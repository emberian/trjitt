"""Relink the exact make output with selected test harness objects replaced."""

from pathlib import Path
import hashlib
import shlex
import subprocess
import sys

log = Path("build.log").read_text().splitlines()
flags = shlex.split(
    next(l for l in log if l.startswith("clang-21 ") and "fd_sol_compat.c " in l).split(
        " -MD "
    )[0]
)
link = shlex.split(
    next(l for l in reversed(log) if "libfd_exec_sol_compat.so.tmp &&" in l).split(
        "&&"
    )[1]
)
link = link[: link.index("-o")]
tests = Path("src/flamenco/runtime/tests")


# The harness patch is version-specific. Reject drift before applying edits.
sources = {
    "fd_block_harness": "ade1edbda52c4c806b9feb83a61999a91d71f2682ba76eb89400b9bd0728d512",
    "fd_solfuzz": "65e247c0b2a76d0d80fac07b45d29788aca8ba008979c69c2840edf2b9169997",
    "fd_bpf_loader_program": "55debf7257677601632a1bd89828208064e95176cb4007634aa46071b43d1aff",
}


def replace(name, transform, tests=tests):
    source = (Path("fd") / tests / (name + ".c")).read_text()
    if hashlib.sha256(source.encode()).hexdigest() != sources[name]:
        raise ValueError(f"unexpected Firedancer source for {name}")
    Path(name + ".c").write_text(transform(source))
    subprocess.run(
        [
            *flags,
            "-Isrc",
            "-I" + str(tests),
            "-c",
            "../" + name + ".c",
            "-o",
            "../" + name + ".o",
        ],
        cwd="fd",
        check=True,
    )
    idx = next(i for i, x in enumerate(link) if x.endswith("/" + name + ".o"))
    link[idx] = "-Wl,../" + name + ".o"


replace(
    "fd_solfuzz",
    lambda s: s.replace("= 1024UL;", "= 131072UL;")
    .replace(
        "fd_accdb_footprint( max_live_slots, 0 )",
        "fd_accdb_footprint( max_live_slots, 1 )",
    )
    .replace("NULL, NULL, 0UL, 0 )", "NULL, NULL, 0UL, 1 )")
    .replace("fd_progcache_shmem_min_sz( txn_max )", "(512UL<<20)"),
)


def harness(s):
    s = s.replace("#include <stdlib.h>", '#include <stdlib.h>\n#include "chain.h"')
    s = s.replace(
        "    else          fd_vote_stakes_snap_insert_t_2( vote_stakes, vote_stakes_fork_id, &vote_pubkey, &node_pubkey, stake, commission, no_bls,",
        "    else          fd_vote_stakes_snap_insert_t_2( vote_stakes, vote_stakes_fork_id, &vote_pubkey, &node_pubkey, stake, commission, vote_key(i,&vote_pubkey),",
    )
    s = s.replace(
        "  fd_vote_stakes_refresh(",
        "  fd_vote_stakes_finalize( vote_stakes, parent->vote_stakes_fork_id, FD_VOTE_STAKES_ITER_T_2 );\n  fd_vote_stakes_refresh(",
    )
    s = s.replace(
        "    fd_runtime_block_execute_finalize( runner->bank, runner->accdb, capture_ctx, NULL, (ushort)0, NULL );",
        "    FD_TEST(!fd_runtime_block_execute_finalize( runner->bank, runner->accdb, capture_ctx, &marker.footer, version, NULL ));",
    )
    s = s.replace(
        "  fd_banks_clear_bank(",
        "  read_marker();\n  before_slot((fd_exec_test_block_bank_t *)&test_ctx->bank);\n  fd_banks_clear_bank(",
    )
    s = s.replace(
        "fd_progcache_attach_child( runner->progcache->join, fd_progcache_fork_id_initial() )",
        "runner->progcache->join->shmem->txn.root",
    )
    s = s.replace(
        "fd_progcache_reset( runner->progcache->join );",
        "fd_progcache_advance_root( runner->progcache->join, runner->bank->progcache_fork_id );",
    )
    s = s.replace(
        "fork_id = fd_accdb_attach_child(",
        "fork_id = chain.slot ? chain.fork : fd_accdb_attach_child(",
    )
    s = s.replace("  fd_accdb_purge(", "  if(!chain.enabled) fd_accdb_purge(")
    s = s.replace(
        "  fd_solfuzz_pb_create_feature_accounts(",
        "  if(!chain.slot) fd_solfuzz_pb_create_feature_accounts(",
    )
    s = s.replace(
        "  for( ushort i=0; i<test_ctx->acct_states_count;",
        """  for(uint j=0;j<chain.stake_count;j++)
    fd_solfuzz_block_register_stake_delegation(accdb,fork_id,stake_delegations,chain.stakes+j);
  for( uint i=0; i<test_ctx->acct_states_count;""",
    )
    s = s.replace(
        "    fd_solfuzz_block_register_stake_delegation( accdb,",
        """    if(chain.enabled && !memcmp(test_ctx->acct_states[i].owner,&fd_solana_stake_program_id,32)) {
      FD_TEST(chain.stake_count<2048);
      chain.stakes[chain.stake_count++]=pubkey;
    }
    fd_solfuzz_block_register_stake_delegation( accdb,""",
    )
    s = s.replace(
        "    /* Start saving block",
        "    after_slot(runner->bank);\n    /* Start saving block",
    )
    s = s.replace(
        "    /* Sequential transaction",
        """    char filename[4096];
    snprintf(filename,sizeof filename,"%s/block-%lu.wire",getenv("SOLCAP_DIR"),runner->bank->f.slot);
    FILE *w=fopen(filename,"rb");
    uchar raw[FD_TXN_MTU];
    FD_TEST(w && fread(raw,1,8,w)==8 && !memcmp(raw,"SVMWIRE1",8));
    for(ulong i=0;i<txn_cnt;i++) {
      ushort n;
      FD_TEST(fread(&n,2,1,w)==1 && n==txn_ptrs[i].payload_sz && n<=sizeof(raw));
      FD_TEST(fread(raw,1,n,w)==n && !memcmp(raw,txn_ptrs[i].payload,n));
    }
    FD_TEST(fgetc(w)==EOF);
    fclose(w);
    /* Sequential transaction""",
    )
    s = s.replace(
        "    fd_runtime_block_execute_prepare(",
        """    ulong const *restart=fd_sysvar_cache_last_restart_slot_read(runner->runtime->sysvar_cache);
    FD_TEST(restart);
    runner->bank->f.hard_fork_cnt=1;
    runner->bank->f.hard_forks[0].slot=*restart;
    fd_runtime_block_execute_prepare(""",
    )
    s = s.replace(
        "      txn_out->err.exec_err = res;",
        """      fprintf(stderr,"tx %lu %d %d %u %lu\\n",i,res,txn_out->err.exec_err,
              res ? txn_out->err.custom_err : 0U,
              txn_out->details.compute_budget.compute_unit_limit-txn_out->details.compute_budget.compute_meter);
      txn_out->err.exec_err = res;""",
    )
    return (
        s.replace(
            "    /* Execute the constructed",
            """    long started=fd_log_wallclock();
    long cycle=fd_tickcount();
    ulong ticks_before = runner->runtime->metrics.vm_exec_cum_ticks;
    /* Execute the constructed""",
        )
        .replace(
            "    /* Start saving block",
            """    long ns=fd_log_wallclock()-started;
    fprintf(stderr,"runtime %ld tsc %ld\\n",ns,fd_tickcount()-cycle);
    fprintf(stderr,"VM ticks %lu tx %lu\\n",runner->runtime->metrics.vm_exec_cum_ticks-ticks_before,txn_cnt);
    /* Start saving block""",
        )
        .replace(
            "        fd_runtime_cancel_txn(",
            """        fprintf(stderr,"cancel %lu err %d\\n",i,res);
        fd_runtime_cancel_txn(""",
        )
    )


replace("fd_block_harness", harness)
subprocess.run([*link, "-o", "../stock.next"], cwd="fd", check=True)
Path("stock.next").replace("stock.so")
if "jit" in sys.argv:
    subprocess.run(
        [
            *flags,
            "-Isrc",
            "-I../include",
            "-c",
            "../fd_vm_trjitt_hook.c",
            "-o",
            "../hook.o",
        ],
        cwd="fd",
        check=True,
    )
    replace(
        "fd_bpf_loader_program",
        lambda s: s.replace(
            "int exec_err = fd_vm_exec( vm );",
            "extern int solcap_exec(fd_vm_t *,fd_progcache_rec_t const *); int exec_err = solcap_exec(vm,cache_entry);",
        ),
        tests.parent / "program",
    )
    subprocess.run(
        [
            *link,
            "../hook.o",
            "-L..",
            "-lleansvm_jit",
            "-Wl,-rpath,$ORIGIN",
            "-o",
            "../jit.next",
        ],
        cwd="fd",
        check=True,
    )
    Path("jit.next").replace("jit.so")
