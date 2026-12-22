import sys, collections
rows = [dict(zip(h, l.rstrip('\n').split('\t'))) for h in [open(sys.argv[1]).readline().rstrip('\n').split('\t')] for l in open(sys.argv[1]).readlines()[1:]]
SYS = {0xb6fc1a11:'abort',0x686093bb:'sol_panic_',0x207559bd:'sol_log_',0x5c2a3178:'sol_log_64_',0x52ba5096:'sol_log_compute_units_',0x717cc4a3:'sol_memcpy_',0x434371f8:'sol_memmove_',0x3770fb22:'sol_memset_',0x5fdcde31:'sol_memcmp_',0xd56b5fe9:'sol_get_clock_sysvar',0xbf7188f6:'sol_get_rent_sysvar',0x13c1b505:'sol_get_sysvar',0x11f49d86:'sol_sha256',0xa226d3eb:'sol_set_return_data',0x5d2245e4:'sol_get_return_data',0x7ef088ca:'sol_log_pubkey',0x7317b434:'sol_log_data',0x85532d94:'sol_get_stack_height',0x9377323c:'sol_create_program_address',0x48504a38:'sol_try_find_program_address',0xa22b9c85:'sol_invoke_signed_rust',0xd7449092:'sol_invoke_signed_c', 0x83f00e8f:'sol_alloc_free_', 0xadb8efc8:'sol_get_processed_sibling_instruction', 0x3b97b73c:'sol_get_fees_sysvar', 0x23a29a61:'sol_get_epoch_schedule_sysvar', 0xd7793abb:'sol_keccak256', 0x174c5122:'sol_blake3', 0x17e40350:'sol_secp256k1_recover', 0xaa2607ca:'sol_curve_validate_point'}
for w in ('1', '8'):
    rs = [r for r in rows if r['disc_width'] == w]
    tot = sum(int(r['calls']) for r in rs); cert = [r for r in rs if r['status'] == 'certified']
    print(f"== disc width {w}: shapes {len(rs)}, calls {tot}; certified shapes {len(cert)}, calls {sum(int(r['calls']) for r in cert)}")
    why = collections.Counter(); whyc = collections.Counter()
    for r in rs:
        if r['status'] != 'certified':
            d = r['detail'].replace('Trjitt.Analysis.Why.', '')
            if d == 'syscall':
                try: h = int(r['detail_insn'].split()[-1]); d = 'syscall:' + SYS.get(h, hex(h))
                except Exception: pass
            if r['status'] != 'refused': d = r['status']
            why[d] += 1; whyc[d] += int(r['calls'])
    for k, v in whyc.most_common(25): print(f"   refused {k:42s} shapes {why[k]:4d} calls {v:5d}")
    progs = collections.OrderedDict()
    for r in rs:
        p = progs.setdefault(r['program'], [0, 0, 0, 0]); p[0] += 1; p[1] += int(r['calls'])
        if r['status'] == 'certified': p[2] += 1; p[3] += int(r['calls'])
    print("   programs with a certified shape:", sum(1 for p in progs.values() if p[2]), "of", len(progs), "; fully certified:", sum(1 for p in progs.values() if p[2] == p[0]))
    for k, p in sorted(progs.items(), key=lambda kv: -kv[1][3]):
        if p[2]: print(f"     {k[:14]:15s} shapes {p[2]}/{p[0]} calls {p[3]}/{p[1]}")
    us = sorted(int(r['analysis_us']) for r in rs if r['analysis_us'].isdigit())
    if us: print("   analysis us per shape: median", us[len(us)//2], "p90", us[int(len(us)*.9)], "max", us[-1], "sum_ms", sum(us)/1000)
