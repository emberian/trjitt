"""Drive the sol-compat public C ABI. Keep only one input resident."""

import ctypes as c
import os
from pathlib import Path
import resource
import sys
from footer import unpack_footer
import time

if not __debug__:
    raise RuntimeError("assertions required")
lib, start, count, repeats, out = sys.argv[1:]
if int(count) > 1 and int(repeats) != 1:
    raise ValueError("chain state must advance on each call")
os.environ.pop("SOLCAP_CHAIN", None)


def counters(command):
    if "PERF_FIFO" in os.environ:
        ctl = os.environ["PERF_FIFO"]
        with open(ctl, "wb", buffering=0) as f:
            f.write(command + b"\n")
            with open(ctl + ".ack", "rb", buffering=0) as ack:
                assert ack.readline().strip(b"\x00\n") == b"ack"


fd = c.CDLL(lib)
fd.sol_compat_init(3)
buf = c.create_string_buffer(32 << 20)
root = Path(os.environ["SOLCAP_DIR"])
if int(count) > 1:
    os.environ["SOLCAP_CHAIN"] = "1"
out = Path(out)
out.mkdir(exist_ok=True)
for slot in range(int(start), int(start) + int(count)):
    p = root / f"block-{slot}"
    data = p.with_suffix(".blockctx").read_bytes()
    footer = p.with_suffix(".footer").read_bytes()
    assert footer[:8] == b"SOLCAP01" and int.from_bytes(footer[8:16], "little") == slot
    assert footer[48] == int(slot == int(start))
    marker = unpack_footer(root.parent / "blocks" / f"shreds-{slot}.bin", footer, slot)
    marker_fd = os.memfd_create("footer")
    n = os.write(marker_fd, marker)
    assert n == len(marker)
    os.environ["SOLCAP_FOOTER"] = f"/proc/self/fd/{marker_fd}"
    for rep in range(int(repeats)):
        size = c.c_ulong(len(buf))
        if rep == 1:
            counters(b"enable")
        t = time.monotonic_ns()
        ok = fd.sol_compat_block_execute_v1(
            buf, c.byref(size), data, c.c_ulong(len(data))
        )
        ms = (time.monotonic_ns() - t) / 1e6
        if rep == int(repeats) - 1:
            counters(b"disable")
        if not ok:
            raise RuntimeError(f"no BlockEffects for {slot}")
        effects = buf[: size.value]
        path = out / f"{slot}.pb"
        if not path.exists() and lib.endswith("/jit.so"):
            raise RuntimeError("run the interpreter first for reference effects")
        if path.exists():
            assert path.read_bytes() == effects, f"BlockEffects mismatch {slot}"
        else:
            path.write_bytes(effects)
        failed = effects[0] == 8
        # The encoder emits fields 2 and 3 consecutively on success.
        i = 1
        if not failed:
            assert effects[0] == 16
            while effects[i] >= 128:
                i += 1
            i += 1
        match = not failed and effects[i : i + 34] == bytes([26, 32]) + footer[16:48]
        print(
            slot,
            rep,
            round(ms, 3),
            len(effects),
            "error",
            failed,
            "footer",
            match,
            "KiB",
            resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
            flush=True,
        )
        if not match:
            raise RuntimeError("mainnet footer mismatch")

    os.close(marker_fd)
    del data
fd.sol_compat_fini()
