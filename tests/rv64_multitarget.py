#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Run unmodified RV64 images in QEMU user mode, replaying the private host ABI.

Use the local QEMU debug socket to stop at each instruction. Only initial
entry and private ECALL responses come from the model. Check PC and all
32 registers *before* every ECALL, including computed arguments, and
after every native step. Linux never receives a private service number.
"""
import os
import pathlib
import socket
import struct
import subprocess
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parents[1]
BANK = struct.Struct("<33Q")  # x0..x31, PC
ECALL = b"\x73\x00\x00\x00"
RETURN = 1 << 62


def packet(sock, command):
    data = command.encode("ascii")
    sock.sendall(b"$" + data + b"#%02x" % (sum(data) % 256))
    if sock.recv(1) != b"+":
        raise RuntimeError(f"unacknowledged QEMU command {command[:1]}")
    reply = bytearray()
    while b"#" not in reply or len(reply) < reply.index(b"#") + 3:
        part = sock.recv(4096)
        if not part:
            raise RuntimeError("short QEMU reply")
        reply.extend(part)
    body = reply[1:-3]
    if reply[0:1] != b"$" or reply[-3:-2] != b"#" or sum(body) % 256 != int(reply[-2:], 16):
        raise RuntimeError("malformed QEMU reply")
    sock.sendall(b"+")
    return body.decode("ascii")


def probe(sock, code, states):
    if not packet(sock, "?").startswith(("T05", "S05")):
        raise RuntimeError("QEMU was not stopped at entry")
    exit_pc = BANK.unpack(bytes.fromhex(packet(sock, "g")))[32]

    def install(state):
        if packet(sock, "G" + BANK.pack(*state).hex()) != "OK":
            raise RuntimeError("QEMU rejected guest register bank")

    install(states[0])
    calls = 0
    for i, expected in enumerate(states):
        actual = BANK.unpack(bytes.fromhex(packet(sock, "g")))
        if actual != expected:
            diff = [(f"x{j}" if j < 32 else "pc", hex(x), hex(y))
                    for j, (x, y) in enumerate(zip(actual, expected)) if x != y]
            raise RuntimeError(f"step {i}, QEMU vs Lean {diff}")
        pc = actual[32]
        if i == len(states) - 1:
            if pc != RETURN or actual[1] != RETURN or actual[16] != 38 or actual[27] != 18:
                raise RuntimeError("wrong final ABI state")
            break
        if pc % 4 or pc + 4 > len(code):
            raise RuntimeError(f"bad instruction address {pc}")
        if code[pc:pc+4] == ECALL:
            if states[i+1][32] != pc + 8:
                raise RuntimeError("ECALL must skip the service word")
            install(states[i+1])
            calls += 1
        else:
            status = packet(sock, "s")
            if not status.startswith(("T05", "S05")):
                raise RuntimeError(f"step {i} at {pc:#x}, QEMU stopped with {status}")
    if not 0 < calls < len(states) - 1:
        raise RuntimeError("expected both CPU and host steps")
    install([0] * 32 + [exit_pc])
    if packet(sock, "c") != "W00":
        raise RuntimeError("QEMU exit stub failed")
    return len(states) - 1 - calls, calls


def replay(path):
    code = path.read_bytes()
    states = [tuple(map(int, line.split())) for line in path.with_suffix(".trace").read_text().splitlines()]
    if not 0 < len(code) < 65536 or len(states) < 2:
        raise RuntimeError("invalid fixture size")
    # Place the image at its proved address zero. -B translates guest addresses
    # on the host. The Linux exit stub is separate from the image under test.
    source = path.with_suffix(".s")
    source.write_text(f'''.section .image,"ax"
.incbin "{path.name}"
.text
.global _start
_start:
  li a0,0
  li a7,93
  ecall
''')
    elf = path.with_suffix(".elf")
    subprocess.run([os.getenv("CLANG", "clang-19"), "--target=riscv64-linux-gnu",
                    "-march=rv64im", "-mabi=lp64", "-nostdlib", "-static",
                    "-fuse-ld=lld", "-Wl,--section-start=.image=0,-Ttext=0x20000,-e,_start",
                    source.name, "-o", elf.name], cwd=path.parent, check=True)
    with socket.socket(socket.AF_UNIX) as sock:
        sock.settimeout(10)
        # Use a short name for the per-run Unix socket even with a long TMPDIR.
        proc = subprocess.Popen([os.getenv("QEMU_RISCV64", "qemu-riscv64-static"),
                                 "-B", "0x100000000", "-g", "cpu.sock", elf.name],
                                cwd=path.parent)
        pidfile = path.with_suffix(".pid")
        pidfile.write_text(str(proc.pid))
        try:
            for _ in range(500):
                if proc.poll() is not None:
                    raise RuntimeError("QEMU failed to start")
                try:
                    sock.connect(str(path.parent / "cpu.sock"))
                    break
                except (FileNotFoundError, ConnectionRefusedError):
                    time.sleep(.01)
            else:
                raise RuntimeError("QEMU debug socket timeout")
            cpu, host = probe(sock, code, states)
            if proc.wait(timeout=5):
                raise RuntimeError("QEMU failed")
        finally:
            if proc.poll() is None:
                pid = int(pidfile.read_text())
                if pid == proc.pid and subprocess.run(["ps", "-p", str(pid)]).returncode == 0:
                    proc.terminate()
                    proc.wait(timeout=5)
        (path.parent / "cpu.sock").unlink(missing_ok=True)
    print(f"{path.stem}: {cpu} QEMU instructions, {host} replayed ECALLs, "
          f"{len(states)} register banks matched")


def main():
    with tempfile.TemporaryDirectory(prefix="rv.") as tmp:
        folder = pathlib.Path(tmp).resolve()
        subprocess.run(["tests/run_lean.sh", "tests/MultiTargetCompiler.lean", str(folder)],
                       cwd=ROOT, check=True)
        for source in ("imp", "sbpf"):
            for stage in ("raw", "quick", "full", "bits", "licm", "general"):
                replay(folder / f"{source}-{stage}.bin")


if __name__ == "__main__":
    main()
