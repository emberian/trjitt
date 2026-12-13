#!/usr/bin/env python3
"""Fetch the deployed Solana mainnet programs listed in corpus/mainnet.sha256.

Usage: scripts/fetch_mainnet_corpus.py [OUT_DIR]   (default: corpus/mainnet)

Reads the RPC endpoint from $SOLANA_RPC_URL (default: the public mainnet-beta
endpoint). For BPFLoaderUpgradeable programs the ELF is the programdata account
past its 45-byte header, exactly the bytes the runtime loads. Every file is
checked against the manifest; the exit status is 1 if any program has been
upgraded since the README measurements were taken.
"""
import base64
import hashlib
import json
import os
import struct
import sys
import urllib.request

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MANIFEST = os.path.join(ROOT, "corpus", "mainnet.sha256")
RPC = os.environ.get("SOLANA_RPC_URL", "https://api.mainnet-beta.solana.com")
UPGRADEABLE = "BPFLoaderUpgradeab1e11111111111111111111111"
B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def b58encode(b: bytes) -> str:
    n = int.from_bytes(b, "big")
    out = ""
    while n:
        n, r = divmod(n, 58)
        out = B58[r] + out
    return "1" * (len(b) - len(b.lstrip(b"\0"))) + out


def account_data(pubkey: str) -> tuple[str, bytes]:
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": "getAccountInfo",
                       "params": [pubkey, {"encoding": "base64"}]}).encode()
    req = urllib.request.Request(RPC, data=body, headers={"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=60) as resp:
        value = json.loads(resp.read())["result"]["value"]
    if value is None:
        raise RuntimeError(f"account {pubkey} not found")
    return value["owner"], base64.b64decode(value["data"][0])


def program_elf(program_id: str) -> bytes:
    owner, raw = account_data(program_id)
    if owner == UPGRADEABLE:
        tag, = struct.unpack_from("<I", raw, 0)
        if tag != 2:
            raise RuntimeError(f"{program_id}: not a Program account (tag {tag})")
        _, pd = account_data(b58encode(raw[4:36]))
        tag, = struct.unpack_from("<I", pd, 0)
        if tag != 3:
            raise RuntimeError(f"{program_id}: not a ProgramData account (tag {tag})")
        raw = pd[45:]
    if raw[:4] != b"\x7fELF":
        raise RuntimeError(f"{program_id}: not an ELF image")
    return raw


def main() -> int:
    out_dir = sys.argv[1] if len(sys.argv) > 1 else os.path.join(ROOT, "corpus", "mainnet")
    os.makedirs(out_dir, exist_ok=True)
    changed = 0
    for line in open(MANIFEST):
        if not line.strip() or line.startswith("#"):
            continue
        want, name, program_id = line.split()
        path = os.path.join(out_dir, name)
        if os.path.exists(path):
            elf = open(path, "rb").read()
        else:
            elf = program_elf(program_id)
            with open(path, "wb") as f:
                f.write(elf)
        got = hashlib.sha256(elf).hexdigest()
        status = "OK" if got == want else f"CHANGED (now {got})"
        changed += got != want
        print(f"{name:24} {len(elf):>10} B  {status}")
    return 1 if changed else 0


if __name__ == "__main__":
    sys.exit(main())
