#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Fetch the deployed programs of programs.sha256 into a directory and check them.

    fetch_programs.py OUT_DIR

The endpoint is $SOLANA_RPC_URL, by default the public one of mainnet-beta. A file that is there
already is only checked. Deployed programs are upgraded: once one has been, the chain no longer has
the pinned file and this exits with status 1. Then take it from an archive or an older snapshot;
its SHA-256 decides, not where it came from.
"""
import base64
import hashlib
import json
import os
import sys
import time
import urllib.error
import urllib.request
from pathlib import Path

RPC = os.environ.get("SOLANA_RPC_URL", "https://api.mainnet-beta.solana.com")
B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def b58(b):
    n, s = int.from_bytes(b, "big"), ""
    while n:
        n, r = divmod(n, 58)
        s = B58[r] + s
    return "1" * (len(b) - len(b.lstrip(b"\0"))) + s


def account(address):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": "getAccountInfo", "params": [address, {"encoding": "base64"}]}).encode()
    for wait in (2, 5, 10, 20, 0):
        try:
            with urllib.request.urlopen(urllib.request.Request(RPC, body, {"Content-Type": "application/json"}), timeout=120) as r:
                v = json.load(r)["result"]["value"]
            return v["owner"], base64.b64decode(v["data"][0])
        except urllib.error.HTTPError as e:
            if e.code != 429 or not wait:
                raise
            time.sleep(wait)


def elf(address):
    owner, data = account(address)
    if owner.startswith("BPFLoaderUpgradeab1e"):
        data = account(b58(data[4:36]))[1][45:]
    return data


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    out, wrong = Path(sys.argv[1]), 0
    out.mkdir(parents=True, exist_ok=True)
    for line in (Path(__file__).parent / "programs.sha256").read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        want, name, address = line.split()
        path = out / name
        if not path.exists():
            if address == "ROUTER":
                print(f"{name:20} missing: router/build.sh {out}")
                wrong += 1
                continue
            path.write_bytes(elf(address))
        got = hashlib.sha256(path.read_bytes()).hexdigest()
        wrong += got != want
        print(f"{name:20} {'ok' if got == want else 'not the pinned program, ' + got}")
    return wrong != 0


if __name__ == "__main__":
    sys.exit(main())
