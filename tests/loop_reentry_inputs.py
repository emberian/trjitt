# SPDX-License-Identifier: Apache-2.0
"""Serialize two A→B swaps from the DeFi Braid window's parent accounts."""
from pathlib import Path
from struct import iter_unpack, pack, unpack_from
import sys


def serialize(accounts, key):
    owner, _, _, pool, _ = accounts[key]
    mint_a, mint_b, vault_a, vault_b = [pool[i:i+32] for i in range(32, 160, 32)]
    token = accounts[vault_a][0]
    authority = accounts[vault_a][3][32:64]

    def holders(mint):
        return {data[32:64]: addr for addr, (program, _, _, data, _) in accounts.items()
                if program == token and len(data) >= 136 and data[:32] == mint
                and data[32:64] in accounts and data[32:64] != authority}

    src, dst = holders(mint_a), holders(mint_b)
    user = max(src.keys() & dst.keys(),
               key=lambda u: (unpack_from('<Q', accounts[src[u]][3], 64)[0], u))
    keys = [key, vault_a, vault_b, authority, src[user], dst[user], user, mint_a, mint_b, token]
    data = bytearray(pack('<Q', len(keys)))
    for i, addr in enumerate(keys):
        program, lamports, epoch, value, executable = accounts.get(addr, (bytes(32), 0, 0, b'', 0))
        data.extend(pack('<4BI', 255, i == 6, i in (0, 1, 2, 4, 5), executable, 0))
        data.extend(addr + program + pack('<QQ', lamports, len(value)))
        data.extend(value + bytes(10240 + (-len(value) % 8)) + pack('<Q', epoch))
    data.extend(pack('<QBBBQQ', 19, 1, 1, 0, 10000000, 0) + owner)
    return data


window, out = map(Path, sys.argv[1:])
raw = (window / 'accounts.bin').read_bytes()
rows = iter_unpack('<32s32sQQQIBBHQ', (window / 'accounts.idx').read_bytes())
accounts = {k: (o, lam, epoch, raw[z:z+n], ex)
            for k, o, lam, epoch, z, n, ex, present, *_ in rows if present}
for key, (_, _, _, pool, _) in accounts.items():
    if len(pool) == 1536 and pool[:8] == b'LOPDIARB' and pool[14] in (8, 16):
        (out / f'pool{pool[14]}').write_bytes(serialize(accounts, key))
