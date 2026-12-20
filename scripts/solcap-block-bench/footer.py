"""Recover the original signed footer and epoch validator keys from a capture."""

from pathlib import Path
from struct import pack, unpack_from


def unpack_footer(path: Path, side: bytes, slot: int) -> bytes:
    shreds = path.read_bytes()
    data = bytearray()
    pos = 0
    version = None
    index = 0
    while pos < len(shreds):
        (n,) = unpack_from("<H", shreds, pos)
        s = shreds[pos + 2 : pos + 2 + n]
        pos += n + 2
        assert n == len(s) == 1203
        assert s[64] >> 4 in (9, 11)
        sl, i, ver = unpack_from("<QIH", s, 65)
        assert sl == slot and i == index and version in (None, ver)
        version = ver
        index += 1
        (size,) = unpack_from("<H", s, 86)
        assert 88 <= size <= n
        data.extend(s[88:size])
    # Locate the unique footer by the sidecar's bank hash. This is only
    # for framing. The validator computes its bank hash independently.
    at = data.rfind(side[16:48]) - 14
    assert at >= 0 and data[at : at + 11] == bytes(8) + bytes([1, 0, 0])
    n = 13 + unpack_from("<H", data, at + 11)[0]
    marker = data[at : at + n]
    assert len(marker) == n and marker[13] == 1
    pos = 49
    for size in (2048, 8):
        pos += 1 + side[pos] * size
    assert side[pos] == 1 and side[pos + 1 : pos + 9] == marker[46:54]
    pos += 9
    for _ in range(2):
        present = side[pos]
        pos += 1
        if present:
            pos += 12 + 2 * unpack_from("<I", side, pos + 8)[0]
    (count,) = unpack_from("<I", side, pos)
    pos += 4
    assert len(side) == pos + 121 * count
    return pack("<HHI", version, n, count) + marker + side[pos:]
