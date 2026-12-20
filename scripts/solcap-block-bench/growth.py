"""Apply only in an isolated benchmark build of trjitt.

The x64 slow store already knows how to invoke the host and retry on
copy-on-write. A store just beyond an account's current length also needs
that callback. The validator owns the reservation and checks growth limits.
"""

from pathlib import Path

p = Path("Trjitt/Backend/X64EmitOps.lean")
s = p.read_text()
mark = "        let bytes := patchRel32At bytes cowP cowOff"
assert s.count(mark) == 1
p.write_text(
    s.replace(
        mark,
        mark + """
        let bytes := patchRel32At bytes lenLtPatch cowOff
        let bytes := patchRel32At bytes offGtPatch cowOff""",
    )
)
