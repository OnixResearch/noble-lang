"""Bind only the exact Myers regalloc artifact and its location report. Not a general ELF loader."""

import hashlib
import struct
import sys
from pathlib import Path


SOURCE = "10673dc33274998aae22de591b41a198353bd71b378d480bee8f2de23e19e321"
TEXT = "8403213f46a271e46b0d94f573e459aa29e7dc0b67e9df011524f3f9028e461c"
ELF = "62ee863fb3b4fcb731883bb1a1abcfff36539921a725d17f98bdd6d76b61643e"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def bind(source, raw, elf, model, locations, committed):
    if digest(source) != SOURCE:
        raise ValueError("source")
    if digest(model) != TEXT or len(model) != 2195:
        raise ValueError("Lean image")
    if raw != model:
        raise ValueError("raw bytes")
    # The entire ELF pin includes all headers, dynamic symbol name, value,
    # size and dynamic tables. Never generalize this slice check to other ELFs.
    if digest(elf) != ELF:
        raise ValueError("ELF")
    table, = struct.unpack_from("<Q", elf, 32)
    stride, count = struct.unpack_from("<HH", elf, 54)
    loads = []
    for i in range(count):
        kind, flags, off, va, _, size, memsz, _ = struct.unpack_from(
            "<II6Q", elf, table + stride * i
        )
        if kind == 1 and flags & 1:
            loads.append((flags, va, size, memsz, elf[off:off + size]))
    if loads != [(5, 4096, len(model), len(model), model)]:
        raise ValueError("executable PT_LOAD")
    # NobleRegMyersSkeleton is generated from the committed report; the
    # lowering must still emit exactly that report for this source.
    if locations != committed:
        raise ValueError("locations")


def main(directory):
    root = Path(__file__).resolve().parents[2]
    committed = (root / "verification/levenshtein/regmyers.locations.json").read_bytes()
    inputs = [
        (root / "kernels/search/levenshtein.nssa").read_bytes(),
        (directory / "regmyers.bin").read_bytes(),
        (directory / "regmyers.so").read_bytes(),
        (directory.with_name(directory.name + ".lean") / "model.bin").read_bytes(),
        (directory / "regmyers.locations.json").read_bytes(),
    ]
    bind(*inputs, committed)
    for i, reason in enumerate(("source", "raw bytes", "ELF", "Lean image", "locations")):
        changed = inputs.copy()
        mutant = bytearray(inputs[i])
        mutant[0x1000 + 0x696 if i == 2 else 0x696] ^= 1
        changed[i] = mutant
        try:
            bind(*changed, committed)
        except ValueError as error:
            if str(error) != reason:
                raise
        else:
            raise RuntimeError(f"accepted changed {reason}")
    print(f"RegMyers: 2195 bytes, exact executable PT_LOAD and location report, 5 refusals; sha256={TEXT}")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
