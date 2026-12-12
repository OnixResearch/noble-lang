"""Bind only the exact, previously timed Blocks artifact. Not a general ELF loader."""

import hashlib
import struct
import sys
from pathlib import Path


SOURCE = "cbfdabc0180b2845e2f427b4433af70e0a7c81eaaeea5a80c43e085b166b6572"
TEXT = "a169460aae4a6206161ed05d1d5b96f6035a2d490b6e9e4f0b734a7c69578449"
ELF = "cabc81b9c6d3a74fc808ca7df66c4ce1d76f466f2f65aa25b561e943923c4742"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def bind(source, raw, elf, model):
    if digest(source) != SOURCE:
        raise ValueError("source")
    if digest(model) != TEXT or len(model) != 3660:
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


def main(directory):
    inputs = [
        (Path(__file__).with_name("blocks.nssa")).read_bytes(),
        (directory / "blocks.bin").read_bytes(),
        (directory / "blocks.so").read_bytes(),
        (directory.with_name(directory.name + ".lean") / "model.bin").read_bytes(),
    ]
    bind(*inputs)
    for i, reason in enumerate(("source", "raw bytes", "ELF", "Lean image")):
        changed = inputs.copy()
        mutant = bytearray(inputs[i])
        mutant[0x1000 + 0x19a if i == 2 else 0x19a] ^= 1
        changed[i] = mutant
        try:
            bind(*changed)
        except ValueError as error:
            if str(error) != reason:
                raise
        else:
            raise RuntimeError(f"accepted changed {reason}")
    print(f"Blocks: 3660 bytes, exact executable PT_LOAD, 4 refusals; sha256={TEXT}")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
