"""Bind only the exact Myers superopt artifact. Not a general ELF loader."""

import hashlib
import struct
import sys
from pathlib import Path


SOURCE = "10673dc33274998aae22de591b41a198353bd71b378d480bee8f2de23e19e321"
TEXT = "66eadb6fad09ae4a37014955e360bd6bc0fa0aab03405ba1d02c84dfb3304010"
ELF = "adb321738040820f39c5c9b7893dac5fabe9f981bc17eba1477fb63a05e86b40"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def bind(source, raw, elf, model):
    if digest(source) != SOURCE:
        raise ValueError("source")
    if digest(model) != TEXT or len(model) != 1917:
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
    root = Path(__file__).resolve().parents[2]
    inputs = [
        (root / "kernels/search/levenshtein.nssa").read_bytes(),
        (directory / "myers.bin").read_bytes(),
        (directory / "myers.so").read_bytes(),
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
    print(f"Myers: 1917 bytes, exact executable PT_LOAD, 4 refusals; sha256={TEXT}")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
