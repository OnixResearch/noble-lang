"""Bind only the exact artifacts the translation-validation proofs decode, with their location
reports: the regalloc and superoptimized Myers kernels and regalloc literal_find. Not a general
ELF loader."""

import hashlib
import struct
import sys
from pathlib import Path


ARTIFACTS = (
    {
        "name": "RegMyers", "stem": "regmyers", "image": "model.bin", "size": 2195, "probe": 0x696,
        "source": "kernels/search/levenshtein.nssa",
        "report": "verification/levenshtein/regmyers.locations.json",
        "SOURCE": "10673dc33274998aae22de591b41a198353bd71b378d480bee8f2de23e19e321",
        "TEXT": "8403213f46a271e46b0d94f573e459aa29e7dc0b67e9df011524f3f9028e461c",
        "ELF": "62ee863fb3b4fcb731883bb1a1abcfff36539921a725d17f98bdd6d76b61643e",
    },
    {
        "name": "SupMyers", "stem": "supmyers", "image": "supmyers.bin", "size": 1917, "probe": 0x696,
        "source": "kernels/search/levenshtein.nssa",
        "report": "verification/levenshtein/supmyers.locations.json",
        "SOURCE": "10673dc33274998aae22de591b41a198353bd71b378d480bee8f2de23e19e321",
        "TEXT": "66eadb6fad09ae4a37014955e360bd6bc0fa0aab03405ba1d02c84dfb3304010",
        "ELF": "adb321738040820f39c5c9b7893dac5fabe9f981bc17eba1477fb63a05e86b40",
    },
    {
        "name": "LitFind", "stem": "litfind", "image": "litfind.bin", "size": 1026, "probe": 0x200,
        "source": "kernels/search/literal_find.nssa",
        "report": "verification/search/literal_find.locations.json",
        "SOURCE": "c12f10eb72b457c83c07de2d01d77743eefc5cfc6eb47d6f8ccdf30e2c6a21b7",
        "TEXT": "89e0087a17e1a09e3a969e75de70e7268ada0b9c9dc692d76c811d8e98bed44e",
        "ELF": "877cce7a006f42c57686a4d7f0d5fa57fa7496f3344f94bc0cdc0e9597add5a5",
    },
)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def bind(pins, source, raw, elf, model, locations, committed):
    if digest(source) != pins["SOURCE"]:
        raise ValueError("source")
    if digest(model) != pins["TEXT"] or len(model) != pins["size"]:
        raise ValueError("Lean image")
    if raw != model:
        raise ValueError("raw bytes")
    # The entire ELF pin includes all headers, dynamic symbol name, value,
    # size and dynamic tables. Never generalize this slice check to other ELFs.
    if digest(elf) != pins["ELF"]:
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
    # The Source module is generated from the committed report; the lowering
    # must still emit exactly that report for this source.
    if locations != committed:
        raise ValueError("locations")


def check(root, directory, pins):
    committed = (root / pins["report"]).read_bytes()
    stem = pins["stem"]
    inputs = [
        (root / pins["source"]).read_bytes(),
        (directory / f"{stem}.bin").read_bytes(),
        (directory / f"{stem}.so").read_bytes(),
        (directory.with_name(directory.name + ".lean") / pins["image"]).read_bytes(),
        (directory / f"{stem}.locations.json").read_bytes(),
    ]
    bind(pins, *inputs, committed)
    probe = pins["probe"]
    for i, reason in enumerate(("source", "raw bytes", "ELF", "Lean image", "locations")):
        changed = inputs.copy()
        mutant = bytearray(inputs[i])
        mutant[0x1000 + probe if i == 2 else probe] ^= 1
        changed[i] = mutant
        try:
            bind(pins, *changed, committed)
        except ValueError as error:
            if str(error) != reason:
                raise
        else:
            raise RuntimeError(f"accepted changed {reason} for {pins['name']}")
    print(f"{pins['name']}: {pins['size']} bytes, exact executable PT_LOAD and location report, "
          f"5 refusals; sha256={pins['TEXT']}")


def main(directory):
    root = Path(__file__).resolve().parents[2]
    for pins in ARTIFACTS:
        check(root, directory, pins)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
