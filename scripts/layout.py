"""Check the layout of the Lean library.

The script checks three rules and prints each fault.

1. Each Lean file in `Singularity` starts with a module docstring (`/-!`).
2. Each folder two levels below `Singularity` (for example `Singularity/Alteration/NodeBlowup`) has a root file with the same name (`Singularity/Alteration/NodeBlowup.lean`), and the root file imports each Lean file of the folder.
3. `Singularity.lean` imports each Lean file of `Singularity`, directly or through other files.

The folder `Singularity/WIP` is not checked. The script exits with code 1 when it finds a fault.
"""

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LIB = ROOT / "Singularity"
IMPORT = re.compile(r"^import\s+(Singularity(?:\.\w+)+)\s*$", re.M)


def module(path):
    return ".".join(path.relative_to(ROOT).with_suffix("").parts)


def imports(path):
    return IMPORT.findall(path.read_text(encoding="utf-8"))


def main():
    faults = []
    files = [p for p in LIB.rglob("*.lean") if "WIP" not in p.relative_to(LIB).parts]
    for p in sorted(files):
        if "/-!" not in p.read_text(encoding="utf-8"):
            faults.append(f"{p.relative_to(ROOT)}: the file has no module docstring (/-!)")
    folders = {p.parent for p in files if len(p.relative_to(LIB).parts) >= 3}
    for d in sorted(folders):
        root = d.with_suffix(".lean")
        if not root.exists():
            faults.append(f"{d.relative_to(ROOT)}: the folder has no root file {root.relative_to(ROOT)}")
            continue
        have = set(imports(root))
        for p in sorted(d.glob("*.lean")):
            if module(p) not in have:
                faults.append(f"{root.relative_to(ROOT)}: the root file does not import {module(p)}")
    known = {module(p): p for p in files}
    seen = set()
    todo = imports(ROOT / "Singularity.lean")
    while todo:
        m = todo.pop()
        if m in seen or m not in known:
            continue
        seen.add(m)
        todo.extend(imports(known[m]))
    for m in sorted(set(known) - seen):
        faults.append(f"Singularity.lean: the library does not import {m}")
    for f in faults:
        print(f)
    if faults:
        print(f"{len(faults)} layout faults")
        return 1
    print("the layout of the library is correct")
    return 0


if __name__ == "__main__":
    sys.exit(main())
