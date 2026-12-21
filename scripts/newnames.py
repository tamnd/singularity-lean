#!/usr/bin/env python3
"""Check that each name a pull request adds to formalization.yaml is a declaration of the build.

Lean can drop a declaration without an error: a warning such as "this tactic is never executed" is then the only trace, the build passes, and the axioms check passes too, because it reads only the declarations that exist. The entries of formalization.yaml name every new declaration, so this script compares them with the record that scripts/Export.lean writes. It reads the record, the formalization.yaml of the pull request and the formalization.yaml of its base. Each name that is new in the pull request, has no key `archive: true` and is declared in a file of the main line must be a declaration of the record. The files of the main line are the files of the record. The script reads each of them, follows its namespace, section and mutual blocks, and computes the full name of each declaration, so a name counts as declared in the main line only when its full name matches; a name with the same last component in another namespace does not count. A new name declared only outside the main line, for example in a file of Singularity/Algebra that the main line does not import yet, is not built here and is skipped. The script prints each name that is missing and exits with code 1 when it finds one.

Usage: newnames.py RECORD BASE_YAML
"""

import json
import pathlib
import re
import sys

import yaml

# The C parser of libyaml reads formalization.yaml about ten times faster than the pure Python one and
# builds the same document. The safe pure Python loader is the fallback when PyYAML has no libyaml.
LOADER = getattr(yaml, "CSafeLoader", yaml.SafeLoader)

ROOT = pathlib.Path(__file__).resolve().parent.parent


def names(path):
    doc = yaml.load(pathlib.Path(path).read_text(encoding="utf-8"), Loader=LOADER) or {}
    results = (doc.get("status") or {}).get("main_results") or []
    out = {}
    for entry in results:
        if isinstance(entry, dict) and "name" in entry:
            out[entry["name"]] = entry.get("archive") is True
    return out


DECL = re.compile(r"^[^\S\n]*(?:@\[[^\]]*\][^\S\n]*)?(?:(?:private|protected|noncomputable|nonrec|partial|unsafe)[^\S\n]+)*(?:theorem|lemma|def|abbrev|structure|class|instance|inductive|opaque|axiom)[^\S\n]+([^\s:({\[\u2983\u27e8]+)")
NAMESPACE = re.compile(r"^\s*namespace\s+(\S+)\s*$")
SECTION = re.compile(r"^\s*(?:noncomputable\s+)?section(?:\s+\S+)?\s*$")
MUTUAL = re.compile(r"^\s*mutual\s*$")
END = re.compile(r"^\s*end(?:\s+\S+)?\s*$")


def declared(text):
    """Return the full names of the declarations of a Lean source, following its namespaces."""
    out = set()
    stack = []
    comment = 0
    for line in text.splitlines():
        if comment or "/-" in line:
            comment += line.count("/-") - line.count("-/")
            comment = max(comment, 0)
            continue
        m = NAMESPACE.match(line)
        if m:
            stack.append(m.group(1).split("."))
            continue
        if SECTION.match(line) or MUTUAL.match(line):
            stack.append([])
            continue
        if END.match(line):
            if stack:
                stack.pop()
            continue
        m = DECL.match(line)
        if m:
            ident = m.group(1)
            if ident.startswith("_root_."):
                out.add(ident[len("_root_."):])
            else:
                out.add(".".join([c for part in stack for c in part] + [ident]))
    return out


def main(record, base_yaml):
    with open(record, encoding="utf-8") as f:
        decls = json.load(f)["decls"]
    new = names(ROOT / "formalization.yaml")
    old = names(base_yaml)
    added = sorted(n for n, archived in new.items() if n not in old and not archived)
    files = sorted({d["file"] for d in decls.values() if d.get("file")})
    main_line = set()
    for f in files:
        path = ROOT / f
        if path.is_file():
            main_line |= declared(path.read_text(encoding="utf-8"))
    missing = [n for n in added if n not in decls and n in main_line]
    for n in missing:
        print(f"{n}: listed in formalization.yaml but not a declaration of the build")
    print(f"{len(added)} new names in formalization.yaml, {len(missing)} declared in the main line but missing from the build")
    return 1 if missing else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1], sys.argv[2]))
