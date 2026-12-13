#!/usr/bin/env python3
"""Check that each name a pull request adds to formalization.yaml is a declaration of the build.

Lean can drop a declaration without an error: a warning such as "this tactic is never executed" is then the only trace, the build passes, and the axioms check passes too, because it reads only the declarations that exist. The entries of formalization.yaml name every new declaration, so this script compares them with the record that scripts/Export.lean writes. It reads the record, the formalization.yaml of the pull request and the formalization.yaml of its base. Each name that is new in the pull request, and that has no key `archive: true`, must be a declaration of the record. The script prints each name that is missing and exits with code 1 when it finds one.

Usage: newnames.py RECORD BASE_YAML
"""

import json
import pathlib
import sys

import yaml

ROOT = pathlib.Path(__file__).resolve().parent.parent


def names(path):
    doc = yaml.safe_load(pathlib.Path(path).read_text(encoding="utf-8")) or {}
    results = (doc.get("status") or {}).get("main_results") or []
    out = {}
    for entry in results:
        if isinstance(entry, dict) and "name" in entry:
            out[entry["name"]] = entry.get("archive") is True
    return out


def main(record, base_yaml):
    with open(record, encoding="utf-8") as f:
        decls = json.load(f)["decls"]
    new = names(ROOT / "formalization.yaml")
    old = names(base_yaml)
    added = sorted(n for n, archived in new.items() if n not in old and not archived)
    missing = [n for n in added if n not in decls]
    for n in missing:
        print(f"{n}: listed in formalization.yaml but not a declaration of the build")
    print(f"{len(added)} new names in formalization.yaml, {len(missing)} missing from the build")
    return 1 if missing else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1], sys.argv[2]))
