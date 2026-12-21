"""Check that formalization.yaml can be read and that each status value is allowed.

The script loads formalization.yaml with a YAML parser and prints the parse error if there is one. Then it checks each entry of `status.main_results`: the entry is a mapping with a `name`, its `status` is one of the allowed values, and its key `archive`, if it has one, is `true`. The key `archive` marks a declaration of a module of the archive (docs/layout.md). The script exits with code 1 when it finds a fault. It needs PyYAML. The CI step installs the package python3-yaml if it is not there.
"""

import pathlib
import sys

import yaml

# The C parser of libyaml reads formalization.yaml about ten times faster than the pure Python one and
# builds the same document. The safe pure Python loader is the fallback when PyYAML has no libyaml.
LOADER = getattr(yaml, "CSafeLoader", yaml.SafeLoader)

ROOT = pathlib.Path(__file__).resolve().parent.parent
FILE = ROOT / "formalization.yaml"
STATUSES = {"proved", "open", "known", "refuted"}


def main():
    try:
        doc = yaml.load(FILE.read_text(encoding="utf-8"), Loader=LOADER)
    except yaml.YAMLError as e:
        print(f"formalization.yaml: the YAML parser fails: {e}")
        return 1
    faults = []
    results = (doc.get("status") or {}).get("main_results") if isinstance(doc, dict) else None
    if not isinstance(results, list):
        faults.append("formalization.yaml: status.main_results is not a list")
        results = []
    for i, entry in enumerate(results):
        if not isinstance(entry, dict) or "name" not in entry:
            faults.append(f"formalization.yaml: entry {i} of status.main_results has no name")
            continue
        status = entry.get("status")
        if status not in STATUSES:
            faults.append(f"formalization.yaml: {entry['name']}: status {status!r} is not one of {', '.join(sorted(STATUSES))}")
        if "archive" in entry and entry["archive"] is not True:
            faults.append(f"formalization.yaml: {entry['name']}: archive is {entry['archive']!r}, and the only allowed value is true")
    for fault in faults:
        print(fault)
    if faults:
        return 1
    archived = sum(1 for e in results if isinstance(e, dict) and e.get("archive") is True)
    print(f"formalization.yaml: ok ({len(results)} entries, {archived} of them in the archive)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
