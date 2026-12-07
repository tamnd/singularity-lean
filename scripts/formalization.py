"""Check that formalization.yaml can be read and that each status value is allowed.

The script loads formalization.yaml with a YAML parser and prints the parse error if there is one. Then it checks each entry of `status.main_results`: the entry is a mapping with a `name`, and its `status` is one of the allowed values. The script exits with code 1 when it finds a fault. It needs PyYAML. The CI step installs the package python3-yaml if it is not there.
"""

import pathlib
import sys

import yaml

ROOT = pathlib.Path(__file__).resolve().parent.parent
FILE = ROOT / "formalization.yaml"
STATUSES = {"proved", "open", "known", "refuted"}


def main():
    try:
        doc = yaml.safe_load(FILE.read_text(encoding="utf-8"))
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
    for fault in faults:
        print(fault)
    if faults:
        return 1
    print(f"formalization.yaml: ok ({len(results)} entries)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
