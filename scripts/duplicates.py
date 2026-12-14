#!/usr/bin/env python3
"""Check that no declaration name is declared in two Lean files.

`Singularity.lean` imports every Lean file of the library, so two files that declare the same full name break the build of the whole library, even when each file builds on its own. This happens when two pull requests that add the same name merge close together. Lean accepts the import of two theorems with the same name and the same statement, but the script reports them too, since a later change to one of them breaks the build.

The script reads each Lean file under `Singularity` and `Archive/Singularity` without Lean. It removes comments and strings, follows `namespace`, `section`, `mutual` and `end`, and collects the full names of the declarations made with `theorem`, `lemma`, `def`, `abbrev`, `instance` (when named), `structure`, `class`, `inductive`, `opaque`, `axiom` and `alias`. A name `X.foo` inside `namespace N` is `N.X.foo`, and `_root_.foo` is `foo`. Private declarations are skipped, since their names are local to their file. Auxiliary names (constructors, projections, equation lemmas) are not collected.

The script prints each name declared in more than one file, with the files, and exits with code 1 when it finds one.

With `--statements` the script instead reports the theorems and lemmas whose statements (the text between the name and `:=`, with the spaces normalized) are the same under different names. Such a pair is often a helper lemma proved twice, and one copy can usually go. The report is a list of candidates to read, not a check: it skips statements with `let`, `have` or unbalanced brackets, misses statements that differ only in variable names, and always exits with code 0.
"""

import pathlib
import re
import sys
from collections import defaultdict

ROOT = pathlib.Path(__file__).resolve().parent.parent
TREES = [ROOT / "Singularity", ROOT / "Archive" / "Singularity"]

KEYWORDS = r"theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|axiom|alias"
MODIFIERS = r"private|protected|noncomputable|nonrec|partial|unsafe|scoped|local"
# A declaration: optional attributes, `open ... in` and `set_option ... in` prefixes and modifiers, then the keyword.
DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:open\s+.*?\s+in|set_option\s+\S+\s+\S+\s+in)\s+)*"
    r"(?:@\[[^\]]*\]\s*)*((?:(?:" + MODIFIERS + r")\s+)*)(?:class\s+(?=inductive|abbrev))?"
    r"(" + KEYWORDS + r")\b\s*(.*)$")
NAMESPACE = re.compile(r"^\s*namespace\s+(\S+)")
SECTION = re.compile(r"^\s*(?:noncomputable\s+)?section\b")
MUTUAL = re.compile(r"^\s*mutual\b")
END = re.compile(r"^\s*end\b")
PRIORITY = re.compile(r"^\((?:priority|prio)\s*:=[^)]*\)\s*")
NAME = re.compile(r"^[^\s:({\[⦃⟨]+")


def strip(text: str) -> str:
    """Replace comments and string literals by spaces, keeping the line breaks."""
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        c = text[i]
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
            continue
        if text.startswith("/-", i):
            depth = 1
            i += 2
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append("\n" * text.count("\n", i, j + 1))
            i = j + 1
        elif c == "'" and not (out and (out[-1].isalnum() or out[-1] in "_'!?.")):
            # A character literal such as 'a' or '\n'. A prime that ends a name follows a name
            # character.
            j = text.find("'", i + 2 if text[i + 1 : i + 2] == "\\" else i + 1)
            i = j + 1 if 0 < j < i + 8 else i + 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def declarations(path: pathlib.Path) -> list[tuple[str, int]]:
    """The full names declared in a Lean file, with their line numbers."""
    names = []
    # The stack of open scopes: the namespace components each one adds.
    scopes: list[list[str]] = []
    for lineno, line in enumerate(strip(path.read_text(encoding="utf-8")).split("\n"), 1):
        if m := NAMESPACE.match(line):
            scopes.append(m.group(1).split("."))
            continue
        if SECTION.match(line) or MUTUAL.match(line):
            scopes.append([])
            continue
        if END.match(line):
            if scopes:
                scopes.pop()
            continue
        m = DECL.match(line)
        if not m or "private" in m.group(1).split():
            continue
        rest = m.group(3)
        if m.group(2) == "instance":
            rest = PRIORITY.sub("", rest)
        if m.group(2) == "alias" and rest.startswith("⟨"):
            # `alias ⟨mp, mpr⟩ := h` declares the two directions.
            parts = [p.strip() for p in rest[1:rest.find("⟩")].split(",")]
        else:
            n = NAME.match(rest)
            parts = [n.group(0)] if n else []
        for part in parts:
            if not part or part == "_":
                continue
            # The name stops before the universe parameters of `foo.{u}`.
            part = part.rstrip(".")
            if part.startswith("_root_."):
                full = part[len("_root_."):]
            else:
                full = ".".join([c for s in scopes for c in s] + [part])
            names.append((full, lineno))
    return names


BRACKETS = {"(": ")", "[": "]", "{": "}", "⦃": "⦄", "⟨": "⟩"}
STATEMENT_END = re.compile(r":=|\bwhere\b|^\s*\|", re.M)


def balanced(text: str) -> bool:
    """Whether the brackets of `text` match."""
    stack = []
    for c in text:
        if c in BRACKETS:
            stack.append(BRACKETS[c])
        elif c in BRACKETS.values() and (not stack or stack.pop() != c):
            return False
    return not stack


def statements() -> int:
    """Print the theorems and lemmas with the same statement text under different names."""
    where: dict[str, list[tuple[str, str]]] = defaultdict(list)
    for tree in TREES:
        for path in sorted(tree.rglob("*.lean")):
            rel = path.relative_to(ROOT).as_posix()
            lines = strip(path.read_text(encoding="utf-8")).split("\n")
            for full, lineno in declarations(path):
                if not re.search(r"\b(?:theorem|lemma)\b", lines[lineno - 1]):
                    continue
                text = "\n".join(lines[lineno - 1 : lineno + 40])
                text = re.sub(r"^.*?\b(?:theorem|lemma)\s+\S+", "", text, count=1, flags=re.S)
                end = STATEMENT_END.search(text)
                if not end:
                    continue
                statement = " ".join(text[: end.start()].split())
                if ":" not in statement or not balanced(statement):
                    continue
                if re.search(r"\b(?:letI|haveI|let|have|show)\b", statement):
                    continue
                where[statement].append((full, f"{rel}:{lineno}"))
    groups = 0
    for statement, places in sorted(where.items()):
        if len({full for full, _ in places}) > 1:
            groups += 1
            print(statement)
            for full, place in places:
                print(f"    {full} ({place})")
    print(f"{groups} statements are proved under more than one name")
    return 0


def main() -> int:
    if "--statements" in sys.argv[1:]:
        return statements()
    where: dict[str, list[str]] = defaultdict(list)
    for tree in TREES:
        for path in sorted(tree.rglob("*.lean")):
            rel = path.relative_to(ROOT).as_posix()
            for full, lineno in declarations(path):
                where[full].append(f"{rel}:{lineno}")
    faults = 0
    for full, places in sorted(where.items()):
        files = {p.rsplit(":", 1)[0] for p in places}
        if len(files) > 1:
            faults += 1
            print(f"{full} is declared in {len(files)} files: {', '.join(places)}")
    if faults:
        print(f"{faults} names are declared in more than one file")
        return 1
    print(f"no name is declared in two files ({len(where)} names)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
