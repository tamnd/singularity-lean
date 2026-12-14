# Contributing

Thank you for your help. Read this file before you open a pull request.

## Before you start

1. Find the node of the map that your work is for. The nodes are in `blueprint/nodes/` of [tamnd/singularity](https://github.com/tamnd/singularity). Each node names the Lean declaration that it needs.
2. Find the milestone issue of the node in [the issues of tamnd/singularity](https://github.com/tamnd/singularity/issues).

## The pull request

1. Use Mathlib style and Mathlib names.
2. Give each definition and each theorem a docstring. In a statement file, the docstring has the informal statement and a reference.
3. Do not put `sorry`, `admit` or `axiom` in the main tree. Put unfinished work in `Singularity/WIP/`.
4. Run `lake build`, `sh scripts/scan.sh`, `python3 scripts/layout.py` and `python3 scripts/duplicates.py` before you push. `lake build` builds the main line only. If you change a folder outside the main line, run `lake build SingularityArchive` too. A new file of the main line goes to the folder of its part, and `Singularity/Main.lean` or another file of the main line imports it. `docs/layout.md` lists the folders.
5. Write "Refers to tamnd/singularity#N" in the description, with the number of the milestone issue.
6. Give the pull request one `area/*` label and one `type/*` label.

## Statements

A change to a file of `Singularity/Statements/` changes the meaning of the project. Such a change needs the label `type/statement`, a new line in `manifests/statements.sha256`, and a reason in the description. The same rule applies to the other files in `manifests/statements.sha256`: the index `Singularity/General/Targets.lean`, the files that state the open kernels in `Singularity/Valuation/` (with `T7Statements.lean`, which states `RegularCenterPthRootStep` for the target G5), and the statement files of the targets in `Singularity/General/` (`G2Reductions/QuasiOrdinary.lean`, `G3Known/KnownInputs.lean`, `G4LayerI/Kernels.lean`, `G4LayerI/Parts.lean`, `G4LayerI/PartCount.lean`, `G5DegreeP/Statements.lean`, `G6Defect/Statements.lean`, `G7GroundField/Statements.lean`, `G9Descent/Statements.lean`, `G10Invariants/Statements.lean`, `G10Invariants/Moh.lean` and `G11Arcs/PthPower.lean`). A change to a docstring of one of these files changes its hash too, so it needs a new line in the manifest.

## Credit

If a file follows the anonymous Lean proof described in `NOTICE.md`, in structure, in the order of its lemmas or in wording, end its module docstring with a section `## Source` that says so and points to `NOTICE.md`. Never reword text to hide where it came from.

A new file gets a row in `docs/files.md`.

## Writing

Write in plain technical English. Use short sentences. Do not use an em dash. Do not break a line in the middle of a sentence in Markdown.
