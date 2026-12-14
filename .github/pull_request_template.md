## What this changes

Write one or two sentences.

## Milestone

Refers to tamnd/singularity#

## Checks

- [ ] `lake build` passes.
- [ ] `sh scripts/scan.sh` passes: no `sorry`, `admit`, `axiom` or `native_decide` outside `Singularity/WIP/`.
- [ ] If a file in `manifests/statements.sha256` changes (`Singularity/Statements/`, `Singularity/General/Targets.lean`, a statement file of the open kernels, or a statement file of a target in `Singularity/General/`, such as `G3Known/KnownInputs.lean`, `G4LayerI/PartCount.lean` or `G11Arcs/PthPower.lean`), `manifests/statements.sha256` changes too, and the pull request has the label `type/statement` if a statement changes.
- [ ] Each new node of the map in tamnd/singularity names the new declaration.
- [ ] The pull request has one `area/*` label and one `type/*` label.
