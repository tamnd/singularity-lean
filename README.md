# singularity-lean

This repository is where we try to prove resolution of singularities in characteristic $p > 0$ in Lean, and where we learn how such a proof is put together.

Resolution of singularities says that every algebraic variety can be replaced by a smooth one without changing the part that was already smooth. Hironaka proved it in characteristic 0 in 1964. In characteristic $p$ it has been known only up to dimension 3, and dimension 4 and higher has been a famous open problem for sixty years.

The rest of this README explains where we are, where the ideas come from, how the work is organized, and how to follow along if you are learning this material yourself. The mathematics that goes with the code is in [The Singularity Handbook](https://github.com/tamnd/singularity-handbook), mainly Volume 10. The map of the whole project is in [tamnd/singularity](https://github.com/tamnd/singularity) and on [singularity.tamnd.com](https://singularity.tamnd.com).

## Where the ideas come from

In December 2026, Bhargav Bhatt and János Kollár posted an anonymous Lean proof of resolution of singularities in positive and mixed characteristic at https://www.math.ias.edu/~bhatt/resolutions/. The current route of this repository is modelled on that proof, and some of our files follow it closely. [NOTICE.md](NOTICE.md) says exactly what we took, how we credit it, and what the licence does and does not cover. Please read it.

We are not the authors of that proof, and this repository is not a copy of it. It is our attempt to rebuild the argument piece by piece, in our own definitions, with every step written down and checked, so that we and others can understand why it works.

## Where we are

The honest summary: **the open case is not proved here yet.**

What we do have is a precise reduction. Over a perfect field of characteristic $p$, the main theorem is proved in Lean from three named statements that are still open in this repository:

- **Statement F**, approximate additive flows (`ApproximateAdditiveFlowOver`);
- **Statement C♭**, stable charts that are compatible with the flows (`StableChartFlatOver`);
- **Statement P**, the patching of frames (`FramePatchingCodimFlatOver`).

The theorem that ties them together is `resolution_of_perfect_of_codimPatchingFlat_charP` in `Singularity/MainTheorem/ConditionalCodimFlat.lean`. Each open statement is a hypothesis of that theorem, never an axiom. Each release in [CHANGELOG.md](CHANGELOG.md) says what moved since the last one.

## How we work

We are learners here, and the way we work is meant to make mistakes visible early. Most of these habits come from ordinary software engineering.

**Statements before proofs.** We write down what we are trying to prove before we try to prove it. The statement files are pinned by hash in `manifests/statements.sha256`, so a statement cannot quietly change to make a proof go through. Changing one is a visible, reviewed event with its own label.

**Open steps are hypotheses.** A result we have not proved yet is a `def ... : Prop`, and the theorems that need it take it as an argument. Nothing is assumed with `axiom`, and `sorry` never reaches the main line.

**Check that a hypothesis can be true.** A conditional theorem is worthless if its hypothesis is false, and we have learned this the hard way. More than once a statement we wrote turned out to be impossible to satisfy, for a reason that was obvious in hindsight. So for every open statement we look for an object that satisfies all its conditions at once, over a perfect field other than $\mathbb F_p$, before we spend time proving it.

**Paper before Lean when we are unsure.** If we are not confident a step is true, someone writes the argument out in ordinary mathematics first, and someone else reads it cold. Lean comes after.

**Small changes, always built.** A pull request changes a few hundred lines at most, does one thing, and is merged only after the full build passes. The library has a main line, which the main theorem imports and which every pull request builds, and an archive of older work, which builds once a week. `docs/layout.md` describes both.

**Write down what each build proves.** `scripts/Export.lean` records every declaration of a build with its type and the axioms it uses, so the status of the project can be read from the record instead of from our claims.

## Earlier attempts

This is not our first route. Before December 2026 we tried several others, organized as tracks S0 to S9, T1 to T8 and G0 to G12. Most of that work did not reach the open case, but a good deal of it is still useful algebra, and some of the current proof imports it. It lives in `Archive/`, still builds, and can be read in full at the tag `archive/2026-12-07`. We may come back to some of these routes later.

## Following along

If you want to learn from this repository rather than contribute to it, here is one way in.

1. Read the first chapters of Volume 10 of the handbook for the shape of the argument.
2. Read `Singularity/Statements/`, starting with `Main.lean`. That is what the project claims, in Lean.
3. Read `Singularity/MainTheorem/ConditionalCodimFlat.lean` to see how the open statements fit together into the main theorem.
4. Pick one open statement and follow its folder: `Singularity/Flows` for F, `Singularity/Charts` for C♭, `Singularity/Patching` and `Singularity/Frames` for P.
5. Use [docs/files.md](docs/files.md), the long index of every file, when you need to find something.

The changelog is also a fair record of the journey, including the wrong turns.

## Build

The package uses Lean `v4.35.0` and Mathlib `v4.35.0`, the same pin as resolutionorg/hironaka, which is our base in characteristic 0. `lake-manifest.json` pins Mathlib to commit `56a0058` (tag `v4.35.0`) and each of its dependencies to one commit, so a clean clone builds with the same packages as a release.

`lake build` builds the main line only. `lake build SingularityArchive` builds everything, archive included.

```sh
lake exe cache get
lake build
lake build SingularityArchive
```

To write the record of the main line, and the record of everything:

```sh
lake env lean --run scripts/Export.lean "$(git rev-parse HEAD)" v4.35.0 "$(date -u +%Y-%m-%d)" Singularity.Main > records/lean.json
lake env lean --run scripts/Export.lean "$(git rev-parse HEAD)" v4.35.0 "$(date -u +%Y-%m-%d)" Singularity > records/lean-full.json
python3 scripts/axioms.py records/lean.json
```

A file that moved to the archive keeps its module name. For example, `Archive/Singularity/Curves/Affine.lean` is still the module `Singularity.Curves.Affine`.

## The base package

The directory `base/` is a second Lake package, `SingularityBase`. It depends on this package and on resolutionorg/hironaka at the commit in `manifests/base.yaml`. The part of hironaka it uses has about 630 files, so the first build is slow. The `base` workflow builds it and keeps the result in the Actions cache.

```sh
cd base
lake exe cache get
lake build SingularityBase
lake env lean --run ../scripts/Export.lean "$(git rev-parse HEAD)" v4.35.0 "$(date -u +%Y-%m-%d)" SingularityBase > ../records/base-charzero.json
```

The base proves Main Theorem I for integral varieties. The step to reduced varieties is `Singularity.Reduction.reductionToIntegral` here, so `resolutionInDim_charZero` gives `ResolutionInDim 0 n` for every `n` with no hypothesis.

A small point that matters: our statements say "regular", not "smooth over $k$". Over an imperfect field a regular variety need not be smooth, and the statement with "smooth" would be false there.

## Rules for contributors

1. No `sorry`, `admit`, `axiom` or `native_decide` in the main tree. Unfinished work goes in `Singularity/WIP/`, which nothing imports. `scripts/scan.sh` checks this.
2. A published theorem that is not formalized yet is a `def ... : Prop` used as a hypothesis, never an `axiom`.
3. The files listed in `manifests/statements.sha256` are frozen. A change to one of them, even to a docstring, must update its hash in the same pull request.
4. If a file follows the anonymous proof described in [NOTICE.md](NOTICE.md), its module docstring says so in a "Source" section.

[CONTRIBUTING.md](CONTRIBUTING.md) has the details.

## Licence

Our own work is under the Apache 2.0 licence, in `LICENSE`. That licence does not extend to work we credit in [NOTICE.md](NOTICE.md).
