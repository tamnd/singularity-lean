# The layout of the Lean library

The library has a main line and an archive. The main line is the code that the proof of the main theorem uses, and the only code that the default build and the build of each pull request compile. The archive is everything else: the older work of the tracks S0 to S9, T1 to T8 and G0 to G12. It still builds, once a week, but a pull request does not wait for it. This file describes the two parts, the rules for each, the checks of the CI and the folders.

The tag `archive/2026-12-07` marks the last commit before the split. Each file of the archive can be read at that tag with its full history.

## The main line

The main line is the import closure of `Singularity/Main.lean`. It is the library `SingularityMain` in `lakefile.toml`, and it is the only default target, so `lake build` builds the main line and nothing else. On 2026-12-07 it had 47 modules and 6,663 lines: `Singularity/Main.lean`, the 24 files of `Singularity/Statements`, the 11 files of `Singularity/Patching` and its root file, the 3 files of `Singularity/Frames`, the files `Scheme/Components`, `Scheme/Reduction`, `Scheme/OneBlowup`, `Scheme/FFiniteResolution` and `Scheme/PatchedResolution`, and the two older modules `Algebra/Regular` and `Hypotheses/Integral`, which they import. The main theorem so far is `resolutionInDim_of_patchedKernelsInDim` in `Singularity/Scheme/PatchedResolution.lean`.

All the code of the main line stays under the root `Singularity` and in the namespace `Singularity`. There is one folder for each part of the book:

| Folder | Contents |
| --- | --- |
| `Singularity/Statements` | The statements, pinned by their hashes in `manifests/statements.sha256` |
| `Singularity/Scheme` | The bridges between the statements and the schemes of Mathlib |
| `Singularity/Patching` | Chapter 10 |
| `Singularity/Frames` | Chapters 8, 9, 11 and 12 |
| `Singularity/Reduction` | Chapters 8, 9, 11 and 12 |
| `Singularity/Monomialization` | Later |
| `Singularity/Flows` | Chapters 17 to 19 |
| `Singularity/Charts` | Later |
| `Singularity/MainTheorem` | Chapters 22 and 25 |
| `Singularity/AllFields` | Chapter 23 |

There is no folder `V10` and no namespace `V10`, even where the file lists of the plan use one. A file of the plan named `V10/X.lean` goes to the folder of its part.

A new file of the main line goes to the folder of its part, and `Singularity/Main.lean` or another file of the main line imports it. Each file of the folders `Statements`, `Patching`, `Frames`, `Reduction`, `Monomialization`, `Flows`, `Charts`, `MainTheorem` and `AllFields` must belong to the main line. The folder `Scheme` also holds older files that the main line does not use yet, so this rule does not apply to it. The main line may import a module outside these folders only if the module is listed in `MAIN_MODULES` in `scripts/layout.py`. Today these are `Singularity.Algebra.Regular`, `Singularity.Hypotheses.Integral`, `Singularity.General.G11Arcs.PthPower`, and `Singularity.Algebra.RegularUFD` with the ten modules of `Singularity/Algebra` that it imports. The main line imports `RegularUFD` for the theorem of Auslander and Buchsbaum, a regular local ring is factorial, which Lemma 12.3.3 uses and Mathlib does not have. The last one imports only Mathlib, and the main line imports it so that the record of each build has `arc_lift_iff`, the Lean form of Proposition 24.4.2 of the handbook (map node SG0V102403). The main line also imports `Singularity.Threefold.Moh.Bound` with `Singularity.Invariant.Residual`, `OrderBlowup` and `Order`, which import only Mathlib and `Singularity.Algebra.HilbertSamuel`, so that the record of each build has Definition 24.2.1, `residualOrderAlong` (map node SG00000013), and Moh's bound, Theorem 24.2.2, `residualOrderAlong_pointChart_le` (map node SG00000015). The main line also imports `Singularity.Algebra.PBasis` and `Singularity.Algebra.PIndependence`, which import only Mathlib: `Singularity/Monomialization/PBasis` builds the absolute `p`-bases of Chapter 3 on their relative `p`-bases instead of defining them again. It also imports `Singularity.Algebra.MacLaneCriterion`, which imports only Mathlib: Theorem 3.2.7 in `Singularity/Monomialization/PBasis/MacLane.lean` uses its form of Definition 3.2.2 and its direction of the criterion of Mac Lane that Mathlib does not have. It also imports `Singularity.Algebra.PBasisSeparable` with `PBasisExistence` and `PBasisDifferentials`, which import only Mathlib and the modules above: Lemma 3.2.6 in `Singularity/Monomialization/PBasis/Degree.lean` uses their transfer of a `p`-basis along a separable algebraic extension. It also imports `Singularity.Algebra.PBasisRing` with `DerivationGradings`, which import only Mathlib: Lemma 3.2.11 and the Taylor map of Theorem 3.3.5 in `Singularity/Monomialization/PBasis/Taylor.lean` use their form `IsRingPBasis` of a `p`-basis, with unique expansions `∑ g_c ^ p x^c`, and its derivations `∂_b`. It also imports `Singularity.Algebra.JacobianSeveral` with `Jacobian` and `RegularLocus`, which import only Mathlib and `Singularity.Algebra.RegularLocalization`: the absolute Jacobian criterion of Theorem 3.3.6 in `Singularity/Monomialization/PBasis/Jacobian.lean` applies their Jacobian criterion for derivations to the absolute derivations. It also imports `Singularity.Valuation.ConvexSubgroup` and `Singularity.Valuation.ZariskiRiemann`, which import only Mathlib: the rank of a valuation, Definition 4.1.2 in `Singularity/Monomialization/Valuation/Basic.lean`, counts convex subgroups in the sense of the first, and the residue transcendence degree and the corank of Definitions 4.1.3 and 4.3.1 take the valuations of `K` trivial on `k` as the points of the Zariski-Riemann space `ZR(K/k)` of Definition 4.2.2 of the second. It also imports `Singularity.Valuation.CompositeValuation` with `Extension.CoarseningValueGroup`, `Extension.Coarsening`, `RankDimension` and `Abhyankar.Basic` of `Singularity/Valuation`, which import only Mathlib and `ConvexSubgroup`: Proposition 4.1.4 in `Singularity/Monomialization/Valuation/Structure.lean` uses their correspondence between primes and convex subgroups, their coarsenings and their composite valuations of Volume 3. It also imports `Singularity.Valuation.Chevalley`, which imports only Mathlib: Proposition 4.4.5 in `Singularity/Monomialization/Valuation/Multiplicativity.lean` uses its theorem of Chevalley, that every valuation ring of `K` is the restriction of a valuation ring of `L`. It also imports `Singularity.Algebra.RegularSmooth` and `Singularity.Algebra.RegularLocusField` with `GenericRegular`, `GenericRegularPerfect`, `FlatDescent` and `SmoothRegular`, through `Singularity/Scheme/RegularSmooth.lean`: Corollary 22.2.3 in `Singularity/MainTheorem/Corollaries.lean` uses that a regular scheme of finite type over a perfect field is smooth, and Theorem 22.1.1 in `Singularity/MainTheorem/Conditional.lean` uses that the regular locus of a scheme of finite type over a field is open. It also imports `Singularity.Algebra.NormalizationCharP` with `Normalization`, which import only Mathlib, and `Singularity.Algebra.AdjoinRootRegular`, through `Singularity/Scheme/AffineDimension.lean`: Proposition 22.3.1 in `Singularity/MainTheorem/SmallDim.lean` uses the finiteness of the normalization of a finitely generated domain over a field (E. Noether) and the equality of the Krull dimension and the transcendence degree of such a domain. It also imports `Singularity.Valuation.Temkin.ArtinSchreierRamified` with `ArtinSchreierValue` and `ValueCosets` of `Singularity/Valuation`, which import only Mathlib: the first criterion of Proposition 19.3.1(c) in `Singularity/Flows/ArtinSchreierRadius.lean` uses their value of `∑_i a_i θ^i` for a root `θ` of `Z^p - Z - f` with `|f| > 1` not a `p`-th power of a value. It also imports `Singularity.Algebra.GradedAwayGenerators`, which imports only Mathlib: the affine case of Proposition 6.1.9 in `Singularity/Scheme/ProjectiveBirationalChart.lean` uses its maps `mapId` between homogeneous localizations and its fractions `Away.mk` with unit denominators. A new entry needs a reason in the pull request.

## The archive

### How it works

The files of the archive move to the folder `Archive/Singularity` and keep their module names. The file `Archive/Singularity/Curves/Affine.lean` is still the module `Singularity.Curves.Affine`, and each `import` line, in this package, in the base package and in the open branches, stays valid. So do the names in `comparator.json` and in `formalization.yaml`, since no declaration changes its name either.

`lakefile.toml` has three libraries, and their order matters:

1. `Singularity`, with the umbrella `Singularity.lean`. It covers all the modules `Singularity.*`, and the umbrella imports the main line and the archive. It is not a default target.
2. `SingularityMain`, with the root `Singularity.Main`. This is the main line and the default target.
3. `SingularityArchive`, with the source folder `Archive`, the root `Archive/SingularityArchive.lean` and one glob for each moved folder, for example `Singularity.Curves.+`, or for each moved single module, for example `Singularity.Valuation.T8RankReduction`. Its root imports the umbrella, so `lake build SingularityArchive` builds everything. It is not a default target.

Lake allows libraries whose module trees overlap. When two libraries can build a module, the library declared last in `lakefile.toml` builds it, and Lake looks for the file in the source folder of that library. So the globs of `SingularityArchive` send each module of a moved folder, and each moved single module, to `Archive`, and every other module `Singularity.*` stays with the library `Singularity` and its files in `Singularity`. A module of the main line can import a module of the archive as far as Lake is concerned. The check of the main line below forbids it.

The archive cannot be a library named `Archive` with modules `Archive.*`, which would be the usual name. Mathlib declares a library `Archive`, and Lake then looks for each module `Archive.*` in the Mathlib package. This is why the modules keep their names and the library is named `SingularityArchive`.

Two mistakes are easy to make and fail in Lake with an unclear message. A new file at the old place of a moved folder, for example `Singularity/Curves/New.lean`, does not build, because Lake looks for it in `Archive/Singularity/Curves`. In the same way a moved single module cannot get a new file at its old place. A module with a file in both trees builds from the copy in `Archive` and ignores the other. `scripts/layout.py` reports both.

### What moved and what stayed

On 2026-12-07 the library had 1,334 modules and 460,376 lines, and 1,287 modules with 453,713 lines were outside the main line. The folders without recent work moved to `Archive/Singularity`:

| Folder | Modules | Last work |
| --- | --- | --- |
| `Bridge` | 1 | No change since 2026-12-04 on main, in an open pull request or on a recent branch |
| `Curves` | 2 | The same |
| `Example` | 15 | The same |
| `Fidelity` | 7 | The same |
| `Known` | 1 | The same |
| `Portfolio` | 1 | The same |

These are 27 modules and 7,048 lines. The folders that are outside the main line but still have work in progress stay in `Singularity` for now, so that the open branches and pull requests that change them do not have to move their files:

| Folder | Modules outside the main line | Why it stays |
| --- | --- | --- |
| `Valuation` | 831 | Targets T5, T7 and T8 and pull request #501 |
| `Algebra` | 148 | Target T8 and branches of T5 and G8 |
| `Invariant` | 106 | A change on 2026-12-07 (#1404) |
| `Surface` | 56 | Target T8 |
| `General` | 55 | The G tracks |
| `Alteration` | 27 | Pull request #793 |
| `Threefold` | 25 | A branch of S6 |
| `Scheme` | 12 | The main line uses the other files of the folder, and targets G8 and T8 change these |

`Singularity/Hypotheses` stays because its only file is in the main line. The default build does not compile these folders either: only the archive build and the umbrella do. They are part of the archive in all but their place on disk.

### Single modules

Since 2026-12-08 a single module may move too, when its folder still has live modules. A glob with the exact module name, for example `Singularity.Valuation.T8RankReduction`, claims it, and its file goes to the same place under `Archive`, for example `Archive/Singularity/Valuation/T8RankReduction.lean`. A module moves this way when it is dead:

1. The main line does not use it, the handbook does not cite it (by a declaration, a namespace or the path of its file), and no module that the handbook cites imports it.
2. In the last 7 days no merged pull request with a milestone M1 to M7 changed it, and no open pull request changes it. Sweeps over the whole library do not count.
3. No open pull request or open issue names it, it is not in `Singularity/General`, and `manifests/` does not pin it.
4. No module excluded by 2 or 3 imports it.

A file inside a folder two levels below `Singularity`, for example `Singularity/Valuation/Temkin/Basic.lean`, moves only with its whole folder and root file, by rule 2 below.

### How to move a folder

When the work in a folder ends, move it in a pull request of its own with the labels `area/lean` and `type/refactor`:

1. `git mv Singularity/X Archive/Singularity/X` and, if there is one, `git mv Singularity/X.lean Archive/Singularity/X.lean`.
2. Add the glob `"Singularity.X.+"` to the library `SingularityArchive` in `lakefile.toml`, and `"Singularity.X"` too if the folder has a root file.
3. Run `python3 scripts/layout.py`.

No import, no declaration and no proof changes. Add `archive: true` to the entries of `formalization.yaml` that the folder declares.

### How to move a single module

1. `git mv Singularity/X/Y.lean Archive/Singularity/X/Y.lean`.
2. Add the glob `"Singularity.X.Y"` to the library `SingularityArchive` in `lakefile.toml`.
3. Change the path of the file in `docs/files.md` and in the docstrings that name it, add `archive: true` to the entries of `formalization.yaml` that the module declares, and run `python3 scripts/layout.py`.

A folder of the main line never moves to the archive. A module of the archive that the main line comes to need moves back to the folder of its part, in the same way in reverse.

### formalization.yaml

An entry of `status.main_results` whose declaration is in a module of `Archive` has the key `archive: true`. On 2026-12-07 these were 140 of the 12,317 entries.

## Rules

1. Each Lean file starts with the copyright header, then the imports, then a module docstring (`/-!`). The docstring names the handbook items that the file proves, lists the main results, and says what is not proved.
2. Each folder two levels below `Singularity`, in `Singularity` or in `Archive/Singularity`, for example `Singularity/Alteration/NodeBlowup`, has a root file with the same name, for example `Singularity/Alteration/NodeBlowup.lean`. The root file imports each file of the folder and lists the files in its docstring.
3. `Singularity.lean` imports each file of the library, in both trees, directly or through a root file.
4. The main line imports no module of the archive, and each of its modules lies in a folder of the main line or is listed in `MAIN_MODULES`. Each file of a folder of the main line other than `Scheme` belongs to the main line.
5. A glob of `SingularityArchive` claims each file of `Archive/Singularity`, for a moved folder or a moved single module. No glob claims a file of `Singularity`, and no module has a file in both trees.
6. A move of files is a refactor PR with the labels `area/lean` and `type/refactor`. It moves files and changes imports and globs only. It does not change a declaration name or a proof.

The script `scripts/layout.py` checks the rules 1 to 5. It reads the import lines and `lakefile.toml` and needs no Lean, so it takes less than a second.

The script `scripts/duplicates.py` checks that no full declaration name is declared in two Lean files of either tree. The build on each pull request builds the main line only, and each file can build on its own, so two pull requests that add the same name break only the umbrella `Singularity.lean`, or a later file that imports both. The script reads the files without Lean and takes a few seconds.

## Builds and CI

| What | Command | When |
| --- | --- | --- |
| The main line | `lake build`, the same as `lake build SingularityMain` | Each pull request and each push to main, in the workflow `build` |
| Everything | `lake build SingularityArchive`, or `lake build Singularity` | Each Sunday and on demand, in the workflow `archive`, and in the weekly workflow `trust` |
| The layout and the separation | `python3 scripts/layout.py` | Each pull request, in the workflow `check` |
| No name declared in two files | `python3 scripts/duplicates.py` | Each pull request, in the workflow `check` |

The workflow `build` gets the Mathlib cache with `lake exe cache get`, restores `.lake/build` with `actions/cache` under a key made of the toolchain, the manifest and a hash of the Lean files of `Singularity`, and builds `SingularityMain`. When the key does not match, it restores the newest cache with the same toolchain and manifest, and Lake rebuilds only what changed. Then it writes the record of the main line with `scripts/Export.lean` and checks the axioms. The workflow `archive` does the same for everything, with its own cache, and uploads the full record as `lean-record-full`. The workflow `trust` builds `SingularityArchive` and checks every module with leanchecker, lean4lean, nanoda and the comparator, so its checks still cover the archive.

## Folders


| Folder | Topic | Handbook | Milestone or track |
| --- | --- | --- | --- |
| `Singularity/Statements` | The main statements and their vocabulary: regular schemes, resolutions, varieties | Volume 0 | S0 |
| `Archive/Singularity/Fidelity` | The proofs that the core problems are special cases of the main statements | Volume 0 | S0 |
| `Archive/Singularity/Bridge` | The comparison with the statements of other projects | Volume 0 | S1 |
| `Singularity/Hypotheses` | Named hypotheses and the reductions to them | Volume 0 | S1 |
| `Archive/Singularity/Known` | The known cases of resolution (dimension 0) | Volume 0 | S2 |
| `Archive/Singularity/Curves` | Curves: normalization and resolution in dimension 1 | Volume 1 | S2 |
| `Singularity/Algebra` | Commutative algebra: regular rings, Cohen structure, excellence, Frobenius, multiplicity, derivations | Volume 1 | S1 to S3 |
| `Singularity/Scheme` | Schemes: dimension, regular locus, patching | Volume 1 | S2 and S3 |
| `Singularity/Invariant` | The invariants of resolution: order, log-Jacobian, the residual order | Volumes 2, 6 and 7 | S3, S6 and S7 |
| `Archive/Singularity/Example` | Computed examples of the handbook | Volumes 1 and 4 | S3 and S4 |
| `Singularity/Surface` | Surfaces: blowups, the embedded resolution of curves, the theorem of Lipman, the ADE examples | Volume 4 | S4 |
| `Singularity/Surface/Blowup` | The blowup of an ideal: the Rees algebra, its charts, and the blowup as `Proj` | Volume 4, Section 1.1 | S4 |
| `Singularity/Surface/Regular` | The regular points of surfaces: the criterion of Lemma 2.3.1 and its uses | Volume 4, Section 2.3, and Volume 1, Example 1.2.11 | S4 |
| `Singularity/Surface/Lipman` | The theorem of Lipman and rational singularities | Volume 4, Chapter 2, and steps of Chapters 1 and 3 | S4 |
| `Singularity/Surface/Embedded` | The embedded resolution of a curve on a regular surface: the blowup of a point of a curve, the delta invariant, and the steps to normal crossings | Volume 4, Chapter 3 | S4 |
| `Singularity/Surface/Examples` | The worked examples: the blowups of the ADE singularities and of other surfaces | Volume 4, Chapters 1 to 3 | S4 |
| `Singularity/Valuation` | Valuations, extensions, the Abhyankar inequality, key polynomials, local uniformization, and the research targets T1 and T2 | Volumes 3, 5 and 9 | S5, T1, T2 and S9 |
| `Singularity/Valuation/Abhyankar` | The Abhyankar inequality and the case of equality | Volume 3, Chapter 2, and Volume 5, Chapter 2 | S5 |
| `Singularity/Valuation/Extension` | Extensions of valuations: the fundamental inequality, the approximation lemma, the coarsening, the defect, the decomposition and inertia fields, the étale generators and the henselization | Volume 3, Chapters 2 and 3, and Volume 5, Lemma 1.3.3 and Example 3.2.1 | S5 |
| `Singularity/Valuation/Uniformization` | Local uniformization in the classical cases: the local uniformization of Zariski in characteristic zero, the monomial valuations and the Perron algorithm | Volume 5, and two results of Volume 3 | S5 |
| `Singularity/Valuation/Temkin` | The inseparable local uniformization of Temkin: the steps of degree `p`, the cone argument and the dominant index, the approximation by `p`-th powers, the Artin-Schreier step and the full normalization | Volume 5, Chapter 4 | S5 |
| `Singularity/Threefold/Polyhedron` | The characteristic polyhedron of Hironaka and the invariants of Cossart and Piltant | Volume 6, Chapter 3, and Volume 7, Section 1.2 | S6 |
| `Singularity/Threefold/Moh` | The bound of Moh and the order of the equations z^p + g | Volume 6, Section 2.3, and Volume 7, Section 1.4 | S6 |
| `Singularity/Threefold/InseparableStep` | The reduction of a purely inseparable step to z^p + g, the order after one blowup, and the statement of Target T7 | Volume 6, Section 2.2, and Volume 9, Section 2.8 | S6 |
| `Singularity/Alteration` | The theorem of de Jong | Volume 8 | S8 |
| `Singularity/Alteration/NodeBlowup` | The node and the charts of its blowup | Volume 8, Chapter 2 | S8 |
| `Singularity/Alteration/Moduli` | The moduli of stable curves as a named hypothesis | Volume 8, Section 2.2 | S8 |
| `Archive/Singularity/Portfolio` | Results of the research notes that have no handbook number yet | Research notes | S7 |
| `Singularity/General` | The general targets G0 to G11 of the target tree: the index `Targets.lean` and one subfolder for each target (`G2Reductions`, `G3Known`, `G4LayerI`, `G5DegreeP`, `G6Defect`, `G7GroundField`, `G8Patching`, `G9Descent`, `G10Invariants` and `G11Arcs`) | Volume 10 | G0 to G11 |
| `Singularity/Patching` | The abstract patching theorem: patching systems, the lemmas of Section 10.3 and the descending induction of Section 10.4 | Volume 10, Chapter 10 | M1 |
| `Singularity/Frames` | Link frames, global property (R), the lexicographic induction and the one blowup theorem | Volume 10, Chapters 9, 11 and 12 | M2 |
| `Singularity/AllFields` | From F-finite fields to all fields: resolution over one field, separably placed subfields, the separable hull, the class (FU), the closure of a `p`-independent set and own-hull fields | Volume 10, Chapter 23 | M7 |

## Planned folders

The milestone issues plan these moves in their Part C. A file of a new step goes to its planned folder at once.

| Folder | Topic | Issue |
| --- | --- | --- |
| `Singularity/Valuation/KeyPolynomial` | Key polynomials and the MacLane-Vaquie chains | tamnd/singularity#6 |
