# The layout of the Lean library

This file lists the folders of `Singularity`, their topics, the handbook volumes they prove, and the milestone or track that changes them. The milestones are the issues of the map repository tamnd/singularity. When you add a file, put it in the folder of its topic. When a topic has a subfolder, put the file in the subfolder.

## Rules

1. Each Lean file starts with the copyright header, then the imports, then a module docstring (`/-!`). The docstring names the handbook items that the file proves, lists the main results, and says what is not proved.
2. Each folder two levels below `Singularity`, for example `Singularity/Alteration/NodeBlowup`, has a root file with the same name, for example `Singularity/Alteration/NodeBlowup.lean`. The root file imports each file of the folder and lists the files in its docstring.
3. `Singularity.lean` imports each file of the library, directly or through a root file.
4. A move of files is a refactor PR with the labels `area/lean` and `type/refactor`. It moves files and changes imports only. It does not change a declaration name or a proof.

The script `scripts/layout.py` checks the rules 1 to 3. The CI job "style, scan and hashes" runs it on each PR.

## Folders

| Folder | Topic | Handbook | Milestone or track |
| --- | --- | --- | --- |
| `Singularity/Statements` | The main statements and their vocabulary: regular schemes, resolutions, varieties | Volume 0 | S0 |
| `Singularity/Fidelity` | The proofs that the core problems are special cases of the main statements | Volume 0 | S0 |
| `Singularity/Bridge` | The comparison with the statements of other projects | Volume 0 | S1 |
| `Singularity/Hypotheses` | Named hypotheses and the reductions to them | Volume 0 | S1 |
| `Singularity/Known` | The known cases of resolution (dimension 0) | Volume 0 | S2 |
| `Singularity/Curves` | Curves: normalization and resolution in dimension 1 | Volume 1 | S2 |
| `Singularity/Algebra` | Commutative algebra: regular rings, Cohen structure, excellence, Frobenius, multiplicity, derivations | Volume 1 | S1 to S3 |
| `Singularity/Scheme` | Schemes: dimension, regular locus, patching | Volume 1 | S2 and S3 |
| `Singularity/Invariant` | The invariants of resolution: order, log-Jacobian, the residual order | Volumes 2, 6 and 7 | S3, S6 and S7 |
| `Singularity/Example` | Computed examples of the handbook | Volumes 1 and 4 | S3 and S4 |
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
| `Singularity/Portfolio` | Results of the research notes that have no handbook number yet | Research notes | S7 |
| `Singularity/General` | The general targets G0 to G11 of the target tree: the index `Targets.lean` and one subfolder for each target (`G2Reductions`, `G3Known`, `G4LayerI`, `G5DegreeP`, `G6Defect`, `G7GroundField`, `G8Patching`, `G9Descent`, `G10Invariants` and `G11Arcs`) | Volume 10 | G0 to G11 |
| `Singularity/Patching` | The abstract patching theorem: patching systems, the lemmas of Section 10.3 and the descending induction of Section 10.4 | Volume 10, Chapter 10 | M1 |
| `Singularity/Frames` | Link frames, global property (R), the lexicographic induction and the one blowup theorem | Volume 10, Chapters 9, 11 and 12 | M2 |

## Planned folders

The milestone issues plan these moves in their Part C. A file of a new step goes to its planned folder at once.

| Folder | Topic | Issue |
| --- | --- | --- |
| `Singularity/Valuation/KeyPolynomial` | Key polynomials and the MacLane-Vaquie chains | tamnd/singularity#6 |
