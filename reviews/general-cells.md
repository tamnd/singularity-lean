---
title: "Faithfulness review of the cells, the parts, G7 and G0"
item: G1-1
target: G1.4
theorem: "Volume 9, Definition 13.8.1, Definition 14.11.1, Lemma 14.11.2, Definition 14.5.2 and Definition 14.10.2; Volume 10, Definition 0.1.1, Theorem 0.1.4 and Chapter 4"
handbook_path:
  - content/09-open/13-the-cells-of-dimension-four/08-the-complete-case.md
  - content/09-open/14-the-assembly-of-the-open-problem/05-the-ground-field.md
  - content/09-open/14-the-assembly-of-the-open-problem/10-routes-to-the-kernel-g.md
  - content/09-open/14-the-assembly-of-the-open-problem/11-dimension-n-after-the-targets.md
  - content/10-every-dimension/00-the-problem-the-tree-and-the-plan/01-the-statement-and-the-tree.md
  - content/10-every-dimension/04-layer-one/01-cells-and-parts.md
  - content/10-every-dimension/04-layer-one/02-the-counting-lemma.md
handbook_commit: 0e9e561a
lean_statements:
  - Singularity.General.G0
  - Singularity.ResolutionInDim
  - Singularity.IsResolution
  - Singularity.IsVariety
  - Singularity.IsCompleteCase
  - Singularity.General.InCell
  - Singularity.General.IsCompletePart
  - Singularity.General.IsPartZ
  - Singularity.General.IsPartN
  - Singularity.General.LocalUniformizationPartZ
  - Singularity.General.LocalUniformizationPartN
  - Singularity.General.KernelTwoInDim
  - Singularity.General.KernelThreeInDim
  - Singularity.General.KernelThreeEveryDim
  - Singularity.General.G4
  - Singularity.General.G7
  - Singularity.General.G7GroundField.GroundFieldInDim
  - Singularity.General.G7GroundField.GroundFieldAtField
  - Singularity.General.G7GroundField.GroundFieldPointwiseInDim
  - Singularity.General.G7GroundField.GroundFieldAcPerfInDim
  - Singularity.General.G7GroundField.GroundFieldPerfAllInDim
  - Singularity.General.G7GroundField.DescentInsInDim
  - Singularity.General.G7GroundField.DescentGalInDim
lean_proofs:
  - Singularity.General.trichotomy_of_inCell
  - Singularity.General.not_isPartZ_one
  - Singularity.General.kernelThreeInDim_iff_parts
  - Singularity.General.G4_iff_kernelThreeEveryDim
  - Singularity.General.G7GroundField.g7_iff_ground
  - Singularity.General.G0_of_G4_G7_G8
lean_commit: 807fbb3a
reviewers: ["referee agent of the project (Claude)"]
kind: referee reading inside the project, not an outside expert reading
date: 2026-12-06
verdict: sign-off with minor fixes
issue: 1282
---

# Faithfulness review of the cells, the parts, G7 and G0

## Scope

This is item G1-1 of the program (note 22, Section 5), rank 2 of the trust audit of note 10. It compares Lean statements with the handbook, line by line, and asks if each Lean statement says what the handbook says. It covers five groups.

1. The complete case: `Singularity.IsCompleteCase` (`Singularity/Valuation/T6Statements.lean`) and the complete part, against Volume 9, Definition 13.8.1.
2. Rank one: the condition `ringKrullDim V = 1`, against the handbook meaning of "rank one".
3. The cells and the parts: `InCell`, `IsCompletePart`, `IsPartZ`, `IsPartN`, the trichotomy and the convention for `r = 1` in `Singularity/General/G4LayerI/Parts.lean`, the kernels in `Kernels.lean` and the counts in `PartCount.lean` (tamnd/singularity-lean#1259, #1264, #1272), against Volume 9, Definition 14.11.1 and Lemma 14.11.2, and Volume 10, Sections 4.1 and 4.2.
4. G7: the statements in `Singularity/General/G7GroundField/Statements.lean` and `Implications.lean` (#1276), against Volume 9, Definition 14.5.2, Section 14.10 (Definition 14.10.2 and Theorem 14.10.3) and note 20, Section 8.
5. G0: `Singularity.General.G0` (`Singularity/General/Targets.lean`) and `Singularity.ResolutionInDim` (`Singularity/Statements/Main.lean`, `Basic.lean`), against Volume 10, Definition 0.1.1 and Theorem 0.1.4.

This is a reading by an agent inside the project. It is not the outside expert reading that the issue label `expert-review` asks for. So this record does not close that need.

## What was checked

1. Definition 13.8.1 asks for a subfunction field $F_0$ of $F/k$ such that $\nu|_{F_0}$ is an Abhyankar valuation of $F_0/k$ and $F_0$ is dense in $F$. `IsCompleteCase k V` asks for an intermediate field `F₀` of `K/k` with `DenseSubfield V.valuation F₀` and `rationalRank V + residueTrdeg k V = Algebra.trdeg k F₀`. Each intermediate field of a function field is finitely generated over $k$, so `F₀` is a subfunction field. A dense subfield has the value group and the residue field of $F$ (Volume 9, Lemma 3.45.5, part 2; in Lean `valueGroupComap_surjective_of_dense` and `residueTrdeg_le_comap`). So the equation on the invariants of `V` is the Abhyankar equation for $\nu|_{F_0}$. `DenseSubfield v E` says that for each `z` and each `y ≠ 0` some `c ∈ E` has `v (z - c) < v y`, which is density in the topology of $\nu$. Faithful.
2. Rank one. The handbook says that $\nu$ has rank one when its value group is a nonzero subgroup of $\mathbb{R}$, that is, archimedean and not trivial. `ringKrullDim V = 1` says that the valuation ring has Krull dimension one. These are equivalent: `Singularity.T4RationalField.ringKrullDim_eq_one_of_mulArchimedean` and `Singularity.exists_valuation_pow_lt_of_ringKrullDim_eq_one` give the two directions (summary in the docstring of `Singularity/Valuation/T7ClassGeneral.lean`). Faithful.
3. The cell. `InCell k r s V` is `Algebra.trdeg k K = r + s`, `ringKrullDim V = 1`, `residueTrdeg k V = 0` and `rationalRank V = r`. Volume 9, Definition 13.1.4 asks for rank one, $d = 0$ and rational rank $r$ with $s = \operatorname{trdeg}_k F - r$. Over an algebraically closed field, $d = 0$ gives $\kappa_\nu = k$ (Remark 13.1.6). The statements `LocalUniformizationPartZ`, `LocalUniformizationPartN` and `LocalUniformizationNotCompleteCell` add `IsAlgClosed k`, `CharP k p`, `IsFunctionField k K` and `IsScalarTower k V K`, so `V` is a valuation of $K/k$. Faithful.
4. The parts. `IsCompletePart`, `IsPartZ` and `IsPartN` match Definition 14.11.1, part 3, with one change of form: `IsPartZ` asks that the value group be finitely generated in place of $\Gamma \cong \mathbb{Z}^r$. In the cell these are equivalent (`IsPartZ.nonempty_valueGroup_linearEquiv`, Volume 9, Lemma 13.9.1, part 2). `IsPartN` does not ask "not complete". This matches the handbook, which proves it (Proposition 13.8.3, part 1; Lean `IsPartN.not_isCompleteCase`). Faithful.
5. The trichotomy. `trichotomy_of_inCell` is Lemma 14.11.2, part 1, for `s ≥ 2`. It holds over each field `k`, so it is a little stronger than the handbook, which works over an algebraically closed field. Faithful.
6. The convention for `r = 1`. The handbook defines $\mathrm{Z}(r, s)$ for each $r$ with one condition and proves that $\mathrm{Z}(1, m - 1)$ is empty (Lemma 14.11.2, part 2). Lean does the same: `IsPartZ` has no condition on `r`, and `not_isPartZ_one` proves emptiness over an algebraically closed field. So `LocalUniformizationPartZ p 1 s` holds with no hypothesis (`localUniformizationPartZ_one`), and K3 for `r = 1` is the part N alone (`notCompleteCell_one_iff`). Faithful.
7. The kernels. `KernelTwoInDim p m` is `LocalUniformizationDefectOneNotFinitelyGenerated p (m - 1)`: rank one, $d = 0$, rational rank $m - 1$, value group not finitely generated. This is Definition 14.7.1, part 1. For `m = 0` the truncated subtraction gives the cell $(0, 1)$, which is empty because a valuation of rank one has rational rank at least one. The docstring says this. `KernelThreeInDim p m` is local uniformization outside the complete case in each cell `(r, s)` with `r + s = m`, `1 ≤ r` and `2 ≤ s`. This is Definition 14.7.1, part 2, with $1 \le r \le m - 2$. `kernelThreeInDim_iff_parts` is Lemma 14.11.2, part 3. Faithful.
8. The counts. `card_openParts` gives $2m - 5$ open parts in dimension $m$, `card_cellsUpTo` gives $(n - 2)(n - 1)/2 - 1$ cells for $n \ge 3$, and `card_openPartsUpTo` gives $(n - 3)(n - 1)$ parts. These are Lemma 14.11.2, parts 3 and 4. The truncated subtraction was checked by hand for $m \le 3$ and $n \le 4$: each value is the true count. Faithful.
9. G4 and K3. `G4` is $\mathrm{LU}^{\mathrm{ac}}(p, m)$ for each prime $p$ and each $m$. `kernelThreeEveryDim_of_G4` gives K3 for each $m \ge 4$ with no hypothesis. `G4_iff_kernelThreeEveryDim` gives the equivalence with four hypotheses: $\mathrm{LU}(p, 2)$ and $\mathrm{LU}(p, 3)$ (cited), the complete case [KK09, Theorem 1.5] (cited) and G7. The docstring of `G4` gave other hypotheses (finding 1).
10. G7. `GroundFieldInDim p m` is $\mathrm{LU}^{\mathrm{ac}}(p, m) \Rightarrow \mathrm{LU}(p, m)$, Definition 14.5.2, part 1. `GroundFieldAcPerfInDim` and `GroundFieldPerfAllInDim` are parts 2 and 3. `groundFieldInDim_iff_acPerf_and_perfAll` joins them. `GroundFieldPointwiseInDim` is the pointwise form of note 10, Section 2.3, and it implies the global form (`groundFieldInDim_of_pointwise`). `G7` is `GroundFieldInDim p m` for each prime and each `m` (`g7_iff`). Faithful.
11. The descents. `DescentInsInDim` matches Definition 14.10.2, part 1: `a ∈ k` with no `p`-th root in `k`, `k' = k(α)` with `α ^ p = a`, `K'` generated over `K` by `k'`, a valuation `W` of `K'` over `V`, a finite set `s ⊆ V`, and "uniformizing model for $Z$" as `HasRegularCenter`. The handbook says "the extension $\nu'$". Lean takes each `W` with `W.comap = V`; the extension is unique, because $F'/F$ is purely inseparable, so the two agree. `DescentGalInDim` matches part 2 with `PerfectField k`, `FiniteDimensional k k₂` and `IsGalois k k₂`. The handbook puts $k_2$ inside $\bar k$; each finite Galois extension embeds in $\bar k$, so the two agree. `descentInsInDim_and_descentGalInDim_of_groundFieldInDim` is the easy direction of Theorem 14.10.3, part 3. Faithful.
12. G0 and $\mathrm{Res}(p, n)$. Definition 0.1.1 asks: each variety $X$ of dimension at most $n$ over each field $k$ of characteristic $p$ has a proper birational $\pi \colon Y \to X$ with $Y$ regular, $\pi$ an isomorphism over $\operatorname{Reg}(X)$, and $\pi^{-1}(\operatorname{Reg}(X))$ dense in $Y$. A variety is a reduced separated scheme of finite type over $k$. The Lean form, point by point:
    - Field: `k : Type u` with `[Field k] [CharP k p]` and no other condition. Non-perfect fields are included. The docstring of `ResolutionInDim` says so.
    - Variety: `IsVariety X f` is reduced, locally of finite type, quasi-compact and separated over `k`. Finite type is locally of finite type plus quasi-compact. Irreducibility is not asked, as in the handbook.
    - Dimension: `topologicalKrullDim X ≤ n`. The empty scheme is allowed, and it has the trivial resolution.
    - Proper or projective: `IsResolution` asks `IsProper π`. Definition 0.1.1 and Volume 9, Definition 2.5.1 also ask proper. The projective variant is target G1.2, which has no Lean statement yet.
    - Isomorphism over the regular locus: `∃ U : X.Opens, U = regularLocus X ∧ IsIso (π ∣_ U)`. The regular locus of a scheme locally of finite type over a field is open, perfect or not (`Singularity.regularLocus_isOpen_of_field`), so `U` exists, and the condition is the handbook condition.
    - Birational: not a separate field. A reduced scheme of finite type over a field has a dense regular locus (each generic point has a field as local ring). So `π` is an isomorphism over a dense open of `X` whose preimage is dense in `Y` (`IsResolution.dense`). This is birational in the sense of the handbook, also for reducible `X`.
    - Regular: `IsRegularScheme Y`.
    - Vacuity: `Singularity/Fidelity/Positive.lean` proves that the identity of a regular scheme is a resolution (`isResolution_id`). `Singularity/Fidelity/Negative.lean` proves that the codiagonal `X ⊔ X → X` of a scheme with a regular point is not one (`not_isResolution_codiag`), so the condition over the regular locus has content. The empty `Y` is a resolution only when $\operatorname{Reg}(X)$ is empty, that is when `X` is empty. A resolution that exists for trivial reasons would need such a degenerate case, and none exists.
    - Characteristic: `G0` quantifies over primes `p`. Characteristic 0 (Hironaka) is outside G0, as in Problem 0.1.2.
    - Universes: `k`, `X` and `Y` are in one universe `u`, and `G0.{u}` is stated for each `u`. This is the convention of note 10, Section 1.3.
   Faithful.
13. The main arrow. `G0_of_G4_G7_G8` is the definition of `PatchInDim` applied. Volume 10, Theorem 0.1.4 names G4 as "$\mathrm{K3}_m(p)$ for every prime $p$ and every $m \ge 4$" and G7 as "$\mathrm{GF}_m(p)$ for every $m \ge 4$". Lean names G4 as $\mathrm{LU}^{\mathrm{ac}}(p, m)$ for every $m$ and G7 for every $m$, as the table of Section 0.1 does. The forms are equivalent with the cited inputs of G3 (`G4_iff_kernelThreeEveryDim`, `g7_iff_ground`). This is finding 3.
14. The trust tooling. `manifests/statements.sha256` was compared with note 22, line 205, which asks a hashed statement file for each target folder (finding 4).

### Lean faithfulness (checklist of note 10, Section 5.5)

1. Ground field: each field of characteristic `p` in `ResolutionInDim`, `LocalUniformizationInDim`, `GroundFieldInDim` and `DescentInsInDim`; perfect in `DescentGalInDim` and in the first layer; algebraically closed in the cells, the parts and `G4`. Each matches the handbook.
2. Objects: valuation subrings `V` of `K` with `IsScalarTower k V K` (valuations of $K/k$); schemes with a morphism to `Spec k`; function fields by `IsFunctionField` (finitely generated). These match.
3. Dimension and the empty case: the empty variety and the empty cell `(0, 1)` are handled and documented. `topologicalKrullDim` of the empty scheme is `⊥`.
4. Quantifier order: in each statement the field, the function field and the valuation are universal, and the model or the resolution is existential after them. No uniformity is asked that the handbook does not ask.
5. Universes: one universe `u` throughout, as in note 10.
6. Existence or data: each conclusion is a `Prop` with `∃`. No choice of data is asked.
7. Degenerate cases: `Z(1, s)` empty, `K2_0` vacuous, `m ≤ 3` for K3 and GF. Each agrees with the handbook.
8. Fidelity lemmas: for G0, `Fidelity/Positive.lean` and `Fidelity/Negative.lean`. For the parts, `IsPartZ.nonempty_valueGroup_linearEquiv` and `IsPartN.not_isCompleteCase`. The parts $\mathrm{N}(r, s)$ are not empty on paper (Volume 9, Proposition 14.11.4); this is not in Lean.
9. Converse lemma for the hypotheses: the converse of the main arrow (bridge B4 of G1.3) is not in Lean. This is risk R4 of note 10, and it is a planned item of G1.3. No new issue.
10. Cited statements: the complete case (`LocalUniformizationCompleteCase`, [KK09, Theorem 1.5]) and LU in transcendence degree 2 and 3 are hypotheses of the equivalences, not axioms. They are fields of `Singularity.General.KnownInputs` (G3).

## Gaps or findings

1. `Singularity/General/Targets.lean`, docstring of `G4`. It said that G4 "is the same as the kernel `K3_m(p)` for each `m ≥ 4`" given "the reductions of G2.2 and the proved cells with `s ≤ 1` (G4.1)". The Lean equivalence `G4_iff_kernelThreeEveryDim` needs other hypotheses: LU in transcendence degree 2 and 3, the complete case and G7. The direction from G4 to K3 needs none. Fix: state the two directions with their real hypotheses. Fixed in this pull request.
2. `Singularity/General/Targets.lean`, the index. The lines of G3, G4, G7 and G11 named issues that are merged ("Statement: issue G3-1", "Issue G4-1 adds the kernels", "Issue G7-1 adds `GroundFieldInDim`", "Statement: issue G11.3-1"). The statements `Singularity.General.G3`, `KernelTwoInDim`, `KernelThreeInDim`, `GroundFieldInDim` and `Singularity.General.G11` are on main. Fix: give the names and files. Fixed in this pull request.
3. Two forms of G4 and G7. Volume 10, Theorem 0.1.4 names G4 as K3 for $m \ge 4$ and G7 for $m \ge 4$. Lean names them for each $m$, as the table of Section 0.1 does. The forms are equivalent given the cited inputs, and Lean proves it. Fix in Lean: the docstrings of `G4` and `G7` now name the handbook form and the equivalence. Fixed in this pull request. Fix in the handbook: make Theorem 0.1.4 and the table use one form, or say that they are equivalent. Reported in tamnd/singularity-handbook#1287.
4. `manifests/statements.sha256`. `Singularity/General/G4LayerI/Kernels.lean` and `Parts.lean` state the kernels K2 and K3 and the parts, but they were not pinned by hash. Note 22, line 205, asks a hashed statement file for each target folder. Fix: add both files to the manifest, and name the statement files of `Singularity/General/` in `CONTRIBUTING.md`, `README.md` and the pull request template. Fixed in this pull request. `Singularity/General/G3Known/KnownInputs.lean` (statement `G3`) and `Singularity/General/G11Arcs/PthPower.lean` (statement `G11`) are also not pinned. They are outside the scope of this review, and other work is open on them, so this pull request does not pin them. Their owners should add them.
5. `Singularity.IsCompleteCase` takes an `[Algebra k V]` with no `IsScalarTower k V K`. With an unrelated algebra structure the definition still makes sense, because it uses only `V.valuation`, the field `K/k` and `residueTrdeg k V`. Each statement that uses it adds `IsScalarTower k V K`. No fix needed.
6. Volume 9, Definition 14.11.1 says "Lean has no names for the parts", and Lemma 14.11.2 says "this statement is not in Lean". Both are stale: `IsCompletePart`, `IsPartZ`, `IsPartN`, `trichotomy_of_inCell`, `not_isPartZ_one`, `kernelThreeInDim_iff_parts` and the counts of `PartCount.lean` are on main. Volume 10, Section 4.1 (Definition 4.1.7, Theorem 4.1.8 and the status list) and Section 4.2 (Lemma 4.2.2, Theorem 4.2.3 and the status list) say that #1262 and G4-3 are "not on the main branch yet". They are. Fix: update the Lean lines. The handbook is read only for this item. Reported in tamnd/singularity-handbook#1287.
7. Volume 9, Definition 14.5.2 says that "the layer $\mathrm{G}^{\mathrm{ac} \to \mathrm{perf}}_n(p)$ and the form $\mathrm{G}_n(p)$ for $n \ne 4$ are not in Lean". Definition 14.10.2 and Theorem 14.10.3 say "not in Lean". These are stale since #1276: `GroundFieldInDim`, `GroundFieldAcPerfInDim`, `GroundFieldPerfAllInDim`, `DescentInsInDim`, `DescentGalInDim` and the easy direction of Theorem 14.10.3, part 3 (`descentInsInDim_and_descentGalInDim_of_groundFieldInDim`). Fix: update the Lean lines. Reported in tamnd/singularity-handbook#1288.
8. Risk R6 of note 10: the field `cell` of `Singularity.T0OpenInDim.T0OpenKernelsInDim` bundles the complete part with K3. This is not a faithfulness error, because the complete part is cited and `G4_iff_kernelThreeEveryDim` takes it as a separate hypothesis. The split is issue tamnd/singularity-lean#1275 (G4-4). No new issue.
9. Risk R4 of note 10 (vacuity of the hypotheses of the main arrow): the converse (bridge B4) is not in Lean. The handbook proves that the parts $\mathrm{N}(r, s)$ are not empty (Proposition 14.11.4), so K3 is not a statement on an empty class; this is not in Lean either. Both are planned items of G1.3. No new issue.

No finding shows a Lean statement that says something other than the handbook. Findings 1 to 4 are fixed here. Findings 6 and 7 are in the handbook.

## Verdict

Sign-off with minor fixes. `IsCompleteCase`, rank one, the cells, the parts Z and N, the trichotomy, the convention for `r = 1`, the kernels K2 and K3, the counts, the statements of G7 and the descents, and `G0` with `ResolutionInDim` are faithful to the handbook. `ResolutionInDim` covers each field of characteristic `p`, perfect or not, asks a proper (not projective) resolution as the handbook does, is an isomorphism exactly over the regular locus, and gives a birational map. It is not vacuous. The minor gaps are docstrings, the hash manifest and stale Lean lines in the handbook.

## What was not read

1. The Lean proofs. Only the statements, the docstrings and the statements of the bridge lemmas were read. Lean was run on server3 only to build the changed files.
2. The proofs of Volume 9, Lemma 13.9.1, Proposition 13.8.3 and Lemma 3.45.5, which the equivalences use.
3. The definitions under the statements: `IsRegularScheme`, `regularLocus`, `IsAffineModel`, `valuationCenter`, `rationalRank` and `residueTrdeg` were read only at the level of their docstrings and their types.
4. The statements of G3, G8 and G11, and the other targets of `Targets.lean`.
