/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3SplitDisc
import Singularity.Valuation.T3BaseChangeHR
import Singularity.Valuation.T3PBasisClosure
import Singularity.Valuation.T3SeparableCoordinate

/-!
# The perfect base and the field of type 4

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box K1 of the proof tree. Box K1 derives the field form `TemkinSplitDiscOver` of Proposition 7.4.15 of Volume 9 of the handbook from the field form `TemkinTypeFourSplit` of [Tem13, Theorem 3.2.3]. The handbook gives this reduction in Theorem 7.4.47, part 2, and Remark 7.4.49. This file proves part 1 of Theorem 7.4.47 in the form of Remark 7.4.49, changes 1 and 2: the closure `\hat P` of the perfect hull of `K` is a base, and the closure `𝕄` of `F.P` is one-dimensional of type 4 over `\hat P`. So `TemkinTypeFourSplit` applies to `\hat P` and `𝕄`.

Let `Ω` be an algebraically closed field of characteristic `p`, complete for a valuation `v` of rank one that is not trivial. Let `K` be a subfield of `Ω`, and let `F` be a field over `K` in `Ω`.

## Main definitions

* `Singularity.T3TypeFourBase.level p K n`: the field `K_n` of the `c ∈ Ω` with `c ^ p ^ n ∈ K`.
* `Singularity.T3TypeFourBase.perfHull p K`: the union `P` of the fields `K_n`, the perfect hull of `K` in `Ω`.
* `Singularity.T3TypeFourBase.closureAlg K`: the closure `C_K` of the field of the elements of `Ω` that are algebraic over `K`.
* `Singularity.T3TypeFourBase.baseField p K`: the closure `\hat P` of `P`.
* `Singularity.T3TypeFourBase.topField p K F`: the closure `𝕄` of the field that `F` and `P` generate.

## Main results

* `Singularity.T3TypeFourBase.exists_mem_closure_union`: an element of the field that a set `S` and an increasing union of fields `A_n` generate lies in the field that `S` and one `A_n` generate.
* `Singularity.T3TypeFourBase.exists_pow_eq_of_mem_topologicalClosure`: Theorem 7.4.47, part 1. The closure of a perfect field is perfect.
* `Singularity.T3TypeFourBase.mem_closureAlg_of_isIntegral`: the field `C_K` is algebraically closed in `Ω`.
* `Singularity.T3TypeFourBase.exists_valuation_ne`: Remark 7.4.49, change 1. The valuation is not trivial on `K`.
* `Singularity.T3TypeFourBase.not_mem_closureAlg`: Theorem 7.4.47, part 1. If `F ⊄ C_K`, then `t ∉ C_K`.
* `Singularity.T3TypeFourBase.exists_isAlgebraic_lt`: Theorem 7.4.47, part 1, and Remark 7.4.49, change 2. The field `𝕄` is transcendentally immediate over `\hat P`.
* `Singularity.T3TypeFourBase.isOneDimTypeFour`: Theorem 7.4.47, part 1. The field `𝕄` is one-dimensional of type 4 over `\hat P`.
* `Singularity.T3TypeFourBase.residueAlgClosed`, `Singularity.T3TypeFourBase.exists_ne_valuation_ne_one` and `Singularity.T3TypeFourBase.isClosedField_baseField`: the other hypotheses of `TemkinTypeFourSplit` for `\hat P`.

## The proofs

Let the residue field of `Ω` be the residue field of `K`: each `a` with `v(a) ≤ 1` has `c ∈ K` with `v(a - c) < 1`. Let the value group of `F` be torsion over the value group of `K`. Let `t ∈ F` be transcendental over `K`, let `F` be finitely generated over `K` and separable over `K(t)`, and let `F ⊄ C_K`.

* The closure of a perfect field is perfect. Let `a` be a limit of elements `d` of `P`, and let `b ^ p = a` in `Ω`. Each `d` has a `p`-th root `d'` in `P`, and `v(b - d') ^ p = v(a - d)`. So `b` is a limit of the elements `d'`.
* The field `C_K` is algebraically closed, by `Singularity.T3SplitDisc.isLimit_of_isIntegral` for the algebraic closure of `K` in `Ω`.
* Remark 7.4.49, change 1. If all values on `K` are `0` or `1`, then by the torsion hypothesis all values on `F` are `0` or `1`. Take `c ∈ K` with `v(t - c) < 1`. Then `t - c ∈ F` has the value `0`, so `t = c ∈ K`. This is false.
* Let `x ∈ 𝕄` be nonzero. Take `y` in the field that `F` and `P` generate with `v(x - y) < v(x)`. Then `y` lies in the field that `F` and `K_n` generate for some `n`, so `y ^ p ^ n ∈ F`. The torsion hypothesis gives `c ∈ K` and `N > 0` with `v(y ^ N) = v(c)`. Take `γ` with `γ ^ N = c`. Then `v(y / γ) = 1`, and some `c₀ ∈ K` has `v(y / γ - c₀) < 1`. The element `α = γ c₀` is algebraic over `K` and `v(x - α) < v(x)`.
* Let `F = K(S)` for a finite set `S`, and let `D` be the closure of `\hat P(t)`. Each `g ∈ S` is algebraic over `K(t) ⊆ D`. So the field `D(S)` is closed (`Singularity.T3PBasisClosure.isClosed_closure_union`). It contains `F` and `P`, so it contains `𝕄`.

## The scope

* The file gives the hypotheses of `TemkinTypeFourSplit` for `\hat P` and `𝕄`. Steps A, B and C of the proof of Theorem 7.4.47, part 2, are in a later module of box K1.
* The handbook states part 1 for `K = k(x)` with the value group `ℤ[1/p] Γ_K` of `\hat P`. The file does not compute the value group. It proves only the properties that `TemkinTypeFourSplit` asks for.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Theorem 7.4.47, part 1, and Remark 7.4.49, changes 1 and 2.
* [Tem13] M. Temkin, Inseparable local uniformization, J. Algebra 373 (2013), Section 3.2 and Theorem 3.2.3.
-/

open IntermediateField Polynomial
open scoped NNReal

namespace Singularity

namespace T3TypeFourBase

open T3QuotedInputs T3PDegreeAtMostM

variable {Ω : Type*} [Field Ω]

section Union

/-- **An increasing union of fields.** Let `A 0 ≤ A 1 ≤ ...` be subfields of `Ω`, and let `S ⊆ Ω`. Each element of the field that `S` and the union of the `A n` generate lies in the field that `S` and one `A n` generate. -/
theorem exists_mem_closure_union {A : ℕ → Subfield Ω} (hA : Monotone A) (S : Set Ω) {x : Ω}
    (hx : x ∈ Subfield.closure (S ∪ ((⨆ n, A n : Subfield Ω) : Set Ω))) :
    ∃ n, x ∈ Subfield.closure (S ∪ (A n : Set Ω)) := by
  have hBm : Monotone fun n => Subfield.closure (S ∪ (A n : Set Ω)) := fun m n h =>
    Subfield.closure_mono (Set.union_subset_union_right S (hA h))
  have hle : Subfield.closure (S ∪ ((⨆ n, A n : Subfield Ω) : Set Ω)) ≤
      ⨆ n, Subfield.closure (S ∪ (A n : Set Ω)) := by
    refine Subfield.closure_le.2 (Set.union_subset (fun y hy => ?_) (fun y hy => ?_))
    · exact (Subfield.mem_iSup_of_directed hBm.directed_le).2
        ⟨0, Subfield.subset_closure (Or.inl hy)⟩
    · obtain ⟨n, hn⟩ := (Subfield.mem_iSup_of_directed hA.directed_le).1 hy
      exact (Subfield.mem_iSup_of_directed hBm.directed_le).2
        ⟨n, Subfield.subset_closure (Or.inr hn)⟩
  exact (Subfield.mem_iSup_of_directed hBm.directed_le).1 (hle hx)

end Union

section Levels

variable {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]

variable (p) in
/-- **The level `K_n`** (Volume 9, Remark 7.4.49 of the handbook). The field of the `c ∈ Ω` with `c ^ p ^ n ∈ K`. -/
def level (K : Subfield Ω) (n : ℕ) : Subfield Ω :=
  K.comap (iterateFrobenius Ω p n)

theorem mem_level {K : Subfield Ω} {n : ℕ} {x : Ω} : x ∈ level p K n ↔ x ^ p ^ n ∈ K := by
  rw [level, Subfield.mem_comap, iterateFrobenius_def]

theorem le_level (K : Subfield Ω) (n : ℕ) : K ≤ level p K n := fun _ hx =>
  mem_level.2 (pow_mem hx _)

theorem level_mono (K : Subfield Ω) : Monotone (level p K) := by
  intro m n h x hx
  rw [mem_level] at hx ⊢
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, pow_mul]
  exact pow_mem hx _

theorem isAlgebraic_of_mem_level {K : Subfield Ω} {n : ℕ} {x : Ω} (hx : x ∈ level p K n) :
    IsAlgebraic K x :=
  IsAlgebraic.of_pow (pow_pos hp.out.pos n)
    (isAlgebraic_algebraMap (⟨x ^ p ^ n, mem_level.1 hx⟩ : K))

/-- **The `p ^ n`-th power of an element of `F.K_n`.** Let `K ≤ F`. Each element `y` of the field that `F` and `K_n` generate has `y ^ p ^ n ∈ F`. -/
theorem pow_mem_of_mem_closure_level {K F : Subfield Ω} (hKF : K ≤ F) {n : ℕ} {y : Ω}
    (hy : y ∈ Subfield.closure ((F : Set Ω) ∪ (level p K n : Set Ω))) : y ^ p ^ n ∈ F := by
  have h : Subfield.closure ((F : Set Ω) ∪ (level p K n : Set Ω)) ≤ level p F n := by
    refine Subfield.closure_le.2 (Set.union_subset (fun x hx => ?_) (fun x hx => ?_))
    · exact mem_level.2 (pow_mem hx _)
    · exact mem_level.2 (hKF (mem_level.1 hx))
  exact mem_level.1 (h hy)

variable (p) in
/-- **The perfect hull `P`** (Volume 9, Theorem 7.4.47 and Remark 7.4.49 of the handbook). The union of the fields `K_n`. -/
def perfHull (K : Subfield Ω) : Subfield Ω :=
  ⨆ n, level p K n

theorem mem_perfHull {K : Subfield Ω} {x : Ω} : x ∈ perfHull p K ↔ ∃ n, x ∈ level p K n :=
  Subfield.mem_iSup_of_directed (level_mono K).directed_le

theorem level_le_perfHull (K : Subfield Ω) (n : ℕ) : level p K n ≤ perfHull p K := fun _ hx =>
  mem_perfHull.2 ⟨n, hx⟩

theorem le_perfHull (K : Subfield Ω) : K ≤ perfHull p K :=
  (le_level K 0).trans (level_le_perfHull K 0)

theorem isAlgebraic_of_mem_perfHull {K : Subfield Ω} {x : Ω} (hx : x ∈ perfHull p K) :
    IsAlgebraic K x := by
  obtain ⟨n, hn⟩ := mem_perfHull.1 hx
  exact isAlgebraic_of_mem_level hn

/-- **The perfect hull is perfect** (Volume 9, Theorem 7.4.47, part 1, of the handbook, by the proof of Corollary 7.4.20). Each element of `P` has a `p`-th root in `P`. -/
theorem exists_pow_eq_of_mem_perfHull [IsAlgClosed Ω] {K : Subfield Ω} {a : Ω}
    (ha : a ∈ perfHull p K) : ∃ b ∈ perfHull p K, b ^ p = a := by
  obtain ⟨n, hn⟩ := mem_perfHull.1 ha
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a hp.out.pos
  refine ⟨b, mem_perfHull.2 ⟨n + 1, ?_⟩, hb⟩
  rw [mem_level, pow_succ', pow_mul, hb]
  exact mem_level.1 hn

end Levels

section ClosureAlg

variable [Valued Ω ℝ≥0]

/-- **The field `C_K`** (Volume 9, Definition 7.4.45 and Remark 7.4.49 of the handbook). The closure of the field of the elements of `Ω` that are algebraic over `K`. -/
noncomputable def closureAlg (K : Subfield Ω) : Subfield Ω :=
  (algebraicClosure K Ω).toSubfield.topologicalClosure

theorem coe_closureAlg (K : Subfield Ω) :
    (closureAlg K : Set Ω) = closure {z : Ω | IsAlgebraic K z} := by
  change closure (algebraicClosure K Ω : Set Ω) = _
  congr 1
  ext z
  exact mem_algebraicClosure_iff

theorem mem_closureAlg {K : Subfield Ω} {x : Ω} :
    x ∈ closureAlg K ↔ x ∈ closure {z : Ω | IsAlgebraic K z} := by
  rw [← coe_closureAlg, SetLike.mem_coe]

theorem isClosed_closureAlg (K : Subfield Ω) : IsClosed (closureAlg K : Set Ω) :=
  Subfield.isClosed_topologicalClosure _

theorem mem_closureAlg_of_isAlgebraic {K : Subfield Ω} {x : Ω} (hx : IsAlgebraic K x) :
    x ∈ closureAlg K :=
  Subfield.le_topologicalClosure _ (show x ∈ algebraicClosure K Ω from
    mem_algebraicClosure_iff.2 hx)

theorem le_closureAlg (K : Subfield Ω) : K ≤ closureAlg K := fun x hx =>
  mem_closureAlg_of_isAlgebraic (isAlgebraic_algebraMap (⟨x, hx⟩ : K))

variable {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]

theorem perfHull_le_closureAlg (K : Subfield Ω) : perfHull p K ≤ closureAlg K := fun _ hx =>
  mem_closureAlg_of_isAlgebraic (isAlgebraic_of_mem_perfHull hx)

variable (p) in
/-- **The base `\hat P`** (Volume 9, Theorem 7.4.47 of the handbook). The closure of the perfect hull `P` of `K`. -/
noncomputable def baseField (K : Subfield Ω) : Subfield Ω :=
  (perfHull p K).topologicalClosure

variable (p) in
/-- **The field `𝕄`** (Volume 9, Theorem 7.4.47 of the handbook). The closure of the field that the set `F` and the perfect hull `P` of `K` generate. -/
noncomputable def topField (K : Subfield Ω) (F : Set Ω) : Subfield Ω :=
  (Subfield.closure (F ∪ (perfHull p K : Set Ω))).topologicalClosure

theorem le_baseField (K : Subfield Ω) : K ≤ baseField p K :=
  (le_perfHull K).trans (Subfield.le_topologicalClosure _)

theorem perfHull_le_baseField (K : Subfield Ω) : perfHull p K ≤ baseField p K :=
  Subfield.le_topologicalClosure _

theorem baseField_le_closureAlg (K : Subfield Ω) : baseField p K ≤ closureAlg K :=
  Subfield.topologicalClosure_minimal _ (perfHull_le_closureAlg K) (isClosed_closureAlg K)

theorem isClosed_baseField (K : Subfield Ω) : IsClosed (baseField p K : Set Ω) :=
  Subfield.isClosed_topologicalClosure _

theorem isClosed_topField (K : Subfield Ω) (F : Set Ω) : IsClosed (topField p K F : Set Ω) :=
  Subfield.isClosed_topologicalClosure _

theorem baseField_le_topField (K : Subfield Ω) (F : Set Ω) : baseField p K ≤ topField p K F :=
  Subfield.topologicalClosure_minimal _
    (le_trans (fun _ hx => Subfield.subset_closure (Or.inr hx) :
      perfHull p K ≤ Subfield.closure (F ∪ (perfHull p K : Set Ω)))
      (Subfield.le_topologicalClosure _)) (isClosed_topField K F)

theorem mem_topField_of_mem {K : Subfield Ω} {F : Set Ω} {x : Ω} (hx : x ∈ F) :
    x ∈ topField p K F :=
  Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inl hx))

end ClosureAlg

section Valued

variable [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

/-- **The field `C_K` is algebraically closed** (Volume 9, Theorem 7.4.47, part 1, of the handbook, by fact (F6)). Let `L ≤ C_K`. Each element of `Ω` that is integral over `L` lies in `C_K`. -/
theorem mem_closureAlg_of_isIntegral [IsAlgClosed Ω] {K L : Subfield Ω} (hL : L ≤ closureAlg K)
    {z : Ω} (hz : IsIntegral L z) : z ∈ closureAlg K := by
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed (R := K)
  have hr : Set.range (algebraMap (algebraicClosure K Ω) Ω) = {z : Ω | IsAlgebraic K z} := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact mem_algebraicClosure_iff.1 a.2
    · intro hy
      exact ⟨⟨y, mem_algebraicClosure_iff.2 hy⟩, rfl⟩
  have h := T3SplitDisc.isLimit_of_isIntegral (Valued.v : Valuation Ω ℝ≥0).valuationSubring
    (A := algebraicClosure K Ω) (fun a ha => by
      rw [hr, T3BaseChangeHR.isLimit_iff_mem_closure, ← mem_closureAlg]
      exact hL ha) hz
  rw [hr, T3BaseChangeHR.isLimit_iff_mem_closure] at h
  exact mem_closureAlg.2 h

/-- **An element outside `C_K` is transcendental** over each subfield `L ≤ C_K`. -/
theorem transcendental_of_not_mem [IsAlgClosed Ω] {K L : Subfield Ω} (hL : L ≤ closureAlg K)
    {z : Ω} (hz : z ∉ closureAlg K) : Transcendental L z := fun h =>
  hz (mem_closureAlg_of_isIntegral hL h.isIntegral)

variable {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]

/-- **The closure of a perfect field is perfect** (Volume 9, Theorem 7.4.47, part 1, of the handbook). Let each element of `P` have a `p`-th root in `P`. Then each element of the closure of `P` has a `p`-th root in the closure of `P`. -/
theorem exists_pow_eq_of_mem_topologicalClosure [IsAlgClosed Ω] {P : Subfield Ω}
    (hP : ∀ a ∈ P, ∃ b ∈ P, b ^ p = a) {a : Ω} (ha : a ∈ P.topologicalClosure) :
    ∃ b ∈ P.topologicalClosure, b ^ p = a := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a hp.out.pos
  refine ⟨b, ?_, hb⟩
  have ha' : a ∈ closure (P : Set Ω) := ha
  change b ∈ closure (P : Set Ω)
  rw [mem_closure_iff_valuation]
  intro ε hε
  obtain ⟨d, hd, hlt⟩ := mem_closure_iff_valuation.1 ha' (ε ^ p) (pow_pos hε p)
  obtain ⟨d', hd', rfl⟩ := hP d hd
  refine ⟨d', hd', ?_⟩
  have e := (frobenius Ω p).map_sub b d'
  simp only [frobenius_def] at e
  have h : Valued.v (b - d') ^ p < ε ^ p := by
    rw [← map_pow, e, hb]
    exact hlt
  exact lt_of_pow_lt_pow_left₀ p zero_le h

theorem exists_pow_eq_of_mem_baseField [IsAlgClosed Ω] {K : Subfield Ω} {a : Ω}
    (ha : a ∈ baseField p K) : ∃ b ∈ baseField p K, b ^ p = a :=
  exists_pow_eq_of_mem_topologicalClosure (fun _ hc => exists_pow_eq_of_mem_perfHull hc) ha

section TypeFour

variable [IsAlgClosed Ω] {K : Subfield Ω} {F : IntermediateField K Ω} {t : Ω}

omit [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [IsAlgClosed Ω] in
theorem mem_of_mem_base {c : Ω} (hc : c ∈ K) : c ∈ F :=
  F.algebraMap_mem ⟨c, hc⟩

omit [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [IsAlgClosed Ω] in
/-- **The valuation is not trivial on `K`** (Volume 9, Remark 7.4.49, change 1, of the handbook). Let the residue field of `Ω` be the residue field of `K`, let the value group of `F` be torsion over the value group of `K`, and let `t ∈ F` be transcendental over `K`. Then some `a ∈ K` has a value that is not `0` or `1`. -/
theorem exists_valuation_ne
    (hres : ∀ a : Ω, Valued.v a ≤ 1 → ∃ c ∈ K, Valued.v (a - c) < 1)
    (htor : ∀ a ∈ F, a ≠ 0 → ∃ m : ℕ, 0 < m ∧ ∃ c ∈ K, Valued.v (a ^ m) = Valued.v c)
    (htF : t ∈ F) (ht : Transcendental K t) :
    ∃ a ∈ K, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1 := by
  by_contra hK'
  have hK : ∀ a ∈ K, Valued.v a ≠ 0 → Valued.v a = 1 := fun a ha h0 =>
    by_contra fun h1 => hK' ⟨a, ha, h0, h1⟩
  have hF : ∀ a ∈ F, a ≠ 0 → Valued.v a = 1 := by
    intro a ha ha0
    obtain ⟨m, hm, c, hc, he⟩ := htor a ha ha0
    have hc1 : Valued.v c = 1 := hK c hc (by
      rw [← he]
      exact (Valuation.ne_zero_iff _).2 (pow_ne_zero m ha0))
    rw [hc1, map_pow] at he
    exact (pow_eq_one_iff_of_nonneg zero_le hm.ne').1 he
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  obtain ⟨c, hc, hlt⟩ := hres t (hF t htF ht0).le
  have hct : t - c ∈ F := sub_mem htF (mem_of_mem_base hc)
  by_cases h0 : t - c = 0
  · exact ht (by rw [sub_eq_zero.1 h0]; exact isAlgebraic_algebraMap (⟨c, hc⟩ : K))
  · exact absurd (hF _ hct h0) hlt.ne

/-- **The coordinate is not in `C_K`** (Volume 9, Theorem 7.4.47, part 1, of the handbook). Let each element of `F` be separable over `K(t)`, and let `F ⊄ C_K`. Then `t ∉ C_K`. -/
theorem not_mem_closureAlg (hsep : ∀ a ∈ F, IsSeparable K⟮t⟯ a)
    (hnot : ∃ a ∈ F, a ∉ closureAlg K) : t ∉ closureAlg K := by
  intro htC
  obtain ⟨a, ha, haC⟩ := hnot
  have hL : K⟮t⟯.toSubfield ≤ closureAlg K := fun _ hx =>
    T3SeparableCoordinate.mem_of_mem_adjoin (le_closureAlg K) htC hx
  have haL : IsIntegral K⟮t⟯.toSubfield a :=
    (T3SeparableCoordinate.isSeparable_of_forall_exists (fun x => ⟨⟨x.1, x.2⟩, rfl⟩)
      (hsep a ha)).isIntegral
  exact haC (mem_closureAlg_of_isIntegral hL haL)

/-- **The field `𝕄` is transcendentally immediate over `\hat P`** (Volume 9, Theorem 7.4.47, part 1, and Remark 7.4.49, change 2, of the handbook). Let the residue field of `Ω` be the residue field of `K`, and let the value group of `F` be torsion over the value group of `K`. Each nonzero `x ∈ 𝕄` has an element `α` that is algebraic over `\hat P` with `v(x - α) < v(x)`. -/
theorem exists_isAlgebraic_lt
    (hres : ∀ a : Ω, Valued.v a ≤ 1 → ∃ c ∈ K, Valued.v (a - c) < 1)
    (htor : ∀ a ∈ F, a ≠ 0 → ∃ m : ℕ, 0 < m ∧ ∃ c ∈ K, Valued.v (a ^ m) = Valued.v c)
    {x : Ω} (hx : x ∈ topField p K (F : Set Ω)) (hx0 : x ≠ 0) :
    ∃ α : Ω, IsAlgebraic (baseField p K) α ∧ Valued.v (x - α) < Valued.v x := by
  have hxv : 0 < Valued.v x := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hx0)
  have hx' : x ∈ closure
      ((Subfield.closure ((F : Set Ω) ∪ (perfHull p K : Set Ω)) : Subfield Ω) : Set Ω) := hx
  obtain ⟨y, hy, hxy⟩ := mem_closure_iff_valuation.1 hx' _ hxv
  have hyx : Valued.v y = Valued.v x :=
    Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap]; exact hxy)
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hyx
    exact hxv.ne hyx
  obtain ⟨n, hn⟩ := exists_mem_closure_union (level_mono (p := p) K) (F : Set Ω) hy
  have hyF : y ^ p ^ n ∈ F :=
    pow_mem_of_mem_closure_level (F := F.toSubfield) (fun _ hc => mem_of_mem_base hc) hn
  obtain ⟨m, hm, c, hc, he⟩ := htor _ hyF (pow_ne_zero _ hy0)
  obtain ⟨N, hNd⟩ : ∃ N, N = p ^ n * m := ⟨_, rfl⟩
  have hN : 0 < N := hNd ▸ Nat.mul_pos (pow_pos hp.out.pos n) hm
  rw [← pow_mul, ← hNd] at he
  have hc0 : c ≠ 0 := fun h => by
    rw [h, map_zero] at he
    exact pow_ne_zero N hy0 ((Valuation.zero_iff _).1 he)
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq c hN
  have hγv : Valued.v γ = Valued.v y := by
    refine (pow_left_inj₀ zero_le zero_le hN.ne').1 ?_
    rw [← map_pow, ← map_pow, hγ, he]
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    rw [map_zero, hyx] at hγv
    exact hxv.ne hγv
  obtain ⟨c₀, hc₀, hlt⟩ := hres (y / γ) (le_of_eq (by
    rw [map_div₀, hγv, div_self ((Valuation.ne_zero_iff _).2 hy0)]))
  have hKB := le_baseField (p := p) K
  refine ⟨γ * c₀, ?_, ?_⟩
  · have hγa : IsAlgebraic (baseField p K) γ := IsAlgebraic.of_pow hN (by
      rw [hγ]
      exact isAlgebraic_algebraMap (⟨c, hKB hc⟩ : baseField p K))
    have hc₀a : IsAlgebraic (baseField p K) c₀ :=
      isAlgebraic_algebraMap (⟨c₀, hKB hc₀⟩ : baseField p K)
    exact mem_algebraicClosure_iff.1 ((algebraicClosure (baseField p K) Ω).mul_mem
      (mem_algebraicClosure_iff.2 hγa) (mem_algebraicClosure_iff.2 hc₀a))
  · have e1 : γ * (y / γ) = y := by field_simp
    have e : x - γ * c₀ = (x - y) + γ * (y / γ - c₀) := by
      rw [mul_sub, e1]
      ring
    rw [e]
    refine Valuation.map_add_lt _ hxy ?_
    rw [map_mul, ← hyx, ← hγv]
    exact mul_lt_of_lt_one_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hγ0)) hlt

variable [CompleteSpace Ω]

/-- **The field `𝕄` is one-dimensional of type 4 over `\hat P`** (Volume 9, Theorem 7.4.47, part 1, and Remark 7.4.49, change 2, of the handbook). Let the residue field of `Ω` be the residue field of `K`, and let the value group of `F` be torsion over the value group of `K`. Let `F` be finitely generated over `K`, let `t ∈ F` be transcendental over `K`, let each element of `F` be separable over `K(t)`, and let `F ⊄ C_K`. Then `𝕄` is one-dimensional of type 4 over `\hat P`, with the coordinate `z = t`. -/
theorem isOneDimTypeFour
    (hres : ∀ a : Ω, Valued.v a ≤ 1 → ∃ c ∈ K, Valued.v (a - c) < 1)
    (htor : ∀ a ∈ F, a ≠ 0 → ∃ m : ℕ, 0 < m ∧ ∃ c ∈ K, Valued.v (a ^ m) = Valued.v c)
    (hFG : F.FG) (htF : t ∈ F) (ht : Transcendental K t) (hsep : ∀ a ∈ F, IsSeparable K⟮t⟯ a)
    (hnot : ∃ a ∈ F, a ∉ closureAlg K) :
    IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring (baseField p K)
      (topField p K (F : Set Ω)) where
  le := baseField_le_topField K _
  coord := by
    classical
    obtain ⟨S, hS⟩ := hFG
    obtain ⟨a₀, ha₀, hv⟩ := exists_valuation_ne hres htor htF ht
    have hKP := le_baseField (p := p) K
    have hKD : K ≤ adjoinClosure (baseField p K) t :=
      hKP.trans (le_adjoinClosure _ _)
    have htD : t ∈ adjoinClosure (baseField p K) t := mem_adjoinClosure _ _
    have hsepD : ∀ a ∈ F, IsSeparable (adjoinClosure (baseField p K) t) a := fun a ha =>
      T3SeparableCoordinate.isSeparable_of_forall_exists
        (fun x => ⟨⟨x.1, T3SeparableCoordinate.mem_of_mem_adjoin hKD htD x.2⟩, rfl⟩) (hsep a ha)
    have hSF : ∀ g ∈ S, g ∈ F := fun g hg => by
      rw [← hS]
      exact subset_adjoin K (S : Set Ω) hg
    refine ⟨t, mem_topField_of_mem htF, ?_, S, fun g hg => ⟨mem_topField_of_mem (hSF g hg), ?_⟩,
      ?_⟩
    · rw [T3BaseChangeHR.isLimit_iff_mem_closure]
      intro h
      exact not_mem_closureAlg hsep hnot
        (closure_minimal (fun x hx => mem_closureAlg_of_isIntegral (baseField_le_closureAlg K)
          (IsAlgebraic.isIntegral hx)) (isClosed_closureAlg K) h)
    · have hgi : IsIntegral K⟮t⟯ g := (hsep g (hSF g hg)).isIntegral
      refine ⟨(minpoly K⟮t⟯ g).map (algebraMap K⟮t⟯ Ω),
        Polynomial.map_ne_zero (minpoly.ne_zero hgi), fun i => ?_, ?_⟩
      · rw [Polynomial.coeff_map]
        refine isLimit_of_mem _ (T3SeparableCoordinate.mem_of_mem_adjoin
          (hKP.trans fun x hx => Subfield.subset_closure (Set.mem_insert_of_mem t hx))
          (Subfield.subset_closure (Set.mem_insert t _)) (coeff (minpoly K⟮t⟯ g) i).2)
      · rw [Polynomial.eval_map_algebraMap, minpoly.aeval]
    · intro y hy
      have hcl := T3PBasisClosure.isClosed_closure_union (isClosed_adjoinClosure _ t)
        ⟨a₀, hKD ha₀, hv⟩ S (fun g hg => (hsepD g (hSF g hg)).isIntegral)
      have hle : Subfield.closure ((F : Set Ω) ∪ (perfHull p K : Set Ω)) ≤
          Subfield.closure ((adjoinClosure (baseField p K) t : Set Ω) ∪ S) := by
        refine Subfield.closure_le.2 (Set.union_subset (fun a ha => ?_) (fun a ha => ?_))
        · rw [← hS] at ha
          have h : adjoin K (S : Set Ω) ≤
              (Subfield.closure ((adjoinClosure (baseField p K) t : Set Ω) ∪ S)).toIntermediateField
                (fun c => Subfield.subset_closure (Or.inl (hKD c.2))) :=
            adjoin_le_iff.2 fun g hg => Subfield.subset_closure (Or.inr hg)
          exact h ha
        · exact Subfield.subset_closure
            (Or.inl (le_adjoinClosure _ t (perfHull_le_baseField K ha)))
      have hM := Subfield.topologicalClosure_minimal _ hle hcl hy
      refine Subfield.closure_mono ?_ hM
      rintro x (hx | hx)
      · exact Or.inr (T3BaseChangeHR.isLimit_iff_mem_closure.2 hx)
      · exact Or.inl hx
  approx := by
    have he := Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)
    intro x hx hx0
    obtain ⟨α, hα, hlt⟩ := exists_isAlgebraic_lt hres htor hx hx0
    exact ⟨α, hα, he.lt_iff_lt.1 hlt⟩

omit [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [IsAlgClosed Ω] [CompleteSpace Ω] in
/-- **The residue field of `\hat P` is algebraically closed** (Volume 9, Remark 7.4.49, change 2, of the handbook). It is the residue field of `Ω`, because `K ⊆ \hat P`. -/
theorem residueAlgClosed (hres : ∀ a : Ω, Valued.v a ≤ 1 → ∃ c ∈ K, Valued.v (a - c) < 1) :
    ResidueAlgClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring (baseField p K) := by
  have he := Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)
  intro x _ hx
  obtain ⟨c, hc, hlt⟩ := hres x (he.le_one_iff_le_one.2 hx)
  exact ⟨c, le_baseField K hc, he.lt_one_iff_lt_one.1 hlt⟩

omit [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [IsAlgClosed Ω] [CompleteSpace Ω] in
/-- **The base `\hat P` is not trivially valued** (Volume 9, Remark 7.4.49, change 1, of the handbook), in the form of `TemkinTypeFourSplit`. -/
theorem exists_ne_valuation_ne_one
    (hres : ∀ a : Ω, Valued.v a ≤ 1 → ∃ c ∈ K, Valued.v (a - c) < 1)
    (htor : ∀ a ∈ F, a ≠ 0 → ∃ m : ℕ, 0 < m ∧ ∃ c ∈ K, Valued.v (a ^ m) = Valued.v c)
    (htF : t ∈ F) (ht : Transcendental K t) :
    ∃ a ∈ baseField p K, a ≠ 0 ∧
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation a ≠ 1 := by
  have he := Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)
  obtain ⟨a, ha, h0, h1⟩ := exists_valuation_ne hres htor htF ht
  exact ⟨a, le_baseField K ha, (Valuation.ne_zero_iff _).1 h0,
    fun h => h1 (he.eq_one_iff_eq_one.2 h)⟩

omit [IsAlgClosed Ω] [CompleteSpace Ω] in
/-- **The base `\hat P` is closed**, in the form of `TemkinTypeFourSplit`. -/
theorem isClosedField_baseField (K : Subfield Ω) :
    IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring (baseField p K) :=
  T3BaseChangeHR.isClosedField_iff.2 (isClosed_baseField K)

omit [IsAlgClosed Ω] [CompleteSpace Ω] in
/-- **The field `𝕄` is closed**, in the form of `TemkinTypeFourSplit`. -/
theorem isClosedField_topField (K : Subfield Ω) (F : Set Ω) :
    IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring (topField p K F) :=
  T3BaseChangeHR.isClosedField_iff.2 (isClosed_topField K F)

end TypeFour

end Valued

end T3TypeFourBase

end Singularity
