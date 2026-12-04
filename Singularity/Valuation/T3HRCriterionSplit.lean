/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3BaseChangeSplit
import Singularity.Valuation.T3HRCriterion

/-!
# A criterion for HR from the split disc

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B8 of the proof tree. It proves Proposition 7.4.25 of Volume 9 of the handbook (Proposition 6.9.14 in Chapter 6), the criterion for HR(`F`) in terms of the split disc of Proposition 7.4.15. Let `d = m + 1`. These statements are equivalent: (1) HR(`F`) holds; (2) (G`_n`)(`x`) holds for some admissible family `x` and some `n ≥ 0`; (3) (G`_0`)(`x`) holds for some admissible family `x`.

## Main definitions

* `Singularity.T3HRCriterionSplit.IsAdmissible k F x t`: the family `x ∈ F^m` is nonzero with free values, and `F | k(x)` is separable with `t`.
* `Singularity.T3HRCriterionSplit.CondG p F x n`: the condition (G`_n`)(`x`). There are `l = \hat K_n(b)`, finite and separable over `\hat K_n`, and `T ∈ \hat F` such that `\hat F_n` is the closure of `l(T)`.

## Main results

* `Singularity.T3HRCriterionSplit.hr_tfae`: Proposition 7.4.25 (Proposition 6.9.14), the three statements are equivalent.
* `Singularity.T3HRCriterionSplit.condG_zero_of_hrWith`: statement 1 gives statement 3.
* `Singularity.T3HRCriterionSplit.hrWith_of_condG`: statement 2 gives statement 1.

## The proof

Statement 3 gives statement 2 with `n = 0`.

Statement 1 gives statement 3. Let HR(`F`) hold with `(y, t)`. Corollary 7.2.13 (`T3BaseChangeSplit.exists_not_isLimit`) gives `a ∈ F` that is transcendental over `k(y)`. Since `F` is algebraic over `k(y, t)`, the family `(y, t)` is algebraically independent, and `y` is an admissible family with `t`. Put `l = \hat K` and `T = t`. The closure `D` of `k(y, t)` is henselian by fact (F2) (`T3HenselComplete`, through `T3BaseChangeHR.henselization_le_closureField`). So `D` contains `h_Ω(k(y, t))` and `F`, and `\hat F` is the closure of `l(T)`.

Statement 2 gives statement 1. Corollary 7.2.13 gives `F ⊄ C_x`. Step 4 of the proof of Proposition 7.4.15 (`T3SplitDisc.transcendental_and_not_isLimit`) gives a finite distance `ρ = dist(T, \tilde l)`. Since `T` lies in `\hat F`, Proposition 7.4.18 with `B = F` and the case `d = m + 1` of Theorem 7.4.19 (`T3BaseChangeHR.hrWith_fieldFn_of_coordinate`) give HR(`F_n`) with `(y', T')` and `T' ∈ F`. Lemma 7.4.12, part 4, and Proposition 7.4.22, part 2 (`T3HRCriterion.hrWith_of_hrWith_closure`), carry HR down to `F`.

## The scope

* The theorem of Knaf and Kuhlmann enters as the named hypothesis `T3QuotedInputs.KnafKuhlmannTrivialBase`, through Proposition 7.4.18. The perturbation of generators, Theorem 3.52.6, enters as `T3QuotedInputs.PerturbationOfGenerators`. They are quoted from [KK05, Theorem 3.4] and Section 3.52. The theorem of Temkin is not used.
* The Setting enters as hypotheses: `F` is an intermediate field of `Ω | k` that is finitely generated over `k`, `m > 0`, the valuation is trivial on `k` with the residue field `k`, the valuation ring of `Ω` has the Krull dimension 1, and `[\hat F : \hat F^p] = p ^ (m + 1)`.
* In (G`_n`)(`x`) the field `l` is given as `\hat K_n(b)`. By the theorem of the primitive element, each field that is finite and separable over `\hat K_n` has this form (`T3BaseChangeSplit.exists_primitive`).
* The question of the handbook after the proof, how to move `T` from `\hat F_n` into `\hat F`, is open. This file does not answer it.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Proposition 7.4.25, Propositions 7.4.15, 7.4.18 and 7.4.22, Theorem 7.4.19, Lemma 7.4.12. Section 7.2: Corollary 7.2.13.
* The handbook, Volume 9, Section 6.9: Proposition 6.9.14, Propositions 6.9.5, 6.9.8 and 6.9.12, Theorem 6.9.9, Lemma 6.9.1. Section 6.8: Corollary 6.8.10.
* [KK05] H. Knaf and F.-V. Kuhlmann, Abhyankar places admit local uniformization in any characteristic, Theorem 3.4.
-/

open IntermediateField
open scoped NNReal

namespace Singularity

namespace T3HRCriterionSplit

open T1DescentAssembly T3QuotedInputs T3SeparableTower T3FrobeniusLink T3ClosurePDegree
  T3CompletionDegree T3FiniteExtensionHR T3SplitDisc T3BaseChangeHR T3BaseChangeSplit

universe u

variable {Ω : Type u} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω] [CompleteSpace Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]
  {k : Subfield Ω} [IsAlgClosed k] {m : ℕ}

section Defs

variable (k) in
/-- **An admissible family** (Volume 9, Section 7.4 of the handbook, before Proposition 7.4.25, which is Proposition 6.9.14). The family `x ∈ F^m` is nonzero with values that are linearly independent over `ℚ`, and `F | k(x)` is separable with `t ∈ F`: the family `(x, t)` is algebraically independent over `k`, and each element of `F` is separable over `k(x, t)`. -/
structure IsAdmissible (F : IntermediateField k Ω) (x : Fin m → Ω) (t : Ω) : Prop where
  /-- The family `x` lies in `F`. -/
  mem_x : ∀ i, x i ∈ F
  /-- The elements `x_i` are not `0`. -/
  ne_zero : ∀ i, x i ≠ 0
  /-- The values of the `x_i` are linearly independent over `ℚ`. -/
  hasFreeValues : HasFreeValues (Valued.v : Valuation Ω ℝ≥0).valuationSubring x
  /-- The element `t` lies in `F`. -/
  mem_t : t ∈ F
  /-- The family `(x, t)` is algebraically independent over `k`. -/
  algebraicIndependent : AlgebraicIndependent k (pairFamily x t)
  /-- Each element of `F` is separable over `k(x, t)`. -/
  isSeparable : ∀ z ∈ F, IsSeparable (adjoin k (insert t (Set.range x))) z

variable (p) in
/-- **The condition (G`_n`)(`x`)** (Volume 9, Section 7.4 of the handbook, before Proposition 7.4.25, which is Proposition 6.9.14). Let `u_i ^ p ^ n = x_i`, so that `K_n = k(u)` and `F_n = F(u)`. There are a field `l = \hat K_n(b)` with `b` separable over `\hat K_n` and an element `T ∈ \hat F` such that `\hat F_n` is the closure of `l(T)`. By the theorem of the primitive element, each field `l` that is finite and separable over `\hat K_n` has this form. -/
def CondG (F : IntermediateField k Ω) (x : Fin m → Ω) (n : ℕ) : Prop :=
  ∃ u : Fin m → Ω, (∀ i, u i ^ p ^ n = x i) ∧ ∃ (Kc l : Subfield Ω) (b : Ω),
    (Kc : Set Ω) = closure (adjoin k (Set.range u) : Set Ω) ∧ IsSeparable Kc b ∧
      (l : Set Ω) = (Kc⟮b⟯ : Set Ω) ∧ ∃ T ∈ closure (F : Set Ω),
        closure (l⟮T⟯ : Set Ω) = closure (fieldFn k F u : Set Ω)

end Defs

section Lemmas

omit [IsAlgClosed Ω] [CompleteSpace Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] in
/-- An element of `A` is a limit of elements of `A`. -/
theorem isLimit_self {A : Set Ω} {a : Ω} (ha : a ∈ A) :
    IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring A a := fun z hz =>
  ⟨a, ha, by
    rw [sub_self, map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz)⟩

omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] [CompleteSpace Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
  [IsAlgClosed k] in
/-- **A transcendental element** (Volume 9, Proposition 7.4.25 of the handbook, which is Proposition 6.9.14, a transfer step). If `a` is transcendental over the subfield `k(x)`, then it is transcendental over the intermediate field `k(x)`. -/
theorem transcendental_adjoin_of_genField {x : Fin m → Ω} {a : Ω}
    (h : Transcendental (genField k x) a) : Transcendental (adjoin k (Set.range x)) a := by
  intro ha
  refine h (isAlgebraic_of_range_subset ?_ ha)
  rintro _ ⟨c, rfl⟩
  have hc : c.1 ∈ (adjoin k (Set.range x)).toSubfield := c.2
  rw [adjoin_toSubfield_eq_genField] at hc
  exact ⟨⟨c.1, hc⟩, rfl⟩

omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] [CompleteSpace Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
  [IsAlgClosed k] in
/-- **The field `F_n` as a closure** (Volume 9, Section 7.4 of the handbook, before Lemma 7.4.12, which is Lemma 6.9.1). The field `F_n = F(u)` is the field that `F` and `u` generate in `Ω`. -/
theorem fieldFn_toSubfield (F : IntermediateField k Ω) (u : Fin m → Ω) :
    (fieldFn k F u).toSubfield =
      Subfield.closure (Set.range (algebraMap F Ω) ∪ Set.range u) := by
  rw [fieldFn, adjoin_toSubfield]
  apply le_antisymm
  · rw [Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | hz | ⟨i, rfl⟩)
    · exact Subfield.subset_closure (Or.inl ⟨⟨_, F.algebraMap_mem c⟩, rfl⟩)
    · exact Subfield.subset_closure (Or.inl ⟨⟨_, hz⟩, rfl⟩)
    · exact Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
  · rw [Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨i, rfl⟩)
    · exact Subfield.subset_closure (Or.inr (Or.inl c.2))
    · exact Subfield.subset_closure (Or.inr (Or.inr ⟨i, rfl⟩))

omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] [CompleteSpace Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
  [IsAlgClosed k] in
theorem fieldRange_algebraMap (F : IntermediateField k Ω) :
    (algebraMap F Ω).fieldRange = F.toSubfield :=
  Subfield.ext fun z => ⟨by rintro ⟨c, rfl⟩; exact c.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩

end Lemmas

section Main

include hp in
/-- **Statement 1 gives statement 3** (Volume 9, Proposition 7.4.25 of the handbook, which is Proposition 6.9.14). Let the nonzero constants have value `1`, let `m > 0` and let `d = m + 1`. If HR(`F`) holds with `(y, t)`, then `y` is an admissible family of `F` with `t`, and (G`_0`)(`y`) holds with `l = \hat K` and `T = t`. The closure of `k(y, t)` is henselian by fact (F2) (`T3HenselComplete`), so it contains `h_Ω(k(y, t))` and `F`. -/
theorem condG_zero_of_hrWith (hm : 0 < m)
    (hk : ∀ c : k, c ≠ 0 →
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (algebraMap k Ω c) = 1)
    {F : IntermediateField k Ω} (hd : pDegree F.toSubfield.topologicalClosure p = p ^ (m + 1))
    {y : Fin m → Ω} {t : Ω}
    (hy : HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring F.toSubfield y t) :
    IsAdmissible k F y t ∧ CondG p F y 0 := by
  set v := (Valued.v : Valuation Ω ℝ≥0)
  set W := v.valuationSubring
  set L := adjoin k (insert t (Set.range y))
  have hyF : ∀ i, y i ∈ F := fun i => hy.mem_y i
  have htF : t ∈ F := hy.mem_t
  have hFv := exists_valuation_ne_of_hasFreeValues hm hyF hy.ne_zero hy.hasFreeValues
  -- The family `(y, t)` is algebraically independent.
  have hyind : AlgebraicIndependent k y :=
    T1DominanceInputs.algebraicIndependent_of_hasFreeValues hk hy.ne_zero hy.hasFreeValues
  obtain ⟨a, haF, hna⟩ := exists_not_isLimit (k := k) (p := p) hyF hFv hd
  have hta : Transcendental (genField k y) a := fun h => hna (isLimit_self h)
  have hpa : AlgebraicIndependent k (pairFamily y a) :=
    AlgebraicIndependent.option_iff.2
      ⟨hyind, IntermediateField.transcendental_adjoin_iff.1 (transcendental_adjoin_of_genField hta)⟩
  have hκ : AlgebraicIndependent k (Fin.cons a y : Fin (m + 1) → Ω) :=
    algebraicIndependent_pairFamily_iff.1 hpa
  have hrange : Set.range (Fin.cons t y : Fin (m + 1) → Ω) = insert t (Set.range y) :=
    Fin.range_cons t y
  have halg : ∀ j, IsAlgebraic (adjoin k (Set.range (Fin.cons t y : Fin (m + 1) → Ω)))
      ((Fin.cons a y : Fin (m + 1) → Ω) j) := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · have h1 := hy.le_henselization a haF
      rw [← hrange] at h1
      exact (isSeparable_of_mem_henselization h1).isIntegral.isAlgebraic
    · simp only [Fin.cons_succ]
      exact isAlgebraic_algebraMap
        (⟨y i, subset_adjoin k _ ⟨i.succ, Fin.cons_succ _ _ _⟩⟩ :
          adjoin k (Set.range (Fin.cons t y : Fin (m + 1) → Ω)))
  have hind : AlgebraicIndependent k (pairFamily y t) :=
    algebraicIndependent_pairFamily_iff.2
      (T3BaseChangeHR.algebraicIndependent_of_isAlgebraic hκ le_rfl halg)
  refine ⟨⟨hyF, hy.ne_zero, hy.hasFreeValues, htF, hind,
    fun z hz => isSeparable_of_mem_henselization (hy.le_henselization z hz)⟩, ?_⟩
  -- The condition (G₀)(y).
  set Kc := (adjoin k (Set.range y)).toSubfield.topologicalClosure
  set l := (Kc⟮(0 : Ω)⟯).toSubfield
  set Fc := F.toSubfield.topologicalClosure
  have hKc : (Kc : Set Ω) = closure (adjoin k (Set.range y) : Set Ω) :=
    T3ClosurePDegree.coe_topologicalClosure _
  have hb : IsSeparable Kc (0 : Ω) := by
    have h : IsSeparable Kc (algebraMap Kc Ω 0) := isSeparable_algebraMap 0
    rwa [map_zero] at h
  have hKcl : ∀ z ∈ Kc, z ∈ l := fun z hz => (Kc⟮(0 : Ω)⟯).algebraMap_mem ⟨z, hz⟩
  have hKcFc : Kc ≤ Fc := by
    refine Subfield.topologicalClosure_minimal _ ?_ (Subfield.isClosed_topologicalClosure _)
    rw [adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨i, rfl⟩)
    · exact Subfield.le_topologicalClosure _ (F.algebraMap_mem c)
    · exact Subfield.le_topologicalClosure _ (hyF i)
  have hlFc : l ≤ Fc := by
    show (Kc⟮(0 : Ω)⟯).toSubfield ≤ Fc
    rw [adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | hz)
    · exact hKcFc c.2
    · rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact zero_mem _
  have hle1 : (l⟮t⟯ : Set Ω) ⊆ Fc := by
    have h : l⟮t⟯ ≤ Fc.toIntermediateField (fun c => hlFc c.2) :=
      adjoin_simple_le_iff.2 (Subfield.le_topologicalClosure _ htF)
    exact h
  have hFnF : (fieldFn k F y : Set Ω) ⊆ F := by
    have h : fieldFn k F y ≤ F :=
      adjoin_le_iff.2 (Set.union_subset subset_rfl (Set.range_subset_iff.2 hyF))
    exact h
  have hLv : ∃ a ∈ L, v a ≠ 0 ∧ v a ≠ 1 :=
    exists_valuation_ne_of_hasFreeValues hm
      (fun i => subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) hy.ne_zero hy.hasFreeValues
  have hLl : (L : Set Ω) ⊆ l⟮t⟯ := by
    have h : L.toSubfield ≤ (l⟮t⟯).toSubfield := by
      rw [adjoin_toSubfield, Subfield.closure_le]
      rintro _ (⟨c, rfl⟩ | rfl | ⟨i, rfl⟩)
      · have hc : (c : Ω) ∈ Kc := Subfield.le_topologicalClosure _
          ((adjoin k (Set.range y)).algebraMap_mem c)
        exact (l⟮t⟯).algebraMap_mem ⟨_, hKcl _ hc⟩
      · exact mem_adjoin_simple_self l _
      · have hc : y i ∈ Kc := Subfield.le_topologicalClosure _ (subset_adjoin k _ ⟨i, rfl⟩)
        exact (l⟮t⟯).algebraMap_mem ⟨_, hKcl _ hc⟩
    exact h
  refine ⟨y, fun i => by rw [pow_zero, pow_one], Kc, l, 0, hKc, hb, rfl, t,
    subset_closure htF, ?_⟩
  apply le_antisymm
  · refine closure_minimal (hle1.trans ?_) isClosed_closure
    rw [T3ClosurePDegree.coe_topologicalClosure]
    exact closure_mono (subset_fieldFn F y)
  · refine closure_minimal (fun z hz => ?_) isClosed_closure
    have h1 := hy.le_henselization z (hFnF hz)
    rw [henselization_valuationSubring] at h1
    have h2 : z ∈ (closureField L : Set Ω) := henselization_le_closureField hLv h1
    rw [coe_closureField] at h2
    exact closure_mono hLl h2

include hp in
/-- **Statement 2 gives statement 1, from the form in rank one of the theorem of Knaf and Kuhlmann** (Volume 9, Proposition 7.4.25 of the handbook, which is Proposition 6.9.14). This is `hrWith_of_condG` with `KnafKuhlmannTrivialBaseRankOne` in place of `KnafKuhlmannTrivialBase`. -/
theorem hrWith_of_condG_rankOne (hKK : KnafKuhlmannTrivialBaseRankOne.{u})
    (hP : PerturbationOfGenerators.{u})
    (hW : ringKrullDim (Valued.v : Valuation Ω ℝ≥0).valuationSubring = 1) (hm : 0 < m)
    (hk : ∀ c : k, c ≠ 0 →
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ (Valued.v : Valuation Ω ℝ≥0).valuationSubring, ∃ c : k,
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (a - algebraMap k Ω c) < 1)
    {F : IntermediateField k Ω} (hFfg : F.FG)
    (hd : pDegree F.toSubfield.topologicalClosure p = p ^ (m + 1)) {x : Fin m → Ω} {t : Ω}
    (hx : IsAdmissible k F x t) {n : ℕ} (hG : CondG p F x n) :
    ∃ y : Fin m → Ω, ∃ T' ∈ F,
      HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring F.toSubfield y T' := by
  obtain ⟨u, hu, Kc, l, b, hKc, hb, hl, T, hTF, hlT⟩ := hG
  set W := (Valued.v : Valuation Ω ℝ≥0).valuationSubring
  set K := genField k x
  have hFv := exists_valuation_ne_of_hasFreeValues hm hx.mem_x hx.ne_zero hx.hasFreeValues
  obtain ⟨a, haF, haC⟩ := exists_not_isLimit (k := k) (p := p) hx.mem_x hFv hd
  -- Step 4 of the proof of Proposition 7.4.15 gives the distance `ρ`.
  set A := algebraicClosure K Ω
  have hA : Set.range (algebraMap A Ω) = {z | IsAlgebraic K z} := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact mem_algebraicClosure_iff.1 w.2
    · intro hz
      exact ⟨⟨z, mem_algebraicClosure_iff.2 hz⟩, rfl⟩
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have hKd : ∀ y ∈ K.topologicalClosure, IsLimit W K y := fun y hy =>
    isLimit_iff_mem_closure.2 hy
  have hL : ∀ c ∈ Kc, IsLimit W (Set.range (algebraMap A Ω)) c := fun c hc => by
    rw [hA]
    have hc' : c ∈ (hatK K.topologicalClosure p n : Set Ω) := by
      rw [coe_hatK hu, ← hKc]
      exact hc
    exact isLimit_of_mem_hatK W hp.out hKd hc'
  have hlc : Subfield.closure ((Kc : Set Ω) ∪ (({b} : Finset Ω) : Set Ω)) = l := by
    apply le_antisymm
    · rw [Subfield.closure_le]
      rintro z (hz | hz)
      · show z ∈ (l : Set Ω)
        rw [hl]
        exact (Kc⟮b⟯).algebraMap_mem ⟨z, hz⟩
      · rw [Finset.coe_singleton, Set.mem_singleton_iff] at hz
        show z ∈ (l : Set Ω)
        rw [hl, hz]
        exact mem_adjoin_simple_self Kc b
    · intro z hz
      have hz' : z ∈ (Kc⟮b⟯ : Set Ω) := by
        rw [← hl]
        exact hz
      have h : (Kc⟮b⟯).toSubfield ≤
          Subfield.closure ((Kc : Set Ω) ∪ (({b} : Finset Ω) : Set Ω)) := by
        rw [adjoin_toSubfield, Subfield.closure_le]
        rintro _ (⟨c, rfl⟩ | hw)
        · exact Subfield.subset_closure (Or.inl c.2)
        · rw [Set.mem_singleton_iff] at hw
          rw [hw]
          exact Subfield.subset_closure (Or.inr (by simp))
      exact h hz'
  have haFn : a ∈ closure (l⟮T⟯ : Set Ω) := by
    rw [hlT]
    exact subset_closure (subset_fieldFn F u haF)
  have hlT3 : (l⟮T⟯ : Set Ω) ⊆
      Subfield.closure (insert T ((Kc : Set Ω) ∪ (({b} : Finset Ω) : Set Ω))) := by
    have hlM : l ≤ Subfield.closure (insert T ((Kc : Set Ω) ∪ (({b} : Finset Ω) : Set Ω))) := by
      rw [← hlc]
      exact Subfield.closure_mono (Set.subset_insert _ _)
    have h : l⟮T⟯ ≤ (Subfield.closure
        (insert T ((Kc : Set Ω) ∪ (({b} : Finset Ω) : Set Ω)))).toIntermediateField
        (fun c => hlM c.2) :=
      adjoin_simple_le_iff.2 (Subfield.subset_closure (Set.mem_insert _ _))
    exact h
  have h4 := transcendental_and_not_isLimit W hL {b}
    (fun c hc => by
      rw [Finset.mem_singleton] at hc
      rw [hc]
      exact hb.isIntegral)
    (isLimit_iff_mem_closure.2 (closure_mono hlT3 haFn)) (by rwa [hA])
  rw [hlc] at h4
  obtain ⟨ρ, hρ0, hρ⟩ := exists_distance h4.2
  -- Proposition 7.4.18 with `B = F` and Theorem 7.4.19 give HR(`F_n`) with `T' ∈ F`.
  obtain ⟨y, T', hT'F, h1, -⟩ := hrWith_fieldFn_of_coordinate_rankOne hKK hP hW hm hk hres hFfg
    hx.mem_x hx.ne_zero hx.hasFreeValues hx.mem_t hx.algebraicIndependent hx.isSeparable hd n hu
    hKc hb hl hρ0 (fun c hc => hρ c hc) hlT (B := F) le_rfl
    (fun z hz => subset_fieldFn F u hz) hTF
  -- Lemma 7.4.12, part 4, and Proposition 7.4.22, part 2, carry HR down to `F`.
  let xF : Fin m → F := fun i => ⟨x i, hx.mem_x i⟩
  let tF : F := ⟨t, hx.mem_t⟩
  have hcomp : (IsScalarTower.toAlgHom k F Ω) ∘ pairFamily xF tF = pairFamily x t := by
    funext o
    cases o <;> rfl
  have hsepF : IsSeparatingWith k xF tF := by
    refine ⟨AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom k F Ω) ?_, ⟨fun z => ?_⟩⟩
    · rw [hcomp]
      exact hx.algebraicIndependent
    · refine isSeparable_of_map (Ω := Ω) _ ?_
      rw [← adjoin_insert_eq_map]
      exact hx.isSeparable z z.2
  rw [fieldFn_toSubfield] at h1
  obtain ⟨y'', -, h⟩ := T3HRCriterion.hrWith_of_hrWith_closure (T := (⟨T', hT'F⟩ : F)) hsepF n
    (u := u) hu h1
  rw [fieldRange_algebraMap] at h
  exact ⟨fun i => y'' i, T', hT'F, h⟩

include hp in
/-- **Statement 2 gives statement 1** (Volume 9, Proposition 7.4.25 of the handbook, which is Proposition 6.9.14). Assume the theorem of Knaf and Kuhlmann and the perturbation of generators, and let the Setting hold with `d = m + 1`. If `x` is an admissible family of `F` with `t` and (G`_n`)(`x`) holds, then HR(`F`) holds with `(y, T')` for some `y` and some `T' ∈ F`. -/
theorem hrWith_of_condG (hKK : KnafKuhlmannTrivialBase.{u}) (hP : PerturbationOfGenerators.{u})
    (hW : ringKrullDim (Valued.v : Valuation Ω ℝ≥0).valuationSubring = 1) (hm : 0 < m)
    (hk : ∀ c : k, c ≠ 0 →
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ (Valued.v : Valuation Ω ℝ≥0).valuationSubring, ∃ c : k,
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (a - algebraMap k Ω c) < 1)
    {F : IntermediateField k Ω} (hFfg : F.FG)
    (hd : pDegree F.toSubfield.topologicalClosure p = p ^ (m + 1)) {x : Fin m → Ω} {t : Ω}
    (hx : IsAdmissible k F x t) {n : ℕ} (hG : CondG p F x n) :
    ∃ y : Fin m → Ω, ∃ T' ∈ F,
      HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring F.toSubfield y T' :=
  hrWith_of_condG_rankOne hKK.rankOne hP hW hm hk hres hFfg hd hx hG

include hp in
/-- **Proposition 7.4.25, from the form in rank one of the theorem of Knaf and Kuhlmann** (Volume 9 of the handbook, which is Proposition 6.9.14). This is `hr_tfae` with `KnafKuhlmannTrivialBaseRankOne` in place of `KnafKuhlmannTrivialBase`. -/
theorem hr_tfae_rankOne (hKK : KnafKuhlmannTrivialBaseRankOne.{u})
    (hP : PerturbationOfGenerators.{u})
    (hW : ringKrullDim (Valued.v : Valuation Ω ℝ≥0).valuationSubring = 1) (hm : 0 < m)
    (hk : ∀ c : k, c ≠ 0 →
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ (Valued.v : Valuation Ω ℝ≥0).valuationSubring, ∃ c : k,
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (a - algebraMap k Ω c) < 1)
    {F : IntermediateField k Ω} (hFfg : F.FG)
    (hd : pDegree F.toSubfield.topologicalClosure p = p ^ (m + 1)) :
    List.TFAE
      [∃ (y : Fin m → Ω) (t : Ω),
          HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring F.toSubfield y t,
        ∃ (x : Fin m → Ω) (t : Ω) (n : ℕ), IsAdmissible k F x t ∧ CondG p F x n,
        ∃ (x : Fin m → Ω) (t : Ω), IsAdmissible k F x t ∧ CondG p F x 0] := by
  tfae_have 1 → 3 := fun ⟨y, t, h⟩ => ⟨y, t, condG_zero_of_hrWith hm hk hd h⟩
  tfae_have 3 → 2 := fun ⟨x, t, h⟩ => ⟨x, t, 0, h⟩
  tfae_have 2 → 1 := fun ⟨x, t, n, hx, hG⟩ =>
    let ⟨y, T', _, h⟩ := hrWith_of_condG_rankOne hKK hP hW hm hk hres hFfg hd hx hG
    ⟨y, T', h⟩
  tfae_finish

include hp in
/-- **Proposition 7.4.25, a criterion for HR(`F`)** (Volume 9 of the handbook, which is Proposition 6.9.14). Assume the theorem of Knaf and Kuhlmann and the perturbation of generators, and let the Setting hold with `m > 0` and `d = m + 1`. These statements are equivalent: (1) HR(`F`) holds; (2) (G`_n`)(`x`) holds for some admissible family `x` with some `t` and some `n ≥ 0`; (3) (G`_0`)(`x`) holds for some admissible family `x` with some `t`. -/
theorem hr_tfae (hKK : KnafKuhlmannTrivialBase.{u}) (hP : PerturbationOfGenerators.{u})
    (hW : ringKrullDim (Valued.v : Valuation Ω ℝ≥0).valuationSubring = 1) (hm : 0 < m)
    (hk : ∀ c : k, c ≠ 0 →
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ (Valued.v : Valuation Ω ℝ≥0).valuationSubring, ∃ c : k,
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (a - algebraMap k Ω c) < 1)
    {F : IntermediateField k Ω} (hFfg : F.FG)
    (hd : pDegree F.toSubfield.topologicalClosure p = p ^ (m + 1)) :
    List.TFAE
      [∃ (y : Fin m → Ω) (t : Ω),
          HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring F.toSubfield y t,
        ∃ (x : Fin m → Ω) (t : Ω) (n : ℕ), IsAdmissible k F x t ∧ CondG p F x n,
        ∃ (x : Fin m → Ω) (t : Ω), IsAdmissible k F x t ∧ CondG p F x 0] :=
  hr_tfae_rankOne hKK.rankOne hP hW hm hk hres hFfg hd

end Main

end T3HRCriterionSplit

end Singularity
