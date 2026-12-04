/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3PerturbGenerators

/-!
# Bounded generators are `p`-independent in the completion

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B3 of the proof tree. It proves Proposition 7.2.14 of Volume 9 of the handbook (Proposition 6.8.11): if the family `ζ = (ζ_0, ..., ζ_n)` has an analytic bound, then `ζ` is `p`-independent in the completion `Ê` of `E = k(ζ)`, and `[Ê : Ê^p] = p ^ (n + 1)`.

## Main results

* `Singularity.T3BoundedPIndependent.relfinrank_closure_eq_pow`: let `T` be a finite set of elements `t` with `t ^ p ∈ A`, and let no `t ∈ T` lie in the field that `A` and the other elements of `T` generate. Then `[A(T) : A] = p ^ |T|`.
* `Singularity.T3BoundedPIndependent.notMem_closure_of_isAnalyticBound`: the main step. No `ζ_i` lies in the field that `Ê^p` and the `ζ_j` with `j ≠ i` generate.
* `Singularity.T3BoundedPIndependent.pDegree_closure_eq_of_isAnalyticBound`: Proposition 7.2.14. The completion `Ê` has the `p`-degree `p ^ (n + 1)`.

## The proof

The upper bound `[Ê : Ê^p] ≤ [E : E^p] ≤ p ^ (n + 1)` is Lemma 7.2.3 (`T3CompletionDegree.finiteDimensional_and_pDegree_le`) and Lemma 7.2.2 (`T3ClosurePDegree.pDegree_genField_le`).

For the lower bound, let `A' = E^p(ζ_j : j ≠ i)`. The Frobenius map is continuous, so `Ê^p` lies in the closure of `E^p`, and the field `Ê^p(ζ_j : j ≠ i)` lies in the closure of `A'`. Assume that `ζ_i` lies in this field. Then some `z ∈ A'` has `v (ζ_i - z) < v (c_i)`. Put `ζ'_i = z` and `ζ'_j = ζ_j` for `j ≠ i`. Theorem 3.52.6, Steps 2 and 3 (`T3PerturbGenerators.isSeparable_of_isAnalyticBound`) make `ζ_i` separable over `k(ζ') ⊆ A'`. But `ζ_i ^ p ∈ A'`, so `ζ_i` is also purely inseparable over `A'`, and so `ζ_i ∈ A'`. The Hasse derivative `∂_i` of `E` is zero on `k`, on `E^p` and on each `ζ_j` with `j ≠ i`, so it is zero on `A'`. But `∂_i ζ_i = 1`. This is a contradiction.

So no `ζ_i` lies in `Ê^p(ζ_j : j ≠ i)`. Each `ζ_i ^ p` lies in `Ê^p`, so `[Ê^p(ζ) : Ê^p] = p ^ (n + 1)`, and `[Ê : Ê^p] ≥ p ^ (n + 1)` by the tower law.

The handbook writes `ζ_0` as a sum `Σ b_β^p ζ''^β` and approximates each `b_β`. The proof here approximates `ζ_i` in the closure of `A'` in one step. The handbook gets the separability from the henselization of `E_1 = E^p(ζ'')`. The proof here uses the separability of `ζ_i` over `k(ζ')` that the proof of Theorem 3.52.6 gives, and it shows `ζ_i ∉ A'` with the Hasse derivative `∂_i`.

## The scope

* The field `E = k(ζ)` is a subfield of `Ω`, and `Ê` is its closure in `Ω`. The valuation of `E` is the restriction of the valuation of `Ω`.
* The handbook asks that the valuation is trivial on `k`. The proof here does not use this. It asks that the valuation of `E` is not trivial.
* The hypothesis `ringKrullDim W = 1` says that the valuation has rank one. It is a hypothesis of Theorem 3.52.6 in `T3PerturbGenerators`.
* The bound `c` has `c_i ≠ 0` for each `i`. In the handbook the bound is a vector of real numbers.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Section 7.2: Proposition 7.2.14 (Proposition 6.8.11).
* The handbook, Volume 9, Section 3.52: Theorem 3.52.6.
-/

open scoped NNReal Polynomial

open Polynomial IntermediateField Singularity.T3CompletionDegree Singularity.T3ClosurePDegree
  Singularity.T3QuotedInputs Singularity.T3PerturbGenerators

namespace Singularity

namespace T3BoundedPIndependent

section Degree

variable {Ω : Type*} [Field Ω] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]

/-- **The degree of an extension by `p`-independent `p`-th roots.** Let `T` be a finite set of elements `t` of `Ω` with `t ^ p ∈ A`. Assume that no `t ∈ T` lies in the field that `A` and the other elements of `T` generate. Then `[A(T) : A] = p ^ |T|`. -/
theorem relfinrank_closure_eq_pow [DecidableEq Ω] (A : Subfield Ω) (T : Finset Ω) (hT : ∀ t ∈ T, t ^ p ∈ A)
    (hind : ∀ t ∈ T, t ∉ Subfield.closure ((A : Set Ω) ∪ ↑(T.erase t))) :
    A.relfinrank (Subfield.closure ((A : Set Ω) ∪ T)) = p ^ T.card := by
  induction T using Finset.induction_on with
  | empty => simp [Subfield.closure_eq, Subfield.relfinrank_self]
  | insert t T htT ih =>
    have ih := ih (fun s hs => hT s (Finset.mem_insert_of_mem hs)) (by
      intro s hs hsc
      apply hind s (Finset.mem_insert_of_mem hs)
      refine Subfield.closure_mono ?_ hsc
      apply Set.union_subset_union_right
      intro y hy
      exact Finset.erase_subset_erase s (Finset.subset_insert t T) hy)
    set B := Subfield.closure ((A : Set Ω) ∪ T) with hB
    have hAB : A ≤ B := fun x hx => Subfield.subset_closure (Or.inl hx)
    have htA : t ^ p ∈ A := hT t (Finset.mem_insert_self t T)
    set c : B := ⟨t ^ p, hAB htA⟩ with hc
    have hq : aeval t (X ^ p - C c) = 0 := by
      rw [map_sub, map_pow, aeval_X, aeval_C]
      exact sub_eq_zero.mpr rfl
    have hne : (X ^ p - C c : B[X]) ≠ 0 := X_pow_sub_C_ne_zero hp.out.pos c
    have htB : IsIntegral B t := isAlgebraic_iff_isIntegral.mp ⟨_, hne, hq⟩
    have htnB : t ∉ B := by
      have h := hind t (Finset.mem_insert_self t T)
      rwa [Finset.erase_insert htT] at h
    have hirr : Irreducible (X ^ p - C c) := by
      refine X_pow_sub_C_irreducible_of_prime hp.out fun b hb => htnB ?_
      have h : (b : Ω) ^ p = t ^ p := by simpa [hc] using congrArg Subtype.val hb
      have hbt : (b : Ω) = t := frobenius_inj Ω p (by simpa [frobenius_def] using h)
      exact hbt ▸ b.2
    have hmin : minpoly B t = X ^ p - C c :=
      (minpoly.eq_of_irreducible_of_monic hirr hq (monic_X_pow_sub_C c hp.out.ne_zero)).symm
    rw [Finset.coe_insert, closure_union_insert, ← hB,
      ← Subfield.relfinrank_mul_relfinrank hAB
        (fun x hx => Subfield.subset_closure (Set.mem_insert_of_mem t hx)),
      relfinrank_closure_insert htB, Finset.card_insert_of_notMem htT, pow_succ, ih, hmin,
      natDegree_X_pow_sub_C]

end Degree

section Kernel

variable {k : Type*} [Field k]

/-- **The kernel of a derivation.** The elements of a field `F` on which a derivation `D` is zero form a subfield. -/
def kerSubfield {F : Type*} [Field F] [Algebra k F] (D : Derivation k F F) : Subfield F where
  carrier := {x | D x = 0}
  zero_mem' := D.map_zero
  add_mem' {a b} (ha : D a = 0) (hb : D b = 0) := show D (a + b) = 0 by
    rw [D.map_add, ha, hb, add_zero]
  neg_mem' {a} (ha : D a = 0) := show D (-a) = 0 by
    rw [D.map_neg, ha, neg_zero]
  one_mem' := D.map_one_eq_zero
  mul_mem' {a b} (ha : D a = 0) (hb : D b = 0) := show D (a * b) = 0 by
    rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  inv_mem' a (ha : D a = 0) := show D a⁻¹ = 0 by
    rw [D.leibniz_inv, ha, smul_zero]

theorem mem_kerSubfield {F : Type*} [Field F] [Algebra k F] (D : Derivation k F F) (x : F) :
    x ∈ kerSubfield D ↔ D x = 0 :=
  Iff.rfl

/-- **A derivation in characteristic `p` is zero on `p`-th powers.** -/
theorem derivation_pow_char {p : ℕ} {F : Type*} [Field F] [Algebra k F] [CharP F p]
    (D : Derivation k F F) (x : F) : D (x ^ p) = 0 := by
  rw [D.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

end Kernel

section Main

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
  [IsAlgClosed Ω] [CompleteSpace Ω] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]

omit [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [IsAlgClosed Ω]
  [CompleteSpace Ω] [CharP Ω p] in
/-- The field `k(ζ)` lies in the intermediate field `k(ζ)` over `k`. -/
theorem mem_adjoin_of_mem_genField {k : Subfield Ω} {m : ℕ} (ζ : Fin m → Ω) {x : Ω}
    (hx : x ∈ genField k ζ) : x ∈ adjoin k (Set.range ζ) := by
  have h : genField k ζ ≤ (adjoin k (Set.range ζ)).toSubfield := by
    rw [genField, Subfield.closure_le]
    rintro y (hy | hy)
    · exact (adjoin k (Set.range ζ)).algebraMap_mem ⟨y, hy⟩
    · exact subset_adjoin k _ hy
  exact h hx

omit [CompleteSpace Ω] in
/-- **The main step of Proposition 7.2.14** (Volume 9, Proposition 7.2.14 of the handbook, which is Proposition 6.8.11). Let `k` be perfect, let `ζ` be algebraically independent over `k`, and let `c` be an analytic bound for `ζ` with `c_i ≠ 0`. Then no `ζ_i` lies in the field that `Ê^p` and the `ζ_j` with `j ≠ i` generate, where `Ê` is the closure of `E = k(ζ)`. -/
theorem notMem_closure_of_isAnalyticBound {k : Subfield Ω} (hk : ∀ x ∈ k, ∃ y ∈ k, y ^ p = x)
    {n : ℕ} {ζ c : Fin (n + 1) → Ω} (hζ : AlgebraicIndependent k ζ) (hc0 : ∀ i, c i ≠ 0)
    (hW : ringKrullDim (Valued.v : Valuation Ω ℝ≥0).valuationSubring = 1)
    (hb : IsAnalyticBound k (Valued.v : Valuation Ω ℝ≥0).valuationSubring ζ c) (i : Fin (n + 1)) :
    ζ i ∉ Subfield.closure
      ((((genField k ζ).topologicalClosure.map (frobenius Ω p) : Subfield Ω) : Set Ω) ∪
        ζ '' {j | j ≠ i}) := by
  classical
  intro hmem
  set W := (Valued.v : Valuation Ω ℝ≥0).valuationSubring with hWdef
  have hequiv : (Valued.v : Valuation Ω ℝ≥0).IsEquiv W.valuation :=
    Valuation.isEquiv_valuation_valuationSubring _
  set E := genField k ζ with hEdef
  set A' := Subfield.closure (((E.map (frobenius Ω p) : Subfield Ω) : Set Ω) ∪ ζ '' {j | j ≠ i})
    with hA'def
  have hζE : ∀ j, ζ j ∈ E := fun j => Subfield.subset_closure (Or.inr ⟨j, rfl⟩)
  have hpowA' : ∀ x ∈ E, x ^ p ∈ A' := fun x hx =>
    Subfield.subset_closure (Or.inl ⟨x, hx, frobenius_def (R := Ω) (p := p) x⟩)
  have hζA' : ∀ j, j ≠ i → ζ j ∈ A' := fun j hj => Subfield.subset_closure (Or.inr ⟨j, hj, rfl⟩)
  have hkA' : k ≤ A' := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hk x hx
    exact hpowA' y (Subfield.subset_closure (Or.inl hy))
  have hA'E : ∀ x ∈ A', x ∈ E := by
    intro x hx
    refine (Subfield.closure_le (t := E)).mpr ?_ hx
    rintro y (⟨z, hz, rfl⟩ | ⟨j, -, rfl⟩)
    · rw [frobenius_def]
      exact pow_mem hz p
    · exact hζE j
  -- `ζ_i` lies in the closure of `A'`.
  have hcl : ζ i ∈ closure (A' : Set Ω) := by
    have hle : Subfield.closure
        ((((E.topologicalClosure.map (frobenius Ω p) : Subfield Ω) : Set Ω) ∪ ζ '' {j | j ≠ i})) ≤
        A'.topologicalClosure := by
      rw [Subfield.closure_le]
      rintro y (⟨x, hx, rfl⟩ | ⟨j, hj, rfl⟩)
      · show frobenius Ω p x ∈ closure (A' : Set Ω)
        rw [frobenius_def]
        have hx' : x ∈ closure (E : Set Ω) := hx
        exact map_mem_closure (f := fun y : Ω => y ^ p) (continuous_pow p) hx' fun z hz =>
          hpowA' z hz
      · exact Subfield.le_topologicalClosure A' (hζA' j hj)
    exact hle hmem
  -- An element `z ∈ A'` near `ζ_i`.
  have hci : 0 < (Valued.v : Valuation Ω ℝ≥0) (c i) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc0 i))
  obtain ⟨z, hzA', hz⟩ := T3AnalyticBound.mem_closure_iff_valuation.mp hcl _ hci
  set ζ' := Function.update ζ i z with hζ'def
  have hζ'A' : ∀ j, ζ' j ∈ A' := by
    intro j
    by_cases hj : j = i
    · rw [hj, hζ'def, Function.update_self]
      exact hzA'
    · rw [hζ'def, Function.update_of_ne hj]
      exact hζA' j hj
  have hL : ∀ j, ζ' j ∈ henselization W.valuation (adjoin k (Set.range ζ)) := fun j =>
    (isHenselizationIn_henselization W.valuation _).le
      (mem_adjoin_of_mem_genField ζ (hA'E _ (hζ'A' j)))
  have hc : ∀ j, W.valuation (ζ' j - ζ j) < W.valuation (c j) := by
    intro j
    by_cases hj : j = i
    · rw [hj, hζ'def, Function.update_self, Valuation.map_sub_swap]
      exact hequiv.lt_iff_lt.mp hz
    · rw [hζ'def, Function.update_of_ne hj, sub_self, map_zero]
      exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc0 j))
  -- `ζ_i` is separable over `A'`.
  set A'' : IntermediateField k Ω := Subfield.extendScalars hkA' with hA''def
  have hsep : IsSeparable A'' (ζ i) := by
    refine isSeparable_of_le ?_ (isSeparable_of_isAnalyticBound W hW hζ hb hL hc i)
    rw [adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact hζ'A' j
  -- So `ζ_i ∈ A'`.
  have hζiA' : ζ i ∈ A' := by
    have : CharP A'' p := (algebraMap A'' Ω).charP (algebraMap A'' Ω).injective p
    have : ExpChar A'' p := ExpChar.prime hp.out
    have h1 : ζ i ∈ separableClosure A'' Ω := mem_separableClosure_iff.mpr hsep
    have h2 : ζ i ∈ perfectClosure A'' Ω := by
      rw [mem_perfectClosure_iff_pow_mem p]
      exact ⟨1, ⟨⟨ζ i ^ p, hpowA' _ (hζE i)⟩, by simp⟩⟩
    have h3 : ζ i ∈ (⊥ : IntermediateField A'' Ω) := by
      rw [← separableClosure_inf_perfectClosure]
      exact ⟨h1, h2⟩
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp h3
    rw [← hy]
    exact y.2
  -- The Hasse derivative `∂_i` is zero on `A'`, but `∂_i ζ_i = 1`.
  set F := adjoin k (Set.range ζ) with hFdef
  have : CharP F p := (algebraMap F Ω).charP (algebraMap F Ω).injective p
  obtain ⟨T, hT, -⟩ := hb
  set δ := taylorDerivation T hT i with hδ
  have hker : A' ≤ (kerSubfield δ).map F.val.toRingHom := by
    rw [hA'def, Subfield.closure_le]
    rintro y (⟨x, hx, rfl⟩ | ⟨j, hj, rfl⟩)
    · refine ⟨(⟨x, mem_adjoin_of_mem_genField ζ hx⟩ : F) ^ p, ?_, ?_⟩
      · show δ _ = 0
        exact derivation_pow_char (p := p) δ _
      · simp [frobenius_def]
    · refine ⟨⟨ζ j, subset_adjoin k _ ⟨j, rfl⟩⟩, ?_, rfl⟩
      show δ _ = 0
      rw [hδ, taylorDerivation_apply_gen, ite_eq_right (Ne.symm hj)]
  obtain ⟨y, hy, hyζ⟩ := hker hζiA'
  have hy' : y = ⟨ζ i, subset_adjoin k _ ⟨i, rfl⟩⟩ := Subtype.ext hyζ
  have hy0 : δ y = 0 := hy
  rw [hy', hδ, taylorDerivation_apply_gen, ite_eq_left rfl] at hy0
  exact one_ne_zero hy0

/-- **Bounded generators are `p`-independent in the completion** (Volume 9, Proposition 7.2.14 of the handbook, which is Proposition 6.8.11). Let `k` be a perfect subfield of `Ω`, let `ζ = (ζ_0, ..., ζ_n)` be algebraically independent over `k`, let the valuation have rank one and be not trivial on `E = k(ζ)`, and let `c` be an analytic bound for `ζ` with `c_i ≠ 0` for each `i`. Then the closure `Ê` of `E` has a finite `p`-degree, and `[Ê : Ê^p] = p ^ (n + 1)`. -/
theorem pDegree_closure_eq_of_isAnalyticBound {k : Subfield Ω}
    (hk : ∀ x ∈ k, ∃ y ∈ k, y ^ p = x) {n : ℕ} {ζ c : Fin (n + 1) → Ω}
    (hζ : AlgebraicIndependent k ζ) (hc0 : ∀ i, c i ≠ 0)
    (hW : ringKrullDim (Valued.v : Valuation Ω ℝ≥0).valuationSubring = 1)
    (hb : IsAnalyticBound k (Valued.v : Valuation Ω ℝ≥0).valuationSubring ζ c)
    (hEv : ∃ x ∈ genField k ζ, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1) :
    FiniteDimensional (pthPowers (genField k ζ).topologicalClosure p)
        (genField k ζ).topologicalClosure ∧
      pDegree (genField k ζ).topologicalClosure p = p ^ (n + 1) := by
  classical
  set E := genField k ζ with hEdef
  set N := E.topologicalClosure with hNdef
  have hEN : E ≤ N := Subfield.le_topologicalClosure E
  have hNc : IsClosed (N : Set Ω) := Subfield.isClosed_topologicalClosure E
  have hNv : ∃ x ∈ N, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1 :=
    let ⟨x, hx, h⟩ := hEv
    ⟨x, hEN hx, h⟩
  obtain ⟨hE0, hEle⟩ := pDegree_genField_le (p := p) hk ζ
  -- Lemma 7.2.3: `[Ê : Ê^p] ≤ [E : E^p]`.
  have hN : FiniteDimensional (pthPowers N p) N ∧ pDegree N p ≤ pDegree E p := by
    let := T3PDegreeAtMostM.subfieldValued N
    have : (Valued.v : Valuation N ℝ≥0).IsNontrivial :=
      T3PDegreeAtMostM.isNontrivial_subfieldValued hNv
    have : CompleteSpace N := hNc.completeSpace_coe
    have : CharP N p := (algebraMap N Ω).charP (algebraMap N Ω).injective p
    have : CharP E p := (algebraMap E Ω).charP (algebraMap E Ω).injective p
    have : FiniteDimensional (pthPowers E p) E :=
      Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hE0)
    refine T3CompletionDegree.finiteDimensional_and_pDegree_le (Subfield.inclusion hEN) ?_
    show Dense (Set.range (Subfield.inclusion hEN))
    rw [Subtype.dense_iff]
    intro x hx
    rw [hNdef, coe_topologicalClosure] at hx
    refine closure_mono ?_ hx
    intro y hy
    exact ⟨⟨y, hEN hy⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
  obtain ⟨hNfin, hNle⟩ := hN
  refine ⟨hNfin, le_antisymm (hNle.trans hEle) ?_⟩
  -- The lower bound.
  have : CharP N p := (algebraMap N Ω).charP (algebraMap N Ω).injective p
  have hN0 : pDegree N p ≠ 0 := (Module.finrank_pos (R := pthPowers N p) (M := N)).ne'
  set A := N.map (frobenius Ω p) with hAdef
  set T : Finset Ω := Finset.univ.image ζ with hTdef
  set G := Subfield.closure ((A : Set Ω) ∪ T) with hGdef
  have hAN : A ≤ N := by
    rintro _ ⟨x, hx, rfl⟩
    rw [frobenius_def]
    exact pow_mem hx p
  have hAG : A ≤ G := fun x hx => Subfield.subset_closure (Or.inl hx)
  have hGN : G ≤ N := by
    rw [hGdef, Subfield.closure_le]
    rintro x (hx | hx)
    · exact hAN hx
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      exact hEN (Subfield.subset_closure (Or.inr ⟨j, rfl⟩))
  have hTA : ∀ t ∈ T, t ^ p ∈ A := by
    intro t ht
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨ζ j, hEN (Subfield.subset_closure (Or.inr ⟨j, rfl⟩)),
      frobenius_def (R := Ω) (p := p) (ζ j)⟩
  have hind : ∀ t ∈ T, t ∉ Subfield.closure ((A : Set Ω) ∪ ↑(T.erase t)) := by
    intro t ht hmem
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
    refine notMem_closure_of_isAnalyticBound hk hζ hc0 hW hb i (Subfield.closure_mono ?_ hmem)
    refine Set.union_subset_union_right _ ?_
    intro x hx
    obtain ⟨hxi, hxT⟩ := Finset.mem_erase.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hxT
    exact ⟨j, fun h => hxi (by rw [h]), rfl⟩
  have hcard : T.card = n + 1 := by
    rw [hTdef, Finset.card_image_of_injective _ hζ.injective, Finset.card_univ, Fintype.card_fin]
  have hAGd := relfinrank_closure_eq_pow A T hTA hind
  rw [← hGdef, hcard] at hAGd
  rw [pDegree_eq_relfinrank, ← hAdef] at hN0 ⊢
  rw [← Subfield.relfinrank_mul_relfinrank hAG hGN, hAGd] at hN0 ⊢
  exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (right_ne_zero_of_mul hN0))

end Main

end T3BoundedPIndependent

end Singularity
