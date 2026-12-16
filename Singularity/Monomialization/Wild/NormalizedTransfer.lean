/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.Toric
import Singularity.Monomialization.OneVariable.Inside
import Singularity.Monomialization.OneVariable.ResolvingChart

/-!
# Resolving charts along the normalized variable

A step of the proof of Statement X after the normalization of the inside wild case (item W12 of the plan on issue #1433, the passage back from the normalized variable). Let `F ⊆ Ω` be a subfield with LM, `U ∈ Ω` with `|U| ≤ 1`, and `b, c ∈ F` with `b ≠ 0`, `|b| = |U - c|`, and `c = 0` or `|U - c| < |U|`, as chosen by the normalization of `Wild/Normalize.lean`. Let `T = (U - c)/b` be the normalized variable, and let `ψ' ∈ F[Y]` with `ψ'(T) = e ψ(U)` for a non-zero `e ∈ F`; in use `ψ' = e ψ(bY + c)`.

Then a resolving chart for `(F, T, ψ'; A', Ψ')` in which a given `w` is a monomial, for a suitable affine model `A'` and finite set `Ψ'`, is itself a resolving chart for `(F, U, ψ; A, Ψ)`. The model `A'` may be asked to contain a given finite set `E` of elements of `F` of absolute value at most `1`; in use `E` holds the normalized approximant `a'` and the coefficients of `ψ'`, and `w = T^q - a'`.

## Main results

* `exists_data_resolvingChart_of_normalizedVar`: for every affine model `A` of `F` and finite `Ψ ⊆ F^×` there are an affine model `A'` containing `E` and a finite `Ψ' ⊆ F^×` such that every resolving chart for `(F, T, ψ'; A', Ψ')` is one for `(F, U, ψ; A, Ψ)`; the chart hypothesis is needed at this one pair only.
* `resolvingChart_of_normalizedVar`: for every affine model `A` of `F` and finite `Ψ ⊆ F^×`, resolving charts for `(F, T, ψ')` over all affine models containing `E`, with `w` a monomial, give a resolving chart for `(F, U, ψ; A, Ψ)` with `w` a monomial, namely the same chart for one choice of `A'` and `Ψ'`.

## Proof

Since `F(T) = F(U)`, a monomial chart of `F(T)` is one of `F(U)`. Take a chart `S` of `F` (LM) with monomial denominators over `A` in which `Ψ`, `b`, `e`, the non-zero elements of `E` and, if `c ≠ 0`, also `c` and `b/c` are adapted monomials, and let `A' = R_A ⊔ A ⊔ k[E]` with `R_A` the model of `S`, as `D_0` in the proof of Lemma 15.5.2 (`OneVariable/Descent.lean`). Let `Ψ'` be `Ψ` together with the coordinates of `S` and the elements above. Take the chart `C` for `(F, T, ψ'; A', Ψ')`.

* Monomial denominators over `A[U]`: `U = bT + c` with `|b|, |c| ≤ 1` adapted, so `A[U] ⊆ R_C`. Every generator of `A'[T]` has a monomial multiplier into `A[U]`: for an element of the model of `S` or of `E`, its denominator over `A` in `S`, a monomial of `C` since the coordinates of `S` are; for `T`, the product `b β_b β_c` of `b` with the denominators of `b` and `c`, since `T b = U - c`.
* `ψ(U) = e^{-1} ψ'(T)` is a monomial.
* If `|U| < 1`: for `c = 0`, `U / b = T`; otherwise `|c| = |U| > |b|` and `U / c = 1 + (b/c) T` with `|b/c| < 1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **Resolving charts along the normalized variable, pointwise**: let `F` have LM, `|U| ≤ 1`, and `b, c ∈ F` with `b ≠ 0`, `|b| = |U - c|`, and `c = 0` or `|U - c| < |U|`; let `T = (U - c)/b`, and `ψ, ψ' ∈ F[Y]` with `ψ'(T) = e ψ(U)` for a non-zero `e ∈ F`. Let `E` be a finite set of elements of `F` of absolute value at most `1`. Then for every affine model `A` of `F` and every finite `Ψ ⊆ F^×` there are an affine model `A'` of `F` containing `E` and a finite `Ψ' ⊆ F^×` such that every resolving chart for `(F, T, ψ'; A', Ψ')` is a resolving chart for `(F, U, ψ; A, Ψ)`. -/
theorem exists_data_resolvingChart_of_normalizedVar {F : IntermediateField k (HahnSeries ℝ κ)}
    (hLM : HasLM F) {U b c : HahnSeries ℝ κ} (hb : b ∈ F) (hb0 : b ≠ 0) (hc : c ∈ F)
    (hU : absVal U ≤ 1) (hbU : absVal b = absVal (U - c))
    (hcU : c = 0 ∨ absVal (U - c) < absVal U) {ψ ψ' : Polynomial F} {e : HahnSeries ℝ κ}
    (he : e ∈ F) (he0 : e ≠ 0) (hψ : aeval (normalizedVar U c b) ψ' = e * aeval U ψ)
    (E : Finset (HahnSeries ℝ κ)) (hE : ∀ x ∈ E, x ∈ F ∧ absVal x ≤ 1)
    (A : Subalgebra k (HahnSeries ℝ κ)) (hA : IsAffineModelIn F A)
    (Ψ : Finset (HahnSeries ℝ κ)) (hΨ : ∀ f ∈ Ψ, f ∈ F ∧ f ≠ 0) :
    ∃ (A' : Subalgebra k (HahnSeries ℝ κ)) (Ψ' : Finset (HahnSeries ℝ κ)),
      IsAffineModelIn F A' ∧ (E : Set (HahnSeries ℝ κ)) ⊆ A' ∧ (∀ f ∈ Ψ', f ∈ F ∧ f ≠ 0) ∧
      ∀ C : Chart k κ, IsResolvingChart F (normalizedVar U c b) ψ' A' Ψ' C →
        IsResolvingChart F U ψ A Ψ C := by
  classical
  set T := normalizedVar U c b with hTdef
  have hTb : T * b = U - c := by rw [hTdef, normalizedVar, div_mul_cancel₀ _ hb0]
  have hUT : U = b * T + c := by rw [mul_comm, hTb, sub_add_cancel]
  -- Step 1: `|b|, |c| ≤ 1`.
  have hUc1 : absVal (U - c) ≤ 1 := by
    rcases hcU with rfl | h
    · rwa [sub_zero]
    · exact h.le.trans hU
  have hb1 : absVal b ≤ 1 := by rw [hbU]; exact hUc1
  have hc1 : absVal c ≤ 1 := by
    rw [← sub_sub_cancel U c]
    exact (Valuation.map_sub _ _ _).trans (max_le hU hUc1)
  -- Step 2: a chart `S` of `F` with monomial denominators over `A`, and the model `A'`.
  set Y : Finset (HahnSeries ℝ κ) := insert b (insert e (insert c (insert (b / c) E)))
  have hYF : ∀ x ∈ Y, x ∈ F := by
    intro x hx
    simp only [Y, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | rfl | rfl | hx
    · exact hb
    · exact he
    · exact hc
    · exact div_mem hb hc
    · exact (hE x hx).1
  set X := Y.filter (· ≠ 0)
  have hXF : ∀ x ∈ X, x ∈ F ∧ x ≠ 0 := fun x hx =>
    ⟨hYF x (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩
  have hXY : ∀ x ∈ Y, x ≠ 0 → x ∈ X := fun x hx hx0 => Finset.mem_filter.2 ⟨hx, hx0⟩
  obtain ⟨S, hS, hSA, hSΨ⟩ := hLM A hA (Ψ ∪ X) fun f hf =>
    (Finset.mem_union.1 hf).elim (hΨ f) (hXF f)
  have hSY : ∀ x ∈ Y, absVal x ≤ 1 → x ∈ S.ring := fun x hx hx1 => by
    by_cases hx0 : x = 0
    · rw [hx0]
      exact zero_mem _
    · exact (hSΨ x (Finset.mem_union_right _ (hXY x hx hx0))).2.1 hx1
  have hEY : ∀ x ∈ E, x ∈ Y := fun x hx => by simp [Y, hx]
  have hSm : ∀ x ∈ S.model, absVal x ≤ 1 := hS.model.2.2.2
  set D₀ := S.model ⊔ A ⊔ Algebra.adjoin k (E : Set (HahnSeries ℝ κ))
  have hAD₀ : A ≤ D₀ := le_sup_right.trans le_sup_left
  have hSD₀ : S.model ≤ D₀ := le_sup_left.trans le_sup_left
  have hED₀ : (E : Set (HahnSeries ℝ κ)) ⊆ D₀ := fun x hx =>
    le_sup_right (a := S.model ⊔ A) (Algebra.subset_adjoin hx)
  have hD₀S : D₀ ≤ S.ring := sup_le (sup_le (fun x hx => mem_localRing_of_mem hx)
    fun x hx => hSA.1 hx) (Algebra.adjoin_le fun x hx => hSY x (hEY x hx) (hE x hx).2)
  have hD₀F : D₀ ≤ F.toSubalgebra := sup_le (sup_le (fun x hx => hS.model.2.1 hx)
    fun x hx => hA.2.1 hx) (Algebra.adjoin_le fun x hx => (hE x hx).1)
  have hD₀ : IsAffineModelIn F D₀ := by
    refine ⟨(hS.model.1.sup hA.1).sup (Subalgebra.fg_adjoin_finset _), fun x hx => hD₀F hx,
      fun g hg => ?_, fun x hx => absVal_le_one_of_mem_localRing hSm (hD₀S hx)⟩
    obtain ⟨x, hx, y, hy, hy0, rfl⟩ := hA.2.2.1 g hg
    exact ⟨x, hAD₀ hx, y, hAD₀ hy, hy0, rfl⟩
  -- Step 3: the set `Ψ'`, and a chart `C` for `(F, T, ψ'; A', Ψ')`.
  set Ψ' := Ψ ∪ Finset.univ.image S.z ∪ X
  have hΨΨ' : ∀ f ∈ Ψ, f ∈ Ψ' := fun f hf =>
    Finset.mem_union_left _ (Finset.mem_union_left _ hf)
  have hSΨ' : ∀ i, S.z i ∈ Ψ' := fun i => Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hXΨ' : ∀ x ∈ X, x ∈ Ψ' := fun x hx => Finset.mem_union_right _ hx
  refine ⟨D₀, Ψ', hD₀, hED₀, ?_, fun C hCr => ?_⟩
  · intro f hf
    rcases Finset.mem_union.1 hf with hf | hf
    · rcases Finset.mem_union.1 hf with hf | hf
      · exact hΨ f hf
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hf
        exact ⟨hS.model.localRing_subset (hS.z_mem i), hS.z_ne_zero i⟩
    · exact hXF f hf
  have hCm : IsMonomialChart (adjoinOne F U) C := by
    have := hCr.isMonomialChart
    rwa [hTdef, adjoinOne_normalizedVar hc hb hb0] at this
  have hz := hCm.z_ne_zero
  have hCmod : ∀ x ∈ C.model, absVal x ≤ 1 := hCm.model.2.2.2
  have hCY : ∀ x ∈ Y, x ≠ 0 → IsAdapted C x := fun x hx hx0 =>
    hCr.isAdapted x (hXΨ' x (hXY x hx hx0))
  have hCY1 : ∀ x ∈ Y, absVal x ≤ 1 → x ∈ C.ring := fun x hx hx1 => by
    by_cases hx0 : x = 0
    · rw [hx0]
      exact zero_mem _
    · exact (hCY x hx hx0).2.1 hx1
  have hbY : b ∈ Y := by simp [Y]
  have heY : e ∈ Y := by simp [Y]
  have hcY : c ∈ Y := by simp [Y]
  have hbcY : b / c ∈ Y := by simp [Y]
  have hTC : T ∈ C.ring :=
    hCr.hasMonomialDenominators.1 (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hD₀C : ∀ x ∈ D₀, x ∈ C.ring := fun x hx =>
    hCr.hasMonomialDenominators.1 (Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx))
  have hSC : S.ring ≤ C.ring := localRing_le_localRing fun x hx => hD₀C x (hSD₀ hx)
  have hSz : ∀ i, IsMonomial C (S.z i) := fun i => (hCr.isAdapted _ (hSΨ' i)).1
  have hmon : ∀ {f : HahnSeries ℝ κ}, IsMonomial S f → IsMonomial C f := fun hf =>
    isMonomial_of_subchart hSm hCmod hz hSC hSz hf
  -- Step 4: `C` is a resolving chart for `(F, U, ψ; A, Ψ)`.
  refine ⟨hCm, ?_, fun f hf => hCr.isAdapted f (hΨΨ' f hf), ?_, fun hU1 => ?_⟩
  · -- Monomial denominators over `A[U]`, through `A'[T]`.
    have hAU : Algebra.adjoin k (insert U (A : Set (HahnSeries ℝ κ))) ≤ C.ring := by
      refine Algebra.adjoin_le ?_
      rintro x (rfl | hx)
      · rw [hUT]
        exact add_mem (mul_mem (hCY1 b hbY hb1) hTC) (hCY1 c hcY hc1)
      · exact hD₀C x (hAD₀ hx)
    have hUmem : U ∈ Algebra.adjoin k (insert U (A : Set (HahnSeries ℝ κ))) :=
      Algebra.subset_adjoin (Set.mem_insert _ _)
    have hAmem : ∀ x ∈ A, x ∈ Algebra.adjoin k (insert U (A : Set (HahnSeries ℝ κ))) :=
      fun x hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)
    refine hasMonomialDenominators_trans hz
      (A := (Algebra.adjoin k (insert U (A : Set (HahnSeries ℝ κ)))).toSubring)
      (fun x hx => hAU hx) hCr.hasMonomialDenominators fun d hd => ?_
    have hd' : d ∈ Algebra.adjoin k (insert T (D₀ : Set (HahnSeries ℝ κ))) := hd
    clear hd
    induction hd' using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · obtain ⟨βb, hβbA, hβb, hbβ⟩ := hSA.2 b (hSY b hbY hb1)
        obtain ⟨βc, hβcA, hβc, hcβ⟩ := hSA.2 c (hSY c hcY hc1)
        refine ⟨b * βb * βc, mul_mem (hAmem _ hbβ) (hAmem _ hβcA),
          isMonomial_mul hz (isMonomial_mul hz (hCY b hbY hb0).1 (hmon hβb)) (hmon hβc), ?_⟩
        rw [show T * (b * βb * βc) = U * βb * βc - c * βc * βb by
          rw [← mul_assoc, ← mul_assoc, hTb]
          ring]
        exact sub_mem (mul_mem (mul_mem hUmem (hAmem _ hβbA)) (hAmem _ hβcA))
          (mul_mem (hAmem _ hcβ) (hAmem _ hβbA))
      · obtain ⟨β, hβA, hβ, hxβ⟩ := hSA.2 x (hD₀S hx)
        exact ⟨β, hAmem _ hβA, hmon hβ, hAmem _ hxβ⟩
    | algebraMap r =>
      exact ⟨1, one_mem _, isMonomial_one, by
        rw [mul_one]
        exact Subalgebra.algebraMap_mem _ r⟩
    | add x y _ _ hx hy =>
      obtain ⟨β, hβ, hβm, hxβ⟩ := hx
      obtain ⟨β', hβ', hβm', hyβ⟩ := hy
      refine ⟨β * β', mul_mem hβ hβ', isMonomial_mul hz hβm hβm', ?_⟩
      rw [show (x + y) * (β * β') = x * β * β' + β * (y * β') by ring]
      exact add_mem (mul_mem hxβ hβ') (mul_mem hβ hyβ)
    | mul x y _ _ hx hy =>
      obtain ⟨β, hβ, hβm, hxβ⟩ := hx
      obtain ⟨β', hβ', hβm', hyβ⟩ := hy
      refine ⟨β * β', mul_mem hβ hβ', isMonomial_mul hz hβm hβm', ?_⟩
      rw [mul_mul_mul_comm]
      exact mul_mem hxβ hyβ
  · -- `ψ(U) = e⁻¹ ψ'(T)`.
    rw [show aeval U ψ = e⁻¹ * aeval T ψ' by rw [hψ, inv_mul_cancel_left₀ he0]]
    exact isMonomial_mul hz (isMonomial_inv (hCY e heY he0).1) hCr.isMonomial_aeval
  · -- The monomial `β_U`: `b` if `c = 0`, and `c` otherwise.
    rcases hcU with rfl | hlt
    · refine ⟨b, (hCY b hbY hb0).1, by rw [hbU, sub_zero], ?_⟩
      rw [show U / b = T by rw [hTdef, normalizedVar, sub_zero]]
      exact hTC
    · have hcabs : absVal c = absVal U := by
        rw [show c = U - (U - c) by ring, Valuation.map_sub_eq_of_lt_left _ hlt]
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [sub_zero] at hlt
        exact hlt.false
      refine ⟨c, (hCY c hcY hc0).1, hcabs, ?_⟩
      have hbc : absVal (b / c) < 1 := by
        rw [map_div₀, hbU, hcabs, div_lt_one (lt_of_le_of_lt zero_le hlt)]
        exact hlt
      rw [show U / c = 1 + b / c * T by
        rw [hUT]
        field_simp
        ring]
      exact add_mem (one_mem _) (mul_mem (hCY1 _ hbcY hbc.le) hTC)

/-- **Resolving charts along the normalized variable**: let `F` have LM, `|U| ≤ 1`, and `b, c ∈ F` with `b ≠ 0`, `|b| = |U - c|`, and `c = 0` or `|U - c| < |U|`; let `T = (U - c)/b`, and `ψ, ψ' ∈ F[Y]` with `ψ'(T) = e ψ(U)` for a non-zero `e ∈ F`. Let `E` be a finite set of elements of `F` of absolute value at most `1`, and `w ∈ Ω`. Suppose that for every affine model `A'` of `F` containing `E` and every finite `Ψ' ⊆ F^×` there is a resolving chart for `(F, T, ψ'; A', Ψ')` in which `w` is a monomial. Then for every affine model `A` of `F` and every finite `Ψ ⊆ F^×` there is a resolving chart for `(F, U, ψ; A, Ψ)` in which `w` is a monomial. -/
theorem resolvingChart_of_normalizedVar {F : IntermediateField k (HahnSeries ℝ κ)}
    (hLM : HasLM F) {U b c : HahnSeries ℝ κ} (hb : b ∈ F) (hb0 : b ≠ 0) (hc : c ∈ F)
    (hU : absVal U ≤ 1) (hbU : absVal b = absVal (U - c))
    (hcU : c = 0 ∨ absVal (U - c) < absVal U) {ψ ψ' : Polynomial F} {e : HahnSeries ℝ κ}
    (he : e ∈ F) (he0 : e ≠ 0) (hψ : aeval (normalizedVar U c b) ψ' = e * aeval U ψ)
    (E : Finset (HahnSeries ℝ κ)) (hE : ∀ x ∈ E, x ∈ F ∧ absVal x ≤ 1) {w : HahnSeries ℝ κ}
    (hC : ∀ A' : Subalgebra k (HahnSeries ℝ κ), IsAffineModelIn F A' →
      (E : Set (HahnSeries ℝ κ)) ⊆ A' →
      ∀ Ψ' : Finset (HahnSeries ℝ κ), (∀ f ∈ Ψ', f ∈ F ∧ f ≠ 0) →
        ∃ C : Chart k κ, IsResolvingChart F (normalizedVar U c b) ψ' A' Ψ' C ∧ IsMonomial C w)
    (A : Subalgebra k (HahnSeries ℝ κ)) (hA : IsAffineModelIn F A)
    (Ψ : Finset (HahnSeries ℝ κ)) (hΨ : ∀ f ∈ Ψ, f ∈ F ∧ f ≠ 0) :
    ∃ C : Chart k κ, IsResolvingChart F U ψ A Ψ C ∧ IsMonomial C w := by
  obtain ⟨A', Ψ', hA', hEA', hΨ', h⟩ := exists_data_resolvingChart_of_normalizedVar hLM hb hb0 hc
    hU hbU hcU he he0 hψ E hE A hA Ψ hΨ
  obtain ⟨C, hCr, hw⟩ := hC A' hA' hEA' Ψ' hΨ'
  exact ⟨C, h C hCr, hw⟩

end Singularity.Monomialization
