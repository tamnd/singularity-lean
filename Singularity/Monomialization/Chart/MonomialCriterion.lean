/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.Monomial

/-!
# A criterion for monomials

Step 2 of the proof of Proposition 13.3.4 of Volume 10 of the handbook. Let `C = (R; x; y; W)` and `C' = (R'; x'; y'; W')` be charts with `R ⊆ R'`, let `K ⊆ Ω` be a field containing the coordinates `x_i` with `R' ∩ K ⊆ R`, and let `x_i = u_i x'_{σ i}` for units `u_i` of `R'` and a bijection `σ` of the indices. Then an element of `K` is a monomial, an adapted monomial, or a multiple of the full monomial of `C` exactly when it is one of `C'`.

In the book `R' ∩ K = R` comes from faithful flatness [Mat, Theorem 7.5]. Here it is a hypothesis, which `div_mem_of_div_mem_localRing_adjoin_insert` of `Chart/RootFlat.lean` provides in the descent of 13.3.4. The book also uses Lemma 13.1.8(e) for adapted monomials. It is not needed here, since the two conditions in the definition of an adapted monomial carry over directly.

## Main results

* `isMonomial_iff_of_isUnitIn_div`: the monomials of `C` in `K` are the monomials of `C'` in `K`.
* `div_prod_mem_iff_of_isUnitIn_div`: `f ∈ x_1 ⋯ x_r R` if and only if `f ∈ x'_1 ⋯ x'_r R'`, for `f ∈ K`.
* `isAdapted_iff_of_isUnitIn_div`: the adapted monomials of `C` in `K` are those of `C'` in `K`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Units

variable {A : Subalgebra k (HahnSeries ℝ κ)}

/-- Units of `R_B` are closed under integral powers. -/
theorem isUnitIn_zpow {e : HahnSeries ℝ κ} (he : IsUnitIn (localRing A) e) (n : ℤ) :
    IsUnitIn (localRing A) (e ^ n) := by
  have hpow : ∀ m : ℕ, IsUnitIn (localRing A) (e ^ m) := fun m => by
    induction m with
    | zero => rw [pow_zero]; exact isUnitIn_one
    | succ m ih => rw [pow_succ]; exact isUnitIn_mul ih he
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hpow m
  | negSucc m => rw [zpow_negSucc]; exact isUnitIn_inv (hpow _)

/-- Units of `R_B` are closed under finite products. -/
theorem isUnitIn_prod {ι : Type*} (s : Finset ι) {f : ι → HahnSeries ℝ κ}
    (hf : ∀ i ∈ s, IsUnitIn (localRing A) (f i)) : IsUnitIn (localRing A) (∏ i ∈ s, f i) :=
  Finset.prod_induction _ _ (fun _ _ => isUnitIn_mul) isUnitIn_one hf

end Units

section Criterion

variable {K : IntermediateField k (HahnSeries ℝ κ)} {C C' : Chart k κ} (σ : Fin C.r ≃ Fin C'.r)

/-- If `x_i = u_i x'_{σ i}` with `u_i ≠ 0`, then `x^m = (∏ u_i^{m_i}) x'^{m ∘ σ⁻¹}`. -/
theorem prod_zpow_eq_of_div_ne_zero (hu : ∀ i, C.z i / C'.z (σ i) ≠ 0) (m : Fin C.r → ℤ) :
    ∏ i, C.z i ^ m i =
      (∏ i, (C.z i / C'.z (σ i)) ^ m i) * ∏ j, C'.z j ^ m (σ.symm j) := by
  have hz : ∀ i, C.z i = C.z i / C'.z (σ i) * C'.z (σ i) := fun i => by
    have h : C'.z (σ i) ≠ 0 := fun h => hu i (by rw [h, div_zero])
    rw [div_mul_cancel₀ _ h]
  have hσ : ∏ i, C'.z (σ i) ^ m i = ∏ j, C'.z j ^ m (σ.symm j) := by
    rw [← σ.prod_comp (fun j => C'.z j ^ m (σ.symm j))]
    simp only [Equiv.symm_apply_apply]
  rw [← hσ, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [← mul_zpow, ← hz i]

variable (hRR' : C.ring ≤ C'.ring) (hK : ∀ g ∈ K, g ∈ C'.ring → g ∈ C.ring)
  (hzK : ∀ i, C.z i ∈ K) (hu : ∀ i, IsUnitIn C'.ring (C.z i / C'.z (σ i)))
include hRR' hK hzK hu

/-- Step 2 of the proof of Proposition 13.3.4 of Volume 10. Let `R_C ⊆ R_{C'}`, `R_{C'} ∩ K ⊆ R_C`, `x_i ∈ K`, and `x_i = u_i x'_{σ i}` with `u_i` units of `R_{C'}`. Then an element of `K` is a monomial of `C` if and only if it is a monomial of `C'`. -/
theorem isMonomial_iff_of_isUnitIn_div {g : HahnSeries ℝ κ} (hg : g ∈ K) :
    IsMonomial C g ↔ IsMonomial C' g := by
  have hu0 : ∀ i, C.z i / C'.z (σ i) ≠ 0 := fun i => (hu i).2.1
  have hU : ∀ m : Fin C.r → ℤ, IsUnitIn C'.ring (∏ i, (C.z i / C'.z (σ i)) ^ m i) :=
    fun m => isUnitIn_prod (A := C'.model) _ fun i _ => isUnitIn_zpow (hu i) _
  constructor
  · rintro ⟨e, he, m, rfl⟩
    refine ⟨e * ∏ i, (C.z i / C'.z (σ i)) ^ m i,
      isUnitIn_mul (A := C'.model) ⟨hRR' he.1, he.2.1, hRR' he.2.2⟩ (hU m),
      fun j => m (σ.symm j), ?_⟩
    rw [prod_zpow_eq_of_div_ne_zero σ hu0, mul_assoc]
  · rintro ⟨e', he', m, rfl⟩
    set m' : Fin C.r → ℤ := fun i => m (σ i)
    have hprod := prod_zpow_eq_of_div_ne_zero σ hu0 m'
    simp only [m', Equiv.apply_symm_apply] at hprod
    set U := ∏ i, (C.z i / C'.z (σ i)) ^ m (σ i)
    set X := ∏ i, C.z i ^ m (σ i)
    set Y := ∏ j, C'.z j ^ m j
    have hX0 : X ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
      zpow_ne_zero _ fun h => hu0 i (by rw [h, zero_div])
    have hY0 : Y ≠ 0 := right_ne_zero_of_mul (hprod ▸ hX0)
    have he : e' * Y * X⁻¹ = e' * U⁻¹ := by
      rw [hprod, mul_inv, mul_comm U⁻¹, ← mul_assoc, mul_assoc e', mul_inv_cancel₀ hY0, mul_one]
    have heK : e' * U⁻¹ ∈ K := by
      rw [← he]
      exact mul_mem hg (inv_mem (prod_mem fun i _ => zpow_mem (hzK i) _))
    have hunit : IsUnitIn C'.ring (e' * U⁻¹) :=
      isUnitIn_mul (A := C'.model) he' (isUnitIn_inv (hU m'))
    refine ⟨e' * U⁻¹, ⟨hK _ heK hunit.1, hunit.2.1, hK _ (inv_mem heK) hunit.2.2⟩, m', ?_⟩
    change e' * Y = e' * U⁻¹ * X
    rw [← he, mul_assoc (e' * Y), inv_mul_cancel₀ hX0, mul_one]

/-- Step 2 of the proof of Proposition 13.3.4 of Volume 10, multiples of the full monomial: under the hypotheses of `isMonomial_iff_of_isUnitIn_div`, an element `g ∈ K` lies in `x_1 ⋯ x_r R_C` if and only if it lies in `x'_1 ⋯ x'_r R_{C'}`. -/
theorem div_prod_mem_iff_of_isUnitIn_div {g : HahnSeries ℝ κ} (hg : g ∈ K) :
    g / ∏ i, C.z i ∈ C.ring ↔ g / ∏ j, C'.z j ∈ C'.ring := by
  have hu0 : ∀ i, C.z i / C'.z (σ i) ≠ 0 := fun i => (hu i).2.1
  have hprod := prod_zpow_eq_of_div_ne_zero σ hu0 1
  simp only [Pi.one_apply, zpow_one] at hprod
  set U := ∏ i, C.z i / C'.z (σ i)
  set X := ∏ i, C.z i
  set Y := ∏ j, C'.z j
  have hU : IsUnitIn C'.ring U := isUnitIn_prod (A := C'.model) _ fun i _ => hu i
  have hdiv : g / X = g / Y * U⁻¹ := by
    rw [hprod, mul_comm U, ← div_div, div_eq_mul_inv (g / Y)]
  constructor
  · intro h
    have h' : g / Y = g / X * U := by
      rw [hdiv, mul_assoc, inv_mul_cancel₀ hU.2.1, mul_one]
    rw [h']
    exact mul_mem (hRR' h) hU.1
  · intro h
    refine hK _ (div_mem hg (prod_mem fun i _ => hzK i)) ?_
    rw [hdiv]
    exact mul_mem h hU.2.2

/-- Step 2 of the proof of Proposition 13.3.4 of Volume 10, adapted monomials: under the hypotheses of `isMonomial_iff_of_isUnitIn_div`, an element of `K` is an adapted monomial of `C` if and only if it is one of `C'`. -/
theorem isAdapted_iff_of_isUnitIn_div {g : HahnSeries ℝ κ} (hg : g ∈ K) :
    IsAdapted C g ↔ IsAdapted C' g := by
  have hmem : g ∈ C.ring ↔ g ∈ C'.ring := ⟨fun h => hRR' h, hK g hg⟩
  unfold IsAdapted
  rw [isMonomial_iff_of_isUnitIn_div σ hRR' hK hzK hu hg, hmem,
    div_prod_mem_iff_of_isUnitIn_div σ hRR' hK hzK hu hg]

end Criterion

end Singularity.Monomialization
