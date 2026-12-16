/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.Progress

/-!
# The degree condition of descent

Proposition 13.3.4(b) of Volume 10 of the handbook assumes `deg H = [K(Z) : K]` for the unit Hensel datum `H` with root `Z`. This file draws the two consequences used in the proof. Here `R` is a `k`-subalgebra of `K` whose quotients exhaust `K`, as the ring of an affine model of `K` does.

* Step 5: if `F ⊆ K` is a subfield with `H` over `F` and `K(Z) ⊆ F(Z)`, then `F = K`. In the book `F` is the fraction field of `B` and `[K(Z) : F] ≤ deg H = [K(Z) : K]`.
* Step 6: `H` is a scalar times the minimal polynomial of `Z` over `K`. So a polynomial `p` over `R` with `p(Z) = 0` satisfies `c p = H q` for some nonzero `c ∈ R` and some `q` over `R`. This is the hypothesis of `faithfullyFlat_localRing_adjoin_insert` (`Chart/RootFlat.lean`), and it replaces the embedding of `S` into `K[X]/(H) ≅ K(Z)` in the book.

## Main results

* `exists_ne_zero_mul_coeff_mem`: a polynomial with coefficients in `K` times some nonzero element of `R` has coefficients in `R`.
* `le_of_natDegree_le_relfinrank`: Step 5, `F = K`.
* `exists_C_mul_eq_mul_of_natDegree_eq_relfinrank`: Step 6, `c p = H q`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

universe u

namespace Singularity.Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Clearing denominators, as in Step 6 of the proof of Proposition 13.3.4 of Volume 10: if every element of `K` is a quotient of elements of `R`, then a polynomial with coefficients in `K` times some nonzero `c ∈ R` has coefficients in `R`. -/
theorem exists_ne_zero_mul_coeff_mem {K : Set (HahnSeries ℝ κ)}
    {R : Subalgebra k (HahnSeries ℝ κ)}
    (hR : ∀ f ∈ K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ f = a / b)
    {p : (HahnSeries ℝ κ)[X]} (hp : ∀ i, p.coeff i ∈ K) :
    ∃ c ∈ R, c ≠ 0 ∧ ∀ i, (C c * p).coeff i ∈ R := by
  choose a ha b hb hb0 hab using fun i => hR _ (hp i)
  refine ⟨∏ i ∈ p.support, b i, prod_mem fun i _ => hb i,
    Finset.prod_ne_zero_iff.2 fun i _ => hb0 i, fun i => ?_⟩
  rw [coeff_C_mul]
  by_cases hi : i ∈ p.support
  · rw [← Finset.mul_prod_erase _ _ hi, hab i, mul_comm (b i), mul_assoc,
      mul_div_cancel₀ _ (hb0 i)]
    exact mul_mem (prod_mem fun j _ => hb j) (ha i)
  · rw [notMem_support_iff.1 hi, mul_zero]
    exact zero_mem R

variable {K : IntermediateField k (HahnSeries ℝ κ)} {Z : HahnSeries ℝ κ} {H : (HahnSeries ℝ κ)[X]}

/-- Step 5 of the proof of Proposition 13.3.4 of Volume 10: let `F ⊆ K`, let `H ≠ 0` have coefficients in `F` with `H(Z) = 0` and `deg H ≤ [K(Z) : K]`, and let `K(Z) ⊆ F(Z)`. Then `K ⊆ F`. Indeed `[K(Z) : F] = [K : F] [K(Z) : K]` and `[F(Z) : F] ≤ deg H`. -/
theorem le_of_natDegree_le_relfinrank {F : IntermediateField k (HahnSeries ℝ κ)} (hFK : F ≤ K)
    (hKF : adjoinOne K Z ≤ adjoinOne F Z) (hH0 : H ≠ 0) (hHF : ∀ i, H.coeff i ∈ F)
    (hHZ : H.eval Z = 0) (hdeg : H.natDegree ≤ K.relfinrank (adjoinOne K Z)) : K ≤ F := by
  obtain ⟨HF, hHF'⟩ : ∃ q : F[X], q.map (algebraMap F (HahnSeries ℝ κ)) = H :=
    (lifts_iff_coeff_lifts H).2 fun n => ⟨⟨_, hHF n⟩, rfl⟩
  have hinj := (algebraMap F (HahnSeries ℝ κ)).injective
  have hHF0 : HF ≠ 0 := fun h => hH0 (by rw [← hHF', h, Polynomial.map_zero])
  have haeval : aeval Z HF = 0 := by rw [aeval_def, eval₂_eq_eval_map, hHF', hHZ]
  have hint : IsIntegral F Z := (IsAlgebraic.isIntegral ⟨HF, hHF0, haeval⟩)
  have hFZ : F.relfinrank (adjoinOne F Z) ≤ K.relfinrank (adjoinOne K Z) := by
    rw [relfinrank_adjoinOne hint]
    refine le_trans (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F Z hHF0 haeval)) ?_
    rw [← hHF', natDegree_map_eq_of_injective hinj] at hdeg
    exact hdeg
  have hpos : 0 < F.relfinrank (adjoinOne F Z) := by
    rw [relfinrank_adjoinOne hint]
    exact minpoly.natDegree_pos hint
  have hG : adjoinOne F Z = adjoinOne K Z :=
    le_antisymm (adjoinOne_le (hFK.trans (le_adjoinOne K Z)) mem_adjoinOne_self) hKF
  have hmul := IntermediateField.relfinrank_mul_relfinrank hFK (le_adjoinOne K Z)
  rw [hG] at hFZ hpos
  rw [← IntermediateField.relfinrank_eq_one_iff]
  have hd : 0 < K.relfinrank (adjoinOne K Z) := lt_of_lt_of_le hpos hFZ
  have h1 : F.relfinrank K ≤ 1 := by
    by_contra h
    replace h : 2 ≤ F.relfinrank K := by omega
    have : 2 * K.relfinrank (adjoinOne K Z) ≤ K.relfinrank (adjoinOne K Z) := by
      calc 2 * K.relfinrank (adjoinOne K Z)
          ≤ F.relfinrank K * K.relfinrank (adjoinOne K Z) := Nat.mul_le_mul_right _ h
        _ = F.relfinrank (adjoinOne K Z) := hmul
        _ ≤ K.relfinrank (adjoinOne K Z) := hFZ
    omega
  have h0 : F.relfinrank K ≠ 0 := fun h => by
    rw [h, zero_mul] at hmul
    omega
  omega

/-- Step 6 of the proof of Proposition 13.3.4 of Volume 10: let `R ⊆ K` with every element of `K` a quotient of elements of `R`, and let `H ≠ 0` have coefficients in `R`, `H(Z) = 0` and `deg H = [K(Z) : K]`. Then `H` is a scalar times the minimal polynomial of `Z` over `K`, so every polynomial `p` over `R` with `p(Z) = 0` satisfies `c p = H q` for a nonzero `c ∈ R` and a polynomial `q` over `R`. -/
theorem exists_C_mul_eq_mul_of_natDegree_eq_relfinrank {R : Subalgebra k (HahnSeries ℝ κ)}
    (hRK : (R : Set (HahnSeries ℝ κ)) ⊆ K)
    (hR : ∀ f ∈ K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ f = a / b) (hH0 : H ≠ 0)
    (hHR : ∀ i, H.coeff i ∈ R) (hHZ : H.eval Z = 0)
    (hdeg : H.natDegree = K.relfinrank (adjoinOne K Z)) {p : (HahnSeries ℝ κ)[X]}
    (hpR : ∀ i, p.coeff i ∈ R) (hpZ : p.eval Z = 0) :
    ∃ c ∈ R, c ≠ 0 ∧ ∃ q : (HahnSeries ℝ κ)[X], (∀ i, q.coeff i ∈ R) ∧ C c * p = H * q := by
  obtain ⟨HK, hHK⟩ : ∃ q : K[X], q.map (algebraMap K (HahnSeries ℝ κ)) = H :=
    (lifts_iff_coeff_lifts H).2 fun n => ⟨⟨_, hRK (hHR n)⟩, rfl⟩
  obtain ⟨pK, hpK⟩ : ∃ q : K[X], q.map (algebraMap K (HahnSeries ℝ κ)) = p :=
    (lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hRK (hpR n)⟩, rfl⟩
  have hinj := (algebraMap K (HahnSeries ℝ κ)).injective
  have hHK0 : HK ≠ 0 := fun h => hH0 (by rw [← hHK, h, Polynomial.map_zero])
  have hHKZ : aeval Z HK = 0 := by rw [aeval_def, eval₂_eq_eval_map, hHK, hHZ]
  have hpKZ : aeval Z pK = 0 := by rw [aeval_def, eval₂_eq_eval_map, hpK, hpZ]
  have hint : IsIntegral K Z := IsAlgebraic.isIntegral ⟨HK, hHK0, hHKZ⟩
  have hdegK : HK.natDegree ≤ (minpoly K Z).natDegree := by
    rw [← relfinrank_adjoinOne hint, ← hdeg, ← hHK, natDegree_map_eq_of_injective hinj]
  have hHKeq := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
    (minpoly.dvd K Z hHKZ) hdegK
  obtain ⟨w, hw⟩ := minpoly.dvd K Z hpKZ
  have hlc : HK.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hHK0
  have hpw : pK = HK * (C HK.leadingCoeff⁻¹ * w) := by
    set l := HK.leadingCoeff
    conv_rhs => rw [hHKeq]
    rw [hw, mul_mul_mul_comm, ← C_mul, mul_inv_cancel₀ hlc, C_1, one_mul]
  have hq₀ : ∀ i, ((C HK.leadingCoeff⁻¹ * w).map (algebraMap K (HahnSeries ℝ κ))).coeff i ∈ K :=
    fun i => by
      rw [coeff_map]
      exact SetLike.coe_mem _
  obtain ⟨c, hc, hc0, hcq⟩ := exists_ne_zero_mul_coeff_mem hR hq₀
  refine ⟨c, hc, hc0, _, hcq, ?_⟩
  rw [← hpK, hpw, Polynomial.map_mul, hHK]
  ring

end Singularity.Monomialization
