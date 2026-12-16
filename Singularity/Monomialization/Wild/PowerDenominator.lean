/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Wild.EtaleNormal

/-!
# Denominators that are powers of one element

Item 6 of the Lean plan for the descent datum of the inside case (item W9b of Statement M), used
for the field `eq_div` of `IsInsideDescentDatum` (`Wild/ChartUpDownIn.lean`). Let `R ⊆ Ω` be an
integrally closed ring with field of fractions `K` and `J ∈ R` nonzero. Every element of `K`
integral over `R[1/J]` is `x / J^n` with `x ∈ R`: the ring `R[1/J]` is integrally closed.

## Main results

* `exists_pow_mul_mem_of_mem_adjoin_insert_inv`: every element of `R[1/J]` is `x / J^n` with
  `x ∈ R`.
* `exists_monic_eval_pow_mul_eq_zero_of_isIntegral`: an element `y` integral over `R[1/J]` has a
  multiple `J^n y` that is a root of a monic polynomial over `R`.
* `mem_of_isIntegral_of_isIntegrallyClosed`: an element of `K` integral over `R` lies in `R`.
* `exists_pow_mul_mem_of_isIntegral_adjoin_insert_inv`: an element `y ∈ K` integral over
  `R[1/J]` has `J^n y ∈ R` for some `n`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section PowerDenominator

variable {R : Subalgebra k (HahnSeries ℝ κ)} {J : HahnSeries ℝ κ}

/-- Every element of `R[1/J]` is `x / J^n` with `x ∈ R`. -/
theorem exists_pow_mul_mem_of_mem_adjoin_insert_inv (hJ : J ∈ R) (hJ0 : J ≠ 0)
    {x : HahnSeries ℝ κ} (hx : x ∈ Algebra.adjoin k (insert J⁻¹ (R : Set (HahnSeries ℝ κ)))) :
    ∃ n : ℕ, J ^ n * x ∈ R := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨1, by rw [pow_one, mul_inv_cancel₀ hJ0]; exact one_mem _⟩
    · exact ⟨0, by rw [pow_zero, one_mul]; exact hx⟩
  | algebraMap c => exact ⟨0, by rw [pow_zero, one_mul]; exact R.algebraMap_mem c⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨m + n, ?_⟩
    have : J ^ (m + n) * (x + y) = J ^ n * (J ^ m * x) + J ^ m * (J ^ n * y) := by ring
    rw [this]
    exact add_mem (mul_mem (pow_mem hJ n) hm) (mul_mem (pow_mem hJ m) hn)
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨m + n, ?_⟩
    have : J ^ (m + n) * (x * y) = (J ^ m * x) * (J ^ n * y) := by ring
    rw [this]
    exact mul_mem hm hn

/-- If `y` is integral over `R[1/J]`, then `J^n y` is a root of a monic polynomial with
coefficients in `R` for some `n`: clear the denominators of the coefficients of an equation of
`y`. -/
theorem exists_monic_eval_pow_mul_eq_zero_of_isIntegral (hJ : J ∈ R) (hJ0 : J ≠ 0)
    {y : HahnSeries ℝ κ}
    (hy : IsIntegral (Algebra.adjoin k (insert J⁻¹ (R : Set (HahnSeries ℝ κ)))) y) :
    ∃ n : ℕ, ∃ q : (HahnSeries ℝ κ)[X], q.Monic ∧ (∀ i, q.coeff i ∈ R) ∧
      q.eval (J ^ n * y) = 0 := by
  classical
  set A := Algebra.adjoin k (insert J⁻¹ (R : Set (HahnSeries ℝ κ)))
  obtain ⟨p, hpm, hp⟩ := hy
  choose m hm using fun i => exists_pow_mul_mem_of_mem_adjoin_insert_inv hJ hJ0 (p.coeff i).2
  set N := p.natDegree
  set M := ∑ i ∈ Finset.range N, m i
  have hJA : J ^ M ∈ A := pow_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ hJ)) M
  set s : A := ⟨J ^ M, hJA⟩
  refine ⟨M, (p.scaleRoots s).map (algebraMap A (HahnSeries ℝ κ)),
    ((monic_scaleRoots_iff s).2 hpm).map _, fun i => ?_, ?_⟩
  · rw [coeff_map, coeff_scaleRoots, map_mul, map_pow]
    change ((p.coeff i : A) : HahnSeries ℝ κ) * (J ^ M) ^ (N - i) ∈ R
    rcases lt_trichotomy i N with hi | rfl | hi
    · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_lt (Nat.sub_pos_of_lt hi)
      have hM : M = m i + ∑ j ∈ (Finset.range N).erase i, m j :=
        (Finset.add_sum_erase _ _ (Finset.mem_range.2 hi)).symm
      have hc : ((p.coeff i : A) : HahnSeries ℝ κ) * (J ^ M) ^ (N - i) =
          (J ^ m i * (p.coeff i : HahnSeries ℝ κ)) * J ^ (∑ j ∈ (Finset.range N).erase i, m j) *
            (J ^ M) ^ e := by
        rw [he, zero_add, pow_succ', hM, pow_add]
        ring
      rw [hc]
      exact mul_mem (mul_mem (hm i) (pow_mem hJ _)) (pow_mem (pow_mem hJ _) _)
    · rw [hpm.coeff_natDegree, Nat.sub_self, pow_zero, mul_one]
      exact one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt hi, ZeroMemClass.coe_zero, zero_mul]
      exact zero_mem _
  · rw [eval_map, show J ^ M * y = algebraMap A (HahnSeries ℝ κ) s * y from rfl,
      scaleRoots_eval₂_mul, hp, mul_zero]

/-- An element of the field of fractions `K` of an integrally closed ring `R ⊆ Ω` that is
integral over `R` lies in `R`. -/
theorem mem_of_isIntegral_of_isIntegrallyClosed [IsIntegrallyClosed R]
    {K : IntermediateField k (HahnSeries ℝ κ)} (hRK : (R : Set (HahnSeries ℝ κ)) ⊆ K)
    (hKR : ∀ f ∈ K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ f = a / b) {y : HahnSeries ℝ κ} (hyK : y ∈ K)
    (hy : IsIntegral R y) : y ∈ R := by
  let i : R →+* K :=
    { toFun := fun a => ⟨a, hRK a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra R K := i.toAlgebra
  have : IsScalarTower R K (HahnSeries ℝ κ) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective _ _).2
    fun _ _ h => Subtype.ext (congrArg (fun z : K => (z : HahnSeries ℝ κ)) h)
  have : IsFractionRing R K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨a, ha, b, hb, -, hz⟩ := hKR z z.2
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext (by rw [hz]; rfl)⟩
  have hinj : Function.Injective (IsScalarTower.toAlgHom R K (HahnSeries ℝ κ)) :=
    (algebraMap K (HahnSeries ℝ κ)).injective
  have hyI : IsIntegral R (⟨y, hyK⟩ : K) := (isIntegral_algHom_iff _ hinj).1 hy
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 hyI
  have hr' : (r : HahnSeries ℝ κ) = y := congrArg (fun z : K => (z : HahnSeries ℝ κ)) hr
  rw [← hr']
  exact r.2

/-- **The ring `R[1/J]` is integrally closed** (item 6 of the Lean plan for W9b). Let `R ⊆ Ω` be
integrally closed with field of fractions `K` and `J ∈ R` nonzero. An element `y ∈ K` integral
over `R[1/J]` is `x / J^n` with `x = J^n y ∈ R`. -/
theorem exists_pow_mul_mem_of_isIntegral_adjoin_insert_inv [IsIntegrallyClosed R]
    {K : IntermediateField k (HahnSeries ℝ κ)} (hRK : (R : Set (HahnSeries ℝ κ)) ⊆ K)
    (hKR : ∀ f ∈ K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ f = a / b) (hJ : J ∈ R) (hJ0 : J ≠ 0)
    {y : HahnSeries ℝ κ} (hyK : y ∈ K)
    (hy : IsIntegral (Algebra.adjoin k (insert J⁻¹ (R : Set (HahnSeries ℝ κ)))) y) :
    ∃ n : ℕ, J ^ n * y ∈ R := by
  obtain ⟨n, q, hqm, hqR, hq0⟩ := exists_monic_eval_pow_mul_eq_zero_of_isIntegral hJ hJ0 hy
  refine ⟨n, mem_of_isIntegral_of_isIntegrallyClosed hRK hKR
    (mul_mem (pow_mem (hRK hJ) n) hyK) ?_⟩
  exact isIntegral_of_monic_of_coeff_mem_range (R := R) hqm (fun i => ⟨⟨_, hqR i⟩, rfl⟩) hq0

end PowerDenominator

end Singularity.Monomialization
