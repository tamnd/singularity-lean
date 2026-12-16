/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.Divisors
import Singularity.Monomialization.Chart.Refinement

/-!
# The exponents of a monomial

Lemma 13.1.8(e) of Volume 10 of the handbook: let `C` be a monomial chart with monomial
coordinates `z_1, ..., z_r`, let `e` be a unit of `R_C` and `a ∈ ℤ^r`. Then `e z^a` lies in `R_C`
if and only if `a ≥ 0`, it is a multiple of the full monomial `z_1 ⋯ z_r` in `R_C` if and only if
`a > 0` (every `a_i > 0`), and `|e z^a| = 1` if and only if `a = 0`. Hence `e z^a` is adapted if
and only if `a = 0`, or `a > 0`, or `|e z^a| > 1`.

The proof follows the book. If `a_i < 0` and `e z^a ∈ R_C`, write `a = a⁺ - a⁻`; then
`(e z^a) z^{a⁻} = e z^{a⁺}` in `R_C`, so the prime `z_i` divides `e z^{a⁺}`
(Lemma 13.1.8(c)). It does not divide the unit `e`, nor `z_i^{a⁺_i} = 1`, so it divides some `z_j`
with `j ≠ i` and is associate to it, which (c) excludes. The full monomial divides `e z^a` exactly
when `e z^{a - (1, ..., 1)}` lies in `R_C`. Finally `|e| = 1` by Lemma 13.1.8(b), and
`|z^a| = 1` forces `a = 0` by the independence (C2) of the values of the `z_i`.

## Main results

* `IsMonomialChart.mul_prod_zpow_mem_ring_iff`: `e z^a ∈ R_C` if and only if `a ≥ 0`.
* `IsMonomialChart.mul_prod_zpow_div_prod_mem_ring_iff`: `e z^a / (z_1 ⋯ z_r) ∈ R_C` if and only
  if `a > 0`.
* `IsMonomialChart.absVal_mul_prod_zpow_eq_one_iff`: `|e z^a| = 1` if and only if `a = 0`.
* `IsMonomialChart.isAdapted_mul_prod_zpow_iff`: `e z^a` is adapted if and only if `a = 0`, or
  `a > 0`, or `|e z^a| > 1`.

## Choices

The last sentence of (e), that an adapted monomial of absolute value at most `1` lies in `R_C` and
one of absolute value less than `1` is a multiple of the full monomial, is the definition of an
adapted monomial in Lean (`Singularity.Charts.IsAdapted`), so it is not restated.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- **Lemma 13.1.8(e)**, first part. In a monomial chart `C`, for `e` a unit of `R_C` and
`a ∈ ℤ^r`, the monomial `e z^a` lies in `R_C` if and only if `a ≥ 0`. If `a_i < 0`, then
`(e z^a) z^{a⁻} = e z^{a⁺}` in `R_C`, and the prime `z_i` would divide `e z^{a⁺}` in `R_C`: it
does not divide the unit `e` nor `z_i^{a⁺_i} = 1`, and it is not associate to any `z_j` with
`j ≠ i` (Lemma 13.1.8(c)). -/
theorem IsMonomialChart.mul_prod_zpow_mem_ring_iff (hC : IsMonomialChart L C)
    {e : HahnSeries ℝ κ} (he : IsUnitIn C.ring e) (m : Fin C.r → ℤ) :
    e * ∏ i, C.z i ^ m i ∈ C.ring ↔ ∀ i, 0 ≤ m i := by
  classical
  refine ⟨fun hf i => ?_, fun hm =>
    mul_mem he.1 (prod_zpow_mem_localRing (A := C.model) hC.z_mem hm)⟩
  by_contra hi
  push Not at hi
  have hC' := hC.toIsRegularLocalChart
  have := IsRegularLocalChart.isRegularLocalRing hC'
  have := Algebra.isDomain_of_isRegularLocalRing C.ring
  let z : Fin C.r → C.ring := fun i => IsRegularLocalChart.coords hC' (Sum.inl i)
  have hzc : ∀ i, (z i : HahnSeries ℝ κ) = C.z i := fun _ => rfl
  have hp : ∀ i, Prime (z i) := IsRegularLocalChart.prime_z hC'
  let e' : C.ring := ⟨e, he.1⟩
  have he' : IsUnit e' :=
    isUnit_iff_exists_inv.2 ⟨⟨e⁻¹, he.2.2⟩, Subtype.ext (mul_inv_cancel₀ he.2.1)⟩
  have hkey : (⟨_, hf⟩ : C.ring) * ∏ j, z j ^ (-m j).toNat = e' * ∏ j, z j ^ (m j).toNat := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, hzc]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hC.z_ne_zero j)]
    congr 1
    omega
  have hdvd : z i ∣ e' * ∏ j, z j ^ (m j).toNat := by
    rw [← hkey]
    refine dvd_mul_of_dvd_right ((dvd_pow_self (z i) (by omega)).trans
      (Finset.dvd_prod_of_mem (fun j => z j ^ (-m j).toNat) (Finset.mem_univ i))) _
  rcases (hp i).dvd_mul.1 hdvd with h | h
  · exact (hp i).not_isUnit (isUnit_of_dvd_unit h he')
  obtain ⟨j, -, hj⟩ := ((hp i).dvd_finsetProd_iff _).1 h
  by_cases hij : i = j
  · rw [← hij, show (m i).toNat = 0 by omega, pow_zero] at hj
    exact (hp i).not_isUnit (isUnit_of_dvd_one hj)
  · exact IsMonomialChart.not_associated_z hC hij
      ((hp i).associated_of_dvd (hp j) ((hp i).dvd_of_dvd_pow hj))

/-- **Lemma 13.1.8(e)**, second part. In a monomial chart `C`, for `e` a unit of `R_C` and
`a ∈ ℤ^r`, the monomial `e z^a` is a multiple of the full monomial `z_1 ⋯ z_r` in `R_C` if and
only if `a > 0`, that is every `a_i > 0`: the quotient is `e z^{a - (1, ..., 1)}`. -/
theorem IsMonomialChart.mul_prod_zpow_div_prod_mem_ring_iff (hC : IsMonomialChart L C)
    {e : HahnSeries ℝ κ} (he : IsUnitIn C.ring e) (m : Fin C.r → ℤ) :
    e * (∏ i, C.z i ^ m i) / ∏ i, C.z i ∈ C.ring ↔ ∀ i, 0 < m i := by
  have h : e * (∏ i, C.z i ^ m i) / ∏ i, C.z i = e * ∏ i, C.z i ^ (m i - 1) := by
    rw [mul_div_assoc, ← Finset.prod_div_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [zpow_sub_one₀ (hC.z_ne_zero i), div_eq_mul_inv]
  rw [h, IsMonomialChart.mul_prod_zpow_mem_ring_iff hC he]
  exact forall_congr' fun i => ⟨fun h => by omega, fun h => by omega⟩

/-- **Lemma 13.1.8(e)**, third part. In a monomial chart `C`, for `e` a unit of `R_C` and
`a ∈ ℤ^r`, `|e z^a| = 1` if and only if `a = 0`: `|e| = 1` (Lemma 13.1.8(b)), and `|z^a| = 1`
means `∑ a_i ord(z_i) = 0`, so `a = 0` by (C2). -/
theorem IsMonomialChart.absVal_mul_prod_zpow_eq_one_iff (hC : IsMonomialChart L C)
    {e : HahnSeries ℝ κ} (he : IsUnitIn C.ring e) (m : Fin C.r → ℤ) :
    absVal (e * ∏ i, C.z i ^ m i) = 1 ↔ m = 0 := by
  have he1 : absVal e = 1 := ((isUnitIn_localRing_iff hC.model.2.2.2).1 he).2
  rw [map_mul, he1, one_mul]
  exact (absVal_zMonomial_eq_one_iff hC.z_ne_zero m).trans
    ((zOrder_injective hC.order_linearIndependent).eq_iff' (map_zero _))

/-- **Lemma 13.1.8(e)**, adapted monomials. In a monomial chart `C`, for `e` a unit of `R_C` and
`a ∈ ℤ^r`, the monomial `e z^a` is adapted if and only if `a = 0`, or `a > 0` (every `a_i > 0`),
or `|e z^a| > 1`. -/
theorem IsMonomialChart.isAdapted_mul_prod_zpow_iff (hC : IsMonomialChart L C)
    {e : HahnSeries ℝ κ} (he : IsUnitIn C.ring e) (m : Fin C.r → ℤ) :
    IsAdapted C (e * ∏ i, C.z i ^ m i) ↔
      m = 0 ∨ (∀ i, 0 < m i) ∨ 1 < absVal (e * ∏ i, C.z i ^ m i) := by
  constructor
  · rintro ⟨-, -, h2⟩
    rcases lt_trichotomy (absVal (e * ∏ i, C.z i ^ m i)) 1 with h | h | h
    · exact Or.inr (Or.inl
        ((IsMonomialChart.mul_prod_zpow_div_prod_mem_ring_iff hC he m).1 (h2 h)))
    · exact Or.inl ((IsMonomialChart.absVal_mul_prod_zpow_eq_one_iff hC he m).1 h)
    · exact Or.inr (Or.inr h)
  · intro h
    refine ⟨⟨e, he, m, rfl⟩, fun h1 => ?_, fun h1 => ?_⟩
    · rcases h with rfl | h | h
      · exact (IsMonomialChart.mul_prod_zpow_mem_ring_iff hC he 0).2 fun _ => by simp
      · exact (IsMonomialChart.mul_prod_zpow_mem_ring_iff hC he m).2 fun i => (h i).le
      · exact absurd h1 (not_le.2 h)
    · rcases h with rfl | h | h
      · exact absurd ((IsMonomialChart.absVal_mul_prod_zpow_eq_one_iff hC he 0).2 rfl) h1.ne
      · exact (IsMonomialChart.mul_prod_zpow_div_prod_mem_ring_iff hC he m).2 h
      · exact absurd h1 (not_lt.2 h.le)

end Singularity.Monomialization
