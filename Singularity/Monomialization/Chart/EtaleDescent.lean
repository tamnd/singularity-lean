/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.Adjunction
import Singularity.Monomialization.Chart.RootDescent
import Singularity.Monomialization.Chart.Toric

/-!
# Descent of a monomial chart along a Hensel root

Proposition 13.3.4(b) of Volume 10 of the handbook. Let `A ⊆ K` be a finitely generated `k`-algebra with `|A| ≤ 1`, let `H` be a unit Hensel datum over `A` with root `Z` and `deg H = [K(Z) : K]`, and let `C'` be a monomial chart of `K(Z)` with monomial denominators over `A[Z]` in which `H(0)` is a multiple of the full monomial. Then there is a monomial chart `C` of `K` with monomial denominators over `A` whose ring `R` has `R_{C'}` as the local ring at the centre of `R[Z]`, such that `R → R_{C'}` is faithfully flat, the monomial coordinates of `C` are those of `C'` times units of `R_{C'}`, and the monomials of `C` and `C'` in `K` agree.

The proof follows Steps 4 to 7 of the book.

* Step 4: the Newton iterate `Z_n = a / e` approximates `Z`, so `Q(Z) - Q(Z_n) ∈ H(0)^{2^n} R_{C'}` for `Q` over `A`. Evaluating at `Z_n` the polynomials that clear the denominators of the generators of `R_{C'}` and of the coordinates of `C'` gives the coordinates `x, y, W` of `C` and the elements `p_v, q_v`.
* Step 5: the ring `B = A[e^{-1}, x, h, p_v, q_v]` has `R_{C'}` as the local ring at the centre of `B[Z]`, and its fraction field is `K` by the degree condition (`isAffineModelIn_of_le_localRing_adjoin_insert`).
* Step 6 is `isMonomialChart_of_localRing_adjoin_insert` of `Chart/RootDescent.lean`, with the faithful flatness of `R → R_{C'}` from `faithfullyFlat_localRing_adjoin_insert_of_natDegree_eq`. The coordinates `x_j` are `x'_j` times units of `R_{C'}`.
* Step 7: every generator of `B` has a monomial multiplier in `A` (`HasMonomialMultiple`), so `C` has monomial denominators over `A` by Lemma 13.2.1(a).

The book also shows `r ≥ 1` from the nontriviality of `|·|` on `K`; here `r ≥ 1` is only needed when `H(0) ≠ 0`, and it comes from Proposition 13.2.3, Step 1 (`exists_eq_sum_mul_z_of_div_prod_mem`).

## Main results

* `pow_mul_prod_zpow_inv_mem`: `δ^N / z^β ∈ R` when `δ ∈ z_1 ⋯ z_r R` and `β_j ≤ N`.
* `isAffineModelIn_of_le_localRing_adjoin_insert`: Step 5, `Frac B = K`.
* `HasMonomialMultiple.of_mem_adjoin`, `hasMonomialDenominators_of_adjoin`: Step 7.
* `exists_isMonomialChart_descent`: Proposition 13.3.4(b).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Approx

variable {M : Subalgebra k (HahnSeries ℝ κ)} {r : ℕ} {z : Fin r → HahnSeries ℝ κ}
  {δ h : HahnSeries ℝ κ}

/-- Steps 4 and 5 of the proof of Proposition 13.3.4 of Volume 10: if `δ = z_1 ⋯ z_r h` with `z_j, h ∈ R_M` and `β_j ≤ N`, then `δ^N / z^β = h^N ∏_j z_j^{N - β_j}` lies in `R_M`. -/
theorem pow_mul_prod_zpow_inv_mem (hz : ∀ j, z j ∈ localRing M) (hz0 : ∀ j, z j ≠ 0)
    (hh : h ∈ localRing M) (hδ : δ = (∏ j, z j) * h) {N : ℕ} {β : Fin r → ℤ}
    (hβ : ∀ j, β j ≤ N) : δ ^ N * (∏ j, z j ^ β j)⁻¹ ∈ localRing M := by
  have heq : δ ^ N * (∏ j, z j ^ β j)⁻¹ = h ^ N * ∏ j, z j ^ ((N : ℤ) - β j) := by
    rw [hδ, mul_pow, ← Finset.prod_pow, ← Finset.prod_inv_distrib, mul_comm _ (h ^ N), mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [zpow_sub₀ (hz0 j), zpow_natCast, div_eq_mul_inv]
  rw [heq]
  exact mul_mem (pow_mem hh N) (prod_zpow_mem_localRing hz fun j => sub_nonneg.2 (hβ j))

/-- Step 4 of the proof of Proposition 13.3.4 of Volume 10: if `δ = z_1 ⋯ z_r h` with `z_j, h ∈ R_M`, `m ≤ N` and `β_j + m ≤ N`, then `δ^N / z^β ∈ δ^m R_M`. -/
theorem exists_pow_mul_prod_zpow_inv_eq (hz : ∀ j, z j ∈ localRing M) (hz0 : ∀ j, z j ≠ 0)
    (hh : h ∈ localRing M) (hδ : δ = (∏ j, z j) * h) {m N : ℕ} (hmN : m ≤ N)
    {β : Fin r → ℤ} (hβ : ∀ j, β j + m ≤ N) :
    ∃ w ∈ localRing M, δ ^ N * (∏ j, z j ^ β j)⁻¹ = δ ^ m * w := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hmN
  refine ⟨_, pow_mul_prod_zpow_inv_mem hz hz0 hh hδ (N := N) fun j => ?_,
    by rw [pow_add, mul_assoc]⟩
  have := hβ j
  push_cast at this
  omega

/-- If `δ = z_1 ⋯ z_r h` with `z_j, h ∈ R_M`, then `δ / z_i ∈ R_M`. -/
theorem div_mem_of_eq_prod_mul (hz : ∀ j, z j ∈ localRing M) (hz0 : ∀ j, z j ≠ 0)
    (hh : h ∈ localRing M) (hδ : δ = (∏ j, z j) * h) (i : Fin r) : δ / z i ∈ localRing M := by
  rw [hδ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_assoc,
    mul_div_cancel_left₀ _ (hz0 i)]
  exact mul_mem (prod_mem fun j _ => hz j) hh

/-- A unit of `R_M` plus an element of absolute value less than `1` is a unit, by Lemma 13.1.8(b). -/
theorem isUnitIn_sub_mul (hM : ∀ a ∈ M, absVal a ≤ 1) {ε w : HahnSeries ℝ κ}
    (hε : IsUnitIn (localRing M) ε) (hδ : δ ∈ localRing M) (hδ1 : absVal δ < 1)
    (hw : w ∈ localRing M) : IsUnitIn (localRing M) (ε - δ * w) := by
  rw [isUnitIn_localRing_iff hM] at hε ⊢
  refine ⟨sub_mem hε.1 (mul_mem hδ hw), ?_⟩
  rw [sub_eq_add_neg, absVal.map_add_eq_of_lt_left, hε.2]
  rw [absVal.map_neg, hε.2, map_mul]
  exact (mul_le_of_le_one_right zero_le (absVal_le_one_of_mem_localRing hM hw)).trans_lt hδ1

/-- Step 4 of the proof of Proposition 13.3.4 of Volume 10. Let `δ = z_1 ⋯ z_r h` in `R_M` with `|δ| < 1`, let `a = v b` with `v ∈ R_M` and `b = ε z^α` a monomial, and let `a_n, b_n` approximate `a, b` to order `δ^N` with `α_j + 2 ≤ N`. Then `b_n = u z^α` for a unit `u` of `R_M`, and `a_n / b_n - v ∈ δ^2 R_M`. -/
theorem exists_eq_unit_mul_of_sub_eq_pow_mul (hM : ∀ a ∈ M, absVal a ≤ 1)
    (hz : ∀ j, z j ∈ localRing M) (hz0 : ∀ j, z j ≠ 0) (hh : h ∈ localRing M)
    (hδ : δ = (∏ j, z j) * h) (hδ1 : absVal δ < 1) {N : ℕ} (hN : 2 ≤ N) {α : Fin r → ℤ}
    (hα : ∀ j, α j + 2 ≤ N) {v a b an bn sa sb ε : HahnSeries ℝ κ} (hv : v ∈ localRing M)
    (hsa : sa ∈ localRing M) (hsb : sb ∈ localRing M) (ha : a - an = δ ^ N * sa)
    (hb : b - bn = δ ^ N * sb) (hab : a = v * b) (hε : IsUnitIn (localRing M) ε)
    (hbε : b = ε * ∏ j, z j ^ α j) :
    ∃ u, IsUnitIn (localRing M) u ∧ bn = u * ∏ j, z j ^ α j ∧
      ∃ c ∈ localRing M, an / bn - v = δ ^ 2 * c := by
  obtain ⟨w, hw, hwe⟩ := exists_pow_mul_prod_zpow_inv_eq hz hz0 hh hδ hN hα
  have hX0 : ∏ j, z j ^ α j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hz0 j)
  have hN' : δ ^ N = δ ^ 2 * w * ∏ j, z j ^ α j := by rw [← hwe, inv_mul_cancel_right₀ hX0]
  have hδM : δ ∈ localRing M := hδ ▸ mul_mem (prod_mem fun j _ => hz j) hh
  have hu := isUnitIn_sub_mul hM hε hδM hδ1 (mul_mem (mul_mem hδM hw) hsb)
  have hbn : bn = (ε - δ * (δ * w * sb)) * ∏ j, z j ^ α j := by
    linear_combination -hb + hbε - sb * hN'
  have key : an - v * bn = δ ^ 2 * (w * (v * sb - sa)) * ∏ j, z j ^ α j := by
    linear_combination -ha + v * hb + hab + (v * sb - sa) * hN'
  refine ⟨_, hu, hbn, w * (v * sb - sa) * (ε - δ * (δ * w * sb))⁻¹,
    mul_mem (mul_mem hw (sub_mem (mul_mem hv hsb) hsa)) hu.2.2, ?_⟩
  have hu' := mul_inv_cancel₀ hu.2.1
  have hbn0 : bn ≠ 0 := by rw [hbn]; exact mul_ne_zero hu.2.1 hX0
  rw [sub_eq_iff_eq_add, div_eq_iff hbn0]
  linear_combination key - δ ^ 2 * (w * (v * sb - sa)) * (ε - δ * (δ * w * sb))⁻¹ * hbn -
    δ ^ 2 * (w * (v * sb - sa)) * (∏ j, z j ^ α j) * hu'

/-- Step 5 of the proof of Proposition 13.3.4 of Volume 10. Let `δ = z_1 ⋯ z_r h` in `R_M`, let `a = v b` with `b ≠ 0` and `|b| = |z^α|`, and let `a_n, b_n` approximate `a, b` to order `δ^N` with `α_j ≤ N` and `a_n / z^α, b_n / z^α ∈ R_M`. Then `v ∈ R_M`. -/
theorem mem_localRing_of_sub_eq_pow_mul (hM : ∀ a ∈ M, absVal a ≤ 1)
    (hz : ∀ j, z j ∈ localRing M) (hz0 : ∀ j, z j ≠ 0) (hh : h ∈ localRing M)
    (hδ : δ = (∏ j, z j) * h) {N : ℕ} {α : Fin r → ℤ} (hα : ∀ j, α j ≤ N)
    {v a b an bn sa sb : HahnSeries ℝ κ} (hsa : sa ∈ localRing M) (hsb : sb ∈ localRing M)
    (ha : a - an = δ ^ N * sa) (hb : b - bn = δ ^ N * sb)
    (han : an * (∏ j, z j ^ α j)⁻¹ ∈ localRing M) (hbn : bn * (∏ j, z j ^ α j)⁻¹ ∈ localRing M)
    (hb0 : b ≠ 0) (hb1 : absVal b = absVal (∏ j, z j ^ α j)) (hab : a = v * b) :
    v ∈ localRing M := by
  have hX0 : ∏ j, z j ^ α j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hz0 j)
  have hd := pow_mul_prod_zpow_inv_mem hz hz0 hh hδ hα
  have haY : a * (∏ j, z j ^ α j)⁻¹ ∈ localRing M := by
    rw [show a * (∏ j, z j ^ α j)⁻¹ = an * (∏ j, z j ^ α j)⁻¹ +
      δ ^ N * (∏ j, z j ^ α j)⁻¹ * sa by linear_combination (∏ j, z j ^ α j)⁻¹ * ha]
    exact add_mem han (mul_mem hd hsa)
  have hbY : b * (∏ j, z j ^ α j)⁻¹ ∈ localRing M := by
    rw [show b * (∏ j, z j ^ α j)⁻¹ = bn * (∏ j, z j ^ α j)⁻¹ +
      δ ^ N * (∏ j, z j ^ α j)⁻¹ * sb by linear_combination (∏ j, z j ^ α j)⁻¹ * hb]
    exact add_mem hbn (mul_mem hd hsb)
  have hbu : IsUnitIn (localRing M) (b * (∏ j, z j ^ α j)⁻¹) :=
    (isUnitIn_localRing_iff hM).2 ⟨hbY, by
      rw [map_mul, map_inv₀, hb1, mul_inv_cancel₀ (absVal.ne_zero_iff.2 hX0)]⟩
  have hv : v = a * (∏ j, z j ^ α j)⁻¹ * (b * (∏ j, z j ^ α j)⁻¹)⁻¹ := by
    rw [hab, mul_inv, inv_inv, mul_mul_mul_comm, inv_mul_cancel₀ hX0, mul_one,
      mul_inv_cancel_right₀ hb0]
  rw [hv]
  exact mul_mem haY hbu.2.2

end Approx

/-- Steps 4 and 8 of the proof of Proposition 13.3.4 of Volume 10: in a monomial chart of `L`, an element `δ ∈ L` with `|δ| < 1` and `δ / (z_1 ⋯ z_r) ∈ R` lies in the ideal `(z_1, …, z_r)` of `R`. If `δ ≠ 0`, then `r ≥ 1` by Proposition 13.2.3, Step 1. -/
theorem exists_eq_sum_mul_z_of_div_prod_mem {L : IntermediateField k (HahnSeries ℝ κ)}
    {C : Chart k κ} (hC : IsMonomialChart L C) {δ : HahnSeries ℝ κ} (hδL : δ ∈ L)
    (hδ1 : absVal δ < 1) (hδ : δ / ∏ i, C.z i ∈ C.ring) :
    ∃ g : Fin C.r → HahnSeries ℝ κ, (∀ i, g i ∈ C.ring) ∧ δ = ∑ i, g i * C.z i := by
  classical
  by_cases hδ0 : δ = 0
  · exact ⟨0, fun _ => zero_mem _, by simp [hδ0]⟩
  have hL : adjoinOne L δ = L := le_antisymm (adjoinOne_le le_rfl hδL) (le_adjoinOne L δ)
  have hr := one_le_r_of_ratRank_eq hC hδ0 hδ1 (by rw [hL])
  set i₀ : Fin C.r := ⟨0, hr⟩
  refine ⟨Pi.single i₀ ((δ / ∏ i, C.z i) * ∏ i ∈ Finset.univ.erase i₀, C.z i), fun i => ?_, ?_⟩
  · by_cases hi : i = i₀
    · subst hi
      rw [Pi.single_eq_same]
      exact mul_mem hδ (prod_mem fun j _ => hC.z_mem j)
    · rw [Pi.single_eq_of_ne hi]
      exact zero_mem _
  · rw [Finset.sum_eq_single i₀ (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_mul])
      (by simp), Pi.single_eq_same, mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ _),
      div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun i _ => hC.z_ne_zero i)]

/-- The elements of `R[Z]` are the values `p(Z)` of the polynomials `p` with coefficients in `R`. -/
theorem exists_eval_eq_of_mem_adjoin_insert {R : Subalgebra k (HahnSeries ℝ κ)}
    {Z x : HahnSeries ℝ κ} (hx : x ∈ Algebra.adjoin k (insert Z (R : Set (HahnSeries ℝ κ)))) :
    ∃ p : (HahnSeries ℝ κ)[X], (∀ i, p.coeff i ∈ R) ∧ p.eval Z = x := by
  obtain ⟨p, rfl⟩ := mem_adjoin_insert_iff.1 hx
  exact ⟨p.map (algebraMap R (HahnSeries ℝ κ)), fun i => by rw [coeff_map]; exact (p.coeff i).2,
    by rw [aeval_def, eval₂_eq_eval_map]⟩

/-- Step 5 of the proof of Proposition 13.3.4 of Volume 10: let `B ⊆ K` be finitely generated with `|B| ≤ 1`, let `H ≠ 0` have coefficients in `B` with `H(Z) = 0` and `deg H ≤ [K(Z) : K]`, and let some affine model of `K(Z)` lie in the local ring at the centre of `B[Z]`. Then `B` is an affine model of `K`: the field `F = Frac B` has `K(Z) ⊆ F(Z)`, so `F = K` by `le_of_natDegree_le_relfinrank`. -/
theorem isAffineModelIn_of_le_localRing_adjoin_insert {K : IntermediateField k (HahnSeries ℝ κ)}
    {B B' : Subalgebra k (HahnSeries ℝ κ)} (hBfg : B.FG)
    (hBK : (B : Set (HahnSeries ℝ κ)) ⊆ K) (hB1 : ∀ a ∈ B, absVal a ≤ 1)
    {H : (HahnSeries ℝ κ)[X]} {Z : HahnSeries ℝ κ} (hH0 : H ≠ 0) (hHB : ∀ i, H.coeff i ∈ B)
    (hHZ : H.eval Z = 0) (hdeg : H.natDegree ≤ K.relfinrank (adjoinOne K Z))
    (hB' : IsAffineModelIn (adjoinOne K Z) B')
    (hB'B : B' ≤ localRing (Algebra.adjoin k (insert Z (B : Set (HahnSeries ℝ κ))))) :
    IsAffineModelIn K B := by
  set F := IntermediateField.adjoin k (B : Set (HahnSeries ℝ κ))
  have hFK : F ≤ K := IntermediateField.adjoin_le_iff.2 hBK
  have hBF : (B : Set (HahnSeries ℝ κ)) ⊆ F := IntermediateField.subset_adjoin k _
  have hT : ∀ x ∈ Algebra.adjoin k (insert Z (B : Set (HahnSeries ℝ κ))), x ∈ adjoinOne F Z :=
    fun x hx => Algebra.adjoin_le (S := (adjoinOne F Z).toSubalgebra)
      (Set.insert_subset_iff.2 ⟨mem_adjoinOne_self, fun y hy => le_adjoinOne F Z (hBF hy)⟩) hx
  have hTF : ∀ x ∈ localRing (Algebra.adjoin k (insert Z (B : Set (HahnSeries ℝ κ)))),
      x ∈ adjoinOne F Z := by
    rintro _ ⟨a, ha, s, hs, -, rfl⟩
    exact div_mem (hT a ha) (hT s hs)
  have hKF : adjoinOne K Z ≤ adjoinOne F Z := fun f hf => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hB'.2.2.1 f hf
    exact div_mem (hTF a (hB'B ha)) (hTF b (hB'B hb))
  have hKF' := le_of_natDegree_le_relfinrank hFK hKF hH0 (fun i => hBF (hHB i)) hHZ hdeg
  refine ⟨hBfg, hBK, fun f hf => ?_, hB1⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 (hKF' hf)
  rw [Algebra.adjoin_eq] at ha hb
  by_cases hb0 : b = 0
  · exact ⟨0, zero_mem B, 1, one_mem B, one_ne_zero, by rw [hb0, div_zero, zero_div]⟩
  · exact ⟨a, ha, b, hb, hb0, rfl⟩

section MonomialMultiple

variable {C : Chart k κ} {A : Subalgebra k (HahnSeries ℝ κ)}

/-- The element `d` has a monomial multiplier in `A`: some monomial `b ∈ A` of the chart `C` has `d b ∈ A`. This is the condition on the elements of `D` in Lemma 13.2.1(a) of Volume 10. -/
def HasMonomialMultiple (C : Chart k κ) (A : Subalgebra k (HahnSeries ℝ κ))
    (d : HahnSeries ℝ κ) : Prop :=
  ∃ b ∈ A, IsMonomial C b ∧ d * b ∈ A

/-- An element of `A` has the monomial multiplier `1`. -/
theorem HasMonomialMultiple.of_mem {d : HahnSeries ℝ κ} (hd : d ∈ A) : HasMonomialMultiple C A d :=
  ⟨1, one_mem A, isMonomial_one, by rwa [mul_one]⟩

variable (hz : ∀ i, C.z i ≠ 0)
include hz

/-- Elements with monomial multipliers are closed under sums. -/
theorem HasMonomialMultiple.add {d d' : HahnSeries ℝ κ} (hd : HasMonomialMultiple C A d)
    (hd' : HasMonomialMultiple C A d') : HasMonomialMultiple C A (d + d') := by
  obtain ⟨b, hb, hbm, hdb⟩ := hd
  obtain ⟨b', hb', hbm', hdb'⟩ := hd'
  refine ⟨b * b', mul_mem hb hb', isMonomial_mul hz hbm hbm', ?_⟩
  rw [show (d + d') * (b * b') = d * b * b' + d' * b' * b by ring]
  exact add_mem (mul_mem hdb hb') (mul_mem hdb' hb)

/-- Elements with monomial multipliers are closed under products. -/
theorem HasMonomialMultiple.mul {d d' : HahnSeries ℝ κ} (hd : HasMonomialMultiple C A d)
    (hd' : HasMonomialMultiple C A d') : HasMonomialMultiple C A (d * d') := by
  obtain ⟨b, hb, hbm, hdb⟩ := hd
  obtain ⟨b', hb', hbm', hdb'⟩ := hd'
  refine ⟨b * b', mul_mem hb hb', isMonomial_mul hz hbm hbm', ?_⟩
  rw [show d * d' * (b * b') = d * b * (d' * b') by ring]
  exact mul_mem hdb hdb'

/-- Elements with monomial multipliers are closed under powers. -/
theorem HasMonomialMultiple.pow {d : HahnSeries ℝ κ} (hd : HasMonomialMultiple C A d) (n : ℕ) :
    HasMonomialMultiple C A (d ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact .of_mem (one_mem A)
  | succ n ih => rw [pow_succ]; exact ih.mul hz hd

/-- Elements with monomial multipliers are closed under finite products. -/
theorem HasMonomialMultiple.prod {ι : Type*} (s : Finset ι) {f : ι → HahnSeries ℝ κ}
    (hf : ∀ i ∈ s, HasMonomialMultiple C A (f i)) : HasMonomialMultiple C A (∏ i ∈ s, f i) :=
  Finset.prod_induction _ _ (fun _ _ ha hb => ha.mul hz hb) (.of_mem (one_mem A)) hf

/-- If a nonzero monomial `d` has a monomial multiplier `b`, then `d⁻¹` has the monomial multiplier `d b`. -/
theorem HasMonomialMultiple.inv {d : HahnSeries ℝ κ} (hd : HasMonomialMultiple C A d)
    (hdm : IsMonomial C d) (hd0 : d ≠ 0) : HasMonomialMultiple C A d⁻¹ := by
  obtain ⟨b, hb, hbm, hdb⟩ := hd
  exact ⟨d * b, hdb, isMonomial_mul hz hdm hbm, by rwa [← mul_assoc, inv_mul_cancel₀ hd0, one_mul]⟩

/-- If `d` and `d⁻¹` have monomial multipliers, so does every integral power of `d`. -/
theorem HasMonomialMultiple.zpow {d : HahnSeries ℝ κ} (hd : HasMonomialMultiple C A d)
    (hdi : HasMonomialMultiple C A d⁻¹) (n : ℤ) : HasMonomialMultiple C A (d ^ n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hd.pow hz n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact hdi.pow hz _

/-- The elements of `A[S]` have monomial multipliers in `A` when the elements of `S` do. -/
theorem HasMonomialMultiple.of_mem_adjoin {S : Set (HahnSeries ℝ κ)}
    (hS : ∀ s ∈ S, HasMonomialMultiple C A s) {d : HahnSeries ℝ κ}
    (hd : d ∈ Algebra.adjoin k S) : HasMonomialMultiple C A d := by
  induction hd using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap c => exact .of_mem (algebraMap_mem A c)
  | add x y _ _ hx hy => exact hx.add hz hy
  | mul x y _ _ hx hy => exact hx.mul hz hy

omit hz in
/-- A chart has monomial denominators over its model: an element of `R` is `a / s` with `a, s` in the model and `|s| = 1`, and `s` is a unit, hence a monomial. -/
theorem hasMonomialDenominators_model (hC1 : ∀ a ∈ C.model, absVal a ≤ 1) :
    HasMonomialDenominators C C.model := by
  refine ⟨fun _ ha => mem_localRing_of_mem ha, ?_⟩
  rintro _ ⟨a, ha, s, hs, hs1, rfl⟩
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs1
  exact ⟨s, hs, isMonomial_of_isUnitIn ((isUnitIn_localRing_iff hC1).2
    ⟨mem_localRing_of_mem hs, hs1⟩), by rwa [div_mul_cancel₀ _ hs0]⟩

/-- Step 7 of the proof of Proposition 13.3.4 of Volume 10, by Lemma 13.2.1(a): if the model of `C` is `k[S]` with `|S| ≤ 1`, `A ⊆ R_C`, and every element of `S` has a monomial multiplier in `A`, then `C` has monomial denominators over `A`. -/
theorem hasMonomialDenominators_of_adjoin {S : Set (HahnSeries ℝ κ)}
    (hC1 : ∀ a ∈ C.model, absVal a ≤ 1) (hCS : C.model = Algebra.adjoin k S) (hAR : A ≤ C.ring)
    (hS : ∀ s ∈ S, HasMonomialMultiple C A s) : HasMonomialDenominators C A :=
  hasMonomialDenominators_trans (A := A.toSubring) hz hAR (hasMonomialDenominators_model hC1)
    fun _ hd => HasMonomialMultiple.of_mem_adjoin hz hS (hCS ▸ hd)

end MonomialMultiple

set_option maxHeartbeats 1000000 in
/-- Proposition 13.3.4(b) of Volume 10, descent of a monomial chart along a Hensel root. Let `A ⊆ K` be a finitely generated `k`-algebra with `|A| ≤ 1`, let `H` be a unit Hensel datum over `A` with root `Z` and `deg H = [K(Z) : K]`, and let `C'` be a monomial chart of `K(Z)` with monomial denominators over `A[Z]` and `H(0) / (x'_1 ⋯ x'_r) ∈ R_{C'}`. Then there is a monomial chart `C` of `K` with monomial denominators over `A` such that `R_{C'}` is the local ring at the centre of `R_C[Z]`, `R_C → R_{C'}` is faithfully flat, the monomial coordinates of `C` are those of `C'` times units of `R_{C'}`, and an element of `K` is a monomial, an adapted monomial, or a multiple of the full monomial of `C` if and only if it is one of `C'`.

The book obtains the regularity of `R_C` from [Mat, Theorem 23.7] and [Mat, Theorem 15.1], and the étaleness of `R_C → R_{C'}` from [Mat, Theorem 22.5]. Here a monomial chart asks only for (C1) to (C4), which descend directly (`isMonomialChart_of_localRing_adjoin_insert`), and faithful flatness comes from the étale pair of `Chart/RootFlat.lean` (`faithfullyFlat_localRing_adjoin_insert_of_natDegree_eq`). -/
theorem exists_isMonomialChart_descent {K : IntermediateField k (HahnSeries ℝ κ)}
    {A : Subalgebra k (HahnSeries ℝ κ)} (hAfg : A.FG) (hAK : (A : Set (HahnSeries ℝ κ)) ⊆ K)
    (hA1 : ∀ a ∈ A, absVal a ≤ 1) {H : (HahnSeries ℝ κ)[X]} {Z : HahnSeries ℝ κ}
    (hH : IsUnitHenselDatumRoot A H Z) (hdeg : H.natDegree = K.relfinrank (adjoinOne K Z))
    {C' : Chart k κ} (hC' : IsMonomialChart (adjoinOne K Z) C')
    (hD' : HasMonomialDenominators C' (Algebra.adjoin k (insert Z (A : Set (HahnSeries ℝ κ)))))
    (hH0 : H.eval 0 / ∏ j, C'.z j ∈ C'.ring) :
    ∃ C : Chart k κ, IsMonomialChart K C ∧ HasMonomialDenominators C A ∧
      C'.ring = localRing (Algebra.adjoin k (insert Z (C.ring : Set (HahnSeries ℝ κ)))) ∧
      RingHom.FaithfullyFlat (Subalgebra.inclusion (le_localRing_adjoin_insert
        (R := C.ring) (Z := Z)) : C.ring →+*
          localRing (Algebra.adjoin k (insert Z (C.ring : Set (HahnSeries ℝ κ))))) ∧
      (∃ σ : Fin C.r ≃ Fin C'.r, ∀ i, IsUnitIn C'.ring (C.z i / C'.z (σ i))) ∧
      ∀ g ∈ K, (IsMonomial C g ↔ IsMonomial C' g) ∧ (IsAdapted C g ↔ IsAdapted C' g) ∧
        (g / ∏ i, C.z i ∈ C.ring ↔ g / ∏ j, C'.z j ∈ C'.ring) := by
  classical
  obtain ⟨δ, hδdef⟩ : ∃ δ, H.eval 0 = δ := ⟨_, rfl⟩
  rw [hδdef] at hH0
  have hB'1 : ∀ a ∈ C'.model, absVal a ≤ 1 := hC'.model.2.2.2
  have hAR' : A ≤ C'.ring := fun _ hx =>
    hD'.1 (Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx))
  have hZR' : Z ∈ C'.ring := hD'.1 (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hδA : δ ∈ A := by rw [← hδdef, ← coeff_zero_eq_eval_zero]; exact hH.1.1 0
  have hδ1 : absVal δ < 1 := hδdef ▸ hH.1.2.1
  have hδR' : δ ∈ C'.ring := hAR' hδA
  have hz'0 := hC'.z_ne_zero
  have hZ'0 : ∏ j, C'.z j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hz'0 j
  have hδ' : δ = (∏ j, C'.z j) * (δ / ∏ j, C'.z j) := (mul_div_cancel₀ _ hZ'0).symm
  -- Step 4: the elements `v` to approximate are the generators of the model of `C'` and the
  -- coordinates of `C'`.
  obtain ⟨G, hG⟩ := hC'.model.1
  obtain ⟨v, hv⟩ : ∃ v : G ⊕ C'.Idx → HahnSeries ℝ κ,
      v = Sum.elim (fun g : G => (g : HahnSeries ℝ κ)) C'.coord := ⟨_, rfl⟩
  have hvg : ∀ g : G, v (Sum.inl g) = g := fun g => by rw [hv]; rfl
  have hvz : ∀ j, v (Sum.inr (Sum.inl j)) = C'.z j := fun j => by rw [hv]; rfl
  have hvy : ∀ j, v (Sum.inr (Sum.inr (Sum.inl j))) = C'.y j := fun j => by rw [hv]; rfl
  have hvw : ∀ l, v (Sum.inr (Sum.inr (Sum.inr l))) = C'.w l := fun l => by rw [hv]; rfl
  have hvR : ∀ i, v i ∈ C'.ring := by
    rintro (g | j | j | l)
    · rw [hvg]
      exact mem_localRing_of_mem (by rw [← hG]; exact Algebra.subset_adjoin g.2)
    · rw [hvz]; exact hC'.z_mem j
    · rw [hvy]; exact hC'.y_mem j
    · rw [hvw]; exact hC'.w_mem l
  choose b hbA hbm hvb using fun i => hD'.2 (v i) (hvR i)
  choose Q hQ hQZ using fun i => exists_eval_eq_of_mem_adjoin_insert (hbA i)
  choose P hP hPZ using fun i => exists_eval_eq_of_mem_adjoin_insert (hvb i)
  choose ε hε α hα using hbm
  -- The Newton iterate `Z_n = a / e` with `α_{ij} + 2 ≤ N = 2^n`.
  obtain ⟨M, hM⟩ := (Set.finite_range fun p : (G ⊕ C'.Idx) × Fin C'.r => α p.1 p.2).bddAbove
  obtain ⟨a, ha, e, he, he1, hZn, hHn⟩ := exists_newton_iterate hA1 hH.1 (M.toNat + 2)
  have he0 : e ≠ 0 := fun h => by simp [h] at he1
  obtain ⟨N, hNdef⟩ : ∃ N, 2 ^ (M.toNat + 2) = N := ⟨_, rfl⟩
  have hNM : M.toNat + 2 < N := by rw [← hNdef]; exact Nat.lt_two_pow_self
  have hN2 : 2 ≤ N := by omega
  have hαN : ∀ i j, α i j + 2 ≤ (N : ℤ) := fun i j => by
    have h1 : α i j ≤ M := hM ⟨(i, j), rfl⟩
    omega
  rw [hNdef, hδdef] at hHn
  have hHn' : ∃ s ∈ localRing C'.model, H.eval (a / e) = δ ^ N * s := by
    obtain ⟨s, hs, hse⟩ := hHn
    exact ⟨s, awayIn_le_localRing hAR' he he1 hs, hse⟩
  choose sQ hsQ hsQe using fun i =>
    exists_eval_sub_eval_eq_pow_mul hB'1 hAR' hH hZR' he he1 hZn hHn' (hQ i)
  choose sP hsP hsPe using fun i =>
    exists_eval_sub_eval_eq_pow_mul hB'1 hAR' hH hZR' he he1 hZn hHn' (hP i)
  choose u hu hQn c hc ht using fun i =>
    exists_eq_unit_mul_of_sub_eq_pow_mul hB'1 hC'.z_mem hz'0 hH0 hδ' hδ1 hN2 (hαN i) (hvR i)
      (hsP i) (hsQ i) (hsPe i) (hsQe i) (by rw [hPZ i, hQZ i]) (hε i) ((hQZ i).trans (hα i))
  -- The approximations `t = P(Z_n) / Q(Z_n)` of `v`.
  obtain ⟨t, htdef⟩ : ∃ t : G ⊕ C'.Idx → HahnSeries ℝ κ,
      ∀ i, t i = (P i).eval (a / e) / (Q i).eval (a / e) := ⟨_, fun _ => rfl⟩
  have ht' : ∀ i, t i - v i = δ ^ 2 * c i := fun i => by rw [htdef]; exact ht i
  have htR' : ∀ i, t i ∈ C'.ring := fun i => by
    rw [← sub_add_cancel (t i) (v i), ht' i]
    exact add_mem (mul_mem (pow_mem hδR' 2) (hc i)) (hvR i)
  have hQn0 : ∀ i, (Q i).eval (a / e) ≠ 0 := fun i => by
    rw [hQn i]
    exact mul_ne_zero (hu i).2.1 (Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hz'0 j))
  -- The monomial coordinates `x` of `C`, with `x_j / x'_j` a unit of `R_{C'}`.
  obtain ⟨x, hxdef⟩ : ∃ x : Fin C'.r → HahnSeries ℝ κ, ∀ j, x j = t (Sum.inr (Sum.inl j)) :=
    ⟨_, fun _ => rfl⟩
  have hdz : ∀ j, δ / C'.z j ∈ C'.ring := div_mem_of_eq_prod_mul hC'.z_mem hz'0 hH0 hδ'
  have hxu : ∀ j, IsUnitIn C'.ring (x j / C'.z j) := fun j => by
    have h := ht' (Sum.inr (Sum.inl j))
    rw [← hxdef, hvz] at h
    have hdzz : δ / C'.z j * C'.z j = δ := div_mul_cancel₀ _ (hz'0 j)
    rw [show x j / C'.z j = 1 - δ * -(δ / C'.z j * c (Sum.inr (Sum.inl j))) by
      rw [div_eq_iff (hz'0 j)]
      linear_combination h - δ * c (Sum.inr (Sum.inl j)) * hdzz]
    exact isUnitIn_sub_mul hB'1 isUnitIn_one hδR' hδ1 (neg_mem (mul_mem (hdz j) (hc _)))
  have hx0 : ∀ j, x j ≠ 0 := fun j => (div_ne_zero_iff.1 (hxu j).2.1).1
  have hx1 : ∀ j, absVal (x j) = absVal (C'.z j) := fun j => by
    have h := ((isUnitIn_localRing_iff hB'1).1 (hxu j)).2
    rwa [map_div₀, div_eq_one_iff_eq (absVal.ne_zero_iff.2 (hz'0 j))] at h
  -- `δ = x_1 ⋯ x_r h`.
  have hX0 : ∏ j, x j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hx0 j
  obtain ⟨h, hhdef⟩ : ∃ h, h = δ / ∏ j, x j := ⟨_, rfl⟩
  have hδx : δ = (∏ j, x j) * h := by rw [hhdef]; exact (mul_div_cancel₀ _ hX0).symm
  have hhR' : h ∈ C'.ring := by
    have hU := isUnitIn_prod (A := C'.model) Finset.univ fun j _ => hxu j
    rw [hhdef, show δ / ∏ j, x j = δ / (∏ j, C'.z j) * (∏ j, (x j / C'.z j))⁻¹ by
      rw [Finset.prod_div_distrib, inv_div, div_mul_div_cancel₀ hZ'0]]
    exact mul_mem hH0 hU.2.2
  -- `p_i = P_i(Z_n) / x^{α_i}` and `q_i = Q_i(Z_n) / x^{α_i}`, with `q_i` a unit of `R_{C'}`.
  have hY0 : ∀ i, ∏ j, x j ^ α i j ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hx0 j)
  have hYX : ∀ i, absVal (∏ j, x j ^ α i j) = absVal (∏ j, C'.z j ^ α i j) := fun i => by
    simp only [map_prod, map_zpow₀, hx1]
  obtain ⟨p, hpdef⟩ : ∃ p : G ⊕ C'.Idx → HahnSeries ℝ κ,
      ∀ i, p i = (P i).eval (a / e) * (∏ j, x j ^ α i j)⁻¹ := ⟨_, fun _ => rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q : G ⊕ C'.Idx → HahnSeries ℝ κ,
      ∀ i, q i = (Q i).eval (a / e) * (∏ j, x j ^ α i j)⁻¹ := ⟨_, fun _ => rfl⟩
  have hqu : ∀ i, IsUnitIn C'.ring (q i) := fun i => by
    have hzx : ∀ j, IsUnitIn C'.ring (C'.z j / x j) := fun j => by
      rw [← inv_div]; exact isUnitIn_inv (hxu j)
    rw [hqdef, hQn i, mul_assoc, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine isUnitIn_mul (hu i) (isUnitIn_prod Finset.univ fun j _ => ?_)
    rw [← div_eq_mul_inv, ← div_zpow]
    exact isUnitIn_zpow (hzx j) _
  have hq0 : ∀ i, q i ≠ 0 := fun i => (hqu i).2.1
  have hq1 : ∀ i, absVal (q i) = 1 := fun i => ((isUnitIn_localRing_iff hB'1).1 (hqu i)).2
  have hpq : ∀ i, p i = t i * q i := fun i => by
    rw [hpdef, htdef, hqdef, ← mul_assoc, div_mul_cancel₀ _ (hQn0 i)]
  have hpR' : ∀ i, p i ∈ C'.ring := fun i => by rw [hpq]; exact mul_mem (htR' i) (hqu i).1
  -- Step 5: the model `B = A[h, p, q]` of `C`.
  obtain ⟨SA, hSA⟩ := hAfg
  obtain ⟨S, hSdef⟩ : ∃ S : Set (HahnSeries ℝ κ),
      S = ↑SA ∪ insert h (Set.range p ∪ Set.range q) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : Subalgebra k (HahnSeries ℝ κ), B = Algebra.adjoin k S := ⟨_, rfl⟩
  have hSAA : ∀ s ∈ (SA : Set (HahnSeries ℝ κ)), s ∈ A := fun s hs => by
    rw [← hSA]; exact Algebra.subset_adjoin hs
  have hAB : A ≤ B := by
    rw [← hSA, hBdef, hSdef]; exact Algebra.adjoin_mono Set.subset_union_left
  have hhB : h ∈ B := by
    rw [hBdef, hSdef]; exact Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_insert _ _))
  have hpB : ∀ i, p i ∈ B := fun i => by
    rw [hBdef, hSdef]
    exact Algebra.subset_adjoin
      (Set.mem_union_right _ (Set.mem_insert_of_mem _ (Set.mem_union_left _ ⟨i, rfl⟩)))
  have hqB : ∀ i, q i ∈ B := fun i => by
    rw [hBdef, hSdef]
    exact Algebra.subset_adjoin
      (Set.mem_union_right _ (Set.mem_insert_of_mem _ (Set.mem_union_right _ ⟨i, rfl⟩)))
  have hBR' : B ≤ C'.ring := by
    rw [hBdef, hSdef]
    refine Algebra.adjoin_le (Set.union_subset (fun s hs => hAR' (hSAA s hs))
      (Set.insert_subset hhR' (Set.union_subset ?_ ?_)))
    · rintro _ ⟨i, rfl⟩; exact hpR' i
    · rintro _ ⟨i, rfl⟩; exact (hqu i).1
  have hB1 : ∀ b ∈ B, absVal b ≤ 1 := fun _ hb => absVal_le_one_of_mem_localRing hB'1 (hBR' hb)
  have hZnK : a / e ∈ K := div_mem (hAK ha) (hAK he)
  have hevK : ∀ F : (HahnSeries ℝ κ)[X], (∀ n, F.coeff n ∈ A) → F.eval (a / e) ∈ K :=
    fun F hF => by
      rw [eval_eq_sum_range]
      exact sum_mem fun n _ => mul_mem (hAK (hF n)) (pow_mem hZnK n)
  have htK : ∀ i, t i ∈ K := fun i => by
    rw [htdef]; exact div_mem (hevK _ (hP i)) (hevK _ (hQ i))
  have hxK : ∀ j, x j ∈ K := fun j => by rw [hxdef]; exact htK _
  have hYK : ∀ i, (∏ j, x j ^ α i j)⁻¹ ∈ K := fun i =>
    inv_mem (prod_mem fun j _ => zpow_mem (hxK j) _)
  have hBK : (B : Set (HahnSeries ℝ κ)) ⊆ K := by
    have hBK' : B ≤ K.toSubalgebra := by
      rw [hBdef, hSdef]
      refine Algebra.adjoin_le (Set.union_subset (fun s hs => hAK (hSAA s hs))
        (Set.insert_subset ?_ (Set.union_subset ?_ ?_)))
      · rw [hhdef]
        exact (div_mem (hAK hδA) (prod_mem fun j _ => hxK j) : δ / ∏ j, x j ∈ K)
      · rintro _ ⟨i, rfl⟩; rw [hpdef]; exact mul_mem (hevK _ (hP i)) (hYK i)
      · rintro _ ⟨i, rfl⟩; rw [hqdef]; exact mul_mem (hevK _ (hQ i)) (hYK i)
    exact fun _ hy => hBK' hy
  have hBfg : B.FG := by
    rw [hBdef]
    exact Subalgebra.fg_def.2 ⟨S, by
      rw [hSdef]
      exact SA.finite_toSet.union (((Set.finite_range p).union (Set.finite_range q)).insert h),
      rfl⟩
  -- `(**)` in the local ring `R_1` at the centre of `B[Z]`, and `v ∈ R_1`.
  have hT1 : ∀ y ∈ Algebra.adjoin k (insert Z (B : Set (HahnSeries ℝ κ))), absVal y ≤ 1 :=
    fun _ hy => absVal_le_one_of_mem_adjoin_insert hB1 hH.2.2.le hy
  have hBR1 : B ≤ localRing (Algebra.adjoin k (insert Z (B : Set (HahnSeries ℝ κ)))) :=
    le_localRing_adjoin_insert
  have hAR1 := hAB.trans hBR1
  have hZR1 : Z ∈ localRing (Algebra.adjoin k (insert Z (B : Set (HahnSeries ℝ κ)))) :=
    mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hHn1 : ∃ s ∈ localRing (Algebra.adjoin k (insert Z (B : Set (HahnSeries ℝ κ)))),
      H.eval (a / e) = δ ^ N * s := by
    obtain ⟨s, hs, hse⟩ := hHn
    exact ⟨s, awayIn_le_localRing hAR1 he he1 hs, hse⟩
  choose sQ1 hsQ1 hsQe1 using fun i =>
    exists_eval_sub_eval_eq_pow_mul hT1 hAR1 hH hZR1 he he1 hZn hHn1 (hQ i)
  choose sP1 hsP1 hsPe1 using fun i =>
    exists_eval_sub_eval_eq_pow_mul hT1 hAR1 hH hZR1 he he1 hZn hHn1 (hP i)
  have htB : ∀ i, t i ∈ localRing B := fun i =>
    ⟨p i, hpB i, q i, hqB i, hq1 i, eq_div_of_mul_eq (hq0 i) (hpq i).symm⟩
  have hxB : ∀ j, x j ∈ localRing B := fun j => by rw [hxdef]; exact htB _
  have hBR1' := localRing_le_localRing hBR1
  have hvR1 : ∀ i, v i ∈ localRing (Algebra.adjoin k (insert Z (B : Set (HahnSeries ℝ κ)))) :=
    fun i => mem_localRing_of_sub_eq_pow_mul (N := N) (α := α i) hT1 (fun j => hBR1' (hxB j)) hx0
      (hBR1 hhB) hδx (fun j => by have := hαN i j; omega) (hsP1 i) (hsQ1 i) (hsPe1 i) (hsQe1 i)
      (by rw [← hpdef]; exact hBR1 (hpB i)) (by rw [← hqdef]; exact hBR1 (hqB i))
      (by
        rw [hQZ i, hα i]
        exact mul_ne_zero (hε i).2.1
          (Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hz'0 j)))
      (by rw [hYX i, hQZ i, hα i, map_mul, ((isUnitIn_localRing_iff hB'1).1 (hε i)).2, one_mul])
      (by rw [hPZ i, hQZ i])
  have hmodel : C'.model ≤ localRing (Algebra.adjoin k (insert Z (B : Set (HahnSeries ℝ κ)))) := by
    rw [← hG]
    refine Algebra.adjoin_le fun g hg => ?_
    have := hvR1 (Sum.inl ⟨g, hg⟩)
    rwa [hvg] at this
  have hR' : C'.ring = localRing (Algebra.adjoin k (insert Z
      (localRing B : Set (HahnSeries ℝ κ)))) :=
    (le_antisymm (localRing_le_localRing hmodel) (localRing_le_localRing (Algebra.adjoin_le
      (Set.insert_subset hZR' fun _ hy => hBR' hy)))).trans localRing_adjoin_insert_localRing.symm
  have hB : IsAffineModelIn K B := isAffineModelIn_of_le_localRing_adjoin_insert hBfg hBK hB1
    hH.ne_zero (fun n => hAB (hH.1.1 n)) hH.2.1 hdeg.le hC'.model hmodel
  have hH1 : IsUnitHenselDatumRoot (localRing B) H Z :=
    hH.mono (hAB.trans fun _ hy => mem_localRing_of_mem hy)
  -- Step 6: the coordinates `y, W` of `C` are close to those of `C'`.
  have hδL : δ ∈ adjoinOne K Z := le_adjoinOne K Z (hAK hδA)
  obtain ⟨gδ, hgδR, hgδ⟩ := exists_eq_sum_mul_z_of_div_prod_mem hC' hδL hδ1 hH0
  have hyy : ∀ j, ∃ g : Fin C'.r → HahnSeries ℝ κ, (∀ l, g l ∈ C'.ring) ∧
      t (Sum.inr (Sum.inr (Sum.inl j))) - C'.y j = ∑ l, g l * C'.z l := fun j => by
    refine ⟨fun l => δ * c (Sum.inr (Sum.inr (Sum.inl j))) * gδ l,
      fun l => mul_mem (mul_mem hδR' (hc _)) (hgδR l), ?_⟩
    calc t _ - C'.y j = δ ^ 2 * c (Sum.inr (Sum.inr (Sum.inl j))) := by rw [← hvy]; exact ht' _
      _ = δ * c (Sum.inr (Sum.inr (Sum.inl j))) * ∑ l, gδ l * C'.z l := by rw [← hgδ]; ring
      _ = ∑ l, δ * c (Sum.inr (Sum.inr (Sum.inl j))) * gδ l * C'.z l := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  have hww : ∀ l, absVal (t (Sum.inr (Sum.inr (Sum.inr l))) - C'.w l) < 1 := fun l => by
    rw [← hvw, ht', pow_two, mul_assoc, map_mul]
    exact (mul_le_of_le_one_right zero_le
      (absVal_le_one_of_mem_localRing hB'1 (mul_mem hδR' (hc _)))).trans_lt hδ1
  set C : Chart k κ := ⟨B, C'.r, C'.c, C'.s, x, fun j => t (Sum.inr (Sum.inr (Sum.inl j))),
    fun l => t (Sum.inr (Sum.inr (Sum.inr l)))⟩ with hCdef
  refine ⟨C, isMonomialChart_of_localRing_adjoin_insert (C := C) hC' hB hH1 hdeg hR' hxB
    (fun j => htB _) (fun l => htB _) (Equiv.refl _) hxu (Equiv.refl _) hyy (Equiv.refl _) hww,
    ?_, hR', faithfullyFlat_localRing_adjoin_insert_of_natDegree_eq hB hH1 hdeg,
    ⟨Equiv.refl _, hxu⟩, fun f hf =>
      isMonomial_iff_of_localRing_adjoin_insert (C := C) hB hH1 hdeg hR' hxK (Equiv.refl _) hxu hf⟩
  -- Step 7: every generator of `B` has a monomial multiplier in `A`.
  have hz0 : ∀ j, C.z j ≠ 0 := hx0
  have heu : ∀ n : ℕ, IsMonomial C (e ^ n) := fun n => isMonomial_of_isUnitIn
    ((isUnitIn_localRing_iff hB1).2 ⟨mem_localRing_of_mem (pow_mem (hAB he) n),
      by rw [map_pow, he1, one_pow]⟩)
  have hev : ∀ F : (HahnSeries ℝ κ)[X], (∀ n, F.coeff n ∈ A) →
      HasMonomialMultiple C A (F.eval (a / e)) := fun F hF =>
    ⟨e ^ F.natDegree, pow_mem he _, heu _, by
      rw [mul_comm]; exact pow_mul_eval_div_mem hF le_rfl ha he he0⟩
  have hQm : ∀ i, IsMonomial C ((Q i).eval (a / e)) := fun i =>
    ⟨q i, (isUnitIn_localRing_iff hB1).2 ⟨mem_localRing_of_mem (hqB i), hq1 i⟩, α i, by
      show _ = _ * ∏ j, x j ^ α i j
      rw [hqdef, mul_assoc, inv_mul_cancel₀ (hY0 i), mul_one]⟩
  have hxm : ∀ j, HasMonomialMultiple C A (x j) := fun j => by
    rw [hxdef, htdef, div_eq_mul_inv]
    exact (hev _ (hP _)).mul hz0 ((hev _ (hQ _)).inv hz0 (hQm _) (hQn0 _))
  have hxi : ∀ j, HasMonomialMultiple C A (x j)⁻¹ := fun j =>
    (hxm j).inv hz0 (isMonomial_z (C := C) j) (hx0 j)
  have hYi : ∀ i, HasMonomialMultiple C A (∏ j, x j ^ α i j)⁻¹ := fun i =>
    (HasMonomialMultiple.prod hz0 Finset.univ fun j _ => (hxm j).zpow hz0 (hxi j) (α i j)).inv
      hz0 (isMonomial_prod hz0 Finset.univ fun j _ =>
        isMonomial_zpow hz0 (isMonomial_z (C := C) j) _) (hY0 i)
  refine hasMonomialDenominators_of_adjoin hz0 hB1 hBdef
    (fun _ hy => mem_localRing_of_mem (hAB hy)) ?_
  rw [hSdef]
  rintro s (hs | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact .of_mem (hSAA s hs)
  · rw [hhdef, div_eq_mul_inv]
    exact (HasMonomialMultiple.of_mem hδA).mul hz0
      ((HasMonomialMultiple.prod hz0 Finset.univ fun j _ => hxm j).inv hz0
        (isMonomial_prod hz0 Finset.univ fun j _ => isMonomial_z (C := C) j) hX0)
  · rw [hpdef]; exact (hev _ (hP i)).mul hz0 (hYi i)
  · rw [hqdef]; exact (hev _ (hQ i)).mul hz0 (hYi i)

end Singularity.Monomialization
