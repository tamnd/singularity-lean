/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Algebraic residue fields and a dense key polynomial: the finite algebra of handbook Section 12.55

This file is a part of the Lean work on Target T8 of milestone S16 (issue #686). It proves the
algebra and the explicit computations of handbook Section 12.55 (punctual uniformization over a
function field of one variable, and Abhyankar valuations over every field).

Valuations are Mathlib valuations `v : Valuation K Γ₀`, written multiplicatively. So a positive
value `v(x) > 0` of the handbook is `v x < 1` here, and a larger additive value is a smaller
multiplicative one.

**Lemma 12.55.6, part 3 (the denominators `H_j`).** If `H ∈ D_0` and `H s ∈ D_0` for each `s` in a
set `S`, then each `z ∈ D_0[S]` has `H^a z ∈ D_0` for some `a` (`exists_pow_mul_mem`). This gives
the exponent `a_j`. One step of the recursion `H_(j+1) = H_j^(a_j) (H_j^(a_j) x_(j,1))` keeps the
property (`denominator_step`), and by induction there are nonzero `H_j ∈ D_0` with
`H_j e_(l,i) ∈ D_0` for each `l < j` (`exists_denominators`). Then
`D_0[S] ⊆ D_0[1/H]` (`closure_le_closure_inv`), which is `D_j ⊆ D_0[1/H_j]`.

**Lemma 12.55.6, part 2 (monomials).** With `e_i = x_i/x_1`,
`∏ x_i^(α_i) = x_1^(∑ α_i) ∏_(i ≥ 2) e_i^(α_i)` (`prod_pow_eq`).

**Lemma 12.55.10, part 2 (the residue field of `K_0(τ)`).** Let `v` be trivial on `K_0` and
`v(τ) > 0`. For a nonzero polynomial `f`, `f(τ) = c τ^n + r` with `c` the trailing coefficient,
`n` the trailing degree and `v(r) > n v(τ)` (`aeval_eq_trailing_add`), so `v(f(τ)) = n v(τ)`
(`valuation_aeval`). A quotient `f(τ)/g(τ)` of value `0` has a residue in `K_0`
(`exists_sub_lt_one`). So the residue field of `K_0(τ)` is `K_0`, and an element with a residue
outside `K_0` is not dense over `K_0(τ)`.

**Lemma 12.55.13 (the types of an element).** In type `(V_res)`, the residue of `(z - e_0)/e_1` is
not the residue of any element of `E` (`not_lt_one_of_isBest`). In type `(V_tr)` the values
`c + iγ` of the monomials are pairwise distinct (`add_zsmul_ne`).

**Theorem 12.55.11 (a dense key polynomial).** The expansion `h = ∑ a_j f^j` with
`deg a_j < deg f` for a monic `f` (`exists_adic_expansion`), the substitution
`f(w) = η + x^M w'` (`exists_expansion_substitute`), and the count of the fundamental inequality
in part 1 (`ramification_eq_one`).

**Example 12.55.12.** `y` is not a `p`-th power in `k(y)` (`not_pow_eq_X`), so `W^p - y` is
irreducible over `k(y)` (`irreducible_X_pow_sub_X`) and an element `w` with `w^p = y` has degree
`p` over `k(y)` (`finrank_adjoin_pth_root`): the residue `y^(1/p)` has degree `p` over `κ_E`.
The values of the coordinates (`ex55_12_values`, `ex55_12_coordinates`), and the existence of a
series with positive value outside each countable set (`ex55_12_part2`), which gives the element
`ξ` transcendental over the countable field `E`.

## What is not here

Function fields, affine models, punctual local rings, quadratic sequences, regular local rings,
completions, the statements `PLU`, `PMon` and property (★), and all statements on rings and schemes
of Section 12.55 (Lemma 12.55.1, Theorem 12.55.2, Corollary 12.55.3, Propositions 12.55.4 and
12.55.5, Lemma 12.55.6, part 1, Corollary 12.55.7, Theorem 12.55.8, Corollary 12.55.9, the ring
part of Theorem 12.55.11) are not formalized here. The theorems below are the algebra and the
arithmetic that these proofs use. In `ex55_12_part2` the completion of `E` is replaced by a ring
of power series in `u_1`.

## References

* The handbook, Section 12.55 (Lemmas 12.55.6, 12.55.10 and 12.55.13, Theorem 12.55.11,
  Example 12.55.12, Exercises 4 and 6).
-/

namespace Singularity.T8DenseKeyPolynomial

open Polynomial

/-! ### Lemma 12.55.6: the denominators `H_j` -/

section Denominators

/-- **Lemma 12.55.6, part 3, the exponent `a_j`.** Let `H ∈ D` with `H s ∈ D` for each `s ∈ S`.
Then each element `z` of `D[S]` has `H^a z ∈ D` for some `a`. -/
theorem exists_pow_mul_mem {F : Type*} [CommRing F] (D : Subring F) (S : Set F) {H : F}
    (hH : H ∈ D) (hS : ∀ s ∈ S, H * s ∈ D) {z : F}
    (hz : z ∈ Subring.closure ((D : Set F) ∪ S)) : ∃ a : ℕ, H ^ a * z ∈ D := by
  induction hz using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨0, by simpa using hx⟩
    · exact ⟨1, by simpa using hS x hx⟩
  | zero => exact ⟨0, by simp [D.zero_mem]⟩
  | one => exact ⟨0, by simp [D.one_mem]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    have : H ^ (a + b) * (x + y) = H ^ b * (H ^ a * x) + H ^ a * (H ^ b * y) := by ring
    rw [this]
    exact D.add_mem (D.mul_mem (D.pow_mem hH b) ha) (D.mul_mem (D.pow_mem hH a) hb)
  | neg x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨a, by rw [mul_neg]; exact D.neg_mem ha⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    have : H ^ (a + b) * (x * y) = (H ^ a * x) * (H ^ b * y) := by ring
    rw [this]
    exact D.mul_mem ha hb

/-- A larger exponent also works. -/
theorem pow_mul_mem_of_le {F : Type*} [CommRing F] (D : Subring F) {H z : F} (hH : H ∈ D)
    {a b : ℕ} (hab : a ≤ b) (h : H ^ a * z ∈ D) : H ^ b * z ∈ D := by
  have : H ^ b * z = H ^ (b - a) * (H ^ a * z) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hab]
  rw [this]
  exact D.mul_mem (D.pow_mem hH _) h

/-- **Lemma 12.55.6, part 3, one step.** Let `H ∈ D` with `H γ ∈ D` for each `γ ∈ Γ`, and let
`a ≥ 1` with `H^a x_1 ∈ D` and `H^a x_i ∈ D`. Then `H' = H^a (H^a x_1) = H^(2a) x_1` lies in
`D`, `H' γ ∈ D` for each `γ ∈ Γ`, and `H' e_i ∈ D` for `e_i = x_i/x_1`. -/
theorem denominator_step {F : Type*} [Field F] (D : Subring F) {H x₁ : F} (hH : H ∈ D)
    {Γ : Set F} (hΓ : ∀ γ ∈ Γ, H * γ ∈ D) {a : ℕ} (ha : 1 ≤ a) (hx₁ : H ^ a * x₁ ∈ D)
    (hx₁0 : x₁ ≠ 0) :
    H ^ a * (H ^ a * x₁) ∈ D ∧ H ^ a * (H ^ a * x₁) = H ^ (2 * a) * x₁ ∧
      (∀ γ ∈ Γ, H ^ a * (H ^ a * x₁) * γ ∈ D) ∧
      ∀ xᵢ : F, H ^ a * xᵢ ∈ D → H ^ a * (H ^ a * x₁) * (xᵢ / x₁) ∈ D := by
  refine ⟨D.mul_mem (D.pow_mem hH a) hx₁, by ring, fun γ hγ => ?_, fun xᵢ hxᵢ => ?_⟩
  · have : H ^ a * (H ^ a * x₁) * γ = (H * γ) * H ^ (a - 1) * (H ^ a * x₁) := by
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
      rw [Nat.add_sub_cancel_left, pow_add]
      ring
    rw [this]
    exact D.mul_mem (D.mul_mem (hΓ γ hγ) (D.pow_mem hH _)) hx₁
  · have : H ^ a * (H ^ a * x₁) * (xᵢ / x₁) = H ^ a * (H ^ a * xᵢ) := by
      field_simp
    rw [this]
    exact D.mul_mem (D.pow_mem hH a) hxᵢ

/-- **Lemma 12.55.6, part 3.** Let `x_(j,0), …, x_(j,m)` be the parameters of level `j`, with
`x_(j,0) ≠ 0` of least value, put `e_(l,i) = x_(l,i)/x_(l,0)`, and assume that the parameters of
level `j` lie in `D_j = D_0[e_(l,i) : l < j]`. Then for each `j` there is a nonzero `H_j ∈ D_0`
with `H_j e_(l,i) ∈ D_0` for each `l < j` and each `i`. -/
theorem exists_denominators {F : Type*} [Field F] (D : Subring F) {m : ℕ}
    (x : ℕ → Fin (m + 1) → F) (hx0 : ∀ j, x j 0 ≠ 0)
    (hgen : ∀ j i, x j i ∈
      Subring.closure ((D : Set F) ∪ {γ | ∃ l < j, ∃ i', γ = x l i' / x l 0})) (j : ℕ) :
    ∃ H ∈ D, H ≠ 0 ∧ ∀ l < j, ∀ i, H * (x l i / x l 0) ∈ D := by
  induction j with
  | zero => exact ⟨1, D.one_mem, one_ne_zero, fun l hl => absurd hl (Nat.not_lt_zero l)⟩
  | succ j ih =>
    obtain ⟨H, hH, hH0, hHe⟩ := ih
    have hS : ∀ s ∈ {γ | ∃ l < j, ∃ i', γ = x l i' / x l 0}, H * s ∈ D := by
      rintro s ⟨l, hl, i', rfl⟩
      exact hHe l hl i'
    have hex := fun i => exists_pow_mul_mem D _ hH hS (hgen j i)
    choose a ha using hex
    set A := (∑ i, a i) + 1 with hA
    have hA1 : 1 ≤ A := by omega
    have hAi : ∀ i, H ^ A * x j i ∈ D := fun i =>
      pow_mul_mem_of_le D hH (by
        have := Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) (Finset.mem_univ i)
        omega) (ha i)
    have hΓ : ∀ γ ∈ {γ | ∃ l < j, ∃ i', γ = x l i' / x l 0}, H * γ ∈ D := hS
    obtain ⟨hmem, -, hγ, hnew⟩ := denominator_step D hH hΓ hA1 (hAi 0) (hx0 j)
    refine ⟨H ^ A * (H ^ A * x j 0), hmem,
      mul_ne_zero (pow_ne_zero _ hH0) (mul_ne_zero (pow_ne_zero _ hH0) (hx0 j)),
      fun l hl i => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
    · exact hγ _ ⟨l, hl, i, rfl⟩
    · exact hnew _ (hAi i)

/-- **Lemma 12.55.6, part 3, `D_j ⊆ D_0[1/H_j]`.** If `H ≠ 0` and `H s ∈ D` for each `s ∈ S`, then
`D[S] ⊆ D[1/H]`. -/
theorem closure_le_closure_inv {F : Type*} [Field F] (D : Subring F) (S : Set F) {H : F}
    (hH0 : H ≠ 0) (hS : ∀ s ∈ S, H * s ∈ D) :
    Subring.closure ((D : Set F) ∪ S) ≤ Subring.closure ((D : Set F) ∪ {H⁻¹}) := by
  rw [Subring.closure_le]
  rintro t (ht | ht)
  · exact Subring.subset_closure (Or.inl ht)
  · have : t = (H * t) * H⁻¹ := by field_simp
    rw [this]
    exact Subring.mul_mem _ (Subring.subset_closure (Or.inl (hS t ht)))
      (Subring.subset_closure (Or.inr rfl))

/-- **Lemma 12.55.6, part 2, the monomials.** With `e_i = x_i/x_1`, a monomial in the parameters of
level `j` is a monomial in `x_1` and the `e_i`:
`∏ x_i^(α_i) = x_1^(∑ α_i) ∏_(i ≥ 2) e_i^(α_i)`. -/
theorem prod_pow_eq {F : Type*} [Field F] {m : ℕ} (x : Fin (m + 1) → F) (hx : x 0 ≠ 0)
    (α : Fin (m + 1) → ℕ) :
    ∏ i, x i ^ α i = x 0 ^ (∑ i, α i) * ∏ i : Fin m, (x i.succ / x 0) ^ α i.succ := by
  rw [Fin.prod_univ_succ, Fin.sum_univ_succ, pow_add, ← Finset.prod_pow_eq_pow_sum, mul_assoc,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← mul_pow]
  congr 1
  field_simp

end Denominators

/-! ### Lemma 12.55.10: the residue field of `K_0(τ)` -/

section Trailing

variable {K₀ K Γ₀ : Type*} [Field K₀] [Field K] [Algebra K₀ K]
  [LinearOrderedCommGroupWithZero Γ₀]

/-- **Lemma 12.55.10, part 2, the leading term.** Let `v` be trivial on `K_0` and let `v(τ) > 0`.
For a nonzero polynomial `f = ∑ c_i X^i`, `f(τ) = c_n τ^n + r` with `n` the least index with
`c_n ≠ 0` and `v(r) > n v(τ)`: the nonzero terms have the distinct values `i v(τ)`. -/
theorem aeval_eq_trailing_add (v : Valuation K Γ₀)
    (hv : ∀ c : K₀, c ≠ 0 → v (algebraMap K₀ K c) = 1) {τ : K} (hτ0 : τ ≠ 0) (hτ : v τ < 1)
    {f : K₀[X]} (hf : f ≠ 0) :
    ∃ r : K, aeval τ f = algebraMap K₀ K f.trailingCoeff * τ ^ f.natTrailingDegree + r ∧
      v r < v τ ^ f.natTrailingDegree := by
  set n := f.natTrailingDegree
  have hvτ : v τ ≠ 0 := (Valuation.ne_zero_iff v).mpr hτ0
  have hpos : 0 < v τ := zero_lt_iff.mpr hvτ
  refine ⟨∑ i ∈ f.support.erase n, algebraMap K₀ K (f.coeff i) * τ ^ i, ?_, ?_⟩
  · rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def,
      ← Finset.add_sum_erase _ _ (natTrailingDegree_mem_support_of_nonzero hf)]
    rfl
  · refine Valuation.map_sum_lt v (pow_ne_zero _ hvτ) fun i hi => ?_
    obtain ⟨hin, hi⟩ := Finset.mem_erase.mp hi
    have hc : f.coeff i ≠ 0 := mem_support_iff.mp hi
    have hni : n < i := lt_of_le_of_ne (natTrailingDegree_le_of_mem_supp i hi) (Ne.symm hin)
    rw [map_mul, hv _ hc, one_mul, map_pow]
    exact pow_lt_pow_right_of_lt_one₀ hpos hτ hni

/-- **Lemma 12.55.10, part 2, the value.** `v(f(τ)) = n v(τ)` with `n` the trailing degree of
`f`. -/
theorem valuation_aeval (v : Valuation K Γ₀)
    (hv : ∀ c : K₀, c ≠ 0 → v (algebraMap K₀ K c) = 1) {τ : K} (hτ0 : τ ≠ 0) (hτ : v τ < 1)
    {f : K₀[X]} (hf : f ≠ 0) : v (aeval τ f) = v τ ^ f.natTrailingDegree := by
  obtain ⟨r, hr, hrv⟩ := aeval_eq_trailing_add v hv hτ0 hτ hf
  have hlead : v (algebraMap K₀ K f.trailingCoeff * τ ^ f.natTrailingDegree) =
      v τ ^ f.natTrailingDegree := by
    rw [map_mul, hv _ (trailingCoeff_nonzero_iff_nonzero.mpr hf), one_mul, map_pow]
  rw [hr, Valuation.map_add_eq_of_lt_left v (hlead ▸ hrv), hlead]

/-- **Lemma 12.55.10, part 2, the residue field of `K_0(τ)` is `K_0`.** Let `v` be trivial on
`K_0` and `v(τ) > 0`. If `f(τ)/g(τ)` has value `0`, then it has the residue of an element
`c ∈ K_0`: `v(f(τ)/g(τ) - c) > 0`. -/
theorem exists_sub_lt_one (v : Valuation K Γ₀)
    (hv : ∀ c : K₀, c ≠ 0 → v (algebraMap K₀ K c) = 1) {τ : K} (hτ0 : τ ≠ 0) (hτ : v τ < 1)
    {f g : K₀[X]} (hg : g ≠ 0) (h1 : v (aeval τ f / aeval τ g) = 1) :
    ∃ c : K₀, v (aeval τ f / aeval τ g - algebraMap K₀ K c) < 1 := by
  have hvτ : v τ ≠ 0 := (Valuation.ne_zero_iff v).mpr hτ0
  have hpos : 0 < v τ := zero_lt_iff.mpr hvτ
  have hf : f ≠ 0 := by
    rintro rfl
    simp at h1
  have hG : v (aeval τ g) = v τ ^ g.natTrailingDegree := valuation_aeval v hv hτ0 hτ hg
  have hGne : v (aeval τ g) ≠ 0 := hG ▸ pow_ne_zero _ hvτ
  have hG0 : aeval τ g ≠ 0 := (Valuation.ne_zero_iff v).mp hGne
  have hFG : v (aeval τ f) = v (aeval τ g) := by
    rw [map_div₀, div_eq_one_iff_eq hGne] at h1
    exact h1
  have hn : f.natTrailingDegree = g.natTrailingDegree := by
    rw [valuation_aeval v hv hτ0 hτ hf, hG] at hFG
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (pow_lt_pow_right_of_lt_one₀ hpos hτ hlt).ne' hFG
    · exact (pow_lt_pow_right_of_lt_one₀ hpos hτ hlt).ne hFG
  obtain ⟨rf, hrf, hrfv⟩ := aeval_eq_trailing_add v hv hτ0 hτ hf
  obtain ⟨rg, hrg, hrgv⟩ := aeval_eq_trailing_add v hv hτ0 hτ hg
  set a := f.trailingCoeff
  set b := g.trailingCoeff
  have ha : a ≠ 0 := trailingCoeff_nonzero_iff_nonzero.mpr hf
  have hb : b ≠ 0 := trailingCoeff_nonzero_iff_nonzero.mpr hg
  set n := g.natTrailingDegree
  rw [hn] at hrf hrfv
  refine ⟨a / b, ?_⟩
  have hB : algebraMap K₀ K b ≠ 0 := (_root_.map_ne_zero _).mpr hb
  have key : aeval τ f / aeval τ g - algebraMap K₀ K (a / b) =
      (rf * algebraMap K₀ K b - rg * algebraMap K₀ K a) / (aeval τ g * algebraMap K₀ K b) := by
    rw [map_div₀, div_sub_div _ _ hG0 hB, hrf, hrg]
    congr 1
    ring
  rw [key, map_div₀, map_mul, hv _ hb, mul_one, hG]
  have hnum : v (rf * algebraMap K₀ K b - rg * algebraMap K₀ K a) < v τ ^ n := by
    refine lt_of_le_of_lt (Valuation.map_sub v _ _) (max_lt ?_ ?_)
    · rw [map_mul, hv _ hb, mul_one]
      exact hrfv
    · rw [map_mul, hv _ ha, mul_one]
      exact hrgv
  exact (div_lt_one₀ (pow_pos hpos n)).mpr hnum

end Trailing

/-! ### Lemma 12.55.13: the types of an element -/

section Types

/-- **Lemma 12.55.13, type `(V_res)`.** Let `γ = v(z - e_0)` be the largest value of `v(z - e)` for
`e ∈ E` (multiplicatively, the least), and let `e_1 ∈ E` have `v(e_1) = γ`. Then the residue of
`(z - e_0)/e_1` is not the residue of any element of `E`: `v((z - e_0)/e_1 - e') = 0` for each
`e' ∈ E`. Otherwise `e_0 + e' e_1` would be a better approximation. -/
theorem not_lt_one_of_isBest {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) (E : Subfield F) {z e₀ e₁ : F} (he₀ : e₀ ∈ E) (he₁ : e₁ ∈ E)
    (he₁0 : e₁ ≠ 0) (hbest : ∀ e ∈ E, v (z - e₀) ≤ v (z - e)) (hv : v e₁ = v (z - e₀)) :
    ∀ e' ∈ E, ¬ v ((z - e₀) / e₁ - e') < 1 := by
  intro e' he' hlt
  have hv0 : v e₁ ≠ 0 := (Valuation.ne_zero_iff v).mpr he₁0
  have hid : z - (e₀ + e' * e₁) = ((z - e₀) / e₁ - e') * e₁ := by
    field_simp
    ring
  have h1 : v (z - (e₀ + e' * e₁)) < v (z - e₀) := by
    rw [hid, map_mul, ← hv]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr hv0) hlt
  exact (not_le.mpr h1) (hbest _ (E.add_mem he₀ (E.mul_mem he' he₁)))

/-- **Lemma 12.55.13, type `(V_tr)`.** If no nonzero multiple of `γ` lies in the group `V`, then the
values `c + iγ` with `c ∈ V` are pairwise distinct for distinct `i`. So `v(∑ c_i y^i)` is the
minimum of the values of the terms. -/
theorem add_zsmul_ne {Γ : Type*} [AddCommGroup Γ] (V : AddSubgroup Γ) {γ : Γ}
    (hγ : ∀ n : ℤ, n ≠ 0 → n • γ ∉ V) {a b : Γ} (ha : a ∈ V) (hb : b ∈ V) {i j : ℤ}
    (hij : i ≠ j) : a + i • γ ≠ b + j • γ := by
  intro h
  have h2 : (i - j) • γ = b - a := by
    rw [sub_zsmul]
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel
  exact hγ _ (sub_ne_zero.mpr hij) (h2 ▸ V.sub_mem hb ha)

end Types

/-! ### Theorem 12.55.11: a dense key polynomial -/

section KeyPolynomial

/-- **Theorem 12.55.11, Step 2, the `f`-adic expansion.** Let `f` be monic of positive degree.
Each polynomial `h` is `∑_j a_j f^j` with `deg a_j < deg f`, by repeated division with remainder. -/
theorem exists_adic_expansion {R : Type*} [CommRing R] [Nontrivial R] {f : R[X]} (hf : f.Monic)
    (hd : 0 < f.natDegree) (h : R[X]) :
    ∃ (N : ℕ) (a : ℕ → R[X]), (∀ j, (a j).degree < f.degree) ∧
      h = ∑ j ∈ Finset.range N, a j * f ^ j := by
  induction hn : h.natDegree using Nat.strong_induction_on generalizing h with
  | _ n ih =>
    by_cases hlt : h.degree < f.degree
    · refine ⟨1, fun j => if j = 0 then h else 0, fun j => ?_, by simp⟩
      by_cases hj : j = 0
      · simp only [hj, ↓reduceIte]
        exact hlt
      · simp only [hj, ↓reduceIte, degree_zero]
        exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hf.ne_zero)
    · have hle : f.natDegree ≤ h.natDegree := natDegree_le_natDegree (not_lt.mp hlt)
      have hq : (h /ₘ f).natDegree < n := by
        rw [natDegree_divByMonic h hf]
        omega
      obtain ⟨N, b, hb, hqe⟩ := ih _ hq (h /ₘ f) rfl
      refine ⟨N + 1, fun j => if j = 0 then h %ₘ f else b (j - 1), fun j => ?_, ?_⟩
      · by_cases hj : j = 0
        · simp only [hj, ↓reduceIte]
          exact degree_modByMonic_lt h hf
        · simp only [hj, ↓reduceIte]
          exact hb _
      · rw [Finset.sum_range_succ']
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_zero, mul_one]
        conv_lhs => rw [← modByMonic_add_div h f, hqe]
        rw [Finset.mul_sum, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

/-- **Theorem 12.55.11, Step 2, the substitution.** If `h = ∑ A_j Y^j` and `Y = η + t`, then
`h = ∑ A_j η^j + t G` for some `G`. With `Y = f(w)`, `A_j = a_(h,j)(w)` and `t = x^M w'`, this is
`h = h^η + x^M G_h`. -/
theorem exists_expansion_substitute {S : Type*} [CommRing S] (A : ℕ → S) (η t : S) (N : ℕ) :
    ∃ G : S, ∑ j ∈ Finset.range N, A j * (η + t) ^ j =
      ∑ j ∈ Finset.range N, A j * η ^ j + t * G := by
  have hdvd : (η + t) - η ∣ ∑ j ∈ Finset.range N, A j * (η + t) ^ j -
      ∑ j ∈ Finset.range N, A j * η ^ j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun j _ => ?_
    rw [← mul_sub]
    exact Dvd.dvd.mul_left (sub_dvd_pow_sub_pow _ _ j) _
  obtain ⟨G, hG⟩ := hdvd
  refine ⟨G, ?_⟩
  rw [add_sub_cancel_left] at hG
  rw [← hG]
  ring

/-- **Theorem 12.55.11, part 1, the count.** Let `e ≥ 1` be the ramification index and `f` the
residue degree of `F/E'`, with `e f ≤ [F : E'] ≤ d` by the fundamental inequality, and
`f ≥ d ≥ 1` because the residue field contains `κ_E(w̄)`. Then `e = 1`, `f = d` and
`[F : E'] = d`, so `vF = vE` and the residue field is `κ_E(w̄)`. -/
theorem ramification_eq_one (e f n d : ℕ) (he : 1 ≤ e) (hd : 1 ≤ d) (hn : e * f ≤ n)
    (hnd : n ≤ d) (hf : d ≤ f) : e = 1 ∧ f = d ∧ n = d := by
  have hef : e * f = f := by nlinarith
  have he1 : e = 1 := by
    have hf0 : f ≠ 0 := by omega
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hf0) (by rw [hef, one_mul])
  subst he1
  omega

end KeyPolynomial

/-! ### Example 12.55.12 -/

section Example12

variable {k : Type*} [Field k]

theorem intDegree_pow {g : RatFunc k} (hg : g ≠ 0) (n : ℕ) :
    (g ^ n).intDegree = n * g.intDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hg) hg, ih]
    push_cast
    ring

/-- **Example 12.55.12, part 4.** For `p ≥ 2`, the variable `y` is not a `p`-th power in `k(y)`:
the degree of `g^p` is a multiple of `p`, and the degree of `y` is `1`. -/
theorem not_pow_eq_X {p : ℕ} (hp : 2 ≤ p) (g : RatFunc k) : g ^ p ≠ RatFunc.X := by
  intro h
  by_cases hg : g = 0
  · rw [hg, zero_pow (by omega)] at h
    exact RatFunc.X_ne_zero h.symm
  · have := congrArg RatFunc.intDegree h
    rw [intDegree_pow hg, RatFunc.intDegree_X] at this
    have := Int.eq_one_of_mul_eq_one_right (by positivity) this
    omega

/-- **Example 12.55.12, part 4.** For a prime `p`, the polynomial `W^p - y` is irreducible over
`k(y)`. -/
theorem irreducible_X_pow_sub_X {p : ℕ} (hp : p.Prime) :
    Irreducible (X ^ p - C (RatFunc.X : RatFunc k)) :=
  X_pow_sub_C_irreducible_of_prime hp fun b => not_pow_eq_X hp.two_le b

/-- **Example 12.55.12, part 4: `y^(1/p)` has degree `p` over `k(y)`.** Let `L` be an extension of
`k(y)` and `w ∈ L` with `w^p = y`, for a prime `p`. Then `[k(y)(w) : k(y)] = p`. With `w` the
residue `y^(1/p)` this is condition (ii) of Theorem 12.55.11 with `d = p`. -/
theorem finrank_adjoin_pth_root {L : Type*} [Field L] [Algebra (RatFunc k) L] {p : ℕ}
    (hp : p.Prime) {w : L} (hw : w ^ p = algebraMap (RatFunc k) L RatFunc.X) :
    Module.finrank (RatFunc k) (IntermediateField.adjoin (RatFunc k) {w}) = p := by
  have hmonic : (X ^ p - C (RatFunc.X : RatFunc k)).Monic := monic_X_pow_sub_C _ hp.ne_zero
  have hroot : aeval w (X ^ p - C (RatFunc.X : RatFunc k)) = 0 := by
    simp [hw]
  have hint : IsIntegral (RatFunc k) w := ⟨_, hmonic, hroot⟩
  rw [IntermediateField.adjoin.finrank hint,
    ← minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_X hp) hroot hmonic,
    natDegree_X_pow_sub_C]

/-- **Example 12.55.12, parts 1, 6 and 7, the values.** For `p ≥ 2`, the values
`v_1(x_1) = 1/p`, `v_1(x_2) = p - 1/p`, `v_1(x_3) = 1/p + v_1(w)` and `v_1(x_4) = 1/p + v_1(y)`
with `v_1(w) = v_1(y) = 0` are positive, and `rr(v) + trdeg κ_v = 2 + 0 < 4`. -/
theorem ex55_12_values (p : ℕ) (hp : 2 ≤ p) (vw vy : ℝ) (hw : vw = 0) (hy : vy = 0) :
    (0 : ℝ) < 1 / p ∧ (0 : ℝ) < p - 1 / p ∧ (1 / p : ℝ) + vw = 1 / p ∧
      (1 / p : ℝ) + vy = 1 / p ∧ (1 + 1) + 0 < 4 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (0 : ℝ) < 1 / p := by positivity
  have h2 : (1 : ℝ) / p ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  refine ⟨h1, by linarith, by rw [hw, add_zero], by rw [hy, add_zero], by norm_num⟩

/-- **Example 12.55.12, parts 6 and 8, the coordinates.** With `x_1 = u_1`, `x_3 = u_1 w` and
`x_4 = u_1 y`: `w = x_3/x_1`, `y = x_4/x_1`, so `k(x_1, …, x_4)` contains `K_0 = k(y)` and
`F = E(w)`, and `B_(0,y)` is generated over `k(y)` by `u_1`, `u_2` and `u_1 w`. -/
theorem ex55_12_coordinates {F : Type*} [Field F] (u₁ w y : F) (hu : u₁ ≠ 0) :
    w = u₁ * w / u₁ ∧ y = u₁ * y / u₁ ∧ u₁ * y = y * u₁ := by
  refine ⟨?_, ?_, mul_comm _ _⟩ <;> field_simp

/-- The series `∑_(i ∈ I) t^(i+1)`. -/
noncomputable def seriesOf (R : Type*) [Semiring R] (I : Set ℕ) : PowerSeries R := by
  classical
  exact PowerSeries.mk fun n => if n = 0 then 0 else if n - 1 ∈ I then 1 else 0

theorem coeff_succ_seriesOf {R : Type*} [Semiring R] (I : Set ℕ) (n : ℕ) [Decidable (n ∈ I)] :
    PowerSeries.coeff (n + 1) (seriesOf R I) = if n ∈ I then 1 else 0 := by
  classical
  simp only [seriesOf, PowerSeries.coeff_mk, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]

theorem seriesOf_injective (R : Type*) [Semiring R] [Nontrivial R] :
    Function.Injective (seriesOf R) := by
  classical
  intro I J h
  ext n
  have := congrArg (PowerSeries.coeff (n + 1)) h
  rw [coeff_succ_seriesOf, coeff_succ_seriesOf] at this
  by_cases hI : n ∈ I <;> by_cases hJ : n ∈ J <;> simp_all

/-- **Example 12.55.12, part 2, the counting.** An injective map from the subsets of `ℕ` has a value
outside each countable set. -/
theorem exists_not_mem_of_countable {Y : Type*} {g : Set ℕ → Y} (hg : Function.Injective g)
    {A : Set Y} (hA : A.Countable) : ∃ I, g I ∉ A := by
  by_contra h
  simp only [not_exists, not_not] at h
  have := hA.to_subtype
  have hinj : Function.Injective fun I => (⟨g I, h I⟩ : A) := fun I J hIJ =>
    hg (congrArg Subtype.val hIJ)
  have : Countable (Set ℕ) := hinj.countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

/-- **Example 12.55.12, part 2.** For each countable set `A` of power series in `t = u_1` there is a
series `∑_(i ∈ I) t^(i+1)` of positive value outside `A`. With `A` the algebraic closure of the
countable field `E` in its completion, this gives the element `ξ` transcendental over `E`. -/
theorem ex55_12_part2 (R : Type*) [Semiring R] [Nontrivial R] {A : Set (PowerSeries R)}
    (hA : A.Countable) :
    ∃ I : Set ℕ, seriesOf R I ∉ A ∧ PowerSeries.constantCoeff (seriesOf R I) = 0 := by
  obtain ⟨I, hI⟩ := exists_not_mem_of_countable (seriesOf_injective R) hA
  refine ⟨I, hI, ?_⟩
  classical
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [seriesOf]

end Example12

end Singularity.T8DenseKeyPolynomial
