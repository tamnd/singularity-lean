/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.GenericTranslate
import Singularity.Flows.Proof.Model.LimitSubst

/-!
# Virtual coordinates of the Taylor model

This file is step F26-14 of item F26 of the plan for Statement F (issue #1434). Let `L` be a level
tower of a model `S`, and let `Φ'(h)`, for `h` in the subfield `M` of `S`, be the series whose
coefficient at `I` is `ξ` of the divided derivative of order `I` of `Φ(h)`, as for the model `S'`
of Taylor data. Then `Φ'` is a system of virtual coordinates over the generic embedding `η'`, with
`Singularity.Model.IsVirtualCoordinates.exists_sum` for every bound `c > 1`
(`Singularity.Model.LevelTower.isVirtualCoordinates_of_coeff`).

The bound cannot be `1` (`Singularity.Model.PowerSeriesModel.not_exists_sum_one`), and the proof
shrinks the bound used for `S` with the size `p^N` of the box.

## Proof

Fix `N`, `m` and `c₀ > 1`, put `D = n p^N`, and choose `c > 1` with a power `c^K ≤ c₀` for an
exponent `K` depending only on `n` and `D`.

* By `exists_sum` for `S` at `N = 1` and bound `c`, each `X_m'` agrees with a combination
  `F_m' = ∑_s a_s Φ(h_s)` in the linear terms. The translates `G_m' = ∑_s a_s Φ'(h_s)` are finite
  sums of terms `b Φ'(h)` with `|b| |η'(h)| ≤ c`, so their coefficients are at most `c`.
* The matrix `A` of linear coefficients of the `G_m'` is `ξ` of the Jacobian matrix of the
  `F_m'`, whose constant term is the identity. So `|det A| ≥ 1`, and the entries of `A⁻¹` are at
  most `c^n` (`Singularity.Model.valuation_inv_le`).
* `Z = A⁻¹ (G - G(0))` is tangent to the identity, and its coefficients are at most
  `θ = c^(n+1)`. By the formal inverse function theorem with bounds
  (`Singularity.Model.isAlmostAutomorphism_of_tangent`) there is `V` with `V_m(Z) = X_m` and
  coefficients of `V_m` at `d` at most `θ^|d|`.
* Truncating `V_m` to exponents below `D` in each variable does not change the coefficients in
  the box, since `Z` has no constant term. Each term `V_(m,d) Z^d` is a finite sum of terms
  `b Φ'(h)` with `|b| |η'(h)| ≤ θ^(2|d|) ≤ c₀`, because `Φ'`, `η'` and the absolute value are
  multiplicative.

The general argument, for any ring map `Φ` with constant terms `η` and coefficients bounded by
`|η|`, is `Singularity.Model.exists_sum_of_linear`.

## Main definitions

* `Singularity.Model.boundedCombinations`: finite sums of terms `a Φ(h)` with `|a| |η(h)| ≤ c`.

## Main results

* `Singularity.Model.exists_sum_of_linear`: `exists_sum` for every bound above `1` from
  combinations with linear part of determinant at least `1`.
* `Singularity.Model.LevelTower.isVirtualCoordinates_of_coeff`: the Taylor coordinates of a level
  tower are virtual coordinates over `η'`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Model

open Polydisc

section Combination

variable {k R Q : Type*} [Field k] [Field R] [Algebra k R] [Field Q] [Algebra k Q]
  {v : Valuation Q ℝ≥0} {n : ℕ} {η : R →ₐ[k] Q} {Φ : R →ₐ[k] MvPowerSeries (Fin n) Q}

variable (v η Φ) in
/-- The terms `a Φ(h)` with `|a| |η(h)| ≤ c`. -/
def boundedTerms (c : ℝ≥0) : Set (MvPowerSeries (Fin n) Q) :=
  {F | ∃ (a : Q) (h : R), v a * v (η h) ≤ c ∧ F = a • Φ h}

variable (v η Φ) in
/-- The finite sums of terms `a Φ(h)` with `|a| |η(h)| ≤ c`. -/
def boundedCombinations (c : ℝ≥0) : AddSubmonoid (MvPowerSeries (Fin n) Q) :=
  AddSubmonoid.closure (boundedTerms v η Φ c)

theorem term_mem_boundedCombinations {c : ℝ≥0} {a : Q} {h : R} (hah : v a * v (η h) ≤ c) :
    a • Φ h ∈ boundedCombinations v η Φ c :=
  AddSubmonoid.subset_closure ⟨a, h, hah, rfl⟩

theorem boundedCombinations_mono {c c' : ℝ≥0} (hcc : c ≤ c') :
    boundedCombinations v η Φ c ≤ boundedCombinations v η Φ c' :=
  AddSubmonoid.closure_mono fun _ ⟨a, h, hah, hF⟩ => ⟨a, h, hah.trans hcc, hF⟩

theorem sum_mem_boundedCombinations {c : ℝ≥0} {r : ℕ} {h : Fin r → R} {a : Fin r → Q}
    (hah : ∀ s, v (a s) * v (η (h s)) ≤ c) :
    ∑ s, a s • Φ (h s) ∈ boundedCombinations v η Φ c :=
  AddSubmonoid.sum_mem _ fun s _ => term_mem_boundedCombinations (hah s)

theorem smul_mem_boundedCombinations {c : ℝ≥0} (b : Q) {F : MvPowerSeries (Fin n) Q}
    (hF : F ∈ boundedCombinations v η Φ c) : b • F ∈ boundedCombinations v η Φ (v b * c) := by
  induction hF using AddSubmonoid.closure_induction with
  | mem F hF =>
    obtain ⟨a, h, hah, rfl⟩ := hF
    rw [smul_smul]
    refine term_mem_boundedCombinations ?_
    rw [map_mul, mul_assoc]
    exact mul_le_mul_right hah _
  | zero => rw [smul_zero]; exact zero_mem _
  | add F G _ _ hF hG => rw [smul_add]; exact add_mem hF hG

theorem mul_mem_boundedCombinations {c c' : ℝ≥0} {F G : MvPowerSeries (Fin n) Q}
    (hF : F ∈ boundedCombinations v η Φ c) (hG : G ∈ boundedCombinations v η Φ c') :
    F * G ∈ boundedCombinations v η Φ (c * c') := by
  induction hF using AddSubmonoid.closure_induction with
  | mem F hF =>
    obtain ⟨a, h, hah, rfl⟩ := hF
    induction hG using AddSubmonoid.closure_induction with
    | mem G hG =>
      obtain ⟨b, g, hbg, rfl⟩ := hG
      rw [smul_mul_smul_comm, ← map_mul]
      refine term_mem_boundedCombinations ?_
      rw [map_mul, map_mul, map_mul, mul_mul_mul_comm]
      exact mul_le_mul' hah hbg
    | zero => rw [mul_zero]; exact zero_mem _
    | add G G' _ _ hG hG' => rw [mul_add]; exact add_mem hG hG'
  | zero => rw [zero_mul]; exact zero_mem _
  | add F F' _ _ hF hF' => rw [add_mul]; exact add_mem hF hF'

theorem one_mem_boundedCombinations :
    (1 : MvPowerSeries (Fin n) Q) ∈ boundedCombinations v η Φ 1 := by
  have h := term_mem_boundedCombinations (v := v) (η := η) (Φ := Φ) (a := 1) (h := 1) (c := 1)
    (by rw [map_one, map_one, map_one, mul_one])
  rwa [map_one, one_smul] at h

theorem pow_mem_boundedCombinations {c : ℝ≥0} {F : MvPowerSeries (Fin n) Q}
    (hF : F ∈ boundedCombinations v η Φ c) (d : ℕ) :
    F ^ d ∈ boundedCombinations v η Φ (c ^ d) := by
  induction d with
  | zero => rw [pow_zero, pow_zero]; exact one_mem_boundedCombinations
  | succ d ih => rw [pow_succ, pow_succ]; exact mul_mem_boundedCombinations ih hF

theorem prod_pow_mem_boundedCombinations {θ : ℝ≥0} {Z : Fin n → MvPowerSeries (Fin n) Q}
    (hZ : ∀ l, Z l ∈ boundedCombinations v η Φ θ) (d : Fin n → ℕ) (s : Finset (Fin n)) :
    ∏ l ∈ s, Z l ^ d l ∈ boundedCombinations v η Φ (θ ^ ∑ l ∈ s, d l) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.prod_empty, Finset.sum_empty, pow_zero]
    exact one_mem_boundedCombinations
  · intro l s hl ih
    rw [Finset.prod_insert hl, Finset.sum_insert hl, pow_add]
    exact mul_mem_boundedCombinations (pow_mem_boundedCombinations (hZ l) _) ih

/-- The coefficients of a combination with bound `c` are at most `c`, if the coefficients of each
`Φ(h)` are at most `|η(h)|`. -/
theorem valuation_coeff_le_of_mem (hΦ : ∀ h u, v (coeff u (Φ h)) ≤ v (η h)) {c : ℝ≥0}
    {F : MvPowerSeries (Fin n) Q} (hF : F ∈ boundedCombinations v η Φ c) (u : Fin n →₀ ℕ) :
    v (coeff u F) ≤ c := by
  induction hF using AddSubmonoid.closure_induction with
  | mem F hF =>
    obtain ⟨a, h, hah, rfl⟩ := hF
    rw [coeff_smul, map_mul]
    exact (mul_le_mul_right (hΦ h u) _).trans hah
  | zero => rw [map_zero, map_zero]; exact zero_le
  | add F G _ _ hF hG => rw [map_add]; exact (v.map_add _ _).trans (max_le hF hG)

/-- Removing the constant term keeps a combination with bound `c`, if the constant term of each
`Φ(h)` is `η(h)`: the constant term of `a Φ(h)` is `a η(h) Φ(1)`. -/
theorem sub_C_mem_boundedCombinations (hΦ0 : ∀ h, constantCoeff (Φ h) = η h) {c : ℝ≥0}
    {F : MvPowerSeries (Fin n) Q} (hF : F ∈ boundedCombinations v η Φ c) :
    F - C (constantCoeff F) ∈ boundedCombinations v η Φ c := by
  induction hF using AddSubmonoid.closure_induction with
  | mem F hF =>
    obtain ⟨a, h, hah, rfl⟩ := hF
    have h1 : C (constantCoeff (a • Φ h)) = (a * η h) • Φ 1 := by
      rw [constantCoeff_smul, hΦ0, smul_eq_mul, map_one, smul_eq_C_mul, mul_one]
    rw [h1, sub_eq_add_neg, ← neg_smul]
    refine add_mem (term_mem_boundedCombinations hah) (term_mem_boundedCombinations ?_)
    rw [Valuation.map_neg, map_mul, map_one, map_one, mul_one]
    exact hah
  | zero => rw [map_zero, map_zero, sub_zero]; exact zero_mem _
  | add F G _ _ hF hG =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hF hG

/-- A combination with bound `c` is a sum indexed by `Fin r`. -/
theorem exists_eq_sum_of_mem {c : ℝ≥0} {F : MvPowerSeries (Fin n) Q}
    (hF : F ∈ boundedCombinations v η Φ c) :
    ∃ (r : ℕ) (h : Fin r → R) (a : Fin r → Q), (∀ s, v (a s) * v (η (h s)) ≤ c) ∧
      F = ∑ s, a s • Φ (h s) := by
  induction hF using AddSubmonoid.closure_induction with
  | mem F hF =>
    obtain ⟨a, h, hah, rfl⟩ := hF
    exact ⟨1, fun _ => h, fun _ => a, fun _ => hah, by simp⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun s => s.elim0, by simp⟩
  | add F G _ _ hF hG =>
    obtain ⟨r, h, a, hb, rfl⟩ := hF
    obtain ⟨r', h', a', hb', rfl⟩ := hG
    refine ⟨r + r', Fin.append h h', Fin.append a a', fun s => ?_, ?_⟩
    · refine Fin.addCases (fun s => ?_) (fun s => ?_) s
      · rw [Fin.append_left, Fin.append_left]; exact hb s
      · rw [Fin.append_right, Fin.append_right]; exact hb' s
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]

end Combination

section Matrix

variable {Q : Type*} [Field Q] {v : Valuation Q ℝ≥0}

/-- A determinant of size `m` with entries at most `c` is at most `c^m`. -/
theorem valuation_det_le {m : ℕ} (A : Matrix (Fin m) (Fin m) Q) {c : ℝ≥0}
    (hA : ∀ i j, v (A i j) ≤ c) : v A.det ≤ c ^ m := by
  rw [Matrix.det_apply]
  refine v.map_sum_le fun σ _ => ?_
  have hs : v (Equiv.Perm.sign σ • ∏ i, A (σ i) i) = v (∏ i, A (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hs, map_prod]
  calc ∏ i, v (A (σ i) i) ≤ ∏ _i : Fin m, c := by gcongr with i; exact hA _ _
    _ = c ^ m := by simp

/-- The entries of the adjugate of a matrix of size `m` with entries at most `c ≥ 1` are at most
`c^m`. -/
theorem valuation_adjugate_le {m : ℕ} (A : Matrix (Fin m) (Fin m) Q) {c : ℝ≥0} (hc : 1 ≤ c)
    (hA : ∀ i j, v (A i j) ≤ c) (i j : Fin m) : v (A.adjugate i j) ≤ c ^ m := by
  rw [Matrix.adjugate_apply]
  refine valuation_det_le _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · rw [map_one]; exact hc
    · rw [map_zero]; exact zero_le
  · exact hA a b

/-- The entries of the inverse of a matrix of size `m` with entries at most `c ≥ 1` and
determinant at least `1` are at most `c^m`. -/
theorem valuation_inv_le {m : ℕ} (A : Matrix (Fin m) (Fin m) Q) {c : ℝ≥0} (hc : 1 ≤ c)
    (hA : ∀ i j, v (A i j) ≤ c) (hdet : 1 ≤ v A.det) (i j : Fin m) : v (A⁻¹ i j) ≤ c ^ m := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv, map_mul, map_inv₀]
  exact (mul_le_of_le_one_left zero_le (inv_le_one_of_one_le₀ hdet)).trans
    (valuation_adjugate_le A hc hA i j)

end Matrix

/-- An exponent of degree `1` is a unit exponent. -/
theorem eq_single_of_degree_eq_one {n : ℕ} {d : Fin n →₀ ℕ} (hd : d.degree = 1) :
    ∃ j, d = Finsupp.single j 1 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have : d = 0 := by ext i; exact h i
    rw [this] at hd
    simp at hd
  refine ⟨j, ?_⟩
  have hsum : ∑ i, d i = 1 := by rw [← Finsupp.degree_eq_sum]; exact hd
  have h := Finset.add_sum_erase Finset.univ (fun i => d i) (Finset.mem_univ j)
  rw [hsum] at h
  have hj1 : d j = 1 := by omega
  have hz : ∑ i ∈ Finset.univ.erase j, d i = 0 := by omega
  rw [Finset.sum_eq_zero_iff] at hz
  ext i
  by_cases hij : i = j
  · subst hij
    rw [Finsupp.single_eq_same, hj1]
  · have := hz i (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩)
    simp [Ne.symm hij, this]

section Sum

variable {k R Q : Type*} [Field k] [Field R] [Algebra k R] [Field Q] [Algebra k Q]
  {v : Valuation Q ℝ≥0} {n : ℕ} {η : R →ₐ[k] Q} {Φ : R →ₐ[k] MvPowerSeries (Fin n) Q}

/-- **Combinations approaching the variables.** Let `Φ` have constant terms `η` and coefficients
at most `|η|`. Suppose that for every `c > 1` there are combinations `G_m` with bound `c` whose
linear coefficients form a matrix with determinant of absolute value at least `1`. Then for every
`N`, `m` and `c₀ > 1` some combination with bound `c₀` agrees with `X_m` at every exponent with
entries below `p^N`. -/
theorem exists_sum_of_linear (hΦ0 : ∀ h, constantCoeff (Φ h) = η h)
    (hΦ : ∀ h u, v (coeff u (Φ h)) ≤ v (η h))
    (hG : ∀ c : ℝ≥0, 1 < c → ∃ G : Fin n → MvPowerSeries (Fin n) Q,
      (∀ m, G m ∈ boundedCombinations v η Φ c) ∧
        1 ≤ v (Matrix.of fun m l => coeff (Finsupp.single l 1) (G m)).det)
    (p N : ℕ) (m : Fin n) (c₀ : ℝ≥0) (hc₀ : 1 < c₀) :
    ∃ (r : ℕ) (h : Fin r → R) (a : Fin r → Q), (∀ s, v (a s) * v (η (h s)) ≤ c₀) ∧
      ∀ u : Fin n →₀ ℕ, (∀ i, u i < p ^ N) →
        coeff u (∑ s, a s • Φ (h s)) = coeff u (X m : MvPowerSeries (Fin n) Q) := by
  classical
  set D := n * p ^ N with hD
  obtain ⟨c, hc, hcM⟩ := exists_one_lt_pow_le hc₀ ((n + 1) * (2 * (n * D)))
  obtain ⟨G, hGm, hdet⟩ := hG c hc
  set A : Matrix (Fin n) (Fin n) Q := Matrix.of fun m l => coeff (Finsupp.single l 1) (G m)
    with hA_def
  have hA : ∀ i j, v (A i j) ≤ c := fun i j => valuation_coeff_le_of_mem hΦ (hGm i) _
  have hunit : IsUnit A.det := by
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    rw [h0, map_zero] at hdet
    exact absurd hdet (not_le.2 zero_lt_one)
  have hBA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hunit
  have hB : ∀ i j, v (A⁻¹ i j) ≤ c ^ n := valuation_inv_le A hc.le hA hdet
  set θ : ℝ≥0 := c ^ (n + 1) with hθ_def
  have hθ : 1 ≤ θ := one_le_pow₀ hc.le
  have hθ0 : θ ≠ 0 := (zero_lt_one.trans_le hθ).ne'
  set Z : Fin n → MvPowerSeries (Fin n) Q := fun l =>
    ∑ m', A⁻¹ l m' • (G m' - C (constantCoeff (G m'))) with hZ_def
  have hZmem : ∀ l, Z l ∈ boundedCombinations v η Φ θ := fun l =>
    AddSubmonoid.sum_mem _ fun m' _ => boundedCombinations_mono
      (by rw [hθ_def, pow_succ]; exact mul_le_mul_left (hB l m') c)
      (smul_mem_boundedCombinations _ (sub_C_mem_boundedCombinations hΦ0 (hGm m')))
  have hZ0 : ∀ l, constantCoeff (Z l) = 0 := fun l => by
    simp only [hZ_def, map_sum, constantCoeff_smul, map_sub, constantCoeff_C, sub_self,
      smul_zero, Finset.sum_const_zero]
  have hZ1 : ∀ l j, coeff (Finsupp.single j 1) (Z l) = (1 : Matrix (Fin n) (Fin n) Q) l j := by
    intro l j
    have hj : Finsupp.single j 1 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
    rw [← hBA, Matrix.mul_apply]
    simp only [hZ_def, map_sum, coeff_smul, map_sub, coeff_C, hj, ite_false, sub_zero, hA_def,
      Matrix.of_apply]
  have hZX : ∀ l, 2 ≤ (Z l - X l).order := fun l => by
    have h : ((2 : ℕ) : ℕ∞) ≤ (Z l - X l).order := by
      refine nat_le_order fun d hd => ?_
      rcases (show d.degree = 0 ∨ d.degree = 1 by omega) with h0 | h1
      · rw [(Finsupp.degree_eq_zero_iff d).1 h0, coeff_zero_eq_constantCoeff_apply, map_sub,
          hZ0, constantCoeff_X, sub_zero]
      · obtain ⟨j, rfl⟩ := eq_single_of_degree_eq_one h1
        rw [map_sub, hZ1, coeff_X, Matrix.one_apply]
        by_cases hjl : l = j
        · subst hjl
          simp
        · have hne : Finsupp.single j 1 ≠ Finsupp.single l 1 := fun h =>
            hjl ((Finsupp.single_left_inj one_ne_zero).1 h).symm
          simp [hjl, hne]
    exact_mod_cast h
  have hY : ∀ l u, v (coeff u (Z l)) ≤ θ⁻¹ * θ ^ u.degree := fun l u => by
    rcases (show u.degree = 0 ∨ u.degree = 1 ∨ 2 ≤ u.degree by omega) with h0 | h1 | h2
    · rw [(Finsupp.degree_eq_zero_iff u).1 h0, coeff_zero_eq_constantCoeff_apply, hZ0, map_zero]
      exact zero_le
    · obtain ⟨j, rfl⟩ := eq_single_of_degree_eq_one h1
      rw [hZ1, h1, pow_one, inv_mul_cancel₀ hθ0, Matrix.one_apply]
      split_ifs
      · rw [map_one]
      · rw [map_zero]; exact zero_le
    · calc v (coeff u (Z l)) ≤ θ := valuation_coeff_le_of_mem hΦ (hZmem l) u
        _ = θ⁻¹ * θ ^ 2 := by rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hθ0, one_mul]
        _ ≤ θ⁻¹ * θ ^ u.degree := mul_le_mul_right (pow_le_pow_right₀ hθ h2) _
  obtain ⟨-, V, ⟨-, hVb⟩, hZV, -⟩ := isAlmostAutomorphism_of_tangent hθ hZX hY
  set B : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => D with hB_def
  set F' : MvPowerSeries (Fin n) Q :=
    ∑ d ∈ Finset.Iic B, coeff d (V m) • ∏ l, Z l ^ d l with hF'_def
  have hF' : F' ∈ boundedCombinations v η Φ c₀ := by
    refine AddSubmonoid.sum_mem _ fun d hd => boundedCombinations_mono ?_
      (smul_mem_boundedCombinations _ (prod_pow_mem_boundedCombinations hZmem d Finset.univ))
    have hdeg : ∑ l, d l = d.degree := (Finsupp.degree_eq_sum d).symm
    have hdD : d.degree ≤ n * D := by
      rw [← hdeg]
      have hle : ∀ l ∈ (Finset.univ : Finset (Fin n)), d l ≤ D := fun l _ => by
        have := (Finset.mem_Iic.1 hd) l
        simpa [hB_def] using this
      simpa using Finset.sum_le_card_nsmul _ _ _ hle
    calc v (coeff d (V m)) * θ ^ ∑ l, d l ≤ θ ^ d.degree * θ ^ d.degree := by
          rw [hdeg]; exact mul_le_mul_left (hVb m d) _
      _ = θ ^ (2 * d.degree) := by rw [two_mul, pow_add]
      _ ≤ θ ^ (2 * (n * D)) := pow_le_pow_right₀ hθ (by omega)
      _ = c ^ ((n + 1) * (2 * (n * D))) := by rw [hθ_def, ← pow_mul]
      _ ≤ c₀ := hcM
  obtain ⟨r, h, a, hb, hEq⟩ := exists_eq_sum_of_mem hF'
  refine ⟨r, h, a, hb, fun u hu => ?_⟩
  rw [← hEq]
  have hs : HasSubst Z := hasSubst_of_constantCoeff_zero hZ0
  have hud : u.degree ≤ D := by
    rw [Finsupp.degree_eq_sum, hD]
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)), u i ≤ p ^ N := fun i _ => (hu i).le
    simpa using Finset.sum_le_card_nsmul _ _ _ hle
  rw [← hZV m, coeff_subst hs, finsum_eq_sum_of_support_subset _ (s := Finset.Iic B) ?_]
  · simp only [hF'_def, map_sum, coeff_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finsupp.prod_fintype _ _ fun i => pow_zero _]
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe, Finset.mem_Iic]
    by_contra hdB
    apply hd
    obtain ⟨i, hi⟩ : ∃ i, B i < d i := by
      by_contra h'
      simp only [not_exists, not_lt] at h'
      exact hdB fun i => h' i
    have hBi : B i = D := by simp [hB_def]
    have hdi : d i ≤ d.degree := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hord : (d.degree : ℕ∞) ≤ (d.prod fun s e => Z s ^ e).order := by
      rw [Finsupp.prod_fintype _ _ fun i => pow_zero _, Finsupp.degree_eq_sum, Nat.cast_sum]
      exact (Finset.sum_le_sum fun i _ => le_order_pow_of_constantCoeff_eq_zero (d i) (hZ0 i)).trans
        (le_order_prod _ _)
    have hlt : (u.degree : ℕ∞) < (d.prod fun s e => Z s ^ e).order :=
      lt_of_lt_of_le (by exact_mod_cast (show u.degree < d.degree by omega)) hord
    rw [coeff_of_lt_order hlt, smul_zero]

/-- A ring map with constant terms `η` and coefficients at most `|η|` is a system of virtual
coordinates, if for every `c > 1` some combinations with bound `c` have linear part with
determinant of absolute value at least `1`. -/
theorem isVirtualCoordinates_of_linear (p : ℕ) (hΦ0 : ∀ h, constantCoeff (Φ h) = η h)
    (hΦ : ∀ h u, v (coeff u (Φ h)) ≤ v (η h))
    (hG : ∀ c : ℝ≥0, 1 < c → ∃ G : Fin n → MvPowerSeries (Fin n) Q,
      (∀ m, G m ∈ boundedCombinations v η Φ c) ∧
        1 ≤ v (Matrix.of fun m l => coeff (Finsupp.single l 1) (G m)).det) :
    IsVirtualCoordinates p v η Φ :=
  ⟨hΦ0, hΦ, fun N m c hc => exists_sum_of_linear hΦ0 hΦ hG p N m c hc⟩

end Sum

open Hull PowerSeriesModel

namespace LevelTower

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p] (L : LevelTower S hj W E)

/-- A series whose coefficient at `I` is `ξ` of the divided derivative of order `I` of `Φ(h)` is
the translate of `Φ(h)` at the generic point. -/
theorem eq_translate_of_coeff (Φ' : S.M →ₐ[k] MvPowerSeries (Fin n) E.Q)
    (hΦ' : ∀ (h : S.M) (I : Fin n →₀ ℕ) f, f.1 = hasseDeriv I (S.Φ h) → coeff I (Φ' h) = L.ξ f)
    (h : S.M) : Φ' h = translate L.ξHom ⟨S.Φ h, S.isVirtualCoordinates.isGaussBounded h⟩ := by
  ext I
  rw [coeff_translate]
  exact hΦ' h I _ rfl

/-- **Virtual coordinates of the Taylor model.** For a level tower `L` of `S`, a map `Φ'` on the
subfield `M` of `S` whose coefficient of `Φ'(h)` at `I` is `ξ` of the divided derivative of order
`I` of `Φ(h)` is a system of virtual coordinates over the generic embedding `η'`. In particular
`exists_sum` holds for `Φ'` with every bound `c > 1`. -/
theorem isVirtualCoordinates_of_coeff (Φ' : S.M →ₐ[k] MvPowerSeries (Fin n) E.Q)
    (hΦ' : ∀ (h : S.M) (I : Fin n →₀ ℕ) f, f.1 = hasseDeriv I (S.Φ h) → coeff I (Φ' h) = L.ξ f) :
    IsVirtualCoordinates p E.val (L.η'.comp S.M.val) Φ' := by
  classical
  have hb : ∀ h : S.M, IsUnitBounded w (S.Φ h) := fun h => S.isVirtualCoordinates.isGaussBounded h
  have hT := L.eq_translate_of_coeff Φ' hΦ'
  have hΦ0 : ∀ h, constantCoeff (Φ' h) = (L.η'.comp S.M.val) h := fun h => by
    rw [hT, constantCoeff_translate]
    exact L.ξ_Φ h _ rfl
  have hΦ : ∀ h u, E.val (coeff u (Φ' h)) ≤ E.val ((L.η'.comp S.M.val) h) := fun h u => by
    rw [hT, coeff_translate, ξHom_apply]
    have h1 := L.valuation_ξ ⟨hasseDeriv u (S.Φ h), isUnitBounded_hasseDeriv (hb h) u⟩
    have h2 : unitNorm w (hasseDeriv u (S.Φ h)) ≤ w (η h) :=
      unitNorm_le_of_forall (NNReal.coe_nonneg _) fun J => by
        exact_mod_cast (valuation_coeff_hasseDeriv_le w u J _).trans
          (S.isVirtualCoordinates.valuation_coeff_le h (J + u))
    have h3 : E.val ((L.η'.comp S.M.val) h) = w (η h) := L.valuation_η' _
    rw [h3]
    exact_mod_cast h1.le.trans h2
  by_cases hp : 1 < p
  swap
  · refine ⟨hΦ0, hΦ, fun N m c hc => ⟨0, Fin.elim0, Fin.elim0, fun s => s.elim0, fun u hu => ?_⟩⟩
    have hpN : p ^ N ≤ 1 := pow_le_one₀ (Nat.zero_le _) (by omega)
    have hu0 : u = 0 := by
      ext i
      have := hu i
      rw [Finsupp.coe_zero, Pi.zero_apply]
      omega
    subst hu0
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, constantCoeff_X,
      map_zero]
  refine isVirtualCoordinates_of_linear p hΦ0 hΦ fun c hc => ?_
  choose r hh a hab hsum using fun m' : Fin n => S.isVirtualCoordinates.exists_sum 1 m' c hc
  have hC : ∀ x : P, L.ξHom ⟨C x, isUnitBounded_C x⟩ = E.i x := fun x => L.ξ_C x _ rfl
  let F : Fin n → unitBoundedSubring (Fin n) w := fun m' =>
    ∑ s, ⟨C (a m' s), isUnitBounded_C _⟩ * ⟨S.Φ (hh m' s), hb _⟩
  have hF : ∀ m', (F m' : MvPowerSeries (Fin n) P) = ∑ s, a m' s • S.Φ (hh m' s) := fun m' => by
    simp [F, smul_eq_C_mul]
  refine ⟨fun m' => translate L.ξHom (F m'), fun m' => ?_, ?_⟩
  · show translate L.ξHom (F m') ∈ _
    have hGF : translate L.ξHom (F m') = ∑ s, E.i (a m' s) • Φ' (hh m' s) := by
      simp only [F, map_sum, map_mul, translate_C, hC, hT, smul_eq_C_mul]
    rw [hGF]
    refine sum_mem_boundedCombinations fun s => ?_
    have h3 : E.val ((L.η'.comp S.M.val) (hh m' s)) = w (η (hh m' s)) := L.valuation_η' _
    rw [E.val_i, h3]
    exact hab m' s
  · let Mx : Matrix (Fin n) (Fin n) (unitBoundedSubring (Fin n) w) := Matrix.of fun a b =>
      ⟨hasseDeriv (Finsupp.single b 1) (F a).1, isUnitBounded_hasseDeriv (F a).2 _⟩
    have hM : (Matrix.of fun m' l => coeff (Finsupp.single l 1) (translate L.ξHom (F m'))) =
        L.ξHom.mapMatrix Mx := by
      ext a b
      rw [Matrix.of_apply, coeff_translate]
      rfl
    have hcoe : ((Mx.det : unitBoundedSubring (Fin n) w) : MvPowerSeries (Fin n) P) =
        Matrix.det (Matrix.of fun a b => hasseDeriv (Finsupp.single b 1) (F a).1) :=
      RingHom.map_det (unitBoundedSubring (Fin n) w).subtype Mx
    have hJ : (constantCoeff : MvPowerSeries (Fin n) P →+* P).mapMatrix
        (Matrix.of fun a b => hasseDeriv (Finsupp.single b 1) (F a).1) = 1 := by
      ext a b
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, constantCoeff_hasseDeriv,
        hF, hsum a _ fun i => ?_, coeff_X, Matrix.one_apply]
      · by_cases hab' : a = b
        · subst hab'
          simp
        · have hne : Finsupp.single b 1 ≠ Finsupp.single a 1 := fun h =>
            hab' ((Finsupp.single_left_inj one_ne_zero).1 h).symm
          simp [hab', hne]
      · rw [pow_one, Finsupp.single_apply]
        split_ifs <;> omega
    have hconst : constantCoeff (Mx.det : MvPowerSeries (Fin n) P) = 1 := by
      rw [hcoe, RingHom.map_det, hJ, Matrix.det_one]
    show 1 ≤ E.val (Matrix.of fun m' l =>
      coeff (Finsupp.single l 1) (translate L.ξHom (F m'))).det
    rw [hM, ← RingHom.map_det, ξHom_apply]
    have h1 := L.valuation_ξ ⟨(Mx.det : MvPowerSeries (Fin n) P), Mx.det.2⟩
    have h2 := IsUnitBounded.coeff_le (w := w) Mx.det.2 0
    rw [coeff_zero_eq_constantCoeff_apply, hconst, map_one] at h2
    have h4 : (1 : ℝ) ≤ E.val (L.ξ ⟨(Mx.det : MvPowerSeries (Fin n) P), Mx.det.2⟩) :=
      h2.trans h1.ge
    exact_mod_cast h4

end LevelTower

end Model

end Singularity
