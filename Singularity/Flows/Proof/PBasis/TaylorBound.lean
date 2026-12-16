/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Singularity.Flows.Proof.PBasis.AlmostOrthogonal

/-!
# Hasse derivative bounds along an almost orthogonal `p`-basis

This file is item F17 of the proof of Statement F (issue #1434). Let `τ` be a `c`-near-orthogonal `p`-basis of a field `K` of characteristic `p` with a rank one valuation `v`, and let `T_τ` be its Taylor map, whose coefficients are the Hasse derivatives `D^{(I)} g` along `τ`. Proposition 19.3.3(a) of Volume 10 (`Singularity.IsNearOrthogonalPBasis.taylor_bound`) bounds them by `|D^{(I)} g| |τ|^I ≤ c^{2|I| - 1} |g|` for `I ≠ 0`. Here this bound is put in the several variable form used by part I of the plan: for all multi-indices `I`, including `I = 0`, `|D^{(I)} g| |τ|^I ≤ (c^2)^|I| |g|`, and after a substitution `X_i ↦ h_i` into a valued extension field with `|h_i| ≤ r |τ_i|`, each term `D^{(I)} g · h^I` of the Taylor expansion has size at most `(c^2 r)^|I| |g|`. When `c^2 r < 1` the terms with `I ≠ 0` are smaller than `|g|` and tend to `0`.

Together with item F16 (`Singularity.IsAbsolutePBasis.exists_isNearOrthogonalPBasis_sub_mem`) this gives, for an absolutely thick `v`, a unitriangular perturbation `τ` of any finite `p`-basis `σ` whose Hasse derivatives satisfy `|D^{(I)} g| |τ|^I ≤ c^|I| |g|` for any prescribed `c > 1`.

## Main results

* `Singularity.IsNearOrthogonalPBasis.mono`: a `c`-near-orthogonal `p`-basis is `c'`-near-orthogonal for `c ≤ c'`.
* `Singularity.IsNearOrthogonalPBasis.valuation_coeff_taylor_mul_prod_le`: `|D^{(I)} g| |τ|^I ≤ (c^2)^|I| |g|` for all `I`.
* `Singularity.IsNearOrthogonalPBasis.valuation_map_coeff_taylor_mul_prod_le`: the bound `(c^2 r)^|I| |g|` for the terms of the Taylor expansion at `h` with `|h_i| ≤ r |τ_i|`.
* `Singularity.IsNearOrthogonalPBasis.valuation_map_coeff_taylor_mul_prod_lt`: the terms with `I ≠ 0` are smaller than `|g|` if `c^2 r < 1`.
* `Singularity.IsNearOrthogonalPBasis.tendsto_valuation_map_coeff_taylor_mul_prod`: the terms tend to `0` along the cofinite filter if `c^2 r < 1`.
* `Singularity.IsAbsolutePBasis.exists_taylor_bound`: for an absolutely thick `v` and `c > 1`, a unitriangular perturbation of a finite `p`-basis with `|D^{(I)} g| |τ|^I ≤ c^|I| |g|`.

## Proof

Since `c ≥ 1`, `c^{2|I| - 1} ≤ c^{2|I|}`; for `I = 0` the coefficient is `g` itself. For the substitution, `|h^I| = ∏_i |h_i|^{I_i} ≤ r^|I| |τ|^I`. The terms tend to `0` because there are only finitely many multi-indices of each degree. For the existence, apply F16 with `√c > 1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPowerSeries Filter Topology

namespace Singularity

section Bound

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {v : Valuation K ℝ≥0}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : ι → K} {c : ℝ≥0}

/-- A `c`-near-orthogonal `p`-basis is `c'`-near-orthogonal for every `c' ≥ c`. -/
theorem IsNearOrthogonalPBasis.mono (hτ : IsNearOrthogonalPBasis p v c τ) {c' : ℝ≥0}
    (hcc : c ≤ c') : IsNearOrthogonalPBasis p v c' τ :=
  ⟨hτ.1, fun a α => (hτ.2 a α).trans (_root_.mul_le_mul_left hcc _)⟩

/-- **The Hasse bound for all multi-indices.** Let `τ` be a `c`-near-orthogonal `p`-basis with `c ≥ 1` and Taylor map `T_τ`. Then `|D^{(I)} g| |τ|^I ≤ (c^2)^|I| |g|` for every multi-index `I`, including `I = 0`. -/
theorem IsNearOrthogonalPBasis.valuation_coeff_taylor_mul_prod_le
    (hτ : IsNearOrthogonalPBasis p v c τ) (hc : 1 ≤ c) (hT : IsRingPBasis p τ) (g : K)
    (I : ι →₀ ℕ) : v (coeff I (hT.taylor g)) * ∏ i, v (τ i) ^ I i ≤ (c ^ 2) ^ I.degree * v g := by
  rcases eq_or_ne I 0 with rfl | hI
  · simp [coeff_zero_eq_constantCoeff_apply, hT.taylor_constantCoeff]
  have h := hτ.taylor_bound hc g hI
  rw [map_mul, map_prod] at h
  simp only [map_pow] at h
  calc v (coeff I (hT.taylor g)) * ∏ i, v (τ i) ^ I i ≤ c ^ (2 * I.degree - 1) * v g := h
    _ ≤ c ^ (2 * I.degree) * v g :=
        _root_.mul_le_mul_left (pow_le_pow_right₀ hc (Nat.sub_le _ _)) _
    _ = (c ^ 2) ^ I.degree * v g := by rw [pow_mul]

variable {L : Type*} [Field L] (w : Valuation L ℝ≥0) (f : K →+* L)

/-- **The terms of a Taylor expansion.** Let `τ` be a `c`-near-orthogonal `p`-basis with `c ≥ 1`, let `f : K → L` be isometric for valuations `v` and `w`, and let `h_i ∈ L` with `|h_i| ≤ r |τ_i|`. Then the term `D^{(I)} g · h^I` of the Taylor expansion of `g` at `h` has `|D^{(I)} g · h^I| ≤ (c^2 r)^|I| |g|`. -/
theorem IsNearOrthogonalPBasis.valuation_map_coeff_taylor_mul_prod_le
    (hτ : IsNearOrthogonalPBasis p v c τ) (hc : 1 ≤ c) (hT : IsRingPBasis p τ)
    (hf : ∀ a, w (f a) = v a) {r : ℝ≥0} {h : ι → L} (hh : ∀ i, w (h i) ≤ r * v (τ i)) (g : K)
    (I : ι →₀ ℕ) :
    w (f (coeff I (hT.taylor g)) * ∏ i, h i ^ I i) ≤ (c ^ 2 * r) ^ I.degree * v g := by
  have h1 := hτ.valuation_coeff_taylor_mul_prod_le hc hT g I
  have h2 : ∏ i, w (h i) ^ I i ≤ r ^ I.degree * ∏ i, v (τ i) ^ I i := by
    rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod' fun i _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ zero_le (hh i) _
  rw [map_mul, map_prod, hf]
  simp only [map_pow]
  calc v (coeff I (hT.taylor g)) * ∏ i, w (h i) ^ I i
      ≤ v (coeff I (hT.taylor g)) * (r ^ I.degree * ∏ i, v (τ i) ^ I i) :=
        _root_.mul_le_mul_right h2 _
    _ = r ^ I.degree * (v (coeff I (hT.taylor g)) * ∏ i, v (τ i) ^ I i) := by ring
    _ ≤ r ^ I.degree * ((c ^ 2) ^ I.degree * v g) := _root_.mul_le_mul_right h1 _
    _ = (c ^ 2 * r) ^ I.degree * v g := by rw [mul_pow]; ring

/-- **The higher terms are small.** In the setting of `Singularity.IsNearOrthogonalPBasis.valuation_map_coeff_taylor_mul_prod_le`, if `c^2 r < 1`, then every term `D^{(I)} g · h^I` with `I ≠ 0` of the Taylor expansion of `g ≠ 0` is smaller than `|g|`. -/
theorem IsNearOrthogonalPBasis.valuation_map_coeff_taylor_mul_prod_lt
    (hτ : IsNearOrthogonalPBasis p v c τ) (hc : 1 ≤ c) (hT : IsRingPBasis p τ)
    (hf : ∀ a, w (f a) = v a) {r : ℝ≥0} {h : ι → L} (hh : ∀ i, w (h i) ≤ r * v (τ i))
    (hr : c ^ 2 * r < 1) {g : K} (hg : g ≠ 0) {I : ι →₀ ℕ} (hI : I ≠ 0) :
    w (f (coeff I (hT.taylor g)) * ∏ i, h i ^ I i) < v g := by
  refine (hτ.valuation_map_coeff_taylor_mul_prod_le w f hc hT hf hh g I).trans_lt ?_
  have hd : I.degree ≠ 0 := (Finsupp.degree_eq_zero_iff I).not.2 hI
  exact mul_lt_of_lt_one_left (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 hg))
    (pow_lt_one₀ zero_le hr hd)

/-- **The terms tend to `0`.** In the setting of `Singularity.IsNearOrthogonalPBasis.valuation_map_coeff_taylor_mul_prod_le`, if `c^2 r < 1`, then the terms `D^{(I)} g · h^I` of the Taylor expansion tend to `0` along the cofinite filter on the multi-indices. -/
theorem IsNearOrthogonalPBasis.tendsto_valuation_map_coeff_taylor_mul_prod
    (hτ : IsNearOrthogonalPBasis p v c τ) (hc : 1 ≤ c) (hT : IsRingPBasis p τ)
    (hf : ∀ a, w (f a) = v a) {r : ℝ≥0} {h : ι → L} (hh : ∀ i, w (h i) ≤ r * v (τ i))
    (hr : c ^ 2 * r < 1) (g : K) :
    Tendsto (fun I : ι →₀ ℕ => w (f (coeff I (hT.taylor g)) * ∏ i, h i ^ I i)) cofinite (𝓝 0) := by
  have hdeg : Tendsto (fun I : ι →₀ ℕ => I.degree) cofinite atTop :=
    tendsto_atTop.2 fun n => eventually_cofinite.2
      ((Finsupp.finite_of_degree_lt n).subset fun _ hI => not_le.1 hI)
  have h0 : Tendsto (fun I : ι →₀ ℕ => (c ^ 2 * r) ^ I.degree * v g) cofinite (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one zero_le hr).comp hdeg).mul_const (v g)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
    fun I => hτ.valuation_map_coeff_taylor_mul_prod_le w f hc hT hf hh g I

end Bound

section Existence

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {v : Valuation K ℝ≥0}

/-- **Almost orthogonal `p`-bases with Hasse bounds.** Let `v` be absolutely thick, and let `(K, v)` embed isometrically in an algebraically closed valued field `(L, w)`. Then for every `c > 1` each finite `p`-basis `σ` of `K` has a `c`-near-orthogonal unitriangular perturbation `τ`, with `τ_i - σ_i ∈ E_i = K^p(σ_j : j < i)`, whose Hasse derivatives satisfy `|D^{(I)} g| |τ|^I ≤ c^|I| |g|` for all `g` and all multi-indices `I`. -/
theorem IsAbsolutePBasis.exists_taylor_bound {n : ℕ} {σ : Fin n → K} (hv : IsAbsolutelyThick v)
    (hσ : IsAbsolutePBasis p σ) {L : Type*} [Field L] [IsAlgClosed L] (w : Valuation L ℝ≥0)
    (f : K →+* L) (hf : ∀ a, w (f a) = v a) {c : ℝ≥0} (hc : 1 < c) :
    ∃ τ : Fin n → K, IsNearOrthogonalPBasis p v c τ ∧ (∀ i : Fin n, τ i - σ i ∈ pBasisLevel p σ i) ∧
      ∀ (hT : IsRingPBasis p τ) (g : K) (I : Fin n →₀ ℕ),
        v (MvPowerSeries.coeff I (hT.taylor g)) * ∏ i, v (τ i) ^ I i ≤ c ^ I.degree * v g := by
  have hc' : 1 < NNReal.sqrt c := by simpa using NNReal.sqrt_lt_sqrt.2 hc
  obtain ⟨τ, hτ, hτσ⟩ := hσ.exists_isNearOrthogonalPBasis_sub_mem hv w f hf hc'
  refine ⟨τ, hτ.mono (NNReal.sqrt_le_iff_le_sq.2 (le_self_pow₀ hc.le two_ne_zero)), hτσ,
    fun hT g I => ?_⟩
  simpa using hτ.valuation_coeff_taylor_mul_prod_le hc'.le hT g I

end Existence

end Singularity
