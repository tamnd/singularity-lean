/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Invariant.LogJacobianResidualOrderMax
import Singularity.Invariant.LogJacobianNonincrease
import Singularity.Invariant.LogJacobianEndCase

/-!
# `ρ` in the adapted parameters `x'_l = u_l x_l`

Let `k` be a field of characteristic `p`, and let `E = V(∏_{l ∈ Δ} x_l)`. Corollary 3.8 of
research note 03 says that the residual order `d` of `g` in each regular system of parameters
adapted to `E` is `ρ` or `ρ + 1`, where `ρ` is the order of the residual log-Jacobian ideal. In the
adapted parameters the coordinates of `E` change as `x'_l = u_l x_l`, with `u_l` a unit.

This file proves the statement for the parameters that are polynomials. Let `φ` be a `k`-algebra
endomorphism of `k[x]`, with these properties (`IsAdaptedParams`):

* `φ(x_l) = u_l x_l` for each `l ∈ Δ`, with `u_l(0) ≠ 0`, so `u_l` is a unit of the local ring at
  the origin,
* `φ(x_i)(0) = 0` for each `i`,
* the matrix of the linear part of `φ` (`linearPart`) is invertible.

Then the `φ(x_i)` are a regular system of parameters at the origin that is adapted to `E`. The
endomorphism `φ` is not an automorphism of `k[x]` in general. A polynomial `G` with
`φ(G) = g + h^p` is the expression of `g` in the new parameters, up to a `p`-th power.

## Main results

* `ord_map_eq_of_linearPart`: `φ` keeps the order of each polynomial.
* `monomial_dvd_of_dvd_map`: if `x^s` divides `φ(a)` and `s` is supported in `Δ`, then `x^s`
  divides `a`.
* `mul_mem_map_logJacobian`, `det_mul_map_mem_logJacobian`: `U Θ(φ(G)) ⊆ φ(Θ(G))` and
  `D φ(Θ(G)) ⊆ Θ(φ(G))`, for `U = ∏_{l ∈ Δ} u_l` and for the determinant `D` of the matrix of
  the log derivations. Both `U` and `D` are units of the local ring.
* `idealOrd_logJacobian_map_eq`, `logJacobian_le_span_monomial_map_iff`: `Θ(φ(G))` and `Θ(G)`
  have the same order and the same monomial factor.
* `logJacobianOrder_le_residualOrderAlong_of_params`,
  `residualOrderAlong_le_logJacobianOrder_add_one_of_params`: Corollary 3.8 of the note for the
  polynomial parameters.
* `residualOrderMaxParams`, `residualOrderMaxParams_eq_or`: the maximum `d^max` of the residual
  order over these parameters is `ρ` or `ρ + 1`.

## What is not proved

The parameters that are power series and not polynomials are not covered. The proof uses
polynomial substitution, and Mathlib has no chain rule for the substitution of power series.

## References

* Research note 03, Section 3.4: Corollary 3.8.
* Volume 7, Section 3.1 of the handbook.
-/

open MvPolynomial
open scoped Matrix

namespace Singularity

/-! ### The order under a change of parameters -/

section Order

variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]
  {φ ψ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k}

/-- The matrix of the linear part of an endomorphism `φ` of `k[x]`: the entry `(i, j)` is the
coefficient of `x_j` in `φ(x_i)`. -/
noncomputable def linearPart (φ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k) : Matrix σ σ k :=
  fun i j => (φ (X i)).coeff (Finsupp.single j 1)

omit [Fintype σ] [DecidableEq σ] in
/-- An endomorphism with `φ(x_i)(0) = 0` for each `i` keeps the constant term. -/
theorem constantCoeff_map_of_origin (h0 : ∀ i, constantCoeff (φ (X i)) = 0)
    (f : MvPolynomial σ k) : constantCoeff (φ f) = constantCoeff f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [algHom_C, algebraMap_eq]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf => simp only [map_mul, hf, h0, constantCoeff_X]

omit [Fintype σ] [DecidableEq σ] in
theorem map_mem_idealOfVars (h0 : ∀ i, constantCoeff (φ (X i)) = 0) {f : MvPolynomial σ k}
    (hf : f ∈ idealOfVars σ k) : φ f ∈ idealOfVars σ k := by
  rw [mem_idealOfVars_iff, constantCoeff_map_of_origin h0]
  exact mem_idealOfVars_iff.mp hf

omit [Fintype σ] [DecidableEq σ] in
theorem map_mem_pow_idealOfVars (h0 : ∀ i, constantCoeff (φ (X i)) = 0) {n : ℕ}
    {f : MvPolynomial σ k} (hf : f ∈ idealOfVars σ k ^ n) : φ f ∈ idealOfVars σ k ^ n :=
  map_pow_idealOfVars_le h0 n (Ideal.mem_map_of_mem φ hf)

omit [Fintype σ] [DecidableEq σ] in
/-- Two endomorphisms that fix the origin agree modulo `𝔪`. -/
theorem sub_mem_idealOfVars (hφ : ∀ i, constantCoeff (φ (X i)) = 0)
    (hψ : ∀ i, constantCoeff (ψ (X i)) = 0) (f : MvPolynomial σ k) :
    φ f - ψ f ∈ idealOfVars σ k := by
  rw [mem_idealOfVars_iff, map_sub, constantCoeff_map_of_origin hφ,
    constantCoeff_map_of_origin hψ, sub_self]

omit [Fintype σ] [DecidableEq σ] in
/-- If `φ(x_i) ≡ ψ(x_i)` modulo `𝔪^2` for each `i`, then `φ(f) ≡ ψ(f)` modulo `𝔪^2` for each
`f ∈ 𝔪`. -/
theorem sub_mem_pow_two (hφ : ∀ i, constantCoeff (φ (X i)) = 0)
    (hψ : ∀ i, constantCoeff (ψ (X i)) = 0)
    (hd : ∀ i, φ (X i) - ψ (X i) ∈ idealOfVars σ k ^ 2) {f : MvPolynomial σ k}
    (hf : f ∈ idealOfVars σ k) : φ f - ψ f ∈ idealOfVars σ k ^ 2 := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hd i
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hx hy
  | smul a x hx' hx =>
    rw [smul_eq_mul, map_mul, map_mul]
    have e : φ a * φ x - ψ a * ψ x = φ a * (φ x - ψ x) + (φ a - ψ a) * ψ x := by ring
    rw [e]
    refine add_mem (Ideal.mul_mem_left _ _ hx) ?_
    rw [pow_two]
    exact Ideal.mul_mem_mul (sub_mem_idealOfVars hφ hψ a) (map_mem_idealOfVars hψ hx')

omit [Fintype σ] [DecidableEq σ] in
/-- If `φ(x_i) ≡ ψ(x_i)` modulo `𝔪^2` for each `i`, then `φ(f) ≡ ψ(f)` modulo `𝔪^{n+1}` for each
`f ∈ 𝔪^n`. -/
theorem sub_mem_pow_succ (hφ : ∀ i, constantCoeff (φ (X i)) = 0)
    (hψ : ∀ i, constantCoeff (ψ (X i)) = 0)
    (hd : ∀ i, φ (X i) - ψ (X i) ∈ idealOfVars σ k ^ 2) (n : ℕ) {f : MvPolynomial σ k}
    (hf : f ∈ idealOfVars σ k ^ n) : φ f - ψ f ∈ idealOfVars σ k ^ (n + 1) := by
  induction n generalizing f with
  | zero =>
    rw [zero_add, pow_one]
    exact sub_mem_idealOfVars hφ hψ f
  | succ n ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · rw [map_mul, map_mul]
      have e : φ a * φ b - ψ a * ψ b = (φ a - ψ a) * φ b + ψ a * (φ b - ψ b) := by ring
      rw [e]
      refine add_mem ?_ ?_
      · rw [pow_succ _ (n + 1)]
        exact Ideal.mul_mem_mul (ih ha) (map_mem_idealOfVars hφ hb)
      · rw [show n + 1 + 1 = n + 2 by ring, pow_add]
        exact Ideal.mul_mem_mul (map_pow_idealOfVars_le hψ n (Ideal.mem_map_of_mem ψ ha))
          (sub_mem_pow_two hφ hψ hd hb)
    · rw [map_add, map_add, add_sub_add_comm]
      exact add_mem hx hy

/-- `φ(x_i)` and its linear part agree modulo `𝔪^2`. -/
theorem sub_linearChange_mem (h0 : ∀ i, constantCoeff (φ (X i)) = 0) (i : σ) :
    φ (X i) - linearChange (linearPart φ) (X i) ∈ idealOfVars σ k ^ 2 := by
  rw [mem_pow_idealOfVars_iff']
  intro d hd
  rw [linearChange_X, coeff_sub, coeff_sum]
  simp only [coeff_C_mul, coeff_X]
  rcases eq_or_ne d 0 with rfl | hd0
  · have h := h0 i
    rw [constantCoeff_eq] at h
    simp [h]
  · obtain ⟨j₀, hj₀⟩ : ∃ j₀, d j₀ ≠ 0 := by
      by_contra h
      push_neg at h
      exact hd0 (Finsupp.ext h)
    have hsum : ∀ j, j ≠ j₀ → d j + d j₀ ≤ Finsupp.degree d := fun j hj => by
      rw [Finsupp.degree_eq_sum, ← Finset.sum_pair hj]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have h1 : d j₀ ≤ Finsupp.degree d := Finsupp.le_degree j₀ d
    have hd1 : d = Finsupp.single j₀ 1 := by
      ext j
      rcases eq_or_ne j j₀ with rfl | hj
      · rw [Finsupp.single_eq_same]
        omega
      · rw [Finsupp.single_apply, if_neg (Ne.symm hj)]
        have := hsum j hj
        omega
    subst hd1
    simp [linearPart, Finsupp.single_left_inj]

/-- **A change of parameters keeps the order.** If `φ` fixes the origin and the linear part of
`φ` is invertible, then `ord(φ(f)) = ord(f)` for each `f`. -/
theorem ord_map_eq_of_linearPart (h0 : ∀ i, constantCoeff (φ (X i)) = 0)
    (hA : (linearPart φ).det ≠ 0) (f : MvPolynomial σ k) : ord (φ f) = ord f := by
  letI : Invertible (linearPart φ) :=
    Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hA)
  rcases eq_or_ne f 0 with rfl | hf
  · rw [map_zero]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ord_ne_top hf)
  have hfn : f ∈ idealOfVars σ k ^ n := le_ord_iff_mem_pow.mp hn.le
  have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ ord (φ f - linearChange (linearPart φ) f) :=
    le_ord_iff_mem_pow.mpr (sub_mem_pow_succ h0 (constantCoeff_linearChange_X _)
      (sub_linearChange_mem h0) n hfn)
  have h2 : ord (linearChange (linearPart φ) f) = n := by rw [ord_linearChange, hn]
  have h3 : ord (linearChange (linearPart φ) f) < ord (φ f - linearChange (linearPart φ) f) := by
    rw [h2]
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) h1
  calc ord (φ f) = ord (linearChange (linearPart φ) f +
        (φ f - linearChange (linearPart φ) f)) := by rw [add_sub_cancel]
    _ = ord (linearChange (linearPart φ) f) := ord_add_of_lt h3
    _ = ord f := by rw [h2, hn]

/-- A change of parameters is injective. -/
theorem eq_zero_of_map_eq_zero (h0 : ∀ i, constantCoeff (φ (X i)) = 0)
    (hA : (linearPart φ).det ≠ 0) {f : MvPolynomial σ k} (hf : φ f = 0) : f = 0 := by
  have h := ord_map_eq_of_linearPart h0 hA f
  rw [hf, ord_zero] at h
  exact ord_eq_top_iff.mp h.symm

/-- A change of parameters keeps the order of ideals. -/
theorem idealOrd_map_eq_of_linearPart (h0 : ∀ i, constantCoeff (φ (X i)) = 0)
    (hA : (linearPart φ).det ≠ 0) (I : Ideal (MvPolynomial σ k)) :
    idealOrd (Ideal.map φ I) = idealOrd I := by
  refine le_antisymm ?_ (idealOrd_le_idealOrd_map h0 I)
  refine le_idealOrd fun f hf => ?_
  rw [← ord_map_eq_of_linearPart h0 hA f]
  exact idealOrd_le_ord (Ideal.mem_map_of_mem φ hf)

end Order

/-! ### Divisibility by the coordinates of `E` -/

section Divisibility

variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]
  {φ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k}

/-- The substitution `x_l ↦ 0`. -/
noncomputable def paramKillVar (l : σ) : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  aeval fun i => if i = l then 0 else X i

omit [Fintype σ] in
theorem paramKillVar_X_self (l : σ) : paramKillVar l (X l : MvPolynomial σ k) = 0 := by
  simp [paramKillVar]

omit [Fintype σ] in
theorem paramKillVar_X_of_ne {i l : σ} (h : i ≠ l) :
    paramKillVar l (X i : MvPolynomial σ k) = X i := by
  simp [paramKillVar, h]

omit [Fintype σ] in
theorem sub_paramKillVar_mem (l : σ) (f : MvPolynomial σ k) :
    f - paramKillVar l f ∈ Ideal.span {X l} := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [paramKillVar]
  | add f g hf hg =>
    rw [map_add, add_sub_add_comm]
    exact add_mem hf hg
  | mul_X f i hf =>
    rw [map_mul]
    have e : f * X i - paramKillVar l f * paramKillVar l (X i) =
        (f - paramKillVar l f) * X i + paramKillVar l f * (X i - paramKillVar l (X i)) := by ring
    rw [e]
    refine add_mem (Ideal.mul_mem_right _ _ hf) (Ideal.mul_mem_left _ _ ?_)
    rcases eq_or_ne i l with rfl | h
    · rw [paramKillVar_X_self, sub_zero]
      exact Ideal.mem_span_singleton_self _
    · rw [paramKillVar_X_of_ne h, sub_self]
      exact zero_mem _

omit [Fintype σ] in
/-- `x_l` divides `f` if and only if `f(x_l = 0) = 0`. -/
theorem X_dvd_iff_paramKillVar (l : σ) (f : MvPolynomial σ k) : X l ∣ f ↔ paramKillVar l f = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [map_mul, paramKillVar_X_self, zero_mul]
  · intro h
    have := sub_paramKillVar_mem l f
    rwa [h, sub_zero, Ideal.mem_span_singleton] at this

omit [Fintype σ] in
theorem paramKillVar_comp_paramKillVar (l : σ) :
    (paramKillVar l).comp (paramKillVar l) =
      (paramKillVar l : MvPolynomial σ k →ₐ[k] MvPolynomial σ k) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  rw [AlgHom.comp_apply]
  rcases eq_or_ne i l with rfl | h
  · rw [paramKillVar_X_self, map_zero]
  · rw [paramKillVar_X_of_ne h, paramKillVar_X_of_ne h]

omit [Fintype σ] in
theorem coeff_single_paramKillVar {j l : σ} (hj : j ≠ l) (f : MvPolynomial σ k) :
    (paramKillVar l f).coeff (Finsupp.single j 1) = f.coeff (Finsupp.single j 1) := by
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (sub_paramKillVar_mem l f)
  have h : (X l * q).coeff (Finsupp.single j 1) = 0 := by
    rw [coeff_X_mul', if_neg]
    rw [Finsupp.mem_support_iff, Finsupp.single_apply, if_neg hj]
    exact fun h => h rfl
  rw [← hq, coeff_sub] at h
  exact (sub_eq_zero.mp h).symm

omit [Fintype σ] in
theorem coeff_single_mul_X (u : MvPolynomial σ k) (j l : σ) :
    (u * X l).coeff (Finsupp.single j 1) = if j = l then constantCoeff u else 0 := by
  by_cases hjl : j = l
  · subst hjl
    have h := coeff_mul_X 0 j u
    rw [zero_add] at h
    rw [h, if_pos rfl, constantCoeff_eq]
  · rw [coeff_mul_X', if_neg hjl, if_neg]
    rw [Finsupp.mem_support_iff, Finsupp.single_apply, if_neg hjl]
    exact fun h => h rfl

/-- The change of parameters `φ` restricted to the hyperplane `x_l = 0`: it sends `x_l` to `x_l`
and `x_i` to `φ(x_i)(x_l = 0)` for `i ≠ l`. -/
noncomputable def restrictChange (φ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k) (l : σ) :
    MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  aeval fun i => if i = l then X l else paramKillVar l (φ (X i))

omit [Fintype σ] in
theorem restrictChange_X_self (l : σ) : restrictChange φ l (X l) = X l := by
  simp [restrictChange]

omit [Fintype σ] in
theorem restrictChange_X_of_ne {i l : σ} (h : i ≠ l) :
    restrictChange φ l (X i) = paramKillVar l (φ (X i)) := by
  simp [restrictChange, h]

omit [Fintype σ] in
theorem paramKillVar_comp_eq_restrictChange {l : σ} {u : MvPolynomial σ k}
    (hu : φ (X l) = u * X l) :
    (paramKillVar l).comp φ = (paramKillVar l).comp (restrictChange φ l) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply]
  rcases eq_or_ne i l with rfl | h
  · rw [hu, restrictChange_X_self, map_mul, paramKillVar_X_self, mul_zero]
  · rw [restrictChange_X_of_ne h, ← AlgHom.comp_apply (paramKillVar l) (paramKillVar l),
      paramKillVar_comp_paramKillVar]

omit [Fintype σ] in
theorem paramKillVar_comp_restrictChange (l : σ) :
    (paramKillVar l).comp (restrictChange φ l) = (restrictChange φ l).comp (paramKillVar l) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply]
  rcases eq_or_ne i l with rfl | h
  · rw [restrictChange_X_self, paramKillVar_X_self, map_zero]
  · rw [restrictChange_X_of_ne h, paramKillVar_X_of_ne h, restrictChange_X_of_ne h,
      ← AlgHom.comp_apply (paramKillVar l) (paramKillVar l), paramKillVar_comp_paramKillVar]

omit [Fintype σ] in
theorem restrictChange_origin (h0 : ∀ i, constantCoeff (φ (X i)) = 0) (l : σ) (i : σ) :
    constantCoeff (restrictChange φ l (X i)) = 0 := by
  rcases eq_or_ne i l with rfl | h
  · rw [restrictChange_X_self, constantCoeff_X]
  · have hk : ∀ j, constantCoeff (paramKillVar l (X j : MvPolynomial σ k)) = 0 := fun j => by
      rcases eq_or_ne j l with rfl | hj
      · rw [paramKillVar_X_self, map_zero]
      · rw [paramKillVar_X_of_ne hj, constantCoeff_X]
    rw [restrictChange_X_of_ne h, constantCoeff_map_of_origin hk, h0]

/-- The linear part of the restricted change is invertible. -/
theorem det_linearPart_restrictChange_ne_zero {l : σ} {u : MvPolynomial σ k}
    (hu : φ (X l) = u * X l) (hA : (linearPart φ).det ≠ 0) :
    (linearPart (restrictChange φ l)).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hrow : ∀ i, ∑ j, linearPart (restrictChange φ l) i j * v j = 0 := fun i =>
    congrFun hBv i
  have hvl : v l = 0 := by
    have h := hrow l
    simp only [linearPart, restrictChange_X_self, coeff_X] at h
    simpa [Finsupp.single_left_inj] using h
  refine hA (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩)
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  rcases eq_or_ne i l with rfl | hi
  · simp only [linearPart, hu, coeff_single_mul_X]
    simp [hvl]
  · rw [← hrow i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j l with rfl | hj
    · rw [hvl, mul_zero, mul_zero]
    · simp only [linearPart, restrictChange_X_of_ne hi, coeff_single_paramKillVar hj]

/-- **`x_l` is not lost.** Let `φ` be a change of parameters with `φ(x_l) = u x_l`. If `x_l`
divides `φ(a)`, then `x_l` divides `a`. -/
theorem X_dvd_of_X_dvd_map (h0 : ∀ i, constantCoeff (φ (X i)) = 0)
    (hA : (linearPart φ).det ≠ 0) {l : σ} {u : MvPolynomial σ k} (hu : φ (X l) = u * X l)
    {a : MvPolynomial σ k} (h : X l ∣ φ a) : X l ∣ a := by
  rw [X_dvd_iff_paramKillVar] at h ⊢
  refine eq_zero_of_map_eq_zero (restrictChange_origin h0 l)
    (det_linearPart_restrictChange_ne_zero hu hA) ?_
  rw [← AlgHom.comp_apply, ← paramKillVar_comp_restrictChange, AlgHom.comp_apply,
    ← AlgHom.comp_apply (paramKillVar l) (restrictChange φ l),
    ← paramKillVar_comp_eq_restrictChange hu,
    AlgHom.comp_apply, h]

theorem X_pow_dvd_of_X_pow_dvd_map (h0 : ∀ i, constantCoeff (φ (X i)) = 0)
    (hA : (linearPart φ).det ≠ 0) {l : σ} {u : MvPolynomial σ k} (hu0 : constantCoeff u ≠ 0)
    (hu : φ (X l) = u * X l) (n : ℕ) {a : MvPolynomial σ k} (h : X l ^ n ∣ φ a) :
    X l ^ n ∣ a := by
  induction n generalizing a with
  | zero => rw [pow_zero]; exact one_dvd a
  | succ n ih =>
    obtain ⟨b, rfl⟩ := X_dvd_of_X_dvd_map h0 hA hu
      ((dvd_pow_self (X l) n.succ_ne_zero).trans h)
    rw [map_mul, hu, pow_succ',
      show u * X l * φ b = X l * (u * φ b) by ring] at h
    have h1 : X l ^ n ∣ u * φ b := (mul_dvd_mul_iff_left (X_ne_zero l)).mp h
    have h2 : X l ^ n ∣ φ b := by
      rw [X_pow_eq_monomial] at h1 ⊢
      exact monomial_one_dvd_of_dvd_mul hu0 h1
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih h2)

omit [Fintype σ] [DecidableEq σ] in
theorem monomial_dvd_iff_forall_X_pow_dvd (s : σ →₀ ℕ) (f : MvPolynomial σ k) :
    monomial s (1 : k) ∣ f ↔ ∀ l, X l ^ s l ∣ f := by
  simp only [X_pow_eq_monomial, monomial_one_dvd_iff, Finsupp.single_le_iff]
  exact ⟨fun h l a ha => h a ha l, fun h a ha l => h l a ha⟩

/-- **The monomial factor is not lost.** Let `φ` be a change of parameters with
`φ(x_l) = u_l x_l` for each `l ∈ Δ`. If `x^s` divides `φ(a)` and `s` is supported in `Δ`, then
`x^s` divides `a`. -/
theorem monomial_dvd_of_dvd_map {Δ : Finset σ} {u : σ → MvPolynomial σ k}
    (hu : ∀ l ∈ Δ, constantCoeff (u l) ≠ 0 ∧ φ (X l) = u l * X l)
    (h0 : ∀ i, constantCoeff (φ (X i)) = 0) (hA : (linearPart φ).det ≠ 0) {s : σ →₀ ℕ}
    (hs : ∀ i, i ∉ Δ → s i = 0) {a : MvPolynomial σ k} (h : monomial s (1 : k) ∣ φ a) :
    monomial s (1 : k) ∣ a := by
  rw [monomial_dvd_iff_forall_X_pow_dvd] at h ⊢
  intro l
  by_cases hl : l ∈ Δ
  · exact X_pow_dvd_of_X_pow_dvd_map h0 hA (hu l hl).1 (hu l hl).2 _ (h l)
  · rw [hs l hl, pow_zero]
    exact one_dvd a

omit [Fintype σ] in
/-- A change of parameters keeps the ideal of a monomial in the coordinates of `Δ`. -/
theorem map_span_monomial_le_of_params {Δ : Finset σ} {u : σ → MvPolynomial σ k}
    (hu : ∀ l ∈ Δ, constantCoeff (u l) ≠ 0 ∧ φ (X l) = u l * X l) {s : σ →₀ ℕ}
    (hs : ∀ i, i ∉ Δ → s i = 0) :
    Ideal.map φ (Ideal.span {monomial s (1 : k)}) ≤ Ideal.span {monomial s (1 : k)} := by
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_span_singleton]
  rw [monomial_eq, map_one, one_mul, map_finsuppProd, Finsupp.prod, Finsupp.prod]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun n hn => ?_
  have hnΔ : n ∈ Δ := by
    by_contra h
    exact Finsupp.mem_support_iff.mp hn (hs n h)
  rw [map_pow, (hu n hnΔ).2]
  exact pow_dvd_pow_of_dvd (Dvd.intro_left _ rfl) _

end Divisibility

/-! ### The log-Jacobian ideal under a change of parameters -/

section Jacobian

variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ] {Δ : Finset σ}
  {φ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k} {u : σ → MvPolynomial σ k}

/-- The coefficient `x_i` for `i ∈ Δ` and `1` for `i ∉ Δ` of the log derivation `x_i ∂_i` or
`∂_i`. -/
noncomputable def logCoord (Δ : Finset σ) (i : σ) : MvPolynomial σ k :=
  if i ∈ Δ then X i else 1

omit [Fintype σ] in
theorem logJacobian_eq_span_range (Δ : Finset σ) (g : MvPolynomial σ k) :
    logJacobian Δ g = Ideal.span (Set.range fun i => logCoord Δ i * pderiv i g) := by
  rw [logJacobian]
  congr 1
  ext f
  simp only [Set.mem_union, Set.mem_image, Finset.mem_coe, Set.mem_compl_iff, Set.mem_range,
    logCoord]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨i, by rw [if_pos hi]⟩
    · exact ⟨j, by rw [if_neg hj, one_mul]⟩
  · rintro ⟨i, rfl⟩
    by_cases hi : i ∈ Δ
    · exact Or.inl ⟨i, hi, by rw [if_pos hi]⟩
    · exact Or.inr ⟨i, hi, by rw [if_neg hi, one_mul]⟩

omit [Fintype σ] in
theorem logCoord_mul_pderiv_mem (Δ : Finset σ) (g : MvPolynomial σ k) (i : σ) :
    logCoord Δ i * pderiv i g ∈ logJacobian Δ g := by
  rw [logJacobian_eq_span_range]
  exact Ideal.subset_span ⟨i, rfl⟩

/-- The matrix of the log derivations of the new parameters. The entry `(i, l)` is
`e_i ∂_i u_l + δ_{il} u_l` for `l ∈ Δ` and `e_i ∂_i φ(x_l)` for `l ∉ Δ`, with `e_i = x_i` for
`i ∈ Δ` and `e_i = 1` for `i ∉ Δ`. -/
noncomputable def logJacobianMatrix (Δ : Finset σ) (φ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k)
    (u : σ → MvPolynomial σ k) : Matrix σ σ (MvPolynomial σ k) :=
  fun i l => if l ∈ Δ then logCoord Δ i * pderiv i (u l) + (if i = l then u l else 0)
    else logCoord Δ i * pderiv i (φ (X l))

/-- **The chain rule for the log derivations**: `e_i ∂_i φ(G) = ∑_l M_{il} e_l φ(∂_l G)`. -/
theorem logCoord_mul_pderiv_map (hu : ∀ l ∈ Δ, φ (X l) = u l * X l) (G : MvPolynomial σ k)
    (i : σ) : logCoord Δ i * pderiv i (φ G) =
      ∑ l, logJacobianMatrix Δ φ u i l * (logCoord Δ l * φ (pderiv l G)) := by
  rw [pderiv_algHom, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l ∈ Δ
  · rw [hu l hl, pderiv_mul]
    rcases eq_or_ne i l with rfl | hil
    · simp only [logJacobianMatrix, logCoord, if_pos hl, reduceIte, pderiv_X_self]
      ring
    · simp only [logJacobianMatrix, logCoord, if_pos hl, if_neg hil,
        pderiv_X_of_ne (Ne.symm hil)]
      ring
  · simp only [logJacobianMatrix, logCoord, if_neg hl]
    ring

/-- `U Θ(φ(G)) ⊆ φ(Θ(G))` for `U = ∏_{l ∈ Δ} u_l`. -/
theorem mul_mem_map_logJacobian (hu : ∀ l ∈ Δ, φ (X l) = u l * X l) (G : MvPolynomial σ k)
    {f : MvPolynomial σ k} (hf : f ∈ logJacobian Δ (φ G)) :
    (∏ l ∈ Δ, u l) * f ∈ Ideal.map φ (logJacobian Δ G) := by
  have hw : ∀ l, (∏ l ∈ Δ, u l) * (logCoord Δ l * φ (pderiv l G)) ∈
      Ideal.map φ (logJacobian Δ G) := fun l => by
    by_cases hl : l ∈ Δ
    · rw [← Finset.mul_prod_erase Δ u hl]
      have e : u l * (∏ l' ∈ Δ.erase l, u l') * (logCoord Δ l * φ (pderiv l G)) =
          (∏ l' ∈ Δ.erase l, u l') * φ (X l * pderiv l G) := by
        rw [map_mul, hu l hl, logCoord, if_pos hl]
        ring
      rw [e]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem φ (X_mul_pderiv_mem_logJacobian hl G))
    · rw [logCoord, if_neg hl, one_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem φ (pderiv_mem_logJacobian hl G))
  rw [logJacobian_eq_span_range] at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    show (∏ l ∈ Δ, u l) * (logCoord Δ i * pderiv i (φ G)) ∈
      Ideal.map φ (logJacobian Δ G)
    rw [logCoord_mul_pderiv_map hu, Finset.mul_sum]
    refine Ideal.sum_mem _ fun l _ => ?_
    rw [mul_left_comm]
    exact Ideal.mul_mem_left _ _ (hw l)
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ _ hx

/-- `D φ(Θ(G)) ⊆ Θ(φ(G))` for the determinant `D` of the matrix of the log derivations. -/
theorem det_mul_map_mem_logJacobian (hu : ∀ l ∈ Δ, φ (X l) = u l * X l) (G : MvPolynomial σ k)
    {f : MvPolynomial σ k} (hf : f ∈ Ideal.map φ (logJacobian Δ G)) :
    (logJacobianMatrix Δ φ u).det * f ∈ logJacobian Δ (φ G) := by
  set M := logJacobianMatrix Δ φ u
  set w : σ → MvPolynomial σ k := fun l => logCoord Δ l * φ (pderiv l G)
  have hθ : (fun i => logCoord Δ i * pderiv i (φ G)) = M *ᵥ w := by
    funext i
    show logCoord Δ i * pderiv i (φ G) = (M *ᵥ w) i
    rw [logCoord_mul_pderiv_map hu]
    rfl
  have hDw : ∀ l, M.det * w l ∈ logJacobian Δ (φ G) := fun l => by
    have e : M.det • w = M.adjugate *ᵥ (M *ᵥ w) := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [← hθ] at e
    have e' := congrFun e l
    simp only [Pi.smul_apply, smul_eq_mul] at e'
    rw [e']
    simp only [Matrix.mulVec, dotProduct]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (logCoord_mul_pderiv_mem Δ _ i)
  rw [logJacobian_eq_span_range, Ideal.map_span] at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨_, ⟨l, rfl⟩, rfl⟩ := hx
    show M.det * φ (logCoord Δ l * pderiv l G) ∈ logJacobian Δ (φ G)
    rw [map_mul]
    by_cases hl : l ∈ Δ
    · have e : M.det * (φ (logCoord Δ l) * φ (pderiv l G)) = u l * (M.det * w l) := by
        simp only [w, logCoord, if_pos hl, hu l hl]
        ring
      rw [e]
      exact Ideal.mul_mem_left _ _ (hDw l)
    · have e : φ (logCoord Δ l) * φ (pderiv l G) = w l := by
        simp only [w, logCoord, if_neg hl, map_one]
      rw [e]
      exact hDw l
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ _ hx

/-- The constant term of `D` is not `0`: `D` is a unit of the local ring at the origin. -/
theorem constantCoeff_det_logJacobianMatrix_ne_zero
    (hu : ∀ l ∈ Δ, constantCoeff (u l) ≠ 0 ∧ φ (X l) = u l * X l)
    (hA : (linearPart φ).det ≠ 0) :
    constantCoeff (logJacobianMatrix Δ φ u).det ≠ 0 := by
  rw [RingHom.map_det]
  intro h
  obtain ⟨w, hw, hwM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  have hcol : ∀ l, ∑ i, w i * constantCoeff (logJacobianMatrix Δ φ u i l) = 0 := fun l =>
    congrFun hwM l
  have hcc : ∀ i, constantCoeff (logCoord Δ i : MvPolynomial σ k) = if i ∈ Δ then 0 else 1 :=
    fun i => by
      by_cases hi : i ∈ Δ
      · rw [logCoord, if_pos hi, if_pos hi, constantCoeff_X]
      · rw [logCoord, if_neg hi, if_neg hi, map_one]
  have hpd : ∀ (i : σ) (f : MvPolynomial σ k),
      constantCoeff (pderiv i f) = f.coeff (Finsupp.single i 1) := fun i f => by
    rw [constantCoeff_eq, coeff_pderiv, zero_add]
    simp
  -- The entries of `M(0)` in the columns `l ∉ Δ` are the entries of the transpose of `A`.
  have hv : (linearPart φ) *ᵥ (fun i => if i ∈ Δ then 0 else w i) = 0 := by
    funext l
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    by_cases hl : l ∈ Δ
    · refine Finset.sum_eq_zero fun i _ => ?_
      simp only [linearPart, (hu l hl).2, coeff_single_mul_X]
      by_cases hil : i = l
      · rw [hil, if_pos hl, mul_zero]
      · rw [if_neg hil, zero_mul]
    · refine (Finset.sum_congr rfl fun i _ => ?_).trans (hcol l)
      simp only [logJacobianMatrix, if_neg hl, map_mul, hcc, hpd, linearPart]
      by_cases hi : i ∈ Δ
      · simp only [hi, reduceIte, mul_zero, zero_mul]
      · simp only [hi, reduceIte, one_mul]
        ring
  have hv0 : ∀ i, i ∉ Δ → w i = 0 := by
    by_contra hne
    push_neg at hne
    obtain ⟨i, hi, hwi⟩ := hne
    refine hA (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, fun h0 => hwi ?_, hv⟩)
    have := congrFun h0 i
    simpa [hi] using this
  refine hw (funext fun l => ?_)
  by_cases hl : l ∈ Δ
  · have h1 := hcol l
    rw [Finset.sum_eq_single l] at h1
    · simp only [logJacobianMatrix, if_pos hl, reduceIte, map_add, map_mul, hcc] at h1
      simp only [if_pos hl, zero_mul, zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_right (hu l hl).1
    · intro i _ hil
      by_cases hi : i ∈ Δ
      · simp only [logJacobianMatrix, if_pos hl, if_neg hil, map_add, map_mul, hcc, if_pos hi,
          zero_mul, add_zero, map_zero, mul_zero]
      · rw [hv0 i hi, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ l) h
  · exact hv0 l hl

end Jacobian

/-! ### Corollary 3.8 for the polynomial parameters -/

section Corollary

variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ] (p : ℕ) [CharP k p]
  {Δ : Finset σ} {φ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k}

/-- **A polynomial regular system of parameters adapted to `E`** at the origin: `φ(x_l) = u_l x_l`
with `u_l(0) ≠ 0` for each `l ∈ Δ`, `φ(x_i)(0) = 0` for each `i`, and the linear part of `φ` is
invertible. -/
def IsAdaptedParams (Δ : Finset σ) (φ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k) : Prop :=
  (∃ u : σ → MvPolynomial σ k, ∀ l ∈ Δ, constantCoeff (u l) ≠ 0 ∧ φ (X l) = u l * X l) ∧
    (∀ i, constantCoeff (φ (X i)) = 0) ∧ (linearPart φ).det ≠ 0

omit [CharP k p] in
/-- **`Θ(φ(G))` and `Θ(G)` have the same order.** -/
theorem idealOrd_logJacobian_map_eq (hφ : IsAdaptedParams Δ φ) (G : MvPolynomial σ k) :
    idealOrd (logJacobian Δ (φ G)) = idealOrd (logJacobian Δ G) := by
  obtain ⟨⟨u, hu⟩, h0, hA⟩ := hφ
  have hu' : ∀ l ∈ Δ, φ (X l) = u l * X l := fun l hl => (hu l hl).2
  rw [← idealOrd_map_eq_of_linearPart h0 hA (logJacobian Δ G)]
  have hU : ord (∏ l ∈ Δ, u l) = 0 := by
    rw [ord_eq_zero_iff_constantCoeff_ne_zero, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun l hl => (hu l hl).1
  have hD : ord (logJacobianMatrix Δ φ u).det = 0 :=
    ord_eq_zero_iff_constantCoeff_ne_zero.mpr
      (constantCoeff_det_logJacobianMatrix_ne_zero hu hA)
  refine le_antisymm (le_idealOrd fun f hf => ?_) (le_idealOrd fun f hf => ?_)
  · calc idealOrd (logJacobian Δ (φ G)) ≤ ord ((logJacobianMatrix Δ φ u).det * f) :=
          idealOrd_le_ord (det_mul_map_mem_logJacobian hu' G hf)
      _ = ord f := by rw [ord_mul, hD, zero_add]
  · calc idealOrd (Ideal.map φ (logJacobian Δ G)) ≤ ord ((∏ l ∈ Δ, u l) * f) :=
          idealOrd_le_ord (mul_mem_map_logJacobian hu' G hf)
      _ = ord f := by rw [ord_mul, hU, zero_add]

omit [CharP k p] in
/-- **`Θ(φ(G))` and `Θ(G)` have the same monomial factor**: for `s` supported in `Δ`,
`Θ(G) ⊆ (x^s)` if and only if `Θ(φ(G)) ⊆ (x^s)`. -/
theorem logJacobian_le_span_monomial_map_iff (hφ : IsAdaptedParams Δ φ) (G : MvPolynomial σ k)
    {s : σ →₀ ℕ} (hs : ∀ i, i ∉ Δ → s i = 0) :
    logJacobian Δ G ≤ Ideal.span {monomial s (1 : k)} ↔
      logJacobian Δ (φ G) ≤ Ideal.span {monomial s (1 : k)} := by
  obtain ⟨⟨u, hu⟩, h0, hA⟩ := hφ
  have hu' : ∀ l ∈ Δ, φ (X l) = u l * X l := fun l hl => (hu l hl).2
  constructor
  · intro h f hf
    have h1 : (∏ l ∈ Δ, u l) * f ∈ Ideal.span {monomial s (1 : k)} :=
      map_span_monomial_le_of_params hu hs (Ideal.map_mono h (mul_mem_map_logJacobian hu' G hf))
    rw [Ideal.mem_span_singleton] at h1 ⊢
    refine monomial_one_dvd_of_dvd_mul ?_ h1
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun l hl => (hu l hl).1
  · intro h f hf
    have h1 := h (det_mul_map_mem_logJacobian hu' G (Ideal.mem_map_of_mem φ hf))
    rw [Ideal.mem_span_singleton] at h1 ⊢
    exact monomial_dvd_of_dvd_map hu h0 hA hs
      (monomial_one_dvd_of_dvd_mul (constantCoeff_det_logJacobianMatrix_ne_zero hu hA) h1)

variable {g g' : MvPolynomial σ k}

omit [Fintype σ] in
/-- Two clean polynomials whose log-Jacobian ideals lie in the same monomial ideals have the same
exponents `r`. -/
theorem divisorExponent_eq_of_logJacobian_le_iff (hg : g ≠ 0) (hc : IsClean p g) (hg' : g' ≠ 0)
    (hc' : IsClean p g')
    (h : ∀ s : σ →₀ ℕ, (∀ i, i ∉ Δ → s i = 0) →
      (logJacobian Δ g ≤ Ideal.span {monomial s (1 : k)} ↔
        logJacobian Δ g' ≤ Ideal.span {monomial s (1 : k)})) :
    divisorExponent Δ g' = divisorExponent Δ g := by
  refine le_antisymm ?_ ?_
  · exact le_divisorExponent_of_logJacobian_le p hg hc (divisorExponent_eq_zero_of_notMem Δ _)
      ((h _ (divisorExponent_eq_zero_of_notMem Δ _)).mpr (logJacobian_le_span_monomial Δ g'))
  · exact le_divisorExponent_of_logJacobian_le p hg' hc' (divisorExponent_eq_zero_of_notMem Δ _)
      ((h _ (divisorExponent_eq_zero_of_notMem Δ _)).mp (logJacobian_le_span_monomial Δ g))

omit [Fintype σ] in
/-- Two clean polynomials whose log-Jacobian ideals have the same order and lie in the same
monomial ideals have the same `ρ`. -/
theorem logJacobianOrder_eq_of_logJacobian_le_iff (hg : g ≠ 0) (hc : IsClean p g) (hg' : g' ≠ 0)
    (hc' : IsClean p g')
    (h : ∀ s : σ →₀ ℕ, (∀ i, i ∉ Δ → s i = 0) →
      (logJacobian Δ g ≤ Ideal.span {monomial s (1 : k)} ↔
        logJacobian Δ g' ≤ Ideal.span {monomial s (1 : k)}))
    (hord : idealOrd (logJacobian Δ g') = idealOrd (logJacobian Δ g)) :
    logJacobianOrder Δ g' = logJacobianOrder Δ g := by
  rw [idealOrd_logJacobian, idealOrd_logJacobian,
    divisorExponent_eq_of_logJacobian_le_iff p hg hc hg' hc' h] at hord
  exact WithTop.add_left_cancel (ENat.natCast_ne_top _) hord

/-- **`ρ` does not depend on the polynomial parameters.** Let `g ≠ 0` be clean, let `φ` be a
polynomial regular system of parameters adapted to `E`, and let `Θ(φ(G)) = Θ(g)`. Then the clean
part of `G` has the same monomial factor and the same `ρ` as `g`. -/
theorem logJacobianOrder_cleanPart_eq_of_params (hφ : IsAdaptedParams Δ φ) (hg : g ≠ 0)
    (hc : IsClean p g) {G : MvPolynomial σ k} (hG : logJacobian Δ (φ G) = logJacobian Δ g) :
    divisorExponent Δ (cleanPart p G) = divisorExponent Δ g ∧
      logJacobianOrder Δ (cleanPart p G) = logJacobianOrder Δ g := by
  have hord : idealOrd (logJacobian Δ (cleanPart p G)) = idealOrd (logJacobian Δ g) := by
    rw [logJacobian_cleanPart, ← idealOrd_logJacobian_map_eq hφ G, hG]
  have hne : cleanPart p G ≠ 0 := by
    intro h0
    rw [h0, logJacobian_zero, idealOrd_bot] at hord
    exact idealOrd_logJacobian_ne_top p hg hc hord.symm
  have h : ∀ s : σ →₀ ℕ, (∀ i, i ∉ Δ → s i = 0) →
      (logJacobian Δ g ≤ Ideal.span {monomial s (1 : k)} ↔
        logJacobian Δ (cleanPart p G) ≤ Ideal.span {monomial s (1 : k)}) := fun s hs => by
    rw [logJacobian_cleanPart, logJacobian_le_span_monomial_map_iff hφ G hs, hG]
  exact ⟨divisorExponent_eq_of_logJacobian_le_iff p hg hc hne (isClean_cleanPart p G) h,
    logJacobianOrder_eq_of_logJacobian_le_iff p hg hc hne (isClean_cleanPart p G) h hord⟩

/-- **Corollary 3.8 of research note 03, lower bound**, for the polynomial parameters:
`ρ(g) ≤ d(G)` if `Θ(φ(G)) = Θ(g)`. -/
theorem logJacobianOrder_le_residualOrderAlong_of_params (hφ : IsAdaptedParams Δ φ) (hg : g ≠ 0)
    (hc : IsClean p g) {G : MvPolynomial σ k} (hG : logJacobian Δ (φ G) = logJacobian Δ g) :
    logJacobianOrder Δ g ≤ residualOrderAlong Δ p G := by
  rw [← (logJacobianOrder_cleanPart_eq_of_params p hφ hg hc hG).2,
    ← residualOrderAlong_cleanPart p Δ G]
  exact logJacobianOrder_le_residualOrderAlong p (isClean_cleanPart p G)

/-- **Corollary 3.8 of research note 03, upper bound**, for the polynomial parameters:
`d(G) ≤ ρ(g) + 1` if `Θ(φ(G)) = Θ(g)`. -/
theorem residualOrderAlong_le_logJacobianOrder_add_one_of_params (hφ : IsAdaptedParams Δ φ)
    (hg : g ≠ 0) (hc : IsClean p g) {G : MvPolynomial σ k}
    (hG : logJacobian Δ (φ G) = logJacobian Δ g) :
    residualOrderAlong Δ p G ≤ logJacobianOrder Δ g + 1 := by
  rw [← (logJacobianOrder_cleanPart_eq_of_params p hφ hg hc hG).2,
    ← residualOrderAlong_cleanPart p Δ G]
  exact residualOrderAlong_le_logJacobianOrder_add_one p (isClean_cleanPart p G)

/-- The identity is a system of parameters adapted to each `Δ`. -/
theorem isAdaptedParams_id : IsAdaptedParams Δ (AlgHom.id k (MvPolynomial σ k)) := by
  refine ⟨⟨fun _ => 1, fun l _ => ⟨by simp, by simp⟩⟩, fun i => by simp, ?_⟩
  have h1 : linearPart (AlgHom.id k (MvPolynomial σ k)) = 1 := by
    ext i j
    simp [linearPart, coeff_X, Matrix.one_apply, Finsupp.single_left_inj]
  rw [h1, Matrix.det_one]
  exact one_ne_zero

/-- The residual orders of `g` in the polynomial regular systems of parameters adapted to `E`:
the residual orders `d(G)` of the `G` with `φ(G) = g + h^p`. -/
def paramsResidualOrders (Δ : Finset σ) (p : ℕ) (g : MvPolynomial σ k) : Set ℕ∞ :=
  {d | ∃ (φ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k) (G h : MvPolynomial σ k),
    IsAdaptedParams Δ φ ∧ φ G = g + h ^ p ∧ residualOrderAlong Δ p G = d}

/-- **The maximal residual order** `d^max` of `g` over the polynomial regular systems of
parameters adapted to `E`. -/
noncomputable def residualOrderMaxParams (Δ : Finset σ) (p : ℕ) (g : MvPolynomial σ k) : ℕ∞ :=
  sSup (paramsResidualOrders Δ p g)

omit [CharP k p] in
theorem residualOrderAlong_add_pow_mem_paramsResidualOrders (g : MvPolynomial σ k) :
    residualOrderAlong Δ p (g + 0 ^ p) ∈ paramsResidualOrders Δ p g :=
  ⟨AlgHom.id k _, g + 0 ^ p, 0, isAdaptedParams_id, rfl, rfl⟩

theorem le_logJacobianOrder_add_one_of_mem_paramsResidualOrders (hg : g ≠ 0) (hc : IsClean p g)
    {d : ℕ∞} (hd : d ∈ paramsResidualOrders Δ p g) :
    logJacobianOrder Δ g ≤ d ∧ d ≤ logJacobianOrder Δ g + 1 := by
  obtain ⟨φ, G, h, hφ, hG, rfl⟩ := hd
  have hΘ : logJacobian Δ (φ G) = logJacobian Δ g := by rw [hG, logJacobian_add_pow]
  exact ⟨logJacobianOrder_le_residualOrderAlong_of_params p hφ hg hc hΘ,
    residualOrderAlong_le_logJacobianOrder_add_one_of_params p hφ hg hc hΘ⟩

/-- **The bound on `d^max`, lower half**: `ρ ≤ d^max`. -/
theorem logJacobianOrder_le_residualOrderMaxParams (hg : g ≠ 0) (hc : IsClean p g) :
    logJacobianOrder Δ g ≤ residualOrderMaxParams Δ p g :=
  (le_logJacobianOrder_add_one_of_mem_paramsResidualOrders p hg hc
    (residualOrderAlong_add_pow_mem_paramsResidualOrders p g)).1.trans
    (le_sSup (residualOrderAlong_add_pow_mem_paramsResidualOrders p g))

/-- **The bound on `d^max`, upper half**: `d^max ≤ ρ + 1`. -/
theorem residualOrderMaxParams_le_logJacobianOrder_add_one (hg : g ≠ 0) (hc : IsClean p g) :
    residualOrderMaxParams Δ p g ≤ logJacobianOrder Δ g + 1 :=
  sSup_le fun _ hd => (le_logJacobianOrder_add_one_of_mem_paramsResidualOrders p hg hc hd).2

/-- **`d^max ∈ {ρ, ρ + 1}`** over the polynomial regular systems of parameters adapted to `E`. -/
theorem residualOrderMaxParams_eq_or (hg : g ≠ 0) (hc : IsClean p g) :
    residualOrderMaxParams Δ p g = logJacobianOrder Δ g ∨
      residualOrderMaxParams Δ p g = logJacobianOrder Δ g + 1 :=
  eq_or_eq_add_one_of_le_of_le (logJacobianOrder_ne_top p hg hc)
    (logJacobianOrder_le_residualOrderMaxParams p hg hc)
    (residualOrderMaxParams_le_logJacobianOrder_add_one p hg hc)

end Corollary

end Singularity
