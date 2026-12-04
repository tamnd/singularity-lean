/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3PerturbRigid

/-!
# The perturbation of generators

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B3 of the proof tree. It proves Theorem 3.52.6 (the perturbation of generators) of Volume 9 of the handbook. With it the named hypothesis `T3QuotedInputs.PerturbationOfGenerators` is a theorem: `Singularity.T3PerturbGenerators.perturbationOfGenerators_holds`.

## Main results

* `Singularity.T3PerturbGenerators.valuation_derivation_le_of_dense`: a derivation bound moves from a dense subring to a separable element. Let `D` be a derivation of a valued field `F`, let `v (D e) ≤ r * v (e)` for each `e` of a subring `E`, and let `y` be a simple root of a polynomial with coefficients in `E`. If `E` is dense near `y`, then `v (D y) ≤ r * v (y)`.
* `Singularity.T3PerturbGenerators.taylorDerivation`: the Hasse derivative `∂_l` of `E = k(ζ)`, the coefficient of `Z_l` in the Taylor map.
* `Singularity.T3PerturbGenerators.valuation_derivation_le_of_isAnalyticBound`: if `v (D ζ_l) ≤ r * v (c_l)` for each `l`, then `v (D g) ≤ r * v (g)` for each `g ∈ E`.
* `Singularity.T3PerturbGenerators.isSeparable_of_forall_derivation_eq_zero`: a finite field extension with no nonzero derivation is separable.
* `Singularity.T3PerturbGenerators.isAlgebraic_of_mem_henselization`: each `ζ_j` is algebraic over `k(ζ')`.
* `Singularity.T3PerturbGenerators.isSeparable_adjoin_of_isAnalyticBound`: the field `L_0 = k(ζ')(ζ)` is separable over `k(ζ')`. This is Step 2 and Step 3 of the proof of the handbook.
* `Singularity.T3PerturbGenerators.perturbationOfGenerators_holds`: Theorem 3.52.6.

## The proof

Let `v` be the valuation of `W`, let `E = k(ζ)`, `L = h(E)`, `K' = k(ζ')` and `M = h(K')`. By `T3PerturbIndependent`, `ζ'` is algebraically independent and `M ≤ L`. The transcendence degree of `k(ζ, ζ')` over `k` is `n + 1`, so each `ζ_j` is algebraic over `K'`, and `L_0 = K'(ζ)` is finite over `K'`.

The separability. Let `D` be a derivation of `L_0` over `K'`, and let `r` be the largest of the ratios `v (D ζ_l) / v (c_l)`. The coefficients `∂_l(g)` of `Z_l` in the Taylor map are derivations of `E`, so `D g = Σ_l ∂_l(g) D ζ_l` for `g ∈ E`, and the analytic bound gives `v (D g) ≤ r * v (g)`. The field `E` is dense in `L` (rank one), and each `y ∈ L_0` is a simple root of its minimal polynomial `f` over `E`. From `D (f(y)) = 0` and `D (f(e))` for `e ∈ E` near `y` we get `v (D y) ≤ r * v (y)`. Now `D ζ'_i = 0`, so `D ζ_i = -D (ζ'_i - ζ_i)` has a value at most `r * v (ζ'_i - ζ_i) < r * v (c_i)`. At the index of the largest ratio this gives `r = 0`, so `D = 0`. Then `Ω[L_0/K'] = 0`, and `L_0/K'` is formally unramified, so it is separable.

The rigidity step `T3PerturbRigid.mem_henselization_of_isSeparable` then gives `ζ_j ∈ M` for each `j`. So `E ≤ M`, and `L ≤ M` since `M` is henselian.

The handbook proves the separability with the matrix `B = 1 + A` of the differentials, and the bound on `L` of Lemma 3.52.4. The proof here uses one derivation at a time, and the bound only on `E`. The handbook proves `ζ_j ∈ M` with a Newton iteration in the completion and the Krasner lemma. The proof here (`T3PerturbRigid`) uses conjugates and the density of `E` in `L`. No completion is used.

## The scope

* The hypothesis of `PerturbationOfGenerators` that the valuation is not trivial on `k(ζ)` is not used.
* The users of `PerturbationOfGenerators` keep it as a parameter. `perturbationOfGenerators_holds` discharges it.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Section 3.52: Definition 3.52.3, Lemma 3.52.5 and Theorem 3.52.6.
* The handbook, Volume 9, Lemma 4.5.1 (the density of a field in its henselization).
-/

open IntermediateField

universe u

namespace Singularity

namespace T3PerturbGenerators

open T3DistanceBound T3QuotedInputs T3PerturbIndependent T3PerturbRigid

section Dense

variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)

/-- The powers are Lipschitz near `y`: if `v (x - y) ≤ 1`, then `v (x ^ i - y ^ i) ≤ B ^ i * v (x - y)` with `B = max 1 (v y)`. -/
theorem valuation_pow_sub_pow_le {x y : F} (h : v (x - y) ≤ 1) (i : ℕ) :
    v (x ^ i - y ^ i) ≤ max 1 (v y) ^ i * v (x - y) := by
  have hx : v x ≤ max 1 (v y) := by
    calc v x = v ((x - y) + y) := by rw [sub_add_cancel]
      _ ≤ max (v (x - y)) (v y) := v.map_add _ _
      _ ≤ max 1 (v y) := max_le_max h le_rfl
  have hB : (1 : Γ₀) ≤ max 1 (v y) := le_max_left _ _
  induction i with
  | zero => simp
  | succ i ih =>
    have e : x ^ (i + 1) - y ^ (i + 1) = x ^ i * (x - y) + (x ^ i - y ^ i) * y := by ring
    rw [e]
    refine (v.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_pow, pow_succ]
      calc v x ^ i * v (x - y) ≤ max 1 (v y) ^ i * v (x - y) :=
            mul_le_mul_left (pow_le_pow_left' hx i) _
        _ ≤ max 1 (v y) ^ i * max 1 (v y) * v (x - y) :=
            mul_le_mul_left (le_mul_of_one_le_right' hB) _
    · rw [map_mul, pow_succ]
      calc v (x ^ i - y ^ i) * v y ≤ max 1 (v y) ^ i * v (x - y) * max 1 (v y) :=
            mul_le_mul' ih (le_max_right _ _)
        _ = max 1 (v y) ^ i * max 1 (v y) * v (x - y) := by
            rw [mul_assoc, mul_comm (v (x - y)), ← mul_assoc]

/-- Finite sums `Σ_i b_i x ^ i` are Lipschitz near `y`. -/
theorem exists_valuation_sum_sub_le (s : Finset ℕ) (b : ℕ → F) (y : F) :
    ∃ C : Γ₀, ∀ x, v (x - y) ≤ 1 →
      v (∑ i ∈ s, b i * x ^ i - ∑ i ∈ s, b i * y ^ i) ≤ C * v (x - y) := by
  refine ⟨∏ i ∈ s, max 1 (v (b i) * max 1 (v y) ^ i), fun x hx => ?_⟩
  rw [← Finset.sum_sub_distrib]
  refine v.map_sum_le fun i hi => ?_
  rw [← mul_sub, map_mul]
  calc v (b i) * v (x ^ i - y ^ i) ≤ v (b i) * (max 1 (v y) ^ i * v (x - y)) :=
        mul_le_mul_right (valuation_pow_sub_pow_le v hx i) _
    _ = v (b i) * max 1 (v y) ^ i * v (x - y) := by rw [mul_assoc]
    _ ≤ _ := mul_le_mul_left ((le_max_right _ _).trans
        (Finset.single_le_prod (f := fun j => max 1 (v (b j) * max 1 (v y) ^ j))
          (fun j _ => le_max_left _ _) hi)) _

/-- Polynomials are Lipschitz near `y`. -/
theorem exists_valuation_eval_sub_le (p : Polynomial F) (y : F) :
    ∃ C : Γ₀, ∀ x, v (x - y) ≤ 1 → v (p.eval x - p.eval y) ≤ C * v (x - y) := by
  obtain ⟨C, hC⟩ := exists_valuation_sum_sub_le v p.support (fun i => p.coeff i) y
  exact ⟨C, fun x hx => by simpa only [Polynomial.eval_eq_sum, Polynomial.sum_def] using hC x hx⟩

/-- **A derivation of a polynomial value.** `D (f(x)) = f^D(x) + f'(x) D x`, where `f^D` has the coefficients `D (f_i)`. -/
theorem derivation_eval {R : Type*} [CommRing R] [Algebra R F] (D : Derivation R F F)
    (p : Polynomial F) (x : F) :
    D (p.eval x) = (p.sum fun i a => D a * x ^ i) + p.derivative.eval x * D x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, map_add, hp, hq, Polynomial.derivative_add, Polynomial.eval_add,
      Polynomial.sum_add_index _ _ _ (fun i => by simp) (fun i a b => by rw [map_add, add_mul])]
    ring
  | monomial n a =>
    rw [Polynomial.eval_monomial, Polynomial.sum_monomial_index _ _ (by simp),
      Polynomial.derivative_monomial, Polynomial.eval_monomial, Derivation.leibniz,
      Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring

/-- **A derivation bound moves to a separable element.** Let `D` be a derivation of the valued field `F`, and let `v (D e) ≤ r * v (e)` for each `e` in a subring `E`. Let `f` have coefficients in `E`, with `f(y) = 0` and `f'(y) ≠ 0`, and let `E` be dense near `y`. Then `v (D y) ≤ r * v (y)`. -/
theorem valuation_derivation_le_of_dense {R : Type*} [CommRing R] [Algebra R F]
    (D : Derivation R F F) (E : Subring F) {r : Γ₀} (hE : ∀ e ∈ E, v (D e) ≤ r * v e)
    {f : Polynomial F} (hf : ∀ i, f.coeff i ∈ E) {y : F} (hy : f.eval y = 0)
    (hy' : f.derivative.eval y ≠ 0) (hdense : ∀ γ : Γ₀, γ ≠ 0 → ∃ e ∈ E, v (y - e) < γ) :
    v (D y) ≤ r * v y := by
  by_contra hlt
  push Not at hlt
  have hDy : v (D y) ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hDy (by rw [map_zero, map_zero])
  obtain ⟨C1, hC1⟩ := exists_valuation_eval_sub_le v f y
  obtain ⟨C3, hC3⟩ := exists_valuation_eval_sub_le v f.derivative y
  obtain ⟨C2, hC2⟩ := exists_valuation_sum_sub_le v f.support (fun i => D (f.coeff i)) y
  have hA0 : v (f.derivative.eval y) ≠ 0 := (Valuation.ne_zero_iff v).2 hy'
  set B := max (max (r * C1) C2) (C3 * (r * v y)) with hB
  set K := max ((v (f.derivative.eval y))⁻¹ * B) 1 with hK
  have hK0 : K ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hγ : min (min 1 (v y)) (v (D y) * K⁻¹) ≠ 0 := by
    refine ne_of_gt (lt_min (lt_min zero_lt_one ?_) ?_)
    · exact zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 hy0)
    · exact zero_lt_iff.2 (mul_ne_zero hDy (inv_ne_zero hK0))
  obtain ⟨e, he, hye⟩ := hdense _ hγ
  have hey : v (e - y) = v (y - e) := v.map_sub_swap _ _
  have h1 : v (e - y) ≤ 1 := hey ▸ (hye.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  have h2 : v (e - y) < v y := hey ▸ hye.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : v (e - y) * K < v (D y) := by
    have := hye.trans_le (min_le_right _ _)
    rw [← hey] at this
    calc v (e - y) * K < v (D y) * K⁻¹ * K := mul_lt_mul_of_pos_right this (zero_lt_iff.2 hK0)
      _ = v (D y) := inv_mul_cancel_right₀ hK0 _
  have hve : v e = v y := by
    have : e = (e - y) + y := by ring
    rw [this, v.map_add_eq_of_lt_right h2]
  have hfe : f.eval e ∈ E := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hf i) (Subring.pow_mem _ he _)
  have hDe := derivation_eval D f e
  have hDy' := derivation_eval D f y
  rw [hy, map_zero] at hDy'
  have key : f.derivative.eval y * (D e - D y) = D (f.eval e) -
      ((f.sum fun i a => D a * e ^ i) - (f.sum fun i a => D a * y ^ i)) -
      (f.derivative.eval e - f.derivative.eval y) * D e := by
    rw [hDe]
    linear_combination hDy'
  have hbound : v (f.derivative.eval y) * v (D e - D y) ≤ B * v (e - y) := by
    rw [← map_mul, key]
    refine v.map_sub_le (v.map_sub_le ?_ ?_) ?_
    · calc v (D (f.eval e)) ≤ r * v (f.eval e) := hE _ hfe
        _ = r * v (f.eval e - f.eval y) := by rw [hy, sub_zero]
        _ ≤ r * (C1 * v (e - y)) := mul_le_mul_right (hC1 e h1) _
        _ = r * C1 * v (e - y) := by rw [mul_assoc]
        _ ≤ B * v (e - y) := mul_le_mul_left ((le_max_left _ _).trans (le_max_left _ _)) _
    · rw [Polynomial.sum_def, Polynomial.sum_def]
      exact (hC2 e h1).trans (mul_le_mul_left ((le_max_right _ _).trans (le_max_left _ _)) _)
    · rw [map_mul]
      calc v (f.derivative.eval e - f.derivative.eval y) * v (D e)
          ≤ C3 * v (e - y) * (r * v e) := mul_le_mul' (hC3 e h1) (hE e he)
        _ = C3 * (r * v y) * v (e - y) := by
            rw [hve, mul_assoc, mul_comm (v (e - y)), ← mul_assoc]
        _ ≤ B * v (e - y) := mul_le_mul_left (le_max_right _ _) _
  have hdiff : v (D e - D y) < v (D y) := by
    calc v (D e - D y) = (v (f.derivative.eval y))⁻¹ *
          (v (f.derivative.eval y) * v (D e - D y)) := by rw [inv_mul_cancel_left₀ hA0]
      _ ≤ (v (f.derivative.eval y))⁻¹ * (B * v (e - y)) := mul_le_mul_right hbound _
      _ = (v (f.derivative.eval y))⁻¹ * B * v (e - y) := by rw [mul_assoc]
      _ ≤ K * v (e - y) := mul_le_mul_left (le_max_left _ _) _
      _ = v (e - y) * K := mul_comm _ _
      _ < v (D y) := h3
  have hDe' : v (D e) < v (D y) := by
    calc v (D e) ≤ r * v e := hE e he
      _ = r * v y := by rw [hve]
      _ < v (D y) := hlt
  have : D y = D e - (D e - D y) := by ring
  have hfinal : v (D y) < v (D y) := by
    calc v (D y) = v (D e - (D e - D y)) := by rw [← this]
      _ ≤ max (v (D e)) (v (D e - D y)) := v.map_sub _ _
      _ < v (D y) := max_lt hDe' hdiff
  exact lt_irrefl _ hfinal

end Dense

section Kaehler

/-- **No derivation gives separability.** Let `K/F` be a finite extension of fields such that each derivation of `K` over `F` with values in `K` is zero. Then `K/F` is separable. The module `Ω[K/F]` is zero, so `K/F` is formally unramified. -/
theorem isSeparable_of_forall_derivation_eq_zero {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] (h : ∀ D : Derivation F K K, D = 0) : Algebra.IsSeparable F K := by
  have hD : ∀ a : K, KaehlerDifferential.D F K a = 0 := fun a =>
    (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => by
      have := DFunLike.congr_fun (h (φ.compDer (KaehlerDifferential.D F K))) a
      simpa using this
  have : Subsingleton (KaehlerDifferential F K) := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    have hx : x ∈ Submodule.span K (Set.range (KaehlerDifferential.D F K)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    have hle : Submodule.span K (Set.range (KaehlerDifferential.D F K)) ≤ ⊥ := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      simp [hD a]
    simpa using hle hx
  have : Algebra.FormallyUnramified F K := ⟨inferInstance⟩
  exact Algebra.FormallyUnramified.isSeparable F K

end Kaehler

section Taylor

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {n : ℕ} {ζ : Fin (n + 1) → Ω}
  (T : adjoin k (Set.range ζ) →ₐ[k] MvPowerSeries (Fin (n + 1)) (adjoin k (Set.range ζ)))
  (hT : ∀ i, T ⟨ζ i, subset_adjoin k _ ⟨i, rfl⟩⟩ =
    MvPowerSeries.C ⟨ζ i, subset_adjoin k _ ⟨i, rfl⟩⟩ + MvPowerSeries.X i)

include hT in
/-- The constant term of `T(g)` is `g`. -/
theorem constantCoeff_apply (g : adjoin k (Set.range ζ)) :
    MvPowerSeries.constantCoeff (T g) = g := by
  let φ : adjoin k (Set.range ζ) →ₐ[k] adjoin k (Set.range ζ) :=
    { (MvPowerSeries.constantCoeff).comp T.toRingHom with
      commutes' := fun a => by simp [MvPowerSeries.algebraMap_apply] }
  have hφ : φ = AlgHom.id k _ := by
    apply adjoin_algHom_ext
    rintro _ ⟨i, rfl⟩
    show MvPowerSeries.constantCoeff (T _) = _
    rw [hT]
    simp
  exact DFunLike.congr_fun hφ g

/-- **The Hasse derivative `∂_l` of `E = k(ζ)`.** The coefficient of `Z_l` in the Taylor map `T(g)`. It is a derivation of `E` over `k`. -/
noncomputable def taylorDerivation (l : Fin (n + 1)) :
    Derivation k (adjoin k (Set.range ζ)) (adjoin k (Set.range ζ)) :=
  Derivation.mk' (((MvPowerSeries.coeff (Finsupp.single l 1)).restrictScalars k).comp
    T.toLinearMap) fun a b => by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.coe_restrictScalars, map_mul, MvPowerSeries.coeff_mul,
      Finsupp.antidiagonal_single, Finset.sum_map]
    simp [Finset.Nat.antidiagonal_succ, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_apply T hT]
    ring

theorem taylorDerivation_apply (l : Fin (n + 1)) (g : adjoin k (Set.range ζ)) :
    taylorDerivation T hT l g = MvPowerSeries.coeff (Finsupp.single l 1) (T g) := rfl

/-- `∂_l(ζ_m)` is `1` for `m = l` and `0` otherwise. -/
theorem taylorDerivation_apply_gen (l m : Fin (n + 1)) :
    taylorDerivation T hT l ⟨ζ m, subset_adjoin k _ ⟨m, rfl⟩⟩ = if l = m then 1 else 0 := by
  rw [taylorDerivation_apply, hT, map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X,
    ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero), zero_add]
  by_cases h : l = m
  · rw [ite_eq_left (by rw [h]), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ((Finsupp.single_left_inj one_ne_zero).1 h')), ite_eq_right h]

/-- **The derivation formula on `E`.** Each derivation `D` of a field `F` that contains `E` satisfies `D g = Σ_l ∂_l(g) D ζ_l` for `g ∈ E`. -/
theorem derivation_apply_eq_sum {F : Type*} [Field F] [Algebra k F]
    (ι : adjoin k (Set.range ζ) →ₐ[k] F) (D : Derivation k F F) (g : adjoin k (Set.range ζ)) :
    D (ι g) = ∑ l, ι (taylorDerivation T hT l g) * D (ι ⟨ζ l, subset_adjoin k _ ⟨l, rfl⟩⟩) := by
  obtain ⟨x, hx⟩ := g
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    rw [Finset.sum_eq_single m]
    · rw [taylorDerivation_apply_gen, ite_eq_left rfl, map_one, one_mul]
    · intro l _ hl
      rw [taylorDerivation_apply_gen, ite_eq_right hl, map_zero, zero_mul]
    · simp
  | algebraMap a =>
    have h : (⟨algebraMap k Ω a, IntermediateField.algebraMap_mem _ _⟩ : adjoin k (Set.range ζ)) =
        algebraMap k _ a := rfl
    simp only [h, AlgHom.commutes, Derivation.map_algebraMap, map_zero, zero_mul,
      Finset.sum_const_zero]
  | add x y hx hy ihx ihy =>
    have h : (⟨x + y, add_mem hx hy⟩ : adjoin k (Set.range ζ)) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [h, map_add, map_add, ihx, ihy, ← Finset.sum_add_distrib]
    simp only [map_add, add_mul]
  | inv x hx ih =>
    have h : (⟨x⁻¹, inv_mem hx⟩ : adjoin k (Set.range ζ)) = (⟨x, hx⟩)⁻¹ := rfl
    rw [h, map_inv₀, Derivation.leibniz_inv, ih]
    simp only [Derivation.leibniz_inv, smul_eq_mul, map_neg, map_mul, map_pow, map_inv₀,
      Finset.mul_sum, neg_mul, Finset.sum_neg_distrib, mul_assoc]
  | mul x y hx hy ihx ihy =>
    have h : (⟨x * y, mul_mem hx hy⟩ : adjoin k (Set.range ζ)) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [h, map_mul, Derivation.leibniz, ihx, ihy]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

/-- **The bound on `∂_l`.** If `c` is an analytic bound, then `v (∂_l(g)) * v (c_l) ≤ v (g)`. -/
theorem valuation_taylorDerivation_mul_le (W : ValuationSubring Ω) {c : Fin (n + 1) → Ω}
    (hb : ∀ (g : adjoin k (Set.range ζ)) (α : Fin (n + 1) →₀ ℕ),
      W.valuation ((MvPowerSeries.coeff α (T g) : adjoin k (Set.range ζ)) : Ω) *
        ∏ i, W.valuation (c i) ^ α i ≤ W.valuation (g : Ω))
    (l : Fin (n + 1)) (g : adjoin k (Set.range ζ)) :
    W.valuation (taylorDerivation T hT l g : Ω) * W.valuation (c l) ≤ W.valuation (g : Ω) := by
  have h := hb g (Finsupp.single l 1)
  have hp : ∏ i, W.valuation (c i) ^ (Finsupp.single l 1 : Fin (n + 1) →₀ ℕ) i =
      W.valuation (c l) := by
    rw [Finset.prod_eq_single l (fun i _ hi => by rw [Finsupp.single_eq_of_ne hi, pow_zero])
      (by simp), Finsupp.single_eq_same, pow_one]
  rwa [hp] at h

include hT in
/-- **The derivation bound on `E`** (Volume 9, Definition 3.52.3 of the handbook, for `α = e_l`). Let `c` be an analytic bound for `ζ`, let `D` be a derivation of a valued field `F` that contains `E`, and let `v (D ζ_l) ≤ r * v (c_l)` for each `l`. Then `v (D g) ≤ r * v (g)` for each `g ∈ E`. -/
theorem valuation_derivation_le_of_isAnalyticBound {F : Type*} [Field F] [Algebra k F]
    (W : ValuationSubring Ω) {c : Fin (n + 1) → Ω}
    (hb : ∀ (g : adjoin k (Set.range ζ)) (α : Fin (n + 1) →₀ ℕ),
      W.valuation ((MvPowerSeries.coeff α (T g) : adjoin k (Set.range ζ)) : Ω) *
        ∏ i, W.valuation (c i) ^ α i ≤ W.valuation (g : Ω))
    (ι : adjoin k (Set.range ζ) →ₐ[k] F) (v : Valuation F W.ValueGroup)
    (hv : ∀ g, v (ι g) = W.valuation (g : Ω)) (D : Derivation k F F) {r : W.ValueGroup}
    (hr : ∀ l, v (D (ι ⟨ζ l, subset_adjoin k _ ⟨l, rfl⟩⟩)) ≤ r * W.valuation (c l))
    (g : adjoin k (Set.range ζ)) : v (D (ι g)) ≤ r * v (ι g) := by
  rw [derivation_apply_eq_sum T hT ι D g]
  refine v.map_sum_le fun l _ => ?_
  rw [map_mul, hv, hv]
  calc W.valuation (taylorDerivation T hT l g : Ω) * v (D (ι ⟨ζ l, _⟩))
      ≤ W.valuation (taylorDerivation T hT l g : Ω) * (r * W.valuation (c l)) :=
        mul_le_mul_right (hr l) _
    _ = r * (W.valuation (taylorDerivation T hT l g : Ω) * W.valuation (c l)) :=
        mul_left_comm _ _ _
    _ ≤ r * W.valuation (g : Ω) := mul_le_mul_right (valuation_taylorDerivation_mul_le T hT W hb l g) _

end Taylor

section Main

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- The elements of a henselization are separable over the field. -/
theorem isSeparable_of_mem_henselization (W : ValuationSubring Ω) {F : IntermediateField k Ω}
    {x : Ω} (hx : x ∈ henselization W.valuation F) : IsSeparable F x := by
  have h : x ∈ henselizationOver (F := F) W.valuation.valuationSubring := by
    rwa [henselization, IntermediateField.mem_restrictScalars] at hx
  exact mem_separableClosure_iff.1
    (henselizationOver_le_separableClosure (F := F) W.valuation.valuationSubring h)

/-- **Each `ζ_j` is algebraic over `k(ζ')`** (Volume 9, the proof of Theorem 3.52.6, Step 2, of the handbook). The family `ζ'` is algebraically independent, and it lies in `h(k(ζ))`, which is algebraic over `k(ζ)`. The transcendence degree is `n + 1`, so `ζ_j` is algebraic over `k(ζ')`. -/
theorem isAlgebraic_of_mem_henselization (W : ValuationSubring Ω) {n : ℕ}
    {ζ ζ' : Fin (n + 1) → Ω} (hζ : AlgebraicIndependent k ζ) (hζ' : AlgebraicIndependent k ζ')
    (hL : ∀ i, ζ' i ∈ henselization W.valuation (adjoin k (Set.range ζ))) (j : Fin (n + 1)) :
    IsAlgebraic (adjoin k (Set.range ζ')) (ζ j) := by
  classical
  set M := AlgebraicIndependent.matroid k Ω
  have hcl : ∀ i, ζ' i ∈ M.closure (Set.range ζ) := by
    intro i
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
    exact IntermediateField.isAlgebraic_adjoin_iff.1
      (isSeparable_of_mem_henselization W (hL i)).isIntegral.isAlgebraic
  by_contra hj
  have hnot : ζ j ∉ M.closure (Set.range ζ') := by
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
    exact fun h => hj (IntermediateField.isAlgebraic_adjoin_iff.2 h)
  have hind : M.Indep (Set.range ζ') := hζ'.to_subtype_range
  have hjI : ζ j ∉ Set.range ζ' := fun h => hnot (M.subset_closure _ (fun x _ => Set.mem_univ x) h)
  have hI := (hind.insert_indep_iff_of_notMem hjI).2 ⟨trivial, hnot⟩
  have hsub : insert (ζ j) (Set.range ζ') ⊆ M.closure (Set.range ζ) := by
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact M.subset_closure _ (fun x _ => Set.mem_univ x) ⟨j, rfl⟩
    · exact hcl i
  have h1 := hI.encard_le_eRk_of_subset hsub
  rw [M.eRk_closure_eq] at h1
  have h2 := h1.trans (M.eRk_le_encard _)
  rw [Set.encard_insert_of_notMem hjI, hζ'.injective.encard_range, hζ.injective.encard_range,
    ENat.card_eq_coe_fintype_card] at h2
  norm_cast at h2
  omega

variable [IsAlgClosed Ω]

/-- **The separability** (Volume 9, the proof of Theorem 3.52.6, Steps 2 and 3, of the handbook). Let `c` be an analytic bound for `ζ`, and let `ζ'_i ∈ h(k(ζ))` with `v (ζ'_i - ζ_i) < v (c_i)`. Then `L_0 = k(ζ')(ζ)` is separable over `k(ζ')`. -/
theorem isSeparable_adjoin_of_isAnalyticBound (W : ValuationSubring Ω) (hW : ringKrullDim W = 1)
    {n : ℕ} {ζ c ζ' : Fin (n + 1) → Ω} (hζ : AlgebraicIndependent k ζ)
    (hb : IsAnalyticBound k W ζ c)
    (hL : ∀ i, ζ' i ∈ henselization W.valuation (adjoin k (Set.range ζ)))
    (hc : ∀ i, W.valuation (ζ' i - ζ i) < W.valuation (c i)) :
    Algebra.IsSeparable (adjoin k (Set.range ζ')) (adjoin (adjoin k (Set.range ζ')) (Set.range ζ)) := by
  classical
  have hζ' : AlgebraicIndependent k ζ' := algebraicIndependent_of_isAnalyticBound W hζ hb hc
  set K' := adjoin k (Set.range ζ') with hK'
  set E := adjoin k (Set.range ζ) with hE
  set L0 := adjoin K' (Set.range ζ) with hL0
  obtain ⟨T, hT, hbT⟩ := hb
  have hζL0 : ∀ i, ζ i ∈ L0 := fun i => subset_adjoin _ _ ⟨i, rfl⟩
  have hEL0 : ∀ x ∈ E, x ∈ L0 := fun x hx => by
    have h : E ≤ L0.restrictScalars k := adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact hζL0 i)
    exact h hx
  have hEL : E ≤ henselization W.valuation E := (isHenselizationIn_henselization W.valuation E).le
  have hK'L : K' ≤ henselization W.valuation E := adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact hL i)
  have hL0L : ∀ x ∈ L0, x ∈ henselization W.valuation E := fun x hx => by
    have h : L0 ≤ IntermediateField.extendScalars hK'L :=
      adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact hEL (subset_adjoin k _ ⟨i, rfl⟩))
    exact h hx
  have : FiniteDimensional K' L0 := finiteDimensional_adjoin fun x hx => by
    obtain ⟨j, rfl⟩ := hx
    exact (isAlgebraic_of_mem_henselization W hζ hζ' hL j).isIntegral
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 →
      ∃ m : ℕ, W.valuation e ^ m < W.valuation y :=
    fun e y he hy => exists_valuation_pow_lt_of_ringKrullDim_eq_one W hW he hy
  refine isSeparable_of_forall_derivation_eq_zero fun D => ?_
  let ι : E →ₐ[k] L0 :=
    { toFun := fun g => ⟨g, hEL0 g g.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let v : Valuation L0 W.ValueGroup := W.valuation.comap (algebraMap L0 Ω)
  have hv : ∀ x : L0, v x = W.valuation (x : Ω) := fun x => rfl
  have hc0 : ∀ l, W.valuation (c l) ≠ 0 := fun l => ne_of_gt (lt_of_le_of_lt zero_le (hc l))
  set r : W.ValueGroup := Finset.univ.sup' Finset.univ_nonempty
    fun l => v (D (ι ⟨ζ l, subset_adjoin k _ ⟨l, rfl⟩⟩)) * (W.valuation (c l))⁻¹ with hrdef
  have hr : ∀ l, v ((D.restrictScalars k) (ι ⟨ζ l, subset_adjoin k _ ⟨l, rfl⟩⟩)) ≤
      r * W.valuation (c l) := fun l => by
    have h := Finset.le_sup' (fun l => v (D (ι ⟨ζ l, subset_adjoin k _ ⟨l, rfl⟩⟩)) *
      (W.valuation (c l))⁻¹) (Finset.mem_univ l)
    calc v ((D.restrictScalars k) (ι ⟨ζ l, _⟩))
        = v (D (ι ⟨ζ l, subset_adjoin k _ ⟨l, rfl⟩⟩)) * (W.valuation (c l))⁻¹ *
            W.valuation (c l) := by
          rw [inv_mul_cancel_right₀ (hc0 l)]
          rfl
      _ ≤ r * W.valuation (c l) := mul_le_mul_left h _
  have hEb : ∀ g : E, v (D (ι g)) ≤ r * v (ι g) :=
    valuation_derivation_le_of_isAnalyticBound T hT W hbT ι v (fun g => rfl)
      (D.restrictScalars k) hr
  have hall : ∀ y : L0, v (D y) ≤ r * v y := fun y => by
    have hyL : (y : Ω) ∈ henselization W.valuation E := hL0L y y.2
    have hsep : IsSeparable E (y : Ω) := isSeparable_of_mem_henselization W hyL
    have hcomp : ∀ p : Polynomial E,
        algebraMap L0 Ω ((p.map (ι : E →+* L0)).eval y) = Polynomial.aeval (y : Ω) p := by
      intro p
      rw [Polynomial.eval_map, Polynomial.hom_eval₂, Polynomial.aeval_def]
      rfl
    refine valuation_derivation_le_of_dense v D (ι : E →ₐ[k] L0).range.toSubring ?_
      (f := (minpoly E (y : Ω)).map (ι : E →+* L0)) ?_ ?_ ?_ ?_
    · rintro _ ⟨g, rfl⟩
      exact hEb g
    · intro i
      rw [Polynomial.coeff_map]
      exact ⟨_, rfl⟩
    · apply (algebraMap L0 Ω).injective
      rw [hcomp, minpoly.aeval, map_zero]
    · rw [Polynomial.derivative_map]
      intro h0
      apply hsep.aeval_derivative_ne_zero (minpoly.aeval E (y : Ω))
      rw [← hcomp, h0, map_zero]
    · intro γ hγ
      obtain ⟨a, rfl⟩ := W.valuation_surjective γ
      have ha : a ≠ 0 := fun h => hγ (by rw [h, map_zero])
      obtain ⟨e, he, hlt⟩ := exists_valuation_sub_lt_of_mem_henselization W harch E hyL ha
      exact ⟨ι ⟨e, he⟩, ⟨_, rfl⟩, hlt⟩
  have hz : ∀ i, v (D (ι ⟨ζ i, subset_adjoin k _ ⟨i, rfl⟩⟩)) ≤
      r * W.valuation (ζ' i - ζ i) := fun i => by
    have hζ'K : ζ' i ∈ K' := subset_adjoin k _ ⟨i, rfl⟩
    have h0 : D (algebraMap K' L0 ⟨ζ' i, hζ'K⟩) = 0 := D.map_algebraMap _
    have h := hall (algebraMap K' L0 ⟨ζ' i, hζ'K⟩ - ι ⟨ζ i, subset_adjoin k _ ⟨i, rfl⟩⟩)
    rw [map_sub, h0, zero_sub, Valuation.map_neg] at h
    exact h
  have hr0 : r = 0 := by
    obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      fun l => v (D (ι ⟨ζ l, subset_adjoin k _ ⟨l, rfl⟩⟩)) * (W.valuation (c l))⁻¹
    by_contra hne
    have h1 : v (D (ι ⟨ζ l, subset_adjoin k _ ⟨l, rfl⟩⟩)) = r * W.valuation (c l) := by
      rw [← hrdef] at hl
      rw [hl, inv_mul_cancel_right₀ (hc0 l)]
    have h2 := hz l
    rw [h1] at h2
    have h3 : W.valuation (c l) ≤ W.valuation (ζ' l - ζ l) := by
      calc W.valuation (c l) = r⁻¹ * (r * W.valuation (c l)) := by rw [inv_mul_cancel_left₀ hne]
        _ ≤ r⁻¹ * (r * W.valuation (ζ' l - ζ l)) := mul_le_mul_right h2 _
        _ = W.valuation (ζ' l - ζ l) := by rw [inv_mul_cancel_left₀ hne]
    exact absurd (hc l) (not_lt.2 h3)
  ext y
  have h := hall y
  rw [hr0, zero_mul] at h
  have h0 := (Valuation.zero_iff v).1 (le_antisymm h zero_le)
  simp [h0]

/-- **Each `ζ_j` is separable over `k(ζ')`.** -/
theorem isSeparable_of_isAnalyticBound (W : ValuationSubring Ω) (hW : ringKrullDim W = 1)
    {n : ℕ} {ζ c ζ' : Fin (n + 1) → Ω} (hζ : AlgebraicIndependent k ζ)
    (hb : IsAnalyticBound k W ζ c)
    (hL : ∀ i, ζ' i ∈ henselization W.valuation (adjoin k (Set.range ζ)))
    (hc : ∀ i, W.valuation (ζ' i - ζ i) < W.valuation (c i)) (j : Fin (n + 1)) :
    IsSeparable (adjoin k (Set.range ζ')) (ζ j) := by
  have h := isSeparable_adjoin_of_isAnalyticBound W hW hζ hb hL hc
  have hj := Algebra.IsSeparable.isSeparable (adjoin k (Set.range ζ'))
    (⟨ζ j, subset_adjoin _ _ ⟨j, rfl⟩⟩ : adjoin (adjoin k (Set.range ζ')) (Set.range ζ))
  unfold IsSeparable at hj ⊢
  rwa [← minpoly.algHom_eq (adjoin (adjoin k (Set.range ζ')) (Set.range ζ)).val
    Subtype.val_injective] at hj

omit [IsAlgClosed Ω] in
/-- Separability moves up from `F` to a larger intermediate field `M`. -/
theorem isSeparable_of_le {F M : IntermediateField k Ω} (h : F ≤ M) {x : Ω}
    (hx : IsSeparable F x) : IsSeparable M x := by
  let φ : F →+* M := (IntermediateField.inclusion h).toRingHom
  have hφ : (algebraMap M Ω).comp φ = algebraMap F Ω := RingHom.ext fun _ => rfl
  refine Polynomial.Separable.of_dvd (Polynomial.Separable.map (p := minpoly F x) hx (f := φ)) (minpoly.dvd M x ?_)
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hφ, ← Polynomial.aeval_def, minpoly.aeval]

end Main

/-- **The perturbation of generators** (Volume 9, Theorem 3.52.6 of the handbook). Let `ζ` be algebraically independent over `k`, let `W` have rank one, let `c` be an analytic bound for `ζ`, and let `ζ'_i ∈ h(k(ζ))` with `v (ζ'_i - ζ_i) < v (c_i)` for each `i`. Then `ζ'` is algebraically independent over `k`, and `h(k(ζ')) = h(k(ζ))`. So the named hypothesis `T3QuotedInputs.PerturbationOfGenerators` holds. -/
theorem perturbationOfGenerators_holds : PerturbationOfGenerators.{u} := by
  intro k Ω _ _ _ _ W hW n ζ c ζ' hζ _ hb hL hc
  refine ⟨algebraicIndependent_of_isAnalyticBound W hζ hb hc,
    le_antisymm (henselization_le_of_mem W hL) ?_⟩
  refine (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn _
    (isHenselizationIn_henselization W.valuation _).isHenselianIn ?_
  rw [adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  refine mem_henselization_of_isSeparable W hW hζ hb hL hc (fun i => ?_) j
  exact isSeparable_of_le (isHenselizationIn_henselization W.valuation _).le
    (isSeparable_of_isAnalyticBound W hW hζ hb hL hc i)

end T3PerturbGenerators

end Singularity
