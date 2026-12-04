/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3DistanceBound

/-!
# The substitution keeps the values of polynomials

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B3 of the proof tree. It proves Lemma 3.52.5, part 3, of Volume 9 of the handbook in the form that Theorem 3.52.6 (the perturbation of generators) uses, and with it the first claim of Theorem 3.52.6: the perturbed family `ζ'` is algebraically independent over `k`.

## Main results

* `Singularity.T3PerturbIndependent.taylor_apply_aeval`: if `T : E → E[[Z]]` is a homomorphism of `k`-algebras with `T(ζ_i) = ζ_i + Z_i`, then `T(P(ζ)) = P(ζ + Z)` for each polynomial `P` over `k`. So the coefficient of `Z ^ α` in `T(P(ζ))` is `(∂^[α] P)(ζ)`.
* `Singularity.T3PerturbIndependent.valuation_aeval_add_eq`: Lemma 3.52.5, part 3, on the polynomials. Let `c` be an analytic bound for `ζ` (`T3QuotedInputs.IsAnalyticBound`), and let `v (z_i) < v (c_i)` for each `i`. Then `v (P(ζ + z)) = v (P(ζ))` for each polynomial `P` with `P(ζ) ≠ 0`.
* `Singularity.T3PerturbIndependent.algebraicIndependent_of_isAnalyticBound`: the first claim of Theorem 3.52.6. If `v (ζ'_i - ζ_i) < v (c_i)` for each `i`, then `ζ'` is algebraically independent over `k`.
* `Singularity.T3PerturbIndependent.henselization_le_of_mem`: if each `ζ'_i` lies in `h(k(ζ))`, then `h(k(ζ')) ≤ h(k(ζ))`. This is the inclusion `M ⊆ L` of the proof of Theorem 3.52.6.

## The proof

The map `P ↦ T(P(ζ))` and the map `P ↦ P(ζ + Z)` are homomorphisms of `k`-algebras on the polynomials, and they agree on the variables. So they are equal, and `T3DistanceBound.coeff_aeval_shift` gives the coefficients. Let `z ∈ Ω ^ (n + 1)` with `v (z_i) < v (c_i)`. Then `P(ζ + z) = Σ_α (∂^[α] P)(ζ) z ^ α`, a finite sum. The term of `α = 0` is `P(ζ)`. For `α ≠ 0` the analytic bound gives `v ((∂^[α] P)(ζ)) * Π_i v (c_i) ^ α_i ≤ v (P(ζ))`, and `Π_i v (z_i) ^ α_i < Π_i v (c_i) ^ α_i`. So each other term has a value less than `v (P(ζ))`, and `v (P(ζ + z)) = v (P(ζ))`. If `P ≠ 0`, then `P(ζ) ≠ 0`, because `ζ` is algebraically independent. So `P(ζ') ≠ 0` with `z = ζ' - ζ`.

This is the proof of Lemma 3.52.5, part 3, of the handbook, read on the polynomials. It uses the bound only on `E = k(ζ)`, and it needs no completion and no bound on the henselization `L`. The elements `z_i` can lie anywhere in `Ω`.

## The scope

* The second claim of Theorem 3.52.6, `h(k(ζ')) = h(k(ζ))`, is not proved here. The proof of the handbook needs the bound on the henselization `L` (Lemma 3.52.4, through the completion of `E`), the derivations `∂^[e_j]` on `L` and the Newton iteration of Step 1. So `T3QuotedInputs.PerturbationOfGenerators` stays a named hypothesis.
* The valuation ring `W` can have any rank here. The rank one hypothesis of Theorem 3.52.6 is not used for the first claim.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Section 3.52: Definition 3.52.3, Lemma 3.52.5 and Theorem 3.52.6.
-/

open MvPolynomial IntermediateField

namespace Singularity

namespace T3PerturbIndependent

open T3DistanceBound T3QuotedInputs

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- **The Taylor map on the polynomials in `ζ`.** If `T : E → E[[Z]]` is a homomorphism of `k`-algebras with `T(ζ_i) = ζ_i + Z_i`, then `T(P(ζ)) = P(ζ + Z)`, the series `taylorPoly ζ P`. -/
theorem taylor_apply_aeval {σ : Type*} [Fintype σ] [DecidableEq σ] {ζ : σ → Ω}
    (T : adjoin k (Set.range ζ) →ₐ[k] MvPowerSeries σ (adjoin k (Set.range ζ)))
    (hT : ∀ i, T (gen k ζ i) = MvPowerSeries.C (gen k ζ i) + MvPowerSeries.X i)
    (P : MvPolynomial σ k) : T (aeval (gen k ζ) P) = taylorPoly ζ P := by
  have h : T.comp (aeval (gen k ζ)) = taylorPoly ζ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, aeval_X, hT]
    simp [taylorPoly]
  exact DFunLike.congr_fun h P

/-- **The coefficients of the Taylor map on the polynomials in `ζ`.** The coefficient of `Z ^ α` in `T(P(ζ))` is `(∂^[α] P)(ζ)`. -/
theorem coeff_taylor_apply_aeval {σ : Type*} [Fintype σ] [DecidableEq σ] {ζ : σ → Ω}
    (T : adjoin k (Set.range ζ) →ₐ[k] MvPowerSeries σ (adjoin k (Set.range ζ)))
    (hT : ∀ i, T (gen k ζ i) = MvPowerSeries.C (gen k ζ i) + MvPowerSeries.X i)
    (P : MvPolynomial σ k) (α : σ →₀ ℕ) :
    ((MvPowerSeries.coeff α (T (aeval (gen k ζ) P)) : adjoin k (Set.range ζ)) : Ω) =
      aeval ζ (hasse α P) := by
  rw [taylor_apply_aeval T hT, coeff_taylorPoly, coe_aeval_gen]

/-- **The finite Taylor expansion.** `P(s + z) = Σ_α (∂^[α] P)(s) z ^ α`, a finite sum over the support of `P(s + Z)`. -/
theorem aeval_add_eq_sum {σ : Type*} [Fintype σ] [DecidableEq σ] (s z : σ → Ω)
    (P : MvPolynomial σ k) :
    aeval (fun i => s i + z i) P =
      ∑ α ∈ (aeval (fun i => C (s i) + X i) P : MvPolynomial σ Ω).support,
        aeval s (hasse α P) * ∏ i, z i ^ α i := by
  have h : ((aeval z).restrictScalars k).comp
      (aeval (fun i => C (s i) + X i) : MvPolynomial σ k →ₐ[k] MvPolynomial σ Ω) =
      aeval (fun i => s i + z i) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp
  rw [← DFunLike.congr_fun h P, AlgHom.comp_apply, AlgHom.restrictScalars_apply]
  change MvPolynomial.eval z _ = _
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [coeff_aeval_shift]

/-- A strict bound for the monomials of positive degree. If `v (z_i) < v (c_i)` for each `i` and `α ≠ 0`, then `Π_i v (z_i) ^ α_i < Π_i v (c_i) ^ α_i`. -/
theorem prod_valuation_pow_lt {n : ℕ} (W : ValuationSubring Ω) {c z : Fin (n + 1) → Ω}
    (hz : ∀ i, W.valuation (z i) < W.valuation (c i)) {α : Fin (n + 1) →₀ ℕ} (hα : α ≠ 0) :
    ∏ i, W.valuation (z i) ^ α i < ∏ i, W.valuation (c i) ^ α i := by
  obtain ⟨j, hj⟩ : ∃ j, α j ≠ 0 := by
    by_contra h
    push Not at h
    exact hα (Finsupp.ext h)
  have hc0 : ∀ i, W.valuation (c i) ≠ 0 := fun i => ne_of_gt (lt_of_le_of_lt zero_le (hz i))
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun i => W.valuation (c i) ^ α i) (Finset.mem_univ j)]
  have hB : ∏ i ∈ Finset.univ.erase j, W.valuation (c i) ^ α i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hc0 i)
  have hA : ∏ i ∈ Finset.univ.erase j, W.valuation (z i) ^ α i ≤
      ∏ i ∈ Finset.univ.erase j, W.valuation (c i) ^ α i :=
    Finset.prod_le_prod fun i _ => pow_le_pow_left₀ zero_le (hz i).le _
  calc W.valuation (z j) ^ α j * ∏ i ∈ Finset.univ.erase j, W.valuation (z i) ^ α i
      ≤ W.valuation (z j) ^ α j * ∏ i ∈ Finset.univ.erase j, W.valuation (c i) ^ α i :=
        mul_le_mul_right hA _
    _ < W.valuation (c j) ^ α j * ∏ i ∈ Finset.univ.erase j, W.valuation (c i) ^ α i :=
        (mul_lt_mul_iff_of_pos_right (zero_lt_iff.2 hB)).2
          (pow_lt_pow_left₀ (hz j) zero_le hj)

/-- **The substitution keeps the values of polynomials** (Volume 9, Lemma 3.52.5, part 3, of the handbook, on the polynomials). Let `c` be an analytic bound for `ζ`, and let `v (z_i) < v (c_i)` for each `i`. Then `v (P(ζ + z)) = v (P(ζ))` for each polynomial `P` over `k` with `P(ζ) ≠ 0`. -/
theorem valuation_aeval_add_eq {n : ℕ} (W : ValuationSubring Ω) {ζ c z : Fin (n + 1) → Ω}
    (hb : IsAnalyticBound k W ζ c) (hz : ∀ i, W.valuation (z i) < W.valuation (c i))
    (P : MvPolynomial (Fin (n + 1)) k) (hP : aeval ζ P ≠ 0) :
    W.valuation (aeval (fun i => ζ i + z i) P) = W.valuation (aeval ζ P) := by
  classical
  obtain ⟨T, hT, hbd⟩ := hb
  set Q : MvPolynomial (Fin (n + 1)) Ω := aeval (fun i => C (ζ i) + X i) P
  have hQ0 : (0 : Fin (n + 1) →₀ ℕ) ∈ Q.support := by
    rw [MvPolynomial.mem_support_iff, coeff_aeval_shift, hasse_zero]
    exact hP
  have hv0 : W.valuation (aeval ζ P) ≠ 0 := (Valuation.ne_zero_iff _).2 hP
  rw [aeval_add_eq_sum, ← Finset.add_sum_erase _ _ hQ0, hasse_zero]
  simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
  refine Valuation.map_add_eq_of_lt_left _ (Valuation.map_sum_lt _ hv0 fun α hα => ?_)
  have hα0 : α ≠ 0 := Finset.ne_of_mem_erase hα
  have hg := hbd (aeval (gen k ζ) P) α
  rw [coeff_taylor_apply_aeval T hT, coe_aeval_gen] at hg
  rw [map_mul, map_prod]
  simp only [map_pow]
  rcases eq_or_ne (W.valuation (aeval ζ (hasse α P))) 0 with h0 | h0
  · rw [h0, zero_mul]
    exact zero_lt_iff.2 hv0
  calc W.valuation (aeval ζ (hasse α P)) * ∏ i, W.valuation (z i) ^ α i
      < W.valuation (aeval ζ (hasse α P)) * ∏ i, W.valuation (c i) ^ α i :=
        (mul_lt_mul_iff_of_pos_left (zero_lt_iff.2 h0)).2 (prod_valuation_pow_lt W hz hα0)
    _ ≤ W.valuation (aeval ζ P) := hg

/-- **The perturbed family is algebraically independent** (Volume 9, Theorem 3.52.6, the first claim, of the handbook, with Lemma 3.52.5, part 3). Let `ζ` be algebraically independent over `k`, let `c` be an analytic bound for `ζ`, and let `v (ζ'_i - ζ_i) < v (c_i)` for each `i`. Then `ζ'` is algebraically independent over `k`. -/
theorem algebraicIndependent_of_isAnalyticBound {n : ℕ} (W : ValuationSubring Ω)
    {ζ c ζ' : Fin (n + 1) → Ω} (hζ : AlgebraicIndependent k ζ) (hb : IsAnalyticBound k W ζ c)
    (hc : ∀ i, W.valuation (ζ' i - ζ i) < W.valuation (c i)) : AlgebraicIndependent k ζ' := by
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hne
  have h0 : aeval ζ P ≠ 0 := fun h =>
    hne ((algebraicIndependent_iff.1 hζ) P h)
  have h1 := valuation_aeval_add_eq W hb hc P h0
  have h2 : (fun i => ζ i + (ζ' i - ζ i)) = ζ' := funext fun i => add_sub_cancel _ _
  rw [h2, hP, map_zero] at h1
  exact (Valuation.ne_zero_iff _).2 h0 h1.symm

/-- **The inclusion `M ⊆ L`** (Volume 9, the proof of Theorem 3.52.6 of the handbook). If each `ζ'_i` lies in `L = h(k(ζ))`, then `M = h(k(ζ')) ≤ L`. -/
theorem henselization_le_of_mem [IsAlgClosed Ω] {σ : Type*} (W : ValuationSubring Ω)
    {ζ ζ' : σ → Ω} (h : ∀ i, ζ' i ∈ henselization W.valuation (adjoin k (Set.range ζ))) :
    henselization W.valuation (adjoin k (Set.range ζ')) ≤
      henselization W.valuation (adjoin k (Set.range ζ)) := by
  refine (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn _
    (isHenselizationIn_henselization W.valuation _).isHenselianIn ?_
  rw [adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  exact h i

end T3PerturbIndependent

end Singularity
