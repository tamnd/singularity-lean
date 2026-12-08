/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.MonomialMax
import Singularity.Link.MonomialValuation

/-!
# One point fibres: Proposition 7.2.6

Let `R` be a regular local ring containing a field, with a regular system of parameters
`z_1, ..., z_d`, and let `α ∈ ℝ^d` with `α ≥ 0`. Proposition 7.2.6 of Volume 10 says: if
`α_1, ..., α_d` are linearly independent over `ℚ`, then every bounded ultrametric multiplicative
seminorm `|·|_w` on `R` with `|z_i|_w = e^{-α_i}` for all `i` is the monomial seminorm `|·|_α`
(`Singularity.apply_eq_monomialNorm_of_linearIndependent`), so there is only one such seminorm
(`Singularity.eq_of_linearIndependent`). Then `𝔭_α` is the maximal ideal
(`Singularity.weightPrime_eq_maximalIdeal_of_linearIndependent`), and `|·|_w` has centre `m`
(`Singularity.apply_lt_one_iff_of_linearIndependent`).

The proof is that of the book. Write `f = ∑ c_β z^β` in `R̂ = K[[z]]` and let `s` be the least
weight of a monomial of `f`. Distinct exponents have distinct weights
(`Singularity.exponentWeight_injective`), so exactly one monomial `z^{β_0}` of `f` has weight `s`.
Lift `c_{β_0}` to `u ∈ R` (`Singularity.exists_constantCoeff_eq`); it is a unit. Then
`h = f - u z^{β_0}` has only monomials of weight greater than `s`, so
`|h|_w ≤ |h|_α < e^{-s} = |u z^{β_0}|_w` by Proposition 7.2.5, and the strict ultrametric equality
gives `|f|_w = e^{-s} = |f|_α`.

The file also states Proposition 7.2.5 with `|f|_α` computed in `S = R_{𝔭_α}`, as in the book,
where some weights may vanish (`Singularity.apply_le_monomialNorm_algebraMap`). It follows from
`Singularity.apply_le_monomialNorm` and `I_t ∩ R = I_t^R` (`Singularity.monomialNorm_algebraMap`).
-/

open IsLocalRing MvPowerSeries

namespace Singularity

variable {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  {z : ι → R} {α : ι → ℝ}

/-- **Proposition 7.2.5** of Volume 10 (maximality of monomial points) with `|f|_α` computed in
`S = R_{𝔭_α}`, as in the book. The weights may vanish. -/
theorem apply_le_monomialNorm_algebraMap (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z)
    [(weightPrime z α).IsPrime] (v : MulRingSeminorm R) (hna : IsNonarchimedean v)
    (hb : ∀ f, v f ≤ 1) (hz : ∀ i, v (z i) ≤ Real.exp (-α i)) (f : R) :
    v f ≤ monomialNorm (algebraMap R (Localization.AtPrime (weightPrime z α)) ∘ z) α
      (algebraMap R (Localization.AtPrime (weightPrime z α)) f) := by
  obtain ⟨φ, hφ⟩ := hexp
  rw [monomialNorm_algebraMap hα φ hφ]
  exact apply_le_monomialNorm v hna hb hz f

/-- If the weights `α_i` are linearly independent over `ℚ`, distinct exponents have distinct
weights. -/
theorem exponentWeight_injective (hlin : LinearIndependent ℚ α) :
    Function.Injective fun β : ι → ℕ => exponentWeight α β := by
  intro β γ h
  have h' := Fintype.linearIndependent_iff.1 hlin (fun i => (β i : ℚ) - γ i) (by
    simp only [exponentWeight] at h
    simp only [Rat.smul_def, Rat.cast_sub, Rat.cast_natCast, sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    simpa only [mul_comm] using h)
  funext i
  have hi := h' i
  rw [sub_eq_zero] at hi
  exact_mod_cast hi

omit [Fintype ι] in
/-- Weights that are `≥ 0` and linearly independent over `ℚ` are positive. -/
theorem pos_of_linearIndependent (hα : 0 ≤ α) (hlin : LinearIndependent ℚ α) (i : ι) :
    0 < α i :=
  (hα i).lt_of_ne (hlin.ne_zero i).symm

omit [Fintype ι] [IsNoetherianRing R] in
/-- Proposition 7.2.6 of Volume 10: if the weights are linearly independent over `ℚ`, then
`𝔭_α = m`. -/
theorem weightPrime_eq_maximalIdeal_of_linearIndependent (hα : 0 ≤ α)
    (hlin : LinearIndependent ℚ α) (hspan : Ideal.span (Set.range z) = maximalIdeal R) :
    weightPrime z α = maximalIdeal R := by
  have h : {i | 0 < α i} = Set.univ :=
    Set.eq_univ_of_forall fun i => pos_of_linearIndependent hα hlin i
  rw [weightPrime, h, Set.image_univ, hspan]

omit [Fintype ι] in
/-- Every element of the residue field of `R̂ = K[[X]]` lifts to `R`: for each `c ∈ K` there is
`u ∈ R` whose expansion has constant coefficient `c`. This holds because `R → R̂` induces a
bijection of residue fields. -/
theorem exists_constantCoeff_eq {K : Type*} [Field K]
    (φ : MvPowerSeries ι K ≃+* AdicCompletion (maximalIdeal R) R) (c : K) :
    ∃ u : R, constantCoeff (φ.symm (algebraMap R (AdicCompletion (maximalIdeal R) R) u)) = c := by
  obtain ⟨y, hy⟩ := (Algebra.adicCompletion_isLocalRing R).2.2.1.2 (residue _ (φ (C c)))
  obtain ⟨u, rfl⟩ := residue_surjective y
  refine ⟨u, ?_⟩
  rw [ResidueField.map_residue, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal,
    mem_nonunits_iff, ← isUnit_map_iff φ.symm, map_sub, RingEquiv.symm_apply_apply,
    MvPowerSeries.isUnit_iff_constantCoeff, map_sub, constantCoeff_C, isUnit_iff_ne_zero,
    not_not, sub_eq_zero] at hy
  exact hy

/-- **Proposition 7.2.6** of Volume 10 (one point fibres): if `α_1, ..., α_d` are linearly
independent over `ℚ`, then a bounded ultrametric multiplicative seminorm `|·|_w` on `R` with
`|z_i|_w = e^{-α_i}` for all `i` is the monomial seminorm: `|f|_w = |f|_α` for every `f ∈ R`. -/
theorem apply_eq_monomialNorm_of_linearIndependent (hα : 0 ≤ α) (hlin : LinearIndependent ℚ α)
    (hexp : HasPowerSeriesExpansion z) (v : MulRingSeminorm R) (hna : IsNonarchimedean v)
    (hb : ∀ f, v f ≤ 1) (hz : ∀ i, v (z i) = Real.exp (-α i)) (f : R) :
    v f = monomialNorm z α f := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [map_zero, monomialNorm_zero]
  obtain ⟨φ, hφ⟩ := hexp
  have hX : ∀ i, φ.symm (algebraMap R (AdicCompletion (maximalIdeal R) R) (z i)) = X i :=
    fun i => by rw [← hφ i, RingEquiv.symm_apply_apply]
  obtain ⟨s, hs⟩ := exists_isMinWeight_of_ne_zero hα φ hf
  have hfs : monomialNorm z α f = Real.exp (-s) :=
    monomialNorm_eq_exp (hs.nonneg hα) (mem_monomialIdeal_iff_le hα φ hφ hs)
  obtain ⟨⟨β₀, hβ₀, hβ₀s⟩, hmin⟩ := hs
  obtain ⟨u, hu⟩ := exists_constantCoeff_eq φ
    (coeff β₀ (φ.symm (algebraMap R (AdicCompletion (maximalIdeal R) R) f)))
  -- `u` lifts the coefficient of `z^{β₀}`, which is nonzero, so `u` is a unit.
  have hunit : IsUnit u := by
    have h1 : IsUnit (φ.symm (algebraMap R (AdicCompletion (maximalIdeal R) R) u)) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, hu, isUnit_iff_ne_zero]
      exact hβ₀
    exact (isUnit_map_iff (algebraMap R (AdicCompletion (maximalIdeal R) R)) u).1
      ((isUnit_map_iff φ.symm _).1 h1)
  -- The value of the leading term `u z^{β₀}` is `e^{-s}`.
  have hvg : v (u * ∏ i, z i ^ β₀ i) = Real.exp (-s) := by
    have hvu : v u = 1 := by
      obtain ⟨w, rfl⟩ := hunit
      have h1 : v (w : R) * v (↑w⁻¹ : R) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
      have h2 := mul_le_of_le_one_right (apply_nonneg v (w : R)) (hb ↑w⁻¹)
      exact le_antisymm (hb _) (by linarith)
    rw [map_mul, hvu, one_mul, map_prod]
    simp only [map_pow, hz]
    rw [← hβ₀s, exponentWeight, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  -- The rest `h = f - u z^{β₀}` has only monomials of weight greater than `s`.
  have hH : φ.symm (algebraMap R (AdicCompletion (maximalIdeal R) R)
      (f - u * ∏ i, z i ^ β₀ i)) =
      φ.symm (algebraMap R (AdicCompletion (maximalIdeal R) R) f) -
        φ.symm (algebraMap R (AdicCompletion (maximalIdeal R) R) u) * monomial β₀ 1 := by
    rw [map_sub, map_sub, map_mul, map_mul, map_prod, map_prod]
    simp only [map_pow, hX]
    rw [prod_X_pow_eq_monomial]
  have hlt : v (f - u * ∏ i, z i ^ β₀ i) < Real.exp (-s) := by
    rcases eq_or_ne (f - u * ∏ i, z i ^ β₀ i) 0 with h0 | h0
    · rw [h0, map_zero]
      exact Real.exp_pos _
    obtain ⟨m, hm⟩ := exists_isMinWeight_of_ne_zero hα φ h0
    have hsm : s < m := by
      obtain ⟨⟨γ, hγ, rfl⟩, -⟩ := hm
      rw [hH, map_sub, coeff_mul_monomial, mul_one] at hγ
      by_contra hle
      rw [not_lt] at hle
      have hge : s ≤ exponentWeight α γ := by
        by_cases hβγ : β₀ ≤ γ
        · rw [← hβ₀s]
          exact exponentWeight_mono hα fun i => Finsupp.le_def.1 hβγ i
        · rw [ite_eq_right hβγ, sub_zero] at hγ
          exact hmin γ hγ
      have hγβ : γ = β₀ :=
        DFunLike.coe_injective (exponentWeight_injective hlin
          ((le_antisymm hle hge).trans hβ₀s.symm))
      rw [hγβ, ite_eq_left le_rfl, tsub_self, coeff_zero_eq_constantCoeff_apply, hu, sub_self] at hγ
      exact hγ rfl
    have h1 := apply_le_monomialNorm v hna hb (fun i => (hz i).le) (f - u * ∏ i, z i ^ β₀ i)
    rw [monomialNorm_eq_exp (hm.nonneg hα) (mem_monomialIdeal_iff_le hα φ hφ hm)] at h1
    exact h1.trans_lt (Real.exp_lt_exp.2 (neg_lt_neg hsm))
  -- The strict ultrametric equality.
  have he : f = u * ∏ i, z i ^ β₀ i + (f - u * ∏ i, z i ^ β₀ i) := by ring
  rw [hfs, he, hna.add_eq_left_of_lt (fun x => map_neg_eq_map v x) (hlt.trans_eq hvg.symm), hvg]

/-- **Proposition 7.2.6** of Volume 10: if `α_1, ..., α_d` are linearly independent over `ℚ`, the
monomial point is the only bounded ultrametric multiplicative seminorm on `R` with
`|z_i| = e^{-α_i}` for all `i`. -/
theorem eq_of_linearIndependent (hα : 0 ≤ α) (hlin : LinearIndependent ℚ α)
    (hexp : HasPowerSeriesExpansion z) {v w : MulRingSeminorm R} (hnav : IsNonarchimedean v)
    (hnaw : IsNonarchimedean w) (hbv : ∀ f, v f ≤ 1) (hbw : ∀ f, w f ≤ 1)
    (hzv : ∀ i, v (z i) = Real.exp (-α i)) (hzw : ∀ i, w (z i) = Real.exp (-α i)) : v = w := by
  ext f
  rw [apply_eq_monomialNorm_of_linearIndependent hα hlin hexp v hnav hbv hzv,
    apply_eq_monomialNorm_of_linearIndependent hα hlin hexp w hnaw hbw hzw]

/-- **Proposition 7.2.6** of Volume 10: if `α_1, ..., α_d` are linearly independent over `ℚ`, a
bounded ultrametric multiplicative seminorm with `|z_i| = e^{-α_i}` for all `i` has centre `m`:
`|f| < 1` exactly for `f ∈ m`. -/
theorem apply_lt_one_iff_of_linearIndependent (hα : 0 ≤ α) (hlin : LinearIndependent ℚ α)
    (hexp : HasPowerSeriesExpansion z) (hspan : Ideal.span (Set.range z) = maximalIdeal R)
    (v : MulRingSeminorm R) (hna : IsNonarchimedean v) (hb : ∀ f, v f ≤ 1)
    (hz : ∀ i, v (z i) = Real.exp (-α i)) (f : R) : v f < 1 ↔ f ∈ maximalIdeal R := by
  rw [apply_eq_monomialNorm_of_linearIndependent hα hlin hexp v hna hb hz f,
    monomialNorm_lt_one_iff_of_hasPowerSeriesExpansion hα hexp,
    weightPrime_eq_maximalIdeal_of_linearIndependent hα hlin hspan]

end Singularity
