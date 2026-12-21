/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Polydisc.CoeffBound
import Singularity.Flows.Proof.Polydisc.NormSeries
import Singularity.Flows.Proof.Tate.PolyDivision

/-!
# One step of the division by a distinguished series

For the leaf route of Statement F (issue #1434, item R-W), let `E` be an ultrametric normed field
and `H` a series in one variable over `E` that is distinguished of degree `D` with tail bound `θ`:
it is restricted, its coefficients have norm at most `1`, its constant term has norm less than `1`,
its coefficient of `X^D` is `1` and its later coefficients have norm at most `θ`. Every restricted
`f` with coefficients of norm at most `M` is then `∑_{i < D} P_i(H) X^i` up to an error with
coefficients of norm at most `θ M`, for polynomials `P_i` whose coefficients have norm at most
`M`. Repeating this step gives the division of `f` by `H` with geometric convergence.

## Main definitions

* `Singularity.Tate.IsDistinguished`: distinguished series of degree `D` with tail bound `θ`.
* `Singularity.Tate.truncPoly`: the polynomial made of the first `N` coefficients of a series.

## Main results

* `Singularity.Tate.coeff_aeval_X_zero`: a polynomial evaluated at `X` has the same coefficients.
* `Singularity.Tate.IsDistinguished.monic_truncPoly`: the truncation `g` of `H` after `X^D` is monic
  of degree `D`.
* `Singularity.Tate.norm_coeff_aeval_sub_aeval_le`: `|P(G) - P(H)| ≤ θ M` when `G`, `H` have
  coefficients of norm at most `1` and `|G - H| ≤ θ`.
* `Singularity.Tate.IsDistinguished.exists_sum_aeval_sub_le`: the division step.

## Proof

Choose `N` with `|a_n| ≤ θ M` for the coefficients `a_n` of `f` with `n ≥ N`, and let `Q` be the
truncation of `f` below `X^N`. Divide `Q` by the monic truncation `g` of `H`
(`Singularity.Tate.exists_sum_comp_mul_X_pow_norm_le`): `Q = ∑_{i < D} P_i(g) X^i`. Then
`f - ∑ P_i(H) X^i = (f - Q) + ∑ (P_i(g) - P_i(H)) X^i`. The first term has coefficients of norm at
most `θ M` by the choice of `N`. For the second, `g^n - H^n = (g - H) ∑ g^k H^(n-1-k)` has
coefficients of norm at most `θ`, because `g - H` consists of the coefficients of `H` after `X^D`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open MvPowerSeries
open scoped Polynomial

namespace Singularity.Tate

open Polydisc

variable {E : Type*} [NormedField E] [IsUltrametricDist E]

/-- A series `H` in one variable is **distinguished of degree `D` with tail bound `θ`** when it is
restricted, its coefficients have norm at most `1`, its constant term has norm less than `1`, its
coefficient of `X^D` is `1`, and its coefficients of `X^n` with `n > D` have norm at most `θ`. -/
structure IsDistinguished (H : MvPowerSeries (Fin 1) E) (D : ℕ) (θ : ℝ) : Prop where
  restricted : IsRestrictedSeries H
  norm_coeff_le_one : ∀ u, ‖coeff u H‖ ≤ 1
  norm_constantCoeff_lt : ‖constantCoeff H‖ < 1
  coeff_single_eq_one : coeff (Finsupp.single 0 D) H = 1
  norm_coeff_le : ∀ u : Fin 1 →₀ ℕ, D < u 0 → ‖coeff u H‖ ≤ θ

omit [IsUltrametricDist E] in
/-- An exponent in one variable is the single exponent of its value. -/
theorem single_zero_apply (u : Fin 1 →₀ ℕ) : Finsupp.single 0 (u 0) = u :=
  (Finsupp.unique_single u).symm

omit [IsUltrametricDist E] in
/-- A polynomial evaluated at the variable `X 0` has the coefficients of the polynomial. -/
theorem coeff_aeval_X_zero (P : E[X]) (u : Fin 1 →₀ ℕ) :
    coeff u (Polynomial.aeval (X 0 : MvPowerSeries (Fin 1) E) P) = P.coeff (u 0) := by
  classical
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.coeff_add]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, coeff_C_mul, coeff_X_pow, Polynomial.coeff_monomial]
    have hu : u = Finsupp.single 0 n ↔ n = u 0 :=
      ⟨fun h => by rw [h, Finsupp.single_eq_same], fun h => by rw [h, single_zero_apply]⟩
    split_ifs with h1 h2 h2
    · exact mul_one a
    · exact absurd (hu.1 h1) h2
    · exact absurd (hu.2 h2) h1
    · exact mul_zero a

/-- The polynomial `∑_{n < N} a_n X^n` made of the first `N` coefficients `a_n` of a series. -/
noncomputable def truncPoly (N : ℕ) (f : MvPowerSeries (Fin 1) E) : E[X] :=
  ∑ n ∈ Finset.range N, Polynomial.monomial n (coeff (Finsupp.single 0 n) f)

omit [IsUltrametricDist E] in
theorem coeff_truncPoly (N : ℕ) (f : MvPowerSeries (Fin 1) E) (n : ℕ) :
    (truncPoly N f).coeff n = if n < N then coeff (Finsupp.single 0 n) f else 0 := by
  classical
  simp [truncPoly, Polynomial.coeff_monomial]

omit [IsUltrametricDist E] in
theorem coeff_aeval_truncPoly (N : ℕ) (f : MvPowerSeries (Fin 1) E) (u : Fin 1 →₀ ℕ) :
    coeff u (Polynomial.aeval (X 0 : MvPowerSeries (Fin 1) E) (truncPoly N f)) =
      if u 0 < N then coeff u f else 0 := by
  rw [coeff_aeval_X_zero, coeff_truncPoly, single_zero_apply]

omit [IsUltrametricDist E] in
theorem norm_coeff_truncPoly_le {N : ℕ} {f : MvPowerSeries (Fin 1) E} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ u, ‖coeff u f‖ ≤ M) (n : ℕ) : ‖(truncPoly N f).coeff n‖ ≤ M := by
  rw [coeff_truncPoly]
  split_ifs
  · exact hf _
  · simpa using hM

namespace IsDistinguished

variable {H : MvPowerSeries (Fin 1) E} {D : ℕ} {θ : ℝ}

omit [IsUltrametricDist E] in
theorem nonneg (hH : IsDistinguished H D θ) : 0 ≤ θ :=
  (norm_nonneg _).trans (hH.norm_coeff_le (Finsupp.single 0 (D + 1)) (by simp))

omit [IsUltrametricDist E] in
theorem pos_degree (hH : IsDistinguished H D θ) : 0 < D := by
  refine Nat.pos_of_ne_zero fun hD => ?_
  have h := hH.coeff_single_eq_one
  rw [hD, Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply] at h
  have h1 := hH.norm_constantCoeff_lt
  rw [h, norm_one] at h1
  exact lt_irrefl 1 h1

omit [IsUltrametricDist E] in
theorem natDegree_truncPoly (hH : IsDistinguished H D θ) : (truncPoly (D + 1) H).natDegree = D := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_) ?_
  · rw [coeff_truncPoly, ite_eq_right (by omega)]
  · rw [coeff_truncPoly, ite_eq_left (by omega), hH.coeff_single_eq_one]
    exact one_ne_zero

omit [IsUltrametricDist E] in
/-- The truncation of `H` after `X^D` is monic of degree `D`. -/
theorem monic_truncPoly (hH : IsDistinguished H D θ) : (truncPoly (D + 1) H).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hH.natDegree_truncPoly, coeff_truncPoly,
    ite_eq_left (by omega), hH.coeff_single_eq_one]

omit [IsUltrametricDist E] in
theorem norm_coeff_aeval_truncPoly_sub_le (hH : IsDistinguished H D θ) (u : Fin 1 →₀ ℕ) :
    ‖coeff u (Polynomial.aeval (X 0) (truncPoly (D + 1) H) - H)‖ ≤ θ := by
  rw [map_sub, coeff_aeval_truncPoly]
  split_ifs with h
  · rw [sub_self, norm_zero]; exact hH.nonneg
  · rw [zero_sub, norm_neg]; exact hH.norm_coeff_le u (by omega)

end IsDistinguished

/-- If `G` and `H` have coefficients of norm at most `1` and `G - H` has coefficients of norm at
most `θ`, then `P(G) - P(H)` has coefficients of norm at most `θ M` for every polynomial `P` whose
coefficients have norm at most `M`. -/
theorem norm_coeff_aeval_sub_aeval_le {σ : Type*} {G H : MvPowerSeries σ E} {θ M : ℝ}
    (hθ : 0 ≤ θ) (hM : 0 ≤ M) (hG : ∀ u, ‖coeff u G‖ ≤ 1) (hH : ∀ u, ‖coeff u H‖ ≤ 1)
    (hGH : ∀ u, ‖coeff u (G - H)‖ ≤ θ) {P : E[X]} (hP : ∀ n, ‖P.coeff n‖ ≤ M) (u : σ →₀ ℕ) :
    ‖coeff u (Polynomial.aeval G P - Polynomial.aeval H P)‖ ≤ θ * M := by
  have hG' := isCoeffBoundedPow_zero_iff (ρ := 1).2 hG
  have hH' := isCoeffBoundedPow_zero_iff (ρ := 1).2 hH
  have hpow : ∀ n, IsCoeffBoundedPow 1 θ 0 (G ^ n - H ^ n) := fun n => by
    rw [← geom_sum₂_mul]
    have hs : IsCoeffBoundedPow 1 1 0 (∑ i ∈ Finset.range n, G ^ i * H ^ (n - 1 - i)) :=
      IsCoeffBoundedPow.sum zero_le_one zero_le_one fun i _ => by
        have h1 := hG'.pow zero_le_one zero_le_one le_rfl i
        have h2 := hH'.pow zero_le_one zero_le_one le_rfl (n - 1 - i)
        simp only [one_pow, mul_zero] at h1 h2
        have h3 := h1.mul zero_le_one zero_le_one zero_le_one le_rfl h2
        rwa [one_mul, add_zero] at h3
    have h4 := hs.mul zero_le_one hθ zero_le_one le_rfl (isCoeffBoundedPow_zero_iff.2 hGH)
    rwa [one_mul, add_zero] at h4
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  refine isCoeffBoundedPow_zero_iff.1 (IsCoeffBoundedPow.sum (by positivity) zero_le_one
    fun n _ v => ?_) u
  rw [MvPowerSeries.coeff_smul, norm_mul, mul_comm θ M, one_pow, mul_one]
  exact mul_le_mul (hP n) (by simpa using hpow n v) (norm_nonneg _) hM

namespace IsDistinguished

variable {H : MvPowerSeries (Fin 1) E} {D : ℕ} {θ : ℝ}

/-- **One division step.** If `H` is distinguished of degree `D` with tail bound `θ > 0` and `f`
is restricted with coefficients of norm at most `M`, there are polynomials `P_i` with coefficients
of norm at most `M` such that `f - ∑_{i < D} P_i(H) X^i` has coefficients of norm at most `θ M`. -/
theorem exists_sum_aeval_sub_le (hH : IsDistinguished H D θ) (hθ : 0 < θ)
    {f : MvPowerSeries (Fin 1) E} (hf : IsRestrictedSeries f) {M : ℝ}
    (hfM : ∀ u, ‖coeff u f‖ ≤ M) :
    ∃ P : ℕ → E[X], (∀ i n, ‖(P i).coeff n‖ ≤ M) ∧
      ∀ u, ‖coeff u (f - ∑ i ∈ Finset.range D, Polynomial.aeval H (P i) * X 0 ^ i)‖ ≤ θ * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hfM 0)
  rcases hM.eq_or_lt with hM0 | hMpos
  · have hf0 : f = 0 := by ext v; simpa [← hM0] using hfM v
    exact ⟨0, fun i n => by simp [← hM0], fun u => by simp [hf0, ← hM0]⟩
  obtain ⟨S, hS⟩ := (isRestrictedSeries_iff.1 hf _ (mul_pos hθ hMpos)).exists_finset_coe
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ u : Fin 1 →₀ ℕ, N ≤ u 0 → ‖coeff u f‖ ≤ θ * M :=
    ⟨S.sup fun t => t 0 + 1, fun u hu => by
      by_contra h
      have hmem : u ∈ S := by rw [← Finset.mem_coe, hS]; exact (not_le.1 h).le
      have h2 : u 0 + 1 ≤ S.sup fun t : Fin 1 →₀ ℕ => t 0 + 1 :=
        Finset.le_sup (f := fun t : Fin 1 →₀ ℕ => t 0 + 1) hmem
      omega⟩
  have hg1 : ∀ n, ‖(truncPoly (D + 1) H).coeff n‖ ≤ 1 :=
    norm_coeff_truncPoly_le zero_le_one hH.norm_coeff_le_one
  have hdeg := hH.natDegree_truncPoly
  obtain ⟨P, hPQ, hPM⟩ := exists_sum_comp_mul_X_pow_norm_le hH.monic_truncPoly hg1
    (by rw [hdeg]; exact hH.pos_degree) hM (truncPoly N f) (norm_coeff_truncPoly_le hM hfM)
  refine ⟨P, hPM, fun u => ?_⟩
  set G := Polynomial.aeval (X 0 : MvPowerSeries (Fin 1) E) (truncPoly (D + 1) H) with hG
  have hQ := congrArg (Polynomial.aeval (X 0 : MvPowerSeries (Fin 1) E)) hPQ
  rw [map_sum, hdeg] at hQ
  simp only [map_mul, map_pow, Polynomial.aeval_comp, Polynomial.aeval_X, ← hG] at hQ
  have key : f - ∑ i ∈ Finset.range D, Polynomial.aeval H (P i) * X 0 ^ i =
      (f - Polynomial.aeval (X 0) (truncPoly N f)) +
        ∑ i ∈ Finset.range D, (Polynomial.aeval G (P i) - Polynomial.aeval H (P i)) * X 0 ^ i := by
    rw [hQ]
    simp only [sub_mul, Finset.sum_sub_distrib]
    abel
  have hGc : ∀ v, ‖coeff v G‖ ≤ 1 := fun v => by
    rw [hG, coeff_aeval_X_zero]; exact hg1 _
  have hX : ∀ i, IsCoeffBoundedPow (1 : ℝ) 1 0 (X 0 ^ i : MvPowerSeries (Fin 1) E) := fun i =>
    isCoeffBoundedPow_zero_iff.2 fun v => by
      classical
      rw [coeff_X_pow]; split_ifs <;> simp
  have hθM : 0 ≤ θ * M := by positivity
  have h1 : IsCoeffBoundedPow (1 : ℝ) (θ * M) 0 (f - Polynomial.aeval (X 0) (truncPoly N f)) :=
    isCoeffBoundedPow_zero_iff.2 fun v => by
      rw [map_sub, coeff_aeval_truncPoly]
      split_ifs with h
      · rw [sub_self, norm_zero]; exact hθM
      · rw [sub_zero]; exact hN v (by omega)
  have h2 : IsCoeffBoundedPow (1 : ℝ) (θ * M) 0 (∑ i ∈ Finset.range D,
      (Polynomial.aeval G (P i) - Polynomial.aeval H (P i)) * X 0 ^ i) :=
    IsCoeffBoundedPow.sum hθM zero_le_one fun i _ => by
      simpa using (isCoeffBoundedPow_zero_iff.2 fun v => norm_coeff_aeval_sub_aeval_le hH.nonneg hM
        hGc hH.norm_coeff_le_one hH.norm_coeff_aeval_truncPoly_sub_le (hPM i) v).mul hθM
        zero_le_one zero_le_one le_rfl (hX i)
  rw [key]
  simpa using h1.add h2 u

end IsDistinguished

end Singularity.Tate
