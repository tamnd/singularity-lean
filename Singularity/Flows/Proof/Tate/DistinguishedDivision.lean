/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Tate.Algebra
import Singularity.Flows.Proof.Tate.DistinguishedStep

/-!
# Division by a distinguished series

For the leaf route of Statement F (issue #1434, item R-W), let `E` be a complete ultrametric normed
field and `H` a series in one variable over `E` that is distinguished of degree `D` with tail bound
`θ < 1` (`Singularity.Tate.IsDistinguished`). Every restricted series `f` whose coefficients have
norm at most `M` is then `∑_{i < D} c_i(H) X^i` for restricted series `c_i` whose coefficients have
norm at most `M`, where `c_i(H)` is the composition `Singularity.Polydisc.comp` with `H`.

## Main results

* `Singularity.Tate.coe_aeval_X_zero`, `Singularity.Tate.aeval_aeval_X_zero`: a polynomial in one
  variable seen as a multivariate polynomial, as a series and evaluated at a series.
* `Singularity.Tate.norm_coeff_sum_mul_X_pow_le`: a bound for `∑_{i < D} g_i X^i`.
* `Singularity.Tate.IsDistinguished.exists_eq_sum_comp`: the division.

## Proof

Apply the division step `Singularity.Tate.IsDistinguished.exists_sum_aeval_sub_le` again and again.
Starting from `r_0 = f`, the step gives polynomials `P_{k,i}` with coefficients of norm at most the
sup norm of `r_k`, and a new remainder `r_{k+1} = r_k - ∑_i P_{k,i}(H) X^i` whose sup norm is at
most `θ` times that of `r_k`. So `|r_k| ≤ θ^k M` and `|P_{k,i}| ≤ θ^k M`. Let `c_i` be the series
with coefficients `∑_k (P_{k,i})_n`, which converge as `θ < 1`. With `S_{K,i} = ∑_{k < K} P_{k,i}`
we have `f = r_K + ∑_i S_{K,i}(H) X^i`, and `c_i - S_{K,i}` has coefficients of norm at most
`θ^K M`, hence so has `c_i(H) - S_{K,i}(H)`. Thus `f - ∑_i c_i(H) X^i` has coefficients of norm at
most `θ^K M` for every `K`, so it is `0`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open MvPowerSeries Filter Topology
open scoped Polynomial

namespace Singularity.Tate

open Polydisc

variable {E : Type*} [NormedField E] [IsUltrametricDist E]

omit [IsUltrametricDist E] in
/-- A polynomial in one variable, seen as a polynomial in the variable `X 0`, has as series the
evaluation at the series `X 0`. -/
theorem coe_aeval_X_zero (S : E[X]) :
    ((Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) E) S : MvPolynomial (Fin 1) E) :
      MvPowerSeries (Fin 1) E) = Polynomial.aeval (X 0 : MvPowerSeries (Fin 1) E) S := by
  induction S using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, MvPolynomial.coe_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, MvPolynomial.coe_mul,
      MvPolynomial.coe_pow, MvPolynomial.coe_X, MvPolynomial.algebraMap_eq, MvPolynomial.coe_C,
      MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

omit [IsUltrametricDist E] in
/-- Evaluating at `H` the polynomial `S` in the variable `X 0` is evaluating `S` at `H`. -/
theorem aeval_aeval_X_zero (H : MvPowerSeries (Fin 1) E) (S : E[X]) :
    MvPolynomial.aeval (fun _ => H)
        (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) E) S) =
      Polynomial.aeval H S := by
  rw [← Polynomial.aeval_algHom_apply (MvPolynomial.aeval fun _ : Fin 1 => H) (MvPolynomial.X 0) S,
    MvPolynomial.aeval_X]

/-- If every `g_i` has coefficients of norm at most `B`, so has `∑_{i < D} g_i X^i`. -/
theorem norm_coeff_sum_mul_X_pow_le {g : ℕ → MvPowerSeries (Fin 1) E} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ i u, ‖coeff u (g i)‖ ≤ B) (D : ℕ) (u : Fin 1 →₀ ℕ) :
    ‖coeff u (∑ i ∈ Finset.range D, g i * X 0 ^ i)‖ ≤ B := by
  have hX : ∀ i, IsCoeffBoundedPow (1 : ℝ) 1 0 (X 0 ^ i : MvPowerSeries (Fin 1) E) := fun i =>
    isCoeffBoundedPow_zero_iff.2 fun v => by
      classical
      rw [coeff_X_pow]; split_ifs <;> simp
  refine isCoeffBoundedPow_zero_iff.1 (IsCoeffBoundedPow.sum hB zero_le_one fun i _ => ?_) u
  simpa using (isCoeffBoundedPow_zero_iff.2 (hg i)).mul hB zero_le_one zero_le_one le_rfl (hX i)

/-- A sequence bounded by `θ^k M` with `0 ≤ θ < 1` is summable, and its tail from `K` on has sum of
norm at most `θ^K M`. -/
theorem summable_and_norm_tsum_nat_add_le [CompleteSpace E] {θ M : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hM : 0 ≤ M) {a : ℕ → E} (ha : ∀ k, ‖a k‖ ≤ θ ^ k * M) :
    Summable a ∧ ∀ K, ‖∑' k, a (k + K)‖ ≤ θ ^ K * M := by
  refine ⟨NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_, fun K => ?_⟩
  · rw [Nat.cofinite_eq_atTop]
    exact squeeze_zero_norm ha (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const M)
  · refine IsUltrametricDist.norm_tsum_le_of_forall_le fun k => (ha (k + K)).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ0 hθ1.le (by omega)) hM

namespace IsDistinguished

variable [CompleteSpace E] {H : MvPowerSeries (Fin 1) E} {D : ℕ} {θ : ℝ}

/-- **Division by a distinguished series.** If `H` is distinguished of degree `D` with tail bound
`0 < θ < 1`, every restricted `f` with coefficients of norm at most `M` is `∑_{i < D} c_i(H) X^i`
for restricted series `c_i` with coefficients of norm at most `M`. -/
theorem exists_eq_sum_comp (hH : IsDistinguished H D θ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {f : MvPowerSeries (Fin 1) E} (hf : IsRestrictedSeries f) {M : ℝ}
    (hfM : ∀ u, ‖coeff u f‖ ≤ M) :
    ∃ c : ℕ → MvPowerSeries (Fin 1) E, (∀ i, IsRestrictedSeries (c i)) ∧
      (∀ i u, ‖coeff u (c i)‖ ≤ M) ∧
      f = ∑ i ∈ Finset.range D, comp NormedField.valuation (fun _ => H) (c i) * X 0 ^ i := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hfM 0)
  have hτ : IsAdmissibleSubst 1 (fun _ : Fin 1 => H) := fun _ =>
    ⟨hH.norm_coeff_le_one, hH.norm_constantCoeff_lt.le⟩
  have hAR : ∀ P : E[X], IsRestrictedSeries (Polynomial.aeval H P) := fun P => by
    rw [← aeval_aeval_X_zero H P]; exact aeval_mem_tateAlgebra (fun _ => hH.restricted) _
  have hXR : IsRestrictedSeries (X 0 : MvPowerSeries (Fin 1) E) := by
    rw [← MvPolynomial.coe_X]; exact isGaussRestricted_coe _
  -- the division step, as a function of the current remainder
  have hstep : ∀ g : MvPowerSeries (Fin 1) E, ∃ Q : ℕ → E[X], IsRestrictedSeries g →
      (∀ i n, ‖(Q i).coeff n‖ ≤ supNorm g) ∧ ∀ u, ‖coeff u
        (g - ∑ i ∈ Finset.range D, Polynomial.aeval H (Q i) * X 0 ^ i)‖ ≤ θ * supNorm g := by
    intro g
    by_cases hg : IsRestrictedSeries g
    · obtain ⟨Q, h1, h2⟩ :=
        hH.exists_sum_aeval_sub_le hθ0 hg
          (norm_coeff_le_supNorm (IsRestrictedSeries.isBoundedSeries hg))
      exact ⟨Q, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hg⟩
  choose Q hQ using hstep
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℕ → MvPowerSeries (Fin 1) E, r 0 = f ∧ ∀ k, r (k + 1) =
      r k - ∑ i ∈ Finset.range D, Polynomial.aeval H (Q (r k) i) * X 0 ^ i :=
    ⟨fun k => (fun g => g - ∑ i ∈ Finset.range D, Polynomial.aeval H (Q g i) * X 0 ^ i)^[k] f,
      rfl, fun k => Function.iterate_succ_apply' _ k f⟩
  have hR : ∀ k, IsRestrictedSeries (r k) ∧ supNorm (r k) ≤ θ ^ k * M := by
    intro k
    induction k with
    | zero => exact ⟨hr0 ▸ hf, by simpa [hr0] using supNorm_le hM hfM⟩
    | succ k ih =>
      rw [hr]
      refine ⟨(tateAlgebra E _).sub_mem ih.1 ((tateAlgebra E _).sum_mem fun i _ =>
        (tateAlgebra E _).mul_mem (hAR _) ((tateAlgebra E _).pow_mem hXR i)), ?_⟩
      refine supNorm_le (by positivity) fun u => ((hQ (r k) ih.1).2 u).trans ?_
      calc θ * supNorm (r k) ≤ θ * (θ ^ k * M) := mul_le_mul_of_nonneg_left ih.2 hθ0.le
        _ = θ ^ (k + 1) * M := by ring
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ → E[X], ∀ k, P k = Q (r k) := ⟨_, fun _ => rfl⟩
  have hPb : ∀ k i n, ‖(P k i).coeff n‖ ≤ θ ^ k * M := fun k i n => by
    rw [hP]; exact ((hQ (r k) (hR k).1).1 i n).trans (hR k).2
  -- the remainder after `K` steps
  have hrK : ∀ K, r K = f - ∑ i ∈ Finset.range D,
      Polynomial.aeval H (∑ k ∈ Finset.range K, P k i) * X 0 ^ i := by
    intro K
    induction K with
    | zero => simp [hr0]
    | succ K ih =>
      rw [hr, ← hP, ih]
      simp only [Finset.sum_range_succ, map_add, add_mul, Finset.sum_add_distrib]
      abel
  -- the limit series
  have hsum : ∀ i n, Summable (fun k => (P k i).coeff n) ∧
      ∀ K, ‖∑' k, (P (k + K) i).coeff n‖ ≤ θ ^ K * M := fun i n =>
    summable_and_norm_tsum_nat_add_le hθ0.le hθ1 hM fun k => hPb k i n
  obtain ⟨c, hc⟩ : ∃ c : ℕ → MvPowerSeries (Fin 1) E,
      ∀ i u, coeff u (c i) = ∑' k, (P k i).coeff (u 0) :=
    ⟨fun i u => ∑' k, (P k i).coeff (u 0), fun i u => MvPowerSeries.coeff_apply _ _⟩
  have htail : ∀ i K u, ‖coeff u (c i - Polynomial.aeval (X 0 : MvPowerSeries (Fin 1) E)
      (∑ k ∈ Finset.range K, P k i))‖ ≤ θ ^ K * M := fun i K u => by
    rw [map_sub, coeff_aeval_X_zero, Polynomial.finsetSum_coeff, hc,
      ← (hsum i (u 0)).1.sum_add_tsum_nat_add K, add_sub_cancel_left]
    exact (hsum i (u 0)).2 K
  have hcM : ∀ i u, ‖coeff u (c i)‖ ≤ M := fun i u => by
    simpa using htail i 0 u
  have hcR : ∀ i, IsRestrictedSeries (c i) := fun i => by
    refine isRestrictedSeries_iff.2 fun ε hε => ?_
    obtain ⟨K, hK⟩ : ∃ K : ℕ, θ ^ K * M < ε :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).mul_const M).eventually
        (gt_mem_nhds (by simpa using hε)) |>.exists
    obtain ⟨S, hS⟩ : ∃ S : E[X], S = ∑ k ∈ Finset.range K, P k i := ⟨_, rfl⟩
    refine ((Finset.range (S.natDegree + 1)).image fun n => Finsupp.single 0 n).finite_toSet.subset
      fun u hu => ?_
    have hu' : ε ≤ ‖coeff u (c i)‖ := hu
    rw [Finset.coe_image, Set.mem_image]
    refine ⟨u 0, Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le ?_)), single_zero_apply u⟩
    by_contra hlt
    have h0 : coeff u (Polynomial.aeval (X 0 : MvPowerSeries (Fin 1) E) S) = 0 := by
      rw [coeff_aeval_X_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hlt)
    have h1 := htail i K u
    rw [← hS, map_sub, h0, sub_zero] at h1
    linarith
  refine ⟨c, hcR, hcM, ?_⟩
  -- the defect `f - ∑ c_i(H) X^i` is coefficientwise at most `θ^K M` for every `K`
  have hbound : ∀ K u, ‖coeff u (f - ∑ i ∈ Finset.range D,
      comp NormedField.valuation (fun _ => H) (c i) * X 0 ^ i)‖ ≤ θ ^ K * M := by
    intro K u
    have hθK : 0 ≤ θ ^ K * M := by positivity
    have hsplit : ∀ i, comp NormedField.valuation (fun _ => H) (c i) =
        Polynomial.aeval H (∑ k ∈ Finset.range K, P k i) +
          comp NormedField.valuation (fun _ => H) (c i - Polynomial.aeval (X 0)
            (∑ k ∈ Finset.range K, P k i)) ∧
        ∀ v, ‖coeff v (comp NormedField.valuation (fun _ => H) (c i - Polynomial.aeval (X 0)
            (∑ k ∈ Finset.range K, P k i)))‖ ≤ θ ^ K * M := fun i => by
      have h := comp_eq_add_of_norm_coeff_sub_le hτ (hcR i)
        (Polynomial.aeval (MvPolynomial.X 0) (∑ k ∈ Finset.range K, P k i)) hθK
        (fun v => by rw [coe_aeval_X_zero]; exact htail i K v)
      rwa [coe_aeval_X_zero, aeval_aeval_X_zero] at h
    have hkey : f - ∑ i ∈ Finset.range D,
        comp NormedField.valuation (fun _ => H) (c i) * X 0 ^ i = r K - ∑ i ∈ Finset.range D,
          comp NormedField.valuation (fun _ => H) (c i - Polynomial.aeval (X 0)
            (∑ k ∈ Finset.range K, P k i)) * X 0 ^ i := by
      have hs1 := fun i => (hsplit i).1
      rw [hrK K]
      simp only [hs1, add_mul, Finset.sum_add_distrib]
      abel
    rw [hkey, map_sub, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (norm_coeff_le_supNorm (IsRestrictedSeries.isBoundedSeries (hR K).1) u).trans (hR K).2
    · rw [norm_neg]
      exact norm_coeff_sum_mul_X_pow_le hθK (fun i => (hsplit i).2) D u
  ext u
  rw [← sub_eq_zero, ← map_sub, ← norm_le_zero_iff]
  exact ge_of_tendsto' (by simpa using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).mul_const M) fun K => hbound K u

end IsDistinguished

end Singularity.Tate
