/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Terminal.JacobianInverse
import Singularity.Flows.Terminal.KaehlerExpansion
import Singularity.Flows.Terminal.Localization

/-!
# Bounded dual derivations of a convergent stable family

A step of the route from Statement F to Statement T (Question 25.2.2 of Volume 10 of the handbook, Section 19.3), part 3d-1 of item T4. Let `θ` be an approximate additive flow of radius `Λ` on a field `K` of characteristic `p`, and let `τ` be a `κ`-near-orthogonal `p`-basis of `K` with `n` members, with derivations `∂_i`. This file defines the bounded dual derivations of a subalgebra `A` at a radius `ρ`, and proves the bound behind them: slightly above `Λ`, `|θ_m(∂_i g)| ρ^m |τ_i| ≤ κ^{2n + 2} ‖θ g‖_ρ`. It also proves the facts about a single element that the choice of the radius needs: near `Λ`, an element `g ≠ 0` with `θ(g)` overconvergent has index zero, and the terms `|θ_m g| ρ^m` tend to `0`.

## Main definitions

* `Singularity.HasBoundedDualDerivations v θ ρ A`: elements `τ_i ≠ 0` of `A` and derivations `D_i` of `K` that kill `k`, keep `A`, satisfy `D_i τ_j = δ_{ij}` and `D g = ∑_i D_i(g) D(τ_i)` for every derivation `D`, give the expansion `dg = ∑_i D_i(g) dτ_i` in `Ω_{A/k}` for `g ∈ A`, and are bounded: `|θ_m(D_i g)| ρ^m |τ_i| ≤ C ‖θ g‖_ρ` for `g ∈ A`.

## Main results

* `Singularity.IsRingPBasis.derivation_eq_sum`: every derivation is `D g = ∑_i ∂_i(g) D(τ_i)`.
* `Singularity.IsRingPBasis.derivFun_mem_indexZeroLocalization`: if `∂_i` maps `A` into its localization at the elements of index zero, it keeps the localization.
* `Singularity.IsNearOrthogonalPBasis.eventually_dualDerivation_bound`: the bound `κ^{2n + 2} ‖θ g‖_ρ` near `Λ`.
* `Singularity.IsApproximateAdditiveFlow.eventually_isIndexZero`: index zero near `Λ`.
* `Singularity.IsRingPBasis.hasBoundedDualDerivations`: bounded dual derivations from the derivations of a `p`-basis.

## Proof of the bound

By the chain rule, `∂_j θ(g) = ∑_k θ(∂_k g) J_{kj}` with `J` the Jacobian of `θ` along `τ` (`Singularity.IsRingPBasis.coeffDeriv_eq_sum`). Slightly above `Λ`, `J` has an inverse `G` with `|G_{ji}|_ρ ≤ κ^{2n} |τ_j| / |τ_i|` (`Singularity.IsNearOrthogonalPBasis.eventually_exists_inverse`), so `θ(∂_i g) = ∑_j ∂_j θ(g) G_{ji}`. The Hasse bound gives `|τ_j ∂_j θ(g)|_ρ ≤ κ^2 ‖θ g‖_ρ`, and the bound follows.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries Finset Filter Topology

noncomputable section

namespace Singularity

open scoped NNReal

variable {K : Type*} [Field K]

section Definition

variable (v : Valuation K ℝ≥0) (θ : K →+* PowerSeries K) (ρ : ℝ≥0)

/-- The `k`-subalgebra `A` of `K` has **bounded dual derivations** at the radius `ρ`: there are elements `τ_1, ..., τ_n ≠ 0` of `A` and derivations `D_1, ..., D_n` of `K` such that

* each `D_i` kills `k` and maps `A` into `A`, and `D_i τ_j = δ_{ij}`;
* every derivation `D` of `K` is `D g = ∑_i D_i(g) D(τ_i)`;
* `dg = ∑_i D_i(g) dτ_i` in `Ω_{A/k}` for `g ∈ A` (`Singularity.HasKaehlerExpansion`). Over `K` this follows from the previous clause, but in `Ω_{A/k}` it can fail by a torsion class. It makes a derivation of a quotient of `A` determined by its values on the images of the `τ_i`;
* `|θ_m(D_i g)| ρ^m |τ_i| ≤ C ‖θ g‖_ρ` for `g ∈ A` and all `i` and `m`. -/
def HasBoundedDualDerivations {k : Type*} [Field k] [Algebra k K] (A : Subalgebra k K) : Prop :=
  ∃ (n : ℕ) (τ : Fin n → K) (D : Fin n → Derivation ℤ K K) (C : ℝ≥0),
    (∀ i, τ i ∈ A) ∧ (∀ i, τ i ≠ 0) ∧ (∀ i j, D i (τ j) = if i = j then 1 else 0) ∧
    (∀ (D' : Derivation ℤ K K) (g : K), D' g = ∑ i, D i g * D' (τ i)) ∧
    (∀ i (c : k), D i (algebraMap k K c) = 0) ∧ (∀ i, ∀ g ∈ A, D i g ∈ A) ∧
    (∀ g ∈ A, HasKaehlerExpansion A τ D g) ∧ ∀ g ∈ A, ∀ i (m : ℕ),
      v (PowerSeries.coeff m (θ (D i g))) * ρ ^ m * v (τ i) ≤ C * familyGaussNorm v θ ρ g

end Definition

section Derivations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [CharP K p]
  {τ : ι → K}

/-- Every derivation of `K` is determined by its values on a `p`-basis: `D g = ∑_i ∂_i(g) D(τ_i)`. -/
theorem IsRingPBasis.derivation_eq_sum (hτ : IsRingPBasis p τ) (D : Derivation ℤ K K) (g : K) :
    D g = ∑ i, hτ.derivFun i g * D (τ i) := by
  have h := congrArg constantCoeff
    (hτ.coeffDeriv_eq_sum D (C : K →+* MvPowerSeries Unit K) g)
  simpa only [coeffDeriv_C, RingHom.coe_coe, map_sum, map_mul, constantCoeff_C] using h

/-- Over a perfect field `k`, the derivations of a `p`-basis kill `k`. -/
theorem IsRingPBasis.derivFun_algebraMap {k : Type*} [Field k] [Algebra k K] [CharP k p]
    [PerfectRing k p] (hτ : IsRingPBasis p τ) (i : ι) (c : k) :
    hτ.derivFun i (algebraMap k K c) = 0 := by
  obtain ⟨d, rfl⟩ := surjective_frobenius k p c
  rw [frobenius_def, map_pow, ← mul_one (algebraMap k K d ^ p), hτ.derivFun_pow_mul,
    ← hτ.pderiv_apply, Derivation.map_one_eq_zero, mul_zero]

/-- If `∂_i` maps the generators of `k[T]` into a subalgebra `B ⊇ T`, it maps `k[T]` into `B`. -/
theorem IsRingPBasis.derivFun_mem_of_mem_adjoin {k : Type*} [Field k] [Algebra k K] [CharP k p]
    [PerfectRing k p] (hτ : IsRingPBasis p τ) (i : ι) {T : Set K} {B : Subalgebra k K}
    (hTB : T ⊆ B) (hT : ∀ x ∈ T, hτ.derivFun i x ∈ B) {g : K} (hg : g ∈ Algebra.adjoin k T) :
    hτ.derivFun i g ∈ B := by
  have hle : Algebra.adjoin k T ≤ B := Algebra.adjoin_le hTB
  induction hg using Algebra.adjoin_induction with
  | mem x hx => exact hT x hx
  | algebraMap c => rw [hτ.derivFun_algebraMap]; exact B.zero_mem
  | add x y _ _ hx hy => rw [hτ.derivFun_add]; exact B.add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [hτ.derivFun_mul]
    exact B.add_mem (B.mul_mem (hle hx') hy) (B.mul_mem (hle hy') hx)

/-- If `∂_i` maps a subalgebra `A` into its localization at the elements of index zero, it keeps the localization, by the quotient rule. -/
theorem IsRingPBasis.derivFun_mem_indexZeroLocalization {k : Type*} [Field k] [Algebra k K]
    (hτ : IsRingPBasis p τ) (i : ι) {v : Valuation K ℝ≥0} {θ : K →+* PowerSeries K} {ρ : ℝ≥0}
    {h0 : ∀ g : K, PowerSeries.constantCoeff (θ g) = g} {A : Subalgebra k K}
    (hA : ∀ g ∈ A, hτ.derivFun i g ∈ indexZeroLocalization v θ ρ h0 A) {x : K}
    (hx : x ∈ indexZeroLocalization v θ ρ h0 A) :
    hτ.derivFun i x ∈ indexZeroLocalization v θ ρ h0 A := by
  obtain ⟨a, ha, s, hs, hs0, rfl⟩ := mem_indexZeroLocalization.1 hx
  have hsi := inv_mem_indexZeroLocalization_of_mem (h0 := h0) hs hs0
  rw [← hτ.pderiv_apply, Derivation.leibniz, Derivation.leibniz_inv, hτ.pderiv_apply,
    hτ.pderiv_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  exact add_mem (mul_mem (le_indexZeroLocalization ha) (mul_mem (neg_mem (pow_mem hsi 2))
    (hA s hs))) (mul_mem hsi (hA a ha))

/-- **Bounded dual derivations from a `p`-basis.** Over a perfect field `k`, if the members of a `p`-basis `τ` are nonzero elements of `A`, the derivations `∂_i` keep `A`, every `g ∈ A` has `dg = ∑_i ∂_i(g) dτ_i` in `Ω_{A/k}`, and `|θ_m(∂_i g)| ρ^m |τ_i| ≤ C ‖θ g‖_ρ` for `g ∈ A`, then `A` has bounded dual derivations at `ρ`. -/
theorem IsRingPBasis.hasBoundedDualDerivations {k : Type*} [Field k] [Algebra k K] [CharP k p]
    [PerfectRing k p] {n : ℕ} {τ : Fin n → K} (hτ : IsRingPBasis p τ) (hτ0 : ∀ i, τ i ≠ 0)
    {v : Valuation K ℝ≥0} {θ : K →+* PowerSeries K} {ρ : ℝ≥0} {A : Subalgebra k K} {C : ℝ≥0}
    (hτA : ∀ i, τ i ∈ A) (hA : ∀ i, ∀ g ∈ A, hτ.derivFun i g ∈ A)
    (hK : ∀ g ∈ A, HasKaehlerExpansion A τ hτ.pderiv g)
    (hC : ∀ g ∈ A, ∀ i (m : ℕ), v (PowerSeries.coeff m (θ (hτ.derivFun i g))) * ρ ^ m * v (τ i) ≤
      C * familyGaussNorm v θ ρ g) :
    HasBoundedDualDerivations v θ ρ A :=
  ⟨n, τ, hτ.pderiv, C, hτA, hτ0, hτ.derivFun_coord, hτ.derivation_eq_sum,
    hτ.derivFun_algebraMap, hA, hK, hC⟩

end Derivations

section Flow

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [CharP K p]
  {τ : ι → K} {κ Λ : ℝ≥0} {θ : K →+* PowerSeries K} {v : Valuation K ℝ≥0}

/-- If `θ(g)` is bounded at a radius `ρ₁ > Λ`, then for `ρ` close enough to `Λ` the terms `|θ_m g| ρ^m` tend to `0`. -/
theorem eventually_tendsto_of_isOverconvergent {g : K}
    (hg : IsOverconvergent (σ := Unit) v Λ (θ g)) :
    ∀ᶠ ρ in 𝓝[>] Λ, Tendsto (fun m => v (PowerSeries.coeff m (θ g)) * ρ ^ m) atTop (𝓝 0) := by
  obtain ⟨ρ₁, hρ₁, B, hB⟩ := hg
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hρ₁)] with ρ hρ
  exact tendsto_coeff_mul_pow_of_seriesBdd hρ hB

omit [DecidableEq ι] in
/-- Near its radius, an approximate additive flow gives index zero to every `g ≠ 0` with `θ(g)` overconvergent. -/
theorem IsApproximateAdditiveFlow.eventually_isIndexZero (hθ : IsApproximateAdditiveFlow p v θ Λ)
    {g : K} (hg0 : g ≠ 0) (hg : IsOverconvergent (σ := Unit) v Λ (θ g)) :
    ∀ᶠ ρ in 𝓝[>] Λ, IsIndexZero v θ ρ g := by
  obtain ⟨ρ₁, hρ₁, B, hB⟩ := hg
  obtain ⟨s, hs, h⟩ := hθ.isSeriesContraction.strict g hg0
  obtain ⟨b, hsb, hbg⟩ := exists_between hs
  filter_upwards [eventually_seriesBdd (σ := Unit) (v := v) (max B (v g)) hθ.pos hρ₁ hsb]
    with ρ hρ
  have h1 := (seriesBdd_powerSeries_iff v).1 (hρ _ h (hB.sub (seriesBdd_C ρ₁ g)))
  refine ⟨hg0, fun m hm => lt_of_le_of_lt ?_ hbg⟩
  have e : PowerSeries.coeff m (θ g - PowerSeries.C g) = PowerSeries.coeff m (θ g) := by
    simp [PowerSeries.coeff_C, hm.ne']
  rw [← e]
  exact h1 m

/-- **The bound on the dual derivations.** Let `θ` be an approximate additive flow of radius `Λ` whose defect at `Λ` is at most `c₀ |g|`, and `τ` a `κ`-near-orthogonal `p`-basis with `n` members, `κ ≥ 1` and `κ^{2n + 2} c₀ < 1`, with `θ(τ_i)` overconvergent. For every radius `ρ > Λ` close enough to `Λ` and every `g` with `‖θ g‖_ρ` finite, `|θ_m(∂_i g)| ρ^m |τ_i| ≤ κ^{2n + 2} ‖θ g‖_ρ`. -/
theorem IsNearOrthogonalPBasis.eventually_dualDerivation_bound
    (hτ : IsNearOrthogonalPBasis p v κ τ) (hκ : 1 ≤ κ) (hθ : IsApproximateAdditiveFlow p v θ Λ)
    {c₀ : ℝ≥0}
    (hc₀ : ∀ (g : K) (l m : ℕ), v (PowerSeries.coeff m (θ (PowerSeries.coeff l (θ g))) -
      ((m + l).choose l : K) * PowerSeries.coeff (m + l) (θ g)) * Λ ^ (m + l) ≤ c₀ * v g)
    (hκc : κ ^ (2 * Fintype.card ι + 2) * c₀ < 1)
    (hover : ∀ i, IsOverconvergent (σ := Unit) v Λ (θ (τ i))) :
    ∀ᶠ ρ in 𝓝[>] Λ, ∀ g : K,
      BddAbove (Set.range fun m : ℕ => v (PowerSeries.coeff m (θ g)) * ρ ^ m) → ∀ (i : ι) (m : ℕ),
      v (PowerSeries.coeff m (θ (hτ.1.isRingPBasis.derivFun i g))) * ρ ^ m * v (τ i) ≤
        κ ^ (2 * Fintype.card ι + 2) * familyGaussNorm v θ ρ g := by
  set n := Fintype.card ι
  set hR := hτ.1.isRingPBasis
  have hτ0 : ∀ i, τ i ≠ 0 := hτ.1.ne_zero
  filter_upwards [hτ.eventually_exists_inverse hκ hθ hc₀ hκc hover] with ρ hGρ g hg i m
  obtain ⟨G, hJG, -, hG⟩ := hGρ
  set B := familyGaussNorm v θ ρ g
  have hθg : SeriesBdd (σ := Unit) v ρ B (θ g) :=
    (seriesBdd_powerSeries_iff v).2 fun m => le_familyGaussNorm hg m
  -- `θ(∂_i g) = ∑_j ∂_j θ(g) G_{ji}`
  have hsum : (θ (hR.derivFun i g) : MvPowerSeries Unit K) =
      ∑ j, coeffDeriv (hR.pderiv j) (θ g : MvPowerSeries Unit K) * G j i := by
    simp only [hR.coeffDeriv_eq_sum (hR.pderiv _) (θ : K →+* MvPowerSeries Unit K) g, sum_mul]
    rw [sum_comm]
    simp only [mul_assoc, ← mul_sum]
    have hJ : ∀ k, ∑ j, coeffDeriv (hR.pderiv j) ((θ : K →+* MvPowerSeries Unit K) (τ k)) * G j i =
        (1 : Matrix ι ι (MvPowerSeries Unit K)) k i := by
      intro k
      rw [← hJG, Matrix.mul_apply]
      rfl
    simp only [hJ, Matrix.one_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  have hbd : SeriesBdd (σ := Unit) v ρ (κ ^ 2 * B * (κ ^ (2 * n) / v (τ i)))
      (θ (hR.derivFun i g)) := by
    rw [hsum]
    refine SeriesBdd.sum _ fun j _ => ?_
    have hj := (hτ.seriesBdd_coeffDeriv hκ hθg j).mul ((seriesBdd_C ρ (τ j)⁻¹).mul (hG j i))
    have e1 : C (τ j) * coeffDeriv (hR.pderiv j) (θ g : MvPowerSeries Unit K) *
        (C (τ j)⁻¹ * G j i) = coeffDeriv (hR.pderiv j) (θ g : MvPowerSeries Unit K) * G j i := by
      rw [mul_comm (C (τ j)), mul_assoc, ← mul_assoc (C (τ j)), ← map_mul,
        mul_inv_cancel₀ (hτ0 j), map_one, one_mul]
    have e2 : v (τ j)⁻¹ * (κ ^ (2 * n) * v (τ j) / v (τ i)) = κ ^ (2 * n) / v (τ i) := by
      have h1 : v (τ j) ≠ 0 := (map_ne_zero v).2 (hτ0 j)
      rw [map_inv₀]
      field_simp
    rw [e1, e2] at hj
    exact hj
  have hvi : v (τ i) ≠ 0 := (map_ne_zero v).2 (hτ0 i)
  calc v (PowerSeries.coeff m (θ (hR.derivFun i g))) * ρ ^ m * v (τ i)
      ≤ κ ^ 2 * B * (κ ^ (2 * n) / v (τ i)) * v (τ i) :=
        mul_le_mul_of_nonneg_right ((seriesBdd_powerSeries_iff v).1 hbd m) zero_le
    _ = κ ^ (2 * n + 2) * B := by
        rw [mul_assoc, div_mul_cancel₀ _ hvi]
        ring

end Flow

end Singularity
