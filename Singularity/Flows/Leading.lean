/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.RingTheory.Derivation.Basic
import Singularity.Flows.Radius

/-!
# The leading coefficient of a Hasse-Schmidt map

This file proves Proposition 18.4.1 and Corollary 18.4.2 of Volume 10. Let `θ` be a Hasse-Schmidt map of a field `K` other than the identity, so that `θ_m ≠ 0` for some `m ≥ 1`, and let `m₀` be the least such `m`, the leading index.

(a) `θ_{m₀}` is a nonzero additive derivation of `K`. In the Leibniz formula `θ_{m₀}(g h) = ∑_{i + j = m₀} θ_i(g) θ_j(h)` every term with `0 < i < m₀` vanishes, and the two remaining terms are `g θ_{m₀}(h)` and `θ_{m₀}(g) h`.

(b) The radius `r(θ)` is finite, and if it is positive, then `|θ_{m₀} g| r(θ)^{m₀} ≤ |g|` for all `g`.

(c) If `θ` is iterative and `K` has prime characteristic `p`, then `m₀` is a power of `p`. For `0 < i < m₀` the iteration rule gives `0 = θ_i θ_{m₀ - i} = C(m₀, i) θ_{m₀}`, so `p` divides every `C(m₀, i)` with `0 < i < m₀`, and by Lucas' theorem `m₀` is a power of `p` (`Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat`).

Corollary 18.4.2: an approximate flow of radius `Λ` is not the identity, by (F3), and its leading coefficient is a nonzero derivation `D` with `|D g| Λ^{m₀} < |g|` for `g ≠ 0`, by (F1).

## Main definitions

* `Singularity.HasseSchmidtMap.leadingIndex θ h`: the least `m ≥ 1` with `θ_m ≠ 0`.
* `Singularity.HasseSchmidtMap.leadingDerivation θ h`: the leading coefficient `θ_{m₀}` as an additive derivation of `K`.

## Main results

* `Singularity.HasseSchmidtMap.leadingCoeff_isDerivation`: Proposition 18.4.1(a), the Leibniz rule for `θ_{m₀}`.
* `Singularity.HasseSchmidtMap.leadingDerivation_ne_zero`: Proposition 18.4.1(a), the derivation is nonzero.
* `Singularity.HasseSchmidtMap.radius_ne_top` and `Singularity.HasseSchmidtMap.leadingDerivation_le`: Proposition 18.4.1(b).
* `Singularity.HasseSchmidtMap.IsIterative.leadingIndex_eq_pow`: Proposition 18.4.1(c).
* `Singularity.IsApproximateFlow.leadingDerivation_spec`: Corollary 18.4.2, stated with the leading index `m₀` and the leading derivation `θ_{m₀}`.
* `Singularity.IsApproximateFlow.leadingDerivation_lt`: the bound `|θ_{m₀} g| Λ^{m₀} < |g|` of Corollary 18.4.2.
* `Singularity.exists_boundedDerivation_of_approxFlow`: Corollary 18.4.2 with the index under an existential.
-/

open NNReal

namespace Singularity

namespace HasseSchmidtMap

variable {K : Type*} [Field K] (θ : HasseSchmidtMap K)

/-- The leading index `m₀ = min {m ≥ 1 : θ_m ≠ 0}` of a Hasse-Schmidt map other than the identity. -/
noncomputable def leadingIndex (_ : ∃ m, 0 < m ∧ θ.coeff m ≠ 0) : ℕ :=
  sInf {m | 0 < m ∧ θ.coeff m ≠ 0}

variable (h : ∃ m, 0 < m ∧ θ.coeff m ≠ 0)

theorem leadingIndex_pos : 0 < θ.leadingIndex h :=
  (Nat.sInf_mem h).1

theorem coeff_leadingIndex_ne_zero : θ.coeff (θ.leadingIndex h) ≠ 0 :=
  (Nat.sInf_mem h).2

theorem coeff_eq_zero_of_lt_leadingIndex {i : ℕ} (hi : 0 < i) (hlt : i < θ.leadingIndex h) :
    θ.coeff i = 0 := by
  by_contra hne
  exact Nat.notMem_of_lt_sInf hlt ⟨hi, hne⟩

/-- Proposition 18.4.1(a): the leading coefficient satisfies the Leibniz rule, `θ_{m₀}(g g') = g θ_{m₀}(g') + g' θ_{m₀}(g)`. -/
theorem leadingCoeff_isDerivation (g g' : K) :
    θ.coeff (θ.leadingIndex h) (g * g') =
      g * θ.coeff (θ.leadingIndex h) g' + g' * θ.coeff (θ.leadingIndex h) g := by
  have h0 := θ.leadingIndex_pos h
  rw [θ.coeff_apply, map_mul, PowerSeries.coeff_mul,
    Finset.sum_eq_add_of_mem (0, θ.leadingIndex h) (θ.leadingIndex h, 0) (by simp) (by simp)
      (by simp [h0.ne])]
  · simp only [← θ.coeff_apply, θ.coeff_zero_apply]
    ring
  · rintro ⟨i, j⟩ hc ⟨h1, h2⟩
    rw [Finset.mem_antidiagonal] at hc
    have hi : i ≠ 0 := by
      rintro rfl
      exact h1 (Prod.ext rfl (by simpa using hc))
    have hj : j ≠ 0 := by
      rintro rfl
      exact h2 (Prod.ext (by simpa using hc) rfl)
    rw [← θ.coeff_apply, θ.coeff_eq_zero_of_lt_leadingIndex h (Nat.pos_of_ne_zero hi) (by omega),
      AddMonoidHom.zero_apply, zero_mul]

/-- Proposition 18.4.1(a): the leading coefficient `θ_{m₀}` as an additive derivation of `K`. -/
noncomputable def leadingDerivation : Derivation ℤ K K :=
  Derivation.mk' (θ.coeff (θ.leadingIndex h)).toIntLinearMap fun g g' => by
    simpa only [AddMonoidHom.coe_toIntLinearMap, smul_eq_mul] using
      θ.leadingCoeff_isDerivation h g g'

@[simp]
theorem leadingDerivation_apply (g : K) :
    θ.leadingDerivation h g = θ.coeff (θ.leadingIndex h) g :=
  rfl

/-- Proposition 18.4.1(a): the leading derivation is nonzero. -/
theorem leadingDerivation_ne_zero : θ.leadingDerivation h ≠ 0 := fun h0 =>
  θ.coeff_leadingIndex_ne_zero h <| AddMonoidHom.ext fun g => by
    simpa using DFunLike.congr_fun h0 g

include h in
/-- Proposition 18.4.1(b): a Hasse-Schmidt map other than the identity has finite radius. -/
theorem radius_ne_top (v : Valuation K ℝ≥0) : θ.radius v ≠ ⊤ := fun ht =>
  θ.coeff_leadingIndex_ne_zero h <|
    AddMonoidHom.ext (radius_eq_top_iff.1 ht _ (θ.leadingIndex_pos h))

/-- Proposition 18.4.1(b): if the radius `r(θ)` is positive, then `|θ_{m₀} g| r(θ)^{m₀} ≤ |g|` for all `g`. -/
theorem leadingDerivation_le (v : Valuation K ℝ≥0) (h0 : 0 < θ.radius v) (g : K) :
    v (θ.leadingDerivation h g) * (θ.radius v).toNNReal ^ θ.leadingIndex h ≤ v g :=
  isIsometricAt_radius h0 (θ.radius_ne_top h v) g _

/-- Proposition 18.4.1(c): in prime characteristic `p` the leading index of an iterative Hasse-Schmidt map is a power of `p`. -/
theorem IsIterative.leadingIndex_eq_pow (p : ℕ) [Fact p.Prime] [CharP K p]
    (hit : θ.IsIterative) : ∃ e : ℕ, θ.leadingIndex h = p ^ e := by
  obtain ⟨g, hg⟩ : ∃ g, θ.coeff (θ.leadingIndex h) g ≠ 0 := by
    by_contra! hall
    exact θ.coeff_leadingIndex_ne_zero h (AddMonoidHom.ext hall)
  refine ⟨_, Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat (θ.leadingIndex_pos h)
    fun i hi => ?_⟩
  rw [Finset.mem_Icc] at hi
  have hle : i ≤ θ.leadingIndex h := by omega
  have hit' := hit i (θ.leadingIndex h - i) g
  rw [θ.coeff_eq_zero_of_lt_leadingIndex h (by omega) (by omega), AddMonoidHom.zero_apply,
    Nat.add_sub_cancel' hle, Nat.choose_symm hle] at hit'
  refine Nat.modEq_zero_iff_dvd.2 ((CharP.cast_eq_zero_iff K p _).1 ?_)
  exact (mul_eq_zero.1 hit'.symm).resolve_right hg

end HasseSchmidtMap

variable {K : Type*} [Field K] {v : Valuation K ℝ≥0} {θ : K →+* PowerSeries K} {Λ : ℝ≥0}

/-- An approximate flow is not the identity: by (F3) some `θ_m` with `m ≥ 1` is nonzero. -/
theorem IsApproximateFlow.exists_coeff_ne_zero (h : IsApproximateFlow v θ Λ) :
    ∃ m, 0 < m ∧ h.toHasseSchmidtMap.coeff m ≠ 0 := by
  obtain ⟨g, hg, m, hm, hle⟩ := h.sharp (Λ + 1) (lt_add_one Λ)
  refine ⟨m, hm, fun h0 => hg ?_⟩
  have hz : PowerSeries.coeff m (θ g) = 0 := DFunLike.congr_fun h0 g
  rwa [hz, v.map_zero, zero_mul, le_zero_iff, v.zero_iff] at hle

/-- Corollary 18.4.2, the bound: for an approximate flow of radius `Λ` with leading index `m₀` and leading coefficient `D = θ_{m₀}`, `|D g| Λ^{m₀} < |g|` for all `g ≠ 0`. This is (F1) at `m = m₀`. -/
theorem IsApproximateFlow.leadingDerivation_lt (h : IsApproximateFlow v θ Λ) {g : K} (hg : g ≠ 0) :
    v (h.toHasseSchmidtMap.leadingDerivation h.exists_coeff_ne_zero g) *
        Λ ^ h.toHasseSchmidtMap.leadingIndex h.exists_coeff_ne_zero < v g :=
  h.lt g hg _ (h.toHasseSchmidtMap.leadingIndex_pos _)

/-- Corollary 18.4.2 with the leading index named. Let `θ` be an approximate flow of radius `Λ` on `K`, and let `m₀` be its leading index. Then `D = θ_{m₀}` is a nonzero derivation of `K` with `|D g| Λ^{m₀} < |g|` for all `g ≠ 0`, and if `θ` is iterative, `m₀` is a power of `p`. -/
theorem IsApproximateFlow.leadingDerivation_spec (p : ℕ) [Fact p.Prime] [CharP K p]
    (h : IsApproximateFlow v θ Λ) :
    0 < h.toHasseSchmidtMap.leadingIndex h.exists_coeff_ne_zero ∧
      h.toHasseSchmidtMap.leadingDerivation h.exists_coeff_ne_zero ≠ 0 ∧
      (∀ g : K, h.toHasseSchmidtMap.leadingDerivation h.exists_coeff_ne_zero g =
        PowerSeries.coeff (h.toHasseSchmidtMap.leadingIndex h.exists_coeff_ne_zero) (θ g)) ∧
      (∀ g : K, g ≠ 0 → v (h.toHasseSchmidtMap.leadingDerivation h.exists_coeff_ne_zero g) *
        Λ ^ h.toHasseSchmidtMap.leadingIndex h.exists_coeff_ne_zero < v g) ∧
      (h.toHasseSchmidtMap.IsIterative →
        ∃ e : ℕ, h.toHasseSchmidtMap.leadingIndex h.exists_coeff_ne_zero = p ^ e) :=
  ⟨h.toHasseSchmidtMap.leadingIndex_pos _, h.toHasseSchmidtMap.leadingDerivation_ne_zero _,
    fun _ => rfl, fun _ hg => h.leadingDerivation_lt hg,
    fun hit => hit.leadingIndex_eq_pow _ _ p⟩

/-- Corollary 18.4.2: the leading coefficient `D = θ_{m₀}` of an approximate flow of radius `Λ` is a nonzero derivation of `K` with `|D g| Λ^{m₀} < |g|` for all `g ≠ 0`, and `m₀` is a power of `p` if the flow is iterative. The form with the leading index named is `Singularity.IsApproximateFlow.leadingDerivation_spec`. -/
theorem exists_boundedDerivation_of_approxFlow (p : ℕ) [Fact p.Prime] [CharP K p]
    (h : IsApproximateFlow v θ Λ) :
    ∃ (m₀ : ℕ) (D : Derivation ℤ K K), 0 < m₀ ∧ D ≠ 0 ∧
      (∀ g : K, D g = PowerSeries.coeff m₀ (θ g)) ∧
      (∀ g : K, g ≠ 0 → v (D g) * Λ ^ m₀ < v g) ∧
      (h.toHasseSchmidtMap.IsIterative → ∃ e : ℕ, m₀ = p ^ e) := by
  have hne := h.exists_coeff_ne_zero
  exact ⟨_, _, h.toHasseSchmidtMap.leadingIndex_pos hne,
    h.toHasseSchmidtMap.leadingDerivation_ne_zero hne, fun g => rfl,
    fun g hg => h.lt g hg _ (h.toHasseSchmidtMap.leadingIndex_pos hne),
    fun hit => hit.leadingIndex_eq_pow _ hne p⟩

end Singularity
