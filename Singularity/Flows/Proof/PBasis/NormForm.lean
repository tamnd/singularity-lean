/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Topology.Algebra.Valued.NormedValued
import Singularity.Flows.Proof.PBasis.Orthonormal
import Singularity.Flows.Proof.Polydisc.NormSeries
import Singularity.Flows.Proof.Wound.EtaleDefs

/-!
# Orthonormal `p`-bases, spherical completeness and sup norms in the language of norms

The power-series layer of Statement F (issue #1434) works over ultrametric normed fields, while
the `p`-basis predicates of the proof are stated for a valuation `v : Valuation K ℝ≥0`. For a
normed field the two meet through `NormedField.valuation`, whose value at `x` is `‖x‖₊`. This file
proves the translations that the later parts of the layer use.

First, for any valuation of a field of characteristic exponent `p > 1`, an orthonormal `p`-basis
(`Singularity.IsOrthonormalPBasis`) is the same as an almost orthonormal `p`-basis with constant `1`
(`Singularity.Wound.IsAlmostOrthonormalPBasis`): the members have value at most `1`, every element
is a combination `∑_I a_I^p u^I`, and `|a_J|^p ≤ |∑_I a_I^p u^I|` for every coefficient. Second, for
a normed field both predicates and spherical completeness (`Singularity.IsSphericallyComplete`) are
restated with norms and closed balls. Third, the sup norm on the closed unit polydisc for the norm
valuation (`Singularity.Polydisc.unitNorm`) is the sup norm `Singularity.Polydisc.supNorm` of
`Polydisc/NormSeries.lean`, and the bounded and restricted series agree as well.

## Main results

* `Singularity.isAlmostOrthonormalPBasis_one_iff`: almost orthonormal with constant `1` is
  orthonormal, for `1 < p`.
* `Singularity.PBasis.isAlmostOrthonormalPBasis_iff`, `Singularity.PBasis.isOrthonormalPBasis_iff`:
  the norm forms for the norm valuation.
* `Singularity.PBasis.isSphericallyComplete_iff`: the norm valuation is spherically complete
  exactly when every nonempty family of closed balls that meet pairwise has a common point.
* `Singularity.Polydisc.unitNorm_valuation`, `Singularity.Polydisc.isUnitBounded_valuation_iff`,
  `Singularity.Polydisc.isUnitRestricted_valuation_iff`: the unit polydisc notions for the norm
  valuation are the norm notions.

## Proof

Orthonormal to almost orthonormal: the members have value `1`; an element is a combination of the
monomials `u^I` over the image `K^p` of Frobenius, and each coefficient there is a `p`-th power;
the value of `∑_I a_I^p u^I` is the largest `|a_I|^p`
(`Singularity.IsOrthonormalPBasis.valuation_sum`), which is at least each `|a_J|^p`.

Almost orthonormal with constant `1` to orthonormal: if `∑_I a_I^p u^I = 0`, every `|a_J|^p` is at
most `0`, so the monomials are linearly independent over `K^p`, and they span by the
representation. The value of a combination is at most the largest value of a term, by the
ultrametric inequality. Each term `a_I^p u^I` has value at most `|a_I|^p`, because the members have
value at most `1`, and so at most the value of the combination. Taking the combination with one
coefficient `1` at the exponent that is `1` at `i` and `0` elsewhere gives `1 ≤ |u_i|`.

Closed balls: in an ultrametric field two closed balls of radii `r, r'` meet exactly when both radii
are nonnegative and the distance of the centres is at most `max r r'`; then the centre of the
smaller ball lies in both.

Sup norms: the seminorm attached to the norm valuation takes the value `‖x‖` at `x`, so it is the
norm seminorm, and the unit polydisc notions are the Gauss notions for that seminorm at radius `1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

namespace Singularity

open Wound

section Bridge

variable {K : Type*} [Field K] {p : ℕ} [ExpChar K p] {v : Valuation K ℝ≥0} {σ : Type*} [Fintype σ]
  [DecidableEq σ]

/-- An orthonormal `p`-basis is an almost orthonormal `p`-basis with constant `1`. -/
theorem IsOrthonormalPBasis.isAlmostOrthonormalPBasis {τ : σ → K}
    (h : IsOrthonormalPBasis p v τ) : IsAlmostOrthonormalPBasis v p τ 1 := by
  refine ⟨fun s => (h.2 s).le, fun x => ?_, fun a J => ?_⟩
  · have hx : x ∈ Submodule.span (frobenius K p).fieldRange
        (Set.range fun α : σ → Fin p => ∏ i, τ i ^ (α i : ℕ)) := by
      rw [h.1.1.2]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := (frobenius K p).fieldRange)).1 hx
    choose b hb using fun α => RingHom.mem_fieldRange.1 (c α).2
    refine ⟨b, ?_⟩
    rw [← hc]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [Subfield.smul_def, smul_eq_mul, ← hb α, frobenius_def]
  · rw [one_mul, h.valuation_sum]
    exact Finset.le_sup (f := fun α => v (a α) ^ p) (Finset.mem_univ J)

/-- For `1 < p`, an almost orthonormal `p`-basis with constant `1` is an orthonormal `p`-basis. -/
theorem Wound.IsAlmostOrthonormalPBasis.isOrthonormalPBasis (hp : 1 < p) {τ : σ → K}
    (h : IsAlmostOrthonormalPBasis v p τ 1) : IsOrthonormalPBasis p v τ := by
  obtain ⟨hle, hspan, hbd⟩ := h
  have hp0 : p ≠ 0 := by omega
  have hbd' : ∀ (a : (σ → Fin p) → K) J,
      v (a J) ^ p ≤ v (∑ I, a I ^ p * ∏ s, τ s ^ (I s : ℕ)) := fun a J => by
    simpa using hbd a J
  have hmon : ∀ I : σ → Fin p, v (∏ s, τ s ^ (I s : ℕ)) ≤ 1 := fun I => by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun _ _ => zero_le) fun s _ => by
      rw [map_pow]
      exact pow_le_one₀ zero_le (hle s)
  -- the monomials are linearly independent over `K^p`
  have hind : LinearIndependent (frobenius K p).fieldRange
      (fun α : σ → Fin p => ∏ i, τ i ^ (α i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg J
    choose b hb using fun α => RingHom.mem_fieldRange.1 (g α).2
    have hsum : ∑ I, b I ^ p * ∏ s, τ s ^ (I s : ℕ) = 0 := by
      rw [← hg]
      refine Finset.sum_congr rfl fun I _ => ?_
      simp only [Subfield.smul_def, smul_eq_mul, ← hb I, frobenius_def]
    have h0 := hbd' b J
    rw [hsum, map_zero] at h0
    have hbJ : b J = 0 :=
      (Valuation.zero_iff v).1 ((pow_eq_zero_iff hp0).1 (le_antisymm h0 zero_le))
    apply Subtype.ext
    rw [← hb J, hbJ, frobenius_def, zero_pow hp0]
    rfl
  -- the monomials span `K` over `K^p`
  have hsp : Submodule.span (frobenius K p).fieldRange
      (Set.range fun α : σ → Fin p => ∏ i, τ i ^ (α i : ℕ)) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun x => ?_
    obtain ⟨a, rfl⟩ := hspan x
    refine Submodule.sum_mem _ fun I _ => ?_
    have hmem : a I ^ p ∈ (frobenius K p).fieldRange :=
      RingHom.mem_fieldRange.2 ⟨a I, by rw [frobenius_def]⟩
    have h := Submodule.smul_mem _ (⟨a I ^ p, hmem⟩ : (frobenius K p).fieldRange)
      (Submodule.subset_span (R := (frobenius K p).fieldRange)
        (Set.mem_range_self (f := fun α : σ → Fin p => ∏ i, τ i ^ (α i : ℕ)) I))
    simpa [Subfield.smul_def] using h
  -- the value of a combination is the largest value of a term
  have horth : ∀ a : (σ → Fin p) → K, v (∑ α, a α ^ p * ∏ i, τ i ^ (α i : ℕ)) =
      Finset.univ.sup fun α => v (a α ^ p * ∏ i, τ i ^ (α i : ℕ)) := by
    intro a
    refine le_antisymm (Valuation.map_sum_le v fun α hα =>
      Finset.le_sup (f := fun α => v (a α ^ p * ∏ i, τ i ^ (α i : ℕ))) hα) ?_
    refine Finset.sup_le fun α _ => ?_
    rw [map_mul, map_pow]
    calc v (a α) ^ p * v (∏ i, τ i ^ (α i : ℕ)) ≤ v (a α) ^ p * 1 :=
          mul_le_mul_of_nonneg_left (hmon α) zero_le
      _ ≤ v (∑ α, a α ^ p * ∏ i, τ i ^ (α i : ℕ)) := by
          rw [mul_one]
          exact hbd' a α
  -- the members have value `1`
  have hval : ∀ i, v (τ i) = 1 := by
    intro i
    refine le_antisymm (hle i) ?_
    let δ : σ → Fin p := fun s => if s = i then ⟨1, hp⟩ else ⟨0, by omega⟩
    have hδ : ∏ s, τ s ^ (δ s : ℕ) = τ i := by
      rw [Finset.prod_eq_single i (fun s _ hs => by simp [δ, hs])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp [δ]
    have hsum : ∑ I, (if I = δ then (1 : K) else 0) ^ p * ∏ s, τ s ^ (I s : ℕ) = τ i := by
      rw [Finset.sum_eq_single δ (fun I _ hI => by rw [ite_eq_right hI, zero_pow hp0, zero_mul])
        (fun h => absurd (Finset.mem_univ δ) h), ite_eq_left rfl, one_pow, one_mul, hδ]
    have h1 : v (if δ = δ then (1 : K) else 0) ^ p ≤
        v (∑ I, (if I = δ then (1 : K) else 0) ^ p * ∏ s, τ s ^ (I s : ℕ)) :=
      hbd' (fun I => if I = δ then 1 else 0) δ
    rwa [hsum, ite_eq_left rfl, map_one, one_pow] at h1
  exact ⟨⟨⟨hind, hsp⟩, horth⟩, hval⟩

/-- For `1 < p`, the almost orthonormal `p`-bases with constant `1` are exactly the orthonormal
`p`-bases. -/
theorem isAlmostOrthonormalPBasis_one_iff (hp : 1 < p) {τ : σ → K} :
    IsAlmostOrthonormalPBasis v p τ 1 ↔ IsOrthonormalPBasis p v τ :=
  ⟨fun h => h.isOrthonormalPBasis hp, fun h => h.isAlmostOrthonormalPBasis⟩

end Bridge

namespace PBasis

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

section Basis

variable {p : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **Almost orthonormal `p`-bases in norm form.** For the norm valuation, `u` is an almost
orthonormal `p`-basis with constant `ρ` when its members have norm at most `1`, every element is a
combination `∑_I a_I^p u^I`, and `‖a_J‖^p ≤ ρ ‖∑_I a_I^p u^I‖` for every coefficient. -/
theorem isAlmostOrthonormalPBasis_iff {u : σ → K} {ρ : ℝ≥0} :
    IsAlmostOrthonormalPBasis (NormedField.valuation (K := K)) p u ρ ↔
      (∀ s, ‖u s‖ ≤ 1) ∧
        (∀ x : K, ∃ a : (σ → Fin p) → K, x = ∑ I, a I ^ p * ∏ s, u s ^ (I s : ℕ)) ∧
        ∀ (a : (σ → Fin p) → K) J, ‖a J‖ ^ p ≤ ρ * ‖∑ I, a I ^ p * ∏ s, u s ^ (I s : ℕ)‖ := by
  unfold IsAlmostOrthonormalPBasis
  simp only [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_pow,
    NNReal.coe_mul, NNReal.coe_one]

/-- **Orthonormal `p`-bases in norm form.** For `1 < p` and the norm valuation, `u` is an
orthonormal `p`-basis when its members have norm at most `1`, every element is a combination
`∑_I a_I^p u^I`, and `‖a_J‖^p ≤ ‖∑_I a_I^p u^I‖` for every coefficient. -/
theorem isOrthonormalPBasis_iff [ExpChar K p] (hp : 1 < p) {u : σ → K} :
    IsOrthonormalPBasis p (NormedField.valuation (K := K)) u ↔
      (∀ s, ‖u s‖ ≤ 1) ∧
        (∀ x : K, ∃ a : (σ → Fin p) → K, x = ∑ I, a I ^ p * ∏ s, u s ^ (I s : ℕ)) ∧
        ∀ (a : (σ → Fin p) → K) J, ‖a J‖ ^ p ≤ ‖∑ I, a I ^ p * ∏ s, u s ^ (I s : ℕ)‖ := by
  rw [← isAlmostOrthonormalPBasis_one_iff hp, isAlmostOrthonormalPBasis_iff]
  simp only [NNReal.coe_one, one_mul]

end Basis

section Spherical

/-- In an ultrametric field two closed balls meet exactly when both radii are nonnegative and the
distance of the centres is at most the larger radius. -/
theorem closedBall_inter_nonempty_iff {c c' : K} {r r' : ℝ} :
    (Metric.closedBall c r ∩ Metric.closedBall c' r').Nonempty ↔
      0 ≤ r ∧ 0 ≤ r' ∧ ‖c - c'‖ ≤ max r r' := by
  constructor
  · rintro ⟨z, hz, hz'⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hz hz'
    refine ⟨(norm_nonneg _).trans hz, (norm_nonneg _).trans hz', ?_⟩
    calc ‖c - c'‖ = ‖(c - z) + (z - c')‖ := by rw [sub_add_sub_cancel]
      _ ≤ max ‖c - z‖ ‖z - c'‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ max r r' := max_le_max (by rw [norm_sub_rev]; exact hz) hz'
  · rintro ⟨hr, hr', h⟩
    rcases le_total r r' with hle | hle
    · refine ⟨c, Metric.mem_closedBall_self hr, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact h.trans (max_eq_right hle).le
    · refine ⟨c', ?_, Metric.mem_closedBall_self hr'⟩
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      exact h.trans (max_eq_left hle).le

/-- **Spherical completeness in norm form.** The norm valuation of an ultrametric field is
spherically complete exactly when every nonempty family of closed balls that meet pairwise has a
common point. A family is a set of pairs of a centre and a radius. -/
theorem isSphericallyComplete_iff :
    IsSphericallyComplete (NormedField.valuation (K := K)) ↔
      ∀ S : Set (K × ℝ), S.Nonempty →
        (∀ a ∈ S, ∀ b ∈ S, (Metric.closedBall a.1 a.2 ∩ Metric.closedBall b.1 b.2).Nonempty) →
          (⋂ a ∈ S, Metric.closedBall a.1 a.2).Nonempty := by
  constructor
  · intro hsc S _ hS
    have key : ∀ a ∈ S, ∀ a' ∈ S, ‖a.1 - a'.1‖₊ ≤ max a.2.toNNReal a'.2.toNNReal := by
      intro a ha a' ha'
      obtain ⟨hr, hr', h⟩ := closedBall_inter_nonempty_iff.1 (hS a ha a' ha')
      rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_max, Real.coe_toNNReal _ hr,
        Real.coe_toNNReal _ hr']
      exact h
    obtain ⟨x, hx⟩ := hsc ((fun a : K × ℝ => (a.1, a.2.toNNReal)) '' S) (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
      exact key a ha a' ha')
    refine ⟨x, Set.mem_iInter₂.2 fun a ha => ?_⟩
    have hr : 0 ≤ a.2 := (closedBall_inter_nonempty_iff.1 (hS a ha a ha)).1
    have h : ‖x - a.1‖₊ ≤ a.2.toNNReal := hx _ ⟨a, ha, rfl⟩
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hr] at h
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact h
  · intro hS B hB
    rcases B.eq_empty_or_nonempty with hBe | hBne
    · exact ⟨0, fun b hb => by simp [hBe] at hb⟩
    obtain ⟨x, hx⟩ := hS ((fun b : K × ℝ≥0 => (b.1, (b.2 : ℝ))) '' B) (hBne.image _) (by
      rintro _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩
      refine closedBall_inter_nonempty_iff.2 ⟨b.2.coe_nonneg, b'.2.coe_nonneg, ?_⟩
      have h : ‖b.1 - b'.1‖₊ ≤ max b.2 b'.2 := hB b hb b' hb'
      rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_max] at h
      exact h)
    refine ⟨x, fun b hb => ?_⟩
    have h := Set.mem_iInter₂.1 hx _ ⟨b, hb, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at h
    show ‖x - b.1‖₊ ≤ b.2
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact h

end Spherical

end PBasis

namespace Polydisc

section Series

variable {K σ : Type*} [NormedField K] [IsUltrametricDist K]

/-- The seminorm attached to the norm valuation of an ultrametric normed field is the norm. -/
theorem seminormOfValuation_valuation :
    seminormOfValuation (NormedField.valuation : Valuation K ℝ≥0) (RingHom.id K) =
      normSeminorm K := by
  ext a
  simp [seminormOfValuation_apply, NormedField.valuation_apply]

/-- The sup norm on the closed unit polydisc for the norm valuation is `supNorm`. -/
theorem unitNorm_valuation (f : MvPowerSeries σ K) :
    unitNorm (NormedField.valuation : Valuation K ℝ≥0) f = supNorm f := by
  unfold unitNorm
  rw [seminormOfValuation_valuation]

/-- A series is bounded on the closed unit polydisc for the norm valuation exactly when its
coefficients are bounded in norm. -/
theorem isUnitBounded_valuation_iff {f : MvPowerSeries σ K} :
    IsUnitBounded (NormedField.valuation : Valuation K ℝ≥0) f ↔ IsBoundedSeries f := by
  unfold IsUnitBounded
  rw [seminormOfValuation_valuation]

/-- A series is restricted on the closed unit polydisc for the norm valuation exactly when its
coefficients tend to `0` in norm. -/
theorem isUnitRestricted_valuation_iff {f : MvPowerSeries σ K} :
    IsUnitRestricted (NormedField.valuation : Valuation K ℝ≥0) f ↔ IsRestrictedSeries f := by
  unfold IsUnitRestricted
  rw [seminormOfValuation_valuation]

end Series

end Polydisc

end Singularity
