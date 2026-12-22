/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.PoleDivisibleCore

/-!
# Pole divisibility of regular local charts

Let `C` be a regular local chart of `L` with ring `R`, and `a` a Gauss tuple of radius `1` over `L`, in a field `κ` whose transcendence degree over `k` exceeds both `ℵ₀` and `#k`. This file shows that `(C, a)` is pole divisible (`Charts.IsPoleDivisible`): if `s = Σ_e d_e (v a_{i₀})^e` has all its tails in `H(C, a)` and `s / μ ∈ H(C, a)` for a monomial `μ`, then `v^e d_e / μ ∈ R` for every `e`.

## Main results

* `Charts.IsRegularLocalChart.isPoleDivisible`: pole divisibility of `(C, a)`.

## The proofs

A monomial is `μ = ε ∏_j z_j^{m_j}` with `ε` a unit of `R`. Let `w = ∏_j z_j^{n_j}`, where `n_j` is the negative part of `m_j`, so that `∏_j z_j^{m_j} = ∏_j z_j^{p_j} / w` with `p_j` the positive part. Multiplying `s` and every `d_e` by `w ∈ R` keeps the tails in `H(C, a)` (when `v^E = 0` the sum is finite and the tail is `0`), and `s w / ∏_j z_j^{p_j} = ε · s / μ` lies in `H(C, a)`. So `Charts.IsRegularLocalChart.pole_core` gives `v^e d_e w / ∏_j z_j^{p_j} ∈ R`, and dividing by the unit `ε` gives `v^e d_e / μ ∈ R`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace IsRegularLocalChart

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- **Pole divisibility.** For a regular local chart `C` of `L` and a Gauss tuple `a` of radius
`1` over `L`, in a field `κ` of transcendence degree over `k` larger than `ℵ₀` and `#k`, the pair
`(C, a)` is pole divisible. -/
theorem isPoleDivisible (hC : IsRegularLocalChart L C) {N : ℕ} {a : Fin N → Ω}
    (ha : IsGaussTuple L a fun _ => 1) (h0 : Cardinal.aleph0 < Algebra.trdeg k κ)
    (h1 : Cardinal.mk k < Algebra.trdeg k κ) : IsPoleDivisible C a := by
  classical
  intro i₀ v hv hv1 d hd hs μ hμ htail hsμ e
  obtain ⟨ε, ⟨hεR, hε0, hεiR⟩, m, rfl⟩ := hμ
  set S := hs.family.hsum
  set w := ∏ j, C.z j ^ (-m j).toNat with hw
  have hwR : w ∈ C.ring := prod_mem fun j _ => pow_mem (hC.z_mem j) _
  have hw0 : w ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hC.z_ne_zero j)
  have hp0 : ∏ j, C.z j ^ (m j).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hC.z_ne_zero j)
  have hmon : ∏ j, C.z j ^ m j = (∏ j, C.z j ^ (m j).toNat) / w := by
    rw [hw, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hC.z_ne_zero j), Int.toNat_sub_toNat_neg]
  -- multiply `s` and every `d_e` by `w`
  have hsw : ∀ E, ∑ e ∈ Finset.range E, d e * w * (v * a i₀) ^ e =
      (∑ e ∈ Finset.range E, d e * (v * a i₀) ^ e) * w := fun E => by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hT : ∀ E : ℕ, ∃ T ∈ chartHensel C a,
      S * w = ∑ e ∈ Finset.range E, d e * w * (v * a i₀) ^ e + v ^ E * T := by
    intro E
    rw [hsw]
    by_cases hvE : v ^ E = 0
    · refine ⟨0, (chartHenselSubring C a).zero_mem, ?_⟩
      have hv0 : v = 0 := by_contra fun h => pow_ne_zero E h hvE
      have hsum : S = ∑ e ∈ Finset.range E, d e * (v * a i₀) ^ e :=
        hs.hsum_eq_sum fun e' he' => by
          have he'0 : e' ≠ 0 := by
            rintro rfl
            rcases Nat.eq_zero_or_pos E with rfl | hE
            · simp at hvE
            · exact he' (Finset.mem_range.2 hE)
          rw [hv0, zero_mul, zero_pow he'0, mul_zero]
      rw [hsum, mul_zero, add_zero]
    · refine ⟨(S - ∑ e ∈ Finset.range E, d e * (v * a i₀) ^ e) / v ^ E * w,
        (chartHenselSubring C a).mul_mem (htail E) (mem_chartHenselSubring_of_mem_ring hwR), ?_⟩
      linear_combination (-w) * div_mul_cancel₀ (S - ∑ e ∈ Finset.range E,
        d e * (v * a i₀) ^ e) hvE
  have hs' : S * w / ∏ j, C.z j ^ (m j).toNat ∈ chartHensel C a := by
    have heq : S * w / ∏ j, C.z j ^ (m j).toNat = ε * (S / (ε * ∏ j, C.z j ^ m j)) := by
      rw [hmon]
      field_simp
    rw [heq]
    exact (chartHenselSubring C a).mul_mem (mem_chartHenselSubring_of_mem_ring hεR) hsμ
  have hcore := pole_core hC ha h0 h1 i₀ hv hv1 (d := fun e => d e * w)
    (fun e => mul_mem (hd e) hwR) hT (fun j => (m j).toNat) hs' e
  have heq : v ^ e * d e / (ε * ∏ j, C.z j ^ m j) =
      ε⁻¹ * (v ^ e * (d e * w) / ∏ j, C.z j ^ (m j).toNat) := by
    rw [hmon]
    field_simp
  rw [heq]
  exact mul_mem hεiR hcore

end IsRegularLocalChart

end Singularity.Charts
