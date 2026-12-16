/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.AxisLetter
import Singularity.Charts.Proof.PoleDivisible
import Singularity.Charts.Proof.TinyRadiusPrep

/-!
# Tight `C♭`: integral scaled coefficients at a pin

Let `C` be a chart with ring `R`, `a` a tuple with `(C, a)` pole divisible (`Charts.IsPoleDivisible`), and `Φ` an isometric automorphism of `Ω` stable at `C`. Let `α : L → L⟦X⟧` be a ring map with constant coefficient the identity, `v ∈ R` with `|v| < 1`, and `P ⊆ L` a set on which `Φ` is an axis family of `α` at the parameter `v a_{i₀}` (`Charts.IsAxisFamily`): for `f ∈ P`, `Φ(f) = Σ_e coeff_e α(f) (v a_{i₀})^e`. Suppose the coefficients `coeff_e α(f)` lie in `R` for `f ∈ P`, every tail of these sums divided by the matching power of `v` lies in `H(C, a)`, and every `f ∈ R` has a monomial denominator in `P`: a monomial `μ ∈ P` of `C` with `f μ ∈ P`. Then `v^e coeff_e α(f) ∈ R` for every `f ∈ R`, and `v^e coeff_e α(z_i) / z_i ∈ R` for every monomial coordinate `z_i`. These are clauses (3b) of a flat solution at a pin of the tight descent.

The proof applies pole divisibility to the sums `Φ(μ)` and `Φ(f μ)` over the denominator `μ`, and to `Φ(z_i μ)` over `z_i μ`. The needed quotients lie in `H(C, a)`: `Φ(μ) / μ` is a product of `Φ(e) / e` for a unit `e` of `R` and of powers of `Φ(z_i) / z_i`, which lie in `H(C, a)` by stability and have inverses there since `Φ` is isometric. The subgroup of rescaled units then removes the denominators.

## Main definitions and results

* `Charts.ne_zero_of_isMonomial`: a monomial of a chart with nonzero coordinates is nonzero.
* `Charts.map_div_mem_chartHensel_of_isMonomial`: for `Φ` isometric and stable at `C`, `Φ(μ) / μ ∈ H(C, a)` for every monomial `μ` of `C`.
* `Charts.scaled_mem_ring_of_isPoleDivisible`: the scaled coefficients of `α` on `R`, and those of the monomial coordinates divided by the coordinate, lie in `R`.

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

variable {C : Chart k κ} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {Φ : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}

/-- A monomial of a chart whose monomial coordinates are nonzero is nonzero. -/
theorem ne_zero_of_isMonomial (hz : ∀ i, C.z i ≠ 0) {μ : Ω} (hμ : IsMonomial C μ) : μ ≠ 0 := by
  obtain ⟨e, ⟨_, he0, _⟩, m, rfl⟩ := hμ
  exact mul_ne_zero he0 (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hz i))

/-- For `Φ` isometric and stable at `C`, and a monomial `μ` of `C`, `Φ(μ) / μ ∈ H(C, a)`: it is
`Φ(e) e⁻¹ ∏ (Φ(z_i) / z_i)^{m_i}`, and each `Φ(z_i) / z_i` lies in `H(C, a)` with absolute value
`1`, so its inverse does too. -/
theorem map_div_mem_chartHensel_of_isMonomial (hz : ∀ i, C.z i ≠ 0) (hΦ : IsStableAt C a Φ)
    (hΦi : IsIsometric Φ) {μ : Ω} (hμ : IsMonomial C μ) : Φ μ / μ ∈ chartHensel C a := by
  set H := hensClosure (Subring.closure ((C.ring : Set Ω) ∪ Set.range a))
  change Φ μ / μ ∈ H
  have hR : ∀ f ∈ C.ring, f ∈ H := fun f hf =>
    le_hensClosure _ (Subring.subset_closure (Or.inl hf))
  have hmap : ∀ f ∈ H, Φ f ∈ H := fun f hf => by
    have h : Φ f ∈ Φ '' chartHensel C a := ⟨f, hf, rfl⟩
    rw [hΦ.1] at h
    exact h
  have hzi : ∀ i, (Φ (C.z i) / C.z i)⁻¹ ∈ H := fun i => by
    refine (isHenselClosed_hensClosure _).1 _ (hΦ.2 i) ?_
    rw [map_div₀, hΦi, div_self ((Valuation.ne_zero_iff _).2 (hz i))]
  have hzpow : ∀ i (n : ℤ), (Φ (C.z i) / C.z i) ^ n ∈ H := fun i n => by
    rcases n with n | n
    · rw [Int.ofNat_eq_natCast, zpow_natCast]
      exact H.pow_mem (hΦ.2 i) n
    · rw [zpow_negSucc, ← inv_pow]
      exact H.pow_mem (hzi i) _
  obtain ⟨e, ⟨he, -, hei⟩, m, rfl⟩ := hμ
  rw [map_mul, mul_div_mul_comm, map_prod, ← Finset.prod_div_distrib]
  simp only [map_zpow₀, ← div_zpow]
  refine H.mul_mem ?_ (H.prod_mem fun i _ => hzpow i (m i))
  rw [div_eq_mul_inv]
  exact H.mul_mem (hmap e (hR e he)) (hR _ hei)

/-- **Clauses (3b) at a pin, from pole divisibility.** Let `(C, a)` be pole divisible, `Φ` isometric
and stable at `C`, and `α : L → L⟦X⟧` a ring map with constant coefficient the identity, with
`R ⊆ L` and `v ∈ R` with `|v| < 1`. Let `P ⊆ L` be a set on which `Φ` is an axis family of `α` at
`v a_{i₀}`, with coefficients in `R`, with every tail
`(Φ(f) - Σ_{e < E} coeff_e α(f) (v a_{i₀})^e) / v^E` in `H(C, a)`, and such that every `f ∈ R` has
a monomial `μ ∈ P` of `C` with `f μ ∈ P`. Then `v^e coeff_e α(f) ∈ R` for `f ∈ R`, and
`v^e coeff_e α(z_i) / z_i ∈ R`. -/
theorem scaled_mem_ring_of_isPoleDivisible (hz : ∀ i, C.z i ≠ 0) (hzR : ∀ i, C.z i ∈ C.ring)
    (hPD : IsPoleDivisible C a) (hΦ : IsStableAt C a Φ) (hΦi : IsIsometric Φ)
    {L : IntermediateField k Ω} {α : L →+* PowerSeries L}
    (hα0 : ∀ f : L, PowerSeries.constantCoeff (α f) = f) (hRL : ∀ f ∈ C.ring, f ∈ L) {v : Ω}
    (hv : v ∈ C.ring) (hv1 : absVal v < 1) {i₀ : Fin N} {P : Set Ω} (hPL : P ⊆ L)
    (hax : IsAxisFamily L α P v a i₀ Φ)
    (hcoef : ∀ f ∈ P, ∀ e, seriesCoeff L α e f ∈ C.ring)
    (htail : ∀ f ∈ P, ∀ E : ℕ,
      (Φ f - ∑ e ∈ Finset.range E, seriesCoeff L α e f * (v * a i₀) ^ e) / v ^ E ∈
        chartHensel C a)
    (hden : ∀ f ∈ C.ring, ∃ μ ∈ P, IsMonomial C μ ∧ f * μ ∈ P) :
    (∀ f ∈ C.ring, ∀ e, v ^ e * seriesCoeff L α e f ∈ C.ring) ∧
      ∀ i e, v ^ e * seriesCoeff L α e (C.z i) / C.z i ∈ C.ring := by
  set H := hensClosure (Subring.closure ((C.ring : Set Ω) ∪ Set.range a))
  have hmapR : ∀ f ∈ C.ring, Φ f ∈ H := fun f hf => by
    have h : Φ f ∈ Φ '' chartHensel C a :=
      ⟨f, le_hensClosure _ (Subring.subset_closure (Or.inl hf)), rfl⟩
    rw [hΦ.1] at h
    exact h
  have hstep : ∀ x ∈ P, ∀ μ : Ω, IsMonomial C μ → Φ x / μ ∈ chartHensel C a →
      ∀ e, v ^ e * seriesCoeff L α e x / μ ∈ C.ring := fun x hx μ hμ hxμ => by
    obtain ⟨hs, hΦx⟩ := hax.1 x hx
    have hs' : IsSmall fun e => seriesCoeff L α e x * (v * a i₀) ^ e := hs
    have hΦx' : Φ x = hs'.family.hsum := hΦx
    refine hPD i₀ hv hv1 (hcoef x hx) hs' hμ (fun E => ?_) ?_
    · rw [← hΦx']
      exact htail x hx E
    · rw [← hΦx']
      exact hxμ
  have hratio : ∀ {μ : Ω}, IsMonomial C μ → Φ μ / μ ∈ H := fun hμ =>
    map_div_mem_chartHensel_of_isMonomial hz hΦ hΦi hμ
  have hne : ∀ {μ : Ω} (hμ : μ ∈ L), μ ≠ 0 → (⟨μ, hμ⟩ : L) ≠ 0 := fun hμ h0 h =>
    h0 (by simpa using congrArg (fun y : L => (y : Ω)) h)
  have hvL : v ∈ L := hRL v hv
  refine ⟨fun f hf e => ?_, fun i e => ?_⟩
  · obtain ⟨μ, hμP, hμ, hfμ⟩ := hden f hf
    refine rescaled_mem_of_mul α hα0 ⟨v, hvL⟩ C.ring (x := ⟨f, hRL f hf⟩) (b := ⟨μ, hPL hμP⟩)
      (hne _ (ne_zero_of_isMonomial hz hμ)) (hstep μ hμP μ hμ (hratio hμ)) (hstep _ hfμ μ hμ ?_) e
    change Φ (f * μ) / μ ∈ H
    rw [map_mul, mul_div_assoc]
    exact H.mul_mem (hmapR f hf) (hratio hμ)
  · obtain ⟨μ, hμP, hμ, hzμ⟩ := hden (C.z i) (hzR i)
    have hν : IsMonomial C (C.z i * μ) := isMonomial_mul hz (isMonomial_z i) hμ
    exact rescaled_div_mem_of_mul_div α hα0 ⟨v, hvL⟩ C.ring (x := ⟨C.z i, hRL _ (hzR i)⟩)
      (b := ⟨μ, hPL hμP⟩) (hne _ (hz i)) (hne _ (ne_zero_of_isMonomial hz hμ))
      (hstep μ hμP μ hμ (hratio hμ)) (hstep _ hzμ _ hν (hratio hν)) e

end Singularity.Charts
