/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Toric.StarSubdivision

/-!
# Projectivity over a fan is transitive

This file proves Theorem 6.5.3(2) of Volume 10 (`projectiveOverTrans`): if `F₁` subdivides `F` and is projective over `F`, and `F₂` subdivides `F₁` and is projective over `F₁`, then `F₂` is projective over `F`.

## The proof

Let `φ₁` be a support function of `F₁` over `F` and `φ₂` one of `F₂` over `F₁`. The support function of `F₂` over `F` is `φ₁ + ε φ₂` for a small rational `ε > 0`.

Let `σ ∈ F` and `σ₂ ∈ F₂` with `σ₂ ⊆ σ`. Take `σ₁ ∈ F₁` with `σ₂ ⊆ σ₁`. Then `ρ = σ₁ ∩ σ` is a face of `σ₁` (`isFace_inf_of_le`), so it is a cone of `F₁` between `σ₂` and `σ`. Take `m₁` for `φ₁` and the pair `ρ ⊆ σ`, and `m₂` for `φ₂` and the pair `σ₂ ⊆ ρ`, and put `L₁ = m₁ - φ₁` and `L₂ = m₂ - φ₂`. Then `L₁ ≥ 0` on `σ` with zeros exactly `ρ`, and `L₂ ≥ 0` on `ρ` with zeros exactly `σ₂`. The form `m₁ + ε m₂` works if `L₁ + ε L₂ ≥ 0` on `σ` with zeros exactly `σ₂`.

Each cone `κ ∈ F₂` meets `σ` in a face `κ ∩ σ = ⟨t⟩` spanned by finitely many integer vectors, and both `φ₁` and `φ₂` are linear on `κ`. So it is enough that `L₁(w) + ε L₂(w) ≥ 0` for the generators `w ∈ t`, with equality only when `L₁(w) = L₂(w) = 0`. This holds as soon as `ε |L₂(w)| < L₁(w)` whenever `L₁(w) > 0`, since `L₁(w) = 0` puts `w` in `ρ`, where `L₂ ≥ 0` (`exists_eps_cone`). There are finitely many such conditions (`exists_pos_rat_forall`).

## Main results

* `Toric.isFace_inf_of_le`: a cone inside a cone of a fan meets each cone of the fan in a face.
* `projectiveOverTrans`: Theorem 6.5.3(2).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open scoped Matrix

namespace Singularity

namespace Toric

variable {r : ℕ}

/-- Finitely many conditions, each true for all small positive rationals, hold together for all small positive rationals. -/
lemma exists_pos_rat_forall {ι : Type*} (s : Finset ι) {P : ι → ℚ → Prop}
    (h : ∀ i ∈ s, ∃ ε₀ : ℚ, 0 < ε₀ ∧ ∀ ε : ℚ, 0 < ε → ε ≤ ε₀ → P i ε) :
    ∃ ε₀ : ℚ, 0 < ε₀ ∧ ∀ ε : ℚ, 0 < ε → ε ≤ ε₀ → ∀ i ∈ s, P i ε := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ _ _ i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a s ha ih =>
    obtain ⟨ε₁, hε₁, h₁⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨ε₂, hε₂, h₂⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hle i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact h₁ ε hε (hle.trans (min_le_left _ _))
    · exact h₂ ε hε (hle.trans (min_le_right _ _)) i hi

/-- A cone `κ` inside a cone `σ'` of a fan meets every cone `σ` of the fan in a face of `κ`. -/
lemma isFace_inf_of_le {F : Set (PointedCone ℝ (Fin r → ℝ))} (hF : IsFan F)
    {σ σ' κ : PointedCone ℝ (Fin r → ℝ)} (hσ : σ ∈ F) (hσ' : σ' ∈ F) (hle : κ ≤ σ') :
    IsFace (κ ⊓ σ) κ := by
  obtain ⟨m, hm, hface⟩ := (hF.2.2.2 σ hσ σ' hσ').2
  refine ⟨m, mem_dual.mpr fun u hu => mem_dual.mp hm u (hle hu), fun u => ?_⟩
  rw [Submodule.mem_inf]
  constructor
  · rintro ⟨hκ, hσu⟩
    exact ⟨hκ, ((hface u).mp (Submodule.mem_inf.mpr ⟨hσu, hle hκ⟩)).2⟩
  · rintro ⟨hκ, hmu⟩
    exact ⟨hκ, (Submodule.mem_inf.mp ((hface u).mpr ⟨hle hκ, hmu⟩)).1⟩

/-- On a cone `⟨t⟩ ⊆ σ` where `L₁` and `L₂` are linear, `L₁ + ε L₂ ≥ 0` with zeros only in `σ₂`, for all small rationals `ε > 0`. -/
lemma exists_eps_cone {σ ρ σ₂ : PointedCone ℝ (Fin r → ℝ)} {L₁ L₂ : (Fin r → ℝ) → ℝ}
    (hL₁ : ∀ x ∈ σ, 0 ≤ L₁ x) (hL₁0 : ∀ x ∈ σ, L₁ x = 0 → x ∈ ρ)
    (hL₂ : ∀ x ∈ ρ, 0 ≤ L₂ x) (hL₂0 : ∀ x ∈ ρ, L₂ x = 0 → x ∈ σ₂)
    {t : Finset (Fin r → ℤ)} (ht : cone t ≤ σ) {ℓ₁ ℓ₂ : Fin r → ℝ}
    (hℓ : ∀ x ∈ cone t, L₁ x = ℓ₁ ⬝ᵥ x ∧ L₂ x = ℓ₂ ⬝ᵥ x) :
    ∃ ε₀ : ℚ, 0 < ε₀ ∧ ∀ ε : ℚ, 0 < ε → ε ≤ ε₀ → ∀ u ∈ cone t,
      0 ≤ L₁ u + ε * L₂ u ∧ (L₁ u + ε * L₂ u = 0 → u ∈ σ₂) := by
  obtain ⟨ε₀, hε₀, hfin⟩ := exists_pos_rat_forall t
    (P := fun w ε => 0 < L₁ (toReal w) → (ε : ℝ) * |L₂ (toReal w)| < L₁ (toReal w)) fun w _ => by
      by_cases hw : 0 < L₁ (toReal w)
      · have hpos : (0 : ℝ) < |L₂ (toReal w)| + 1 := by positivity
        obtain ⟨q, hq0, hq⟩ := exists_rat_btwn (div_pos hw hpos)
        refine ⟨q, by exact_mod_cast hq0, fun ε hε hle _ => ?_⟩
        have hq' : (q : ℝ) * (|L₂ (toReal w)| + 1) < L₁ (toReal w) := (lt_div_iff₀ hpos).mp hq
        have hle' : (ε : ℝ) ≤ q := by exact_mod_cast hle
        have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
        nlinarith [abs_nonneg (L₂ (toReal w))]
      · exact ⟨1, one_pos, fun _ _ _ h => absurd h hw⟩
  refine ⟨ε₀, hε₀, fun ε hε hle u hu => ?_⟩
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hwσ : ∀ w ∈ t, toReal w ∈ σ := fun w hw => ht (subset_cone hw)
  have hD : ∀ w ∈ t, 0 ≤ L₁ (toReal w) + ε * L₂ (toReal w) := fun w hw => by
    rcases (hL₁ _ (hwσ w hw)).lt_or_eq with h | h
    · have h1 := hfin ε hε hle w hw h
      have h2 := mul_le_mul_of_nonneg_left (neg_abs_le (L₂ (toReal w))) hε'.le
      linarith
    · rw [← h, zero_add]
      exact mul_nonneg hε'.le (hL₂ _ (hL₁0 _ (hwσ w hw) h.symm))
  obtain ⟨c, hc, rfl⟩ := mem_cone.mp hu
  have hlin : ∀ (L : (Fin r → ℝ) → ℝ) (ℓ : Fin r → ℝ), (∀ x ∈ cone t, L x = ℓ ⬝ᵥ x) →
      L (∑ w ∈ t, c w • toReal w) = ∑ w ∈ t, c w * L (toReal w) := fun L ℓ h => by
    rw [h _ hu, dotProduct_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [dotProduct_smul, smul_eq_mul, h _ (subset_cone hw)]
  have h1 := hlin L₁ ℓ₁ fun x hx => (hℓ x hx).1
  have h2 := hlin L₂ ℓ₂ fun x hx => (hℓ x hx).2
  have hsum : L₁ (∑ w ∈ t, c w • toReal w) + ε * L₂ (∑ w ∈ t, c w • toReal w) =
      ∑ w ∈ t, c w * (L₁ (toReal w) + ε * L₂ (toReal w)) := by
    rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have hterm : ∀ w ∈ t, 0 ≤ c w * (L₁ (toReal w) + ε * L₂ (toReal w)) := fun w hw =>
    mul_nonneg (hc w hw) (hD w hw)
  refine ⟨by rw [hsum]; exact Finset.sum_nonneg hterm, fun h0 => ?_⟩
  rw [hsum, Finset.sum_eq_zero_iff_of_nonneg hterm] at h0
  have hz : ∀ w ∈ t, c w * L₁ (toReal w) = 0 ∧ c w * L₂ (toReal w) = 0 := fun w hw => by
    rcases (hc w hw).lt_or_eq with hcw | hcw
    · have hDw := (mul_eq_zero.mp (h0 w hw)).resolve_left hcw.ne'
      have hL1w : L₁ (toReal w) = 0 := by
        by_contra hne
        have hpos := lt_of_le_of_ne (hL₁ _ (hwσ w hw)) (Ne.symm hne)
        have h3 := hfin ε hε hle w hw hpos
        have h4 := mul_le_mul_of_nonneg_left (neg_abs_le (L₂ (toReal w))) hε'.le
        linarith
      rw [hL1w, zero_add] at hDw
      exact ⟨by rw [hL1w, mul_zero], by rw [(mul_eq_zero.mp hDw).resolve_left hε'.ne', mul_zero]⟩
    · rw [← hcw]
      exact ⟨zero_mul _, zero_mul _⟩
  have hu1 : L₁ (∑ w ∈ t, c w • toReal w) = 0 := by
    rw [h1]
    exact Finset.sum_eq_zero fun w hw => (hz w hw).1
  have hu2 : L₂ (∑ w ∈ t, c w • toReal w) = 0 := by
    rw [h2]
    exact Finset.sum_eq_zero fun w hw => (hz w hw).2
  exact hL₂0 _ (hL₁0 _ (ht hu) hu1) hu2

lemma ratToReal_add_smul_dotProduct (m₁ m₂ : Fin r → ℚ) (ε : ℚ) (u : Fin r → ℝ) :
    ratToReal (m₁ + ε • m₂) ⬝ᵥ u = ratToReal m₁ ⬝ᵥ u + ε * (ratToReal m₂ ⬝ᵥ u) := by
  simp only [ratToReal, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_add,
    Rat.cast_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

/-- For a pair `σ₂ ⊆ σ` with `σ ∈ F` and `σ₂ ∈ F₂`, the forms `m₁ + ε m₂` work for `φ₁ + ε φ₂` for all small rationals `ε > 0`. -/
lemma exists_eps_pair {F F₁ F₂ : Set (PointedCone ℝ (Fin r → ℝ))} (hF : IsFan F)
    (hF₁ : IsFan F₁) (hF₂ : IsFan F₂) (h₁ : Subdivides F₁ F) (h₂ : Subdivides F₂ F₁)
    {φ₁ φ₂ : (Fin r → ℝ) → ℝ} (hφ₁ : IsSupportFunction F₁ F φ₁)
    (hφ₂ : IsSupportFunction F₂ F₁ φ₂) {σ σ₂ : PointedCone ℝ (Fin r → ℝ)} (hσ : σ ∈ F)
    (hσ₂ : σ₂ ∈ F₂) (hσ₂σ : σ₂ ≤ σ) :
    ∃ ε₀ : ℚ, 0 < ε₀ ∧ ∀ ε : ℚ, 0 < ε → ε ≤ ε₀ → ∃ m : Fin r → ℚ, ∀ u ∈ σ,
      φ₁ u + ε * φ₂ u ≤ ratToReal m ⬝ᵥ u ∧ (ratToReal m ⬝ᵥ u = φ₁ u + ε * φ₂ u ↔ u ∈ σ₂) := by
  classical
  obtain ⟨σ₁, hσ₁, hσ₂σ₁⟩ := h₂.1 σ₂ hσ₂
  obtain ⟨σ', hσ', hσ₁σ'⟩ := h₁.1 σ₁ hσ₁
  have hρ : σ₁ ⊓ σ ∈ F₁ := hF₁.2.2.1 σ₁ hσ₁ _ (isFace_inf_of_le hF hσ hσ' hσ₁σ')
  obtain ⟨m₁, hm₁⟩ := hφ₁.2 σ hσ _ hρ inf_le_right
  obtain ⟨m₂, hm₂⟩ := hφ₂.2 _ hρ σ₂ hσ₂ (le_inf hσ₂σ₁ hσ₂σ)
  have hm₁' : ∀ u ∈ σ, φ₁ u ≤ ratToReal m₁ ⬝ᵥ u ∧
      (ratToReal m₁ ⬝ᵥ u = φ₁ u ↔ u ∈ σ₁ ⊓ σ) := hm₁
  have hm₂' : ∀ u ∈ σ₁ ⊓ σ, φ₂ u ≤ ratToReal m₂ ⬝ᵥ u ∧
      (ratToReal m₂ ⬝ᵥ u = φ₂ u ↔ u ∈ σ₂) := hm₂
  have hL₁ : ∀ x ∈ σ, 0 ≤ ratToReal m₁ ⬝ᵥ x - φ₁ x := fun x hx => sub_nonneg.mpr (hm₁' x hx).1
  have hL₁0 : ∀ x ∈ σ, ratToReal m₁ ⬝ᵥ x - φ₁ x = 0 → x ∈ σ₁ ⊓ σ := fun x hx h =>
    (hm₁' x hx).2.mp (sub_eq_zero.mp h)
  have hL₂ : ∀ x ∈ σ₁ ⊓ σ, 0 ≤ ratToReal m₂ ⬝ᵥ x - φ₂ x := fun x hx =>
    sub_nonneg.mpr (hm₂' x hx).1
  have hL₂0 : ∀ x ∈ σ₁ ⊓ σ, ratToReal m₂ ⬝ᵥ x - φ₂ x = 0 → x ∈ σ₂ := fun x hx h =>
    (hm₂' x hx).2.mp (sub_eq_zero.mp h)
  obtain ⟨ε₀, hε₀, hfin⟩ := exists_pos_rat_forall hF₂.1.toFinset
    (P := fun κ ε => ∀ u ∈ κ ⊓ σ,
      0 ≤ (ratToReal m₁ ⬝ᵥ u - φ₁ u) + ε * (ratToReal m₂ ⬝ᵥ u - φ₂ u) ∧
        ((ratToReal m₁ ⬝ᵥ u - φ₁ u) + ε * (ratToReal m₂ ⬝ᵥ u - φ₂ u) = 0 → u ∈ σ₂))
    fun κ hκ => by
      rw [Set.Finite.mem_toFinset] at hκ
      obtain ⟨κ₁, hκ₁, hκκ₁⟩ := h₂.1 κ hκ
      obtain ⟨κ', hκ', hκ₁κ'⟩ := h₁.1 κ₁ hκ₁
      obtain ⟨n₁, hn₁⟩ := hφ₁.2 κ' hκ' κ₁ hκ₁ hκ₁κ'
      obtain ⟨n₂, hn₂⟩ := hφ₂.2 κ₁ hκ₁ κ hκ hκκ₁
      have hface := isFace_inf_of_le hF hσ hκ' (hκκ₁.trans hκ₁κ')
      obtain ⟨⟨s, hs⟩, -⟩ := hF₂.2.1 κ hκ
      rw [hs] at hface
      obtain ⟨t, -, ht⟩ := hface.exists_subset
      rw [← hs] at ht
      obtain ⟨e, he, hfn⟩ := exists_eps_cone (L₁ := fun x => ratToReal m₁ ⬝ᵥ x - φ₁ x)
        (L₂ := fun x => ratToReal m₂ ⬝ᵥ x - φ₂ x) hL₁ hL₁0 hL₂ hL₂0 (t := t)
        (by rw [← ht]; exact inf_le_right) (ℓ₁ := ratToReal m₁ - ratToReal n₁)
        (ℓ₂ := ratToReal m₂ - ratToReal n₂) fun x hx => by
          rw [← ht, Submodule.mem_inf] at hx
          have e1 : ratToReal n₁ ⬝ᵥ x = φ₁ x := (hn₁ x (hκ₁κ' (hκκ₁ hx.1))).2.mpr (hκκ₁ hx.1)
          have e2 : ratToReal n₂ ⬝ᵥ x = φ₂ x := (hn₂ x (hκκ₁ hx.1)).2.mpr hx.1
          exact ⟨by rw [sub_dotProduct, e1], by rw [sub_dotProduct, e2]⟩
      exact ⟨e, he, fun ε hε hle u hu => hfn ε hε hle u (by rw [← ht]; exact hu)⟩
  refine ⟨ε₀, hε₀, fun ε hε hle => ⟨m₁ + ε • m₂, fun u hu => ?_⟩⟩
  have hM := ratToReal_add_smul_dotProduct m₁ m₂ ε u
  have hsupp : u ∈ support F₂ := by
    rw [h₂.2.trans h₁.2]
    exact Set.mem_iUnion₂.mpr ⟨σ, hσ, hu⟩
  obtain ⟨κ, hκ, huκ⟩ := Set.mem_iUnion₂.mp hsupp
  obtain ⟨hD, hD0⟩ := hfin ε hε hle κ (hF₂.1.mem_toFinset.mpr hκ) u
    (Submodule.mem_inf.mpr ⟨huκ, hu⟩)
  refine ⟨by rw [hM]; linarith, fun h => hD0 (by rw [hM] at h; linarith), fun h2 => ?_⟩
  have hρu : u ∈ σ₁ ⊓ σ := Submodule.mem_inf.mpr ⟨hσ₂σ₁ h2, hu⟩
  rw [hM, (hm₁' u hu).2.mpr hρu, (hm₂' u hρu).2.mpr h2]

end Toric

open Toric

/-- Theorem 6.5.3(2): if `F₁` subdivides `F` and is projective over `F`, and `F₂` subdivides `F₁` and is projective over `F₁`, then `F₂` is projective over `F`. -/
theorem projectiveOverTrans : ProjectiveOverTrans := by
  intro r F F₁ F₂ hF hF₁ hF₂ h₁ h₂ ⟨φ₁, hφ₁⟩ ⟨φ₂, hφ₂⟩
  classical
  obtain ⟨ε₀, hε₀, hfin⟩ := exists_pos_rat_forall (hF.1.prod hF₂.1).toFinset
    (P := fun p ε => p.2 ≤ p.1 → ∃ m : Fin r → ℚ, ∀ u ∈ p.1,
      φ₁ u + ε * φ₂ u ≤ ratToReal m ⬝ᵥ u ∧ (ratToReal m ⬝ᵥ u = φ₁ u + ε * φ₂ u ↔ u ∈ p.2))
    fun p hp => by
      rw [Set.Finite.mem_toFinset, Set.mem_prod] at hp
      by_cases hle : p.2 ≤ p.1
      · obtain ⟨e, he, hfn⟩ := exists_eps_pair hF hF₁ hF₂ h₁ h₂ hφ₁ hφ₂ hp.1 hp.2 hle
        exact ⟨e, he, fun ε hε hεe _ => hfn ε hε hεe⟩
      · exact ⟨1, one_pos, fun _ _ _ h => absurd h hle⟩
  refine ⟨fun u => φ₁ u + ε₀ * φ₂ u, fun u hu => ?_, fun σ hσ σ₂ hσ₂ hle => ?_⟩
  · have h1 := hφ₁.1 u hu
    have h2 := hφ₂.1 u (by rw [h₁.2]; exact hu)
    have hε : (0 : ℝ) ≤ ε₀ := by exact_mod_cast hε₀.le
    exact add_nonneg h1 (mul_nonneg hε h2)
  · exact hfin ε₀ hε₀ le_rfl (σ, σ₂) ((hF.1.prod hF₂.1).mem_toFinset.mpr ⟨hσ, hσ₂⟩) hle

end Singularity
