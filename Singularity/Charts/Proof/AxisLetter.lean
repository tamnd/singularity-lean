/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.FlowFamilyLaw
import Singularity.Charts.Translation

/-!
# The axis letter of a non-tight family

Let `α : L → L⟦X⟧` be norm-nonincreasing at `ρ` and not tight at `ρ`. An axis family of `α` on a
set `R` is an automorphism `Φ` of `Ω = κ((t^ℝ))` that fixes `z` and is given on `R` by the series
`Φ(f) = ∑_e coeff_e α(f) · (z a_{i₀})^e`, a small family in the sense of `Charts.IsSmall`. The
letter is the move of the tuple `a` by `Φ`, at the parameter `a_{i₀}` with `|a_{i₀}| ≤ 1` and with
`|z| ≤ ρ`.

The letter is graded trivial in the uniform form: each element `f` of `L` has its own constant
`θ < 1` with `|Q'(f) - Q(f)| ≤ θ |f|` for every move `Moves L' c Φ Q c' Q'`. A fixed constant for
all of `L` is false in general, so the constant depends on `f`. The constants are closed under
products, inverses and quotients, so a finite set of elements has one constant, their maximum.
Moves realize the letter: a move of `Φ` sends `f ∈ R` to the series of the moved coefficients at
the moved parameter.

A move has an isometric `j` with `j(a) = a'`, so `|a'_{i₀}| = |a_{i₀}|`: moves of one letter do
not reach smaller parameters. A translate at a parameter `c z a_{i₀}` with `|c| < 1` is instead
the letter of the family at `c z`, which is again an axis family with `|c z| ≤ ρ`, so every
result here applies to it unchanged.

## Main results

* `Charts.IsAxisFamily.absVal_sub_lt`: `|Φ(f) - f| < |f|` for `0 ≠ f ∈ R ∩ L`.
* `Charts.isUnifGradedTrivialAt_iff`: uniform graded triviality at `f ∈ L` is `|g f - f| ≤ θ |f|`.
* `Charts.IsUnifGradedTrivialAt.mul`, `.inv`, `.div`, `Charts.exists_isUnifGradedTrivialAt_finset`.
* `Charts.IsAxisFamily.isUnifGradedTrivialAt`: the letter is graded trivial at every `f ∈ L`, given
  an affine model of `L` inside `R`.
* `Charts.IsAxisFamily.moves_eq`: the Moves realization of the letter.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- The `e`-th term `coeff_e α(f) · b^e` of the series of `α` at `f` and the parameter `b`. -/
def axisTerm (L : IntermediateField k Ω) (α : L → PowerSeries L) (b f : Ω) (e : ℕ) : Ω :=
  seriesCoeff L α e f * b ^ e

/-- The automorphism `Φ` of `Ω` is an axis family of `α` on `R` at the parameter `z a_{i₀}`: for
`f ∈ R` the terms `coeff_e α(f) · (z a_{i₀})^e` form a small family with sum `Φ(f)`, and `Φ`
fixes `z`. -/
def IsAxisFamily (L : IntermediateField k Ω) (α : L → PowerSeries L) (R : Set Ω) (z : Ω)
    {N : ℕ} (a : Fin N → Ω) (i₀ : Fin N) (Φ : Ω ≃+* Ω) : Prop :=
  (∀ f ∈ R, ∃ h : IsSmall (axisTerm L α (z * a i₀) f), Φ f = h.family.hsum) ∧ Φ z = z

/-- The automorphism `g` is uniformly graded trivial at `f` over `(L, a)`: there is `θ < 1` with
`|Q'(f) - Q(f)| ≤ θ |f|` for every move `Moves L a g Q a' Q'`. The constant depends on `f`. -/
def IsUnifGradedTrivialAt (L : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) (g : Ω ≃+* Ω)
    (f : Ω) : Prop :=
  ∃ θ : ℝ≥0, θ < 1 ∧ ∀ (Q Q' : Ω → Ω) (a' : Fin N → Ω), Moves L a g Q a' Q' →
    absVal (Q' f - Q f) ≤ θ * absVal f

variable {L : IntermediateField k (HahnSeries ℝ κ)} {α : L → PowerSeries L}

/-- The coefficients of `α` lie in `L`. -/
theorem seriesCoeff_mem (L : IntermediateField k Ω) (α : L → PowerSeries L) (e : ℕ) (f : Ω) :
    seriesCoeff L α e f ∈ L :=
  (PowerSeries.coeff e (α (ofAmbient L f))).2

/-- The term of degree `0` is `f` itself, when `α` has constant coefficient the identity. -/
theorem axisTerm_zero (hα : ∀ f : L, PowerSeries.constantCoeff (α f) = f) (b : Ω) {f : Ω}
    (hf : f ∈ L) : axisTerm L α b f 0 = f := by
  rw [axisTerm, pow_zero, mul_one, seriesCoeff, PowerSeries.coeff_zero_eq_constantCoeff_apply, hα,
    ofAmbient_of_mem hf]

/-- For `α` not tight at `ρ` and `|b| ≤ ρ`, the terms of degree `e ≥ 1` are smaller than `f`. -/
theorem absVal_axisTerm_lt {ρ : ℝ≥0} (hρ : IsNormNonincreasingAt L α ρ) (hnt : ¬ IsTightAt L α ρ)
    {b f : Ω} (hb : absVal b ≤ ρ) (hf : f ∈ L) (hf0 : f ≠ 0) {e : ℕ} (he : e ≠ 0) :
    absVal (axisTerm L α b f e) < absVal f := by
  have hle : absVal (seriesCoeff L α e f) * ρ ^ e ≤ absVal f := hρ ⟨f, hf⟩ e
  have hne : absVal (seriesCoeff L α e f) * ρ ^ e ≠ absVal f := fun heq =>
    hnt ⟨hρ, ⟨f, hf⟩, fun h => hf0 (by simpa using congrArg Subtype.val h), e,
      Nat.one_le_iff_ne_zero.2 he, heq⟩
  rw [axisTerm, map_mul, map_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hb e) zero_le).trans_lt
    (lt_of_le_of_ne hle hne)

variable {R : Set (HahnSeries ℝ κ)} {z : HahnSeries ℝ κ} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {i₀ : Fin N} {Φ : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}

/-- **The axis letter moves strictly.** For a family `α` that is not tight at `ρ`, with `|z| ≤ ρ`
and `|a_{i₀}| ≤ 1`, the letter moves each `0 ≠ f ∈ R ∩ L` by less than `|f|`. -/
theorem IsAxisFamily.absVal_sub_lt (hΦ : IsAxisFamily L α R z a i₀ Φ)
    (hα : ∀ f : L, PowerSeries.constantCoeff (α f) = f) {ρ : ℝ≥0}
    (hρ : IsNormNonincreasingAt L α ρ) (hnt : ¬ IsTightAt L α ρ) (hz : absVal z ≤ ρ)
    (ha : absVal (a i₀) ≤ 1) {f : Ω} (hfR : f ∈ R) (hfL : f ∈ L) (hf0 : f ≠ 0) :
    absVal (Φ f - f) < absVal f := by
  classical
  obtain ⟨h, hΦf⟩ := hΦ.1 f hfR
  have hb : absVal (z * a i₀) ≤ ρ := by
    rw [map_mul]
    simpa using mul_le_mul' hz ha
  have hpos : 0 < absVal f := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hf0)
  have hsub : Φ f - f = (h.family - HahnSeries.SummableFamily.single 0 f).hsum := by
    rw [HahnSeries.SummableFamily.hsum_sub, HahnSeries.SummableFamily.hsum_single, hΦf]
  rw [hsub]
  by_cases h0 : (h.family - HahnSeries.SummableFamily.single 0 f).hsum = 0
  · rw [h0, map_zero]
    exact hpos
  obtain ⟨e, he⟩ := exists_absVal_hsum_le _ h0
  refine he.trans_lt ?_
  rw [HahnSeries.SummableFamily.sub_apply, IsSmall.family_apply,
    HahnSeries.SummableFamily.single_toFun]
  rcases eq_or_ne e 0 with rfl | he0
  · rw [Pi.single_eq_same, axisTerm_zero hα _ hfL, sub_self, map_zero]
    exact hpos
  · rw [Pi.single_eq_of_ne he0, sub_zero]
    exact absVal_axisTerm_lt hρ hnt hb hfL hf0 he0

/-- The trivial move of `g`: `Q = id`, `a' = a`, `Q' = g`, with `j` the identity. -/
theorem moves_refl (L : IntermediateField k Ω) (a : Fin N → Ω) (g : Ω ≃+* Ω) :
    Moves L a g id a g :=
  ⟨RingEquiv.refl _, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

variable {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} {f f₁ f₂ : HahnSeries ℝ κ}

/-- Uniform graded triviality at `f ∈ L` is the bound `|g f - f| ≤ θ |f|` with `θ < 1`: a move
`Moves L a g Q a' Q'` acts on `L` as `j` and `j ∘ g` with `j` isometric. -/
theorem isUnifGradedTrivialAt_iff (hf : f ∈ L) :
    IsUnifGradedTrivialAt L a g f ↔ ∃ θ : ℝ≥0, θ < 1 ∧ absVal (g f - f) ≤ θ * absVal f := by
  refine ⟨fun ⟨θ, hθ, h⟩ => ⟨θ, hθ, h id g a (moves_refl L a g)⟩,
    fun ⟨θ, hθ, h⟩ => ⟨θ, hθ, ?_⟩⟩
  rintro Q Q' a' ⟨j, hj, hjQ, -, hQ'⟩
  rw [hQ' f hf, ← hjQ f hf, ← map_sub, hj]
  exact h

/-- Graded triviality at `f ∈ L` from the strict bound `|g f - f| < |f|`, with `θ = |g f - f| / |f|`. -/
theorem isUnifGradedTrivialAt_of_absVal_sub_lt (hf : f ∈ L)
    (h : f ≠ 0 → absVal (g f - f) < absVal f) : IsUnifGradedTrivialAt L a g f := by
  rw [isUnifGradedTrivialAt_iff hf]
  rcases eq_or_ne f 0 with rfl | hf0
  · exact ⟨0, zero_lt_one, by simp⟩
  have hpos : 0 < absVal f := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hf0)
  exact ⟨absVal (g f - f) / absVal f, (div_lt_one hpos).2 (h hf0),
    (div_mul_cancel₀ _ hpos.ne').ge⟩

/-- An element of `L` fixed by `g` is a point of uniform graded triviality, with `θ = 0`. -/
theorem isUnifGradedTrivialAt_of_map_eq (hf : f ∈ L) (h : g f = f) :
    IsUnifGradedTrivialAt L a g f :=
  isUnifGradedTrivialAt_of_absVal_sub_lt hf fun hf0 => by
    rw [h, sub_self, map_zero]
    exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hf0)

/-- A uniform graded-trivial bound keeps the absolute value from above: `|g f| ≤ |f|`. -/
theorem absVal_map_le_of_absVal_sub_le {θ : ℝ≥0} (hθ : θ < 1)
    (h : absVal (g f - f) ≤ θ * absVal f) : absVal (g f) ≤ absVal f :=
  calc absVal (g f) = absVal ((g f - f) + f) := by rw [sub_add_cancel]
    _ ≤ max (absVal (g f - f)) (absVal f) := Valuation.map_add _ _ _
    _ ≤ absVal f := max_le (h.trans (mul_le_of_le_one_left zero_le hθ.le)) le_rfl

/-- Uniform graded triviality is closed under products, with the larger constant. -/
theorem IsUnifGradedTrivialAt.mul (h₁ : IsUnifGradedTrivialAt L a g f₁)
    (h₂ : IsUnifGradedTrivialAt L a g f₂) (hf₁ : f₁ ∈ L) (hf₂ : f₂ ∈ L) :
    IsUnifGradedTrivialAt L a g (f₁ * f₂) := by
  rw [isUnifGradedTrivialAt_iff hf₁] at h₁
  rw [isUnifGradedTrivialAt_iff hf₂] at h₂
  rw [isUnifGradedTrivialAt_iff (L.mul_mem hf₁ hf₂)]
  obtain ⟨θ, hθ, hθ₁⟩ := h₁
  obtain ⟨η, hη, hη₂⟩ := h₂
  refine ⟨max θ η, max_lt hθ hη, ?_⟩
  have hg₁ := absVal_map_le_of_absVal_sub_le hθ hθ₁
  have key : g (f₁ * f₂) - f₁ * f₂ = g f₁ * (g f₂ - f₂) + (g f₁ - f₁) * f₂ := by
    rw [map_mul]
    ring
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_) <;> rw [map_mul, map_mul]
  · calc absVal (g f₁) * absVal (g f₂ - f₂) ≤ absVal f₁ * (η * absVal f₂) := mul_le_mul' hg₁ hη₂
      _ = η * (absVal f₁ * absVal f₂) := mul_left_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le
  · calc absVal (g f₁ - f₁) * absVal f₂ ≤ θ * absVal f₁ * absVal f₂ :=
          mul_le_mul_of_nonneg_right hθ₁ zero_le
      _ = θ * (absVal f₁ * absVal f₂) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le

/-- Uniform graded triviality is closed under inverses, with the same constant. -/
theorem IsUnifGradedTrivialAt.inv (h : IsUnifGradedTrivialAt L a g f) (hf : f ∈ L) :
    IsUnifGradedTrivialAt L a g f⁻¹ := by
  rw [isUnifGradedTrivialAt_iff hf] at h
  rw [isUnifGradedTrivialAt_iff (L.inv_mem hf)]
  obtain ⟨θ, hθ, hθf⟩ := h
  refine ⟨θ, hθ, ?_⟩
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  have hpos : 0 < absVal f := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hf0)
  have hlt : absVal (g f - f) < absVal f := hθf.trans_lt (mul_lt_of_lt_one_left hpos hθ)
  have hgf : absVal (g f) = absVal f := by
    rw [← sub_add_cancel (g f) f]
    exact Valuation.map_add_eq_of_lt_right _ hlt
  have hg0 : g f ≠ 0 := fun h0 => hpos.ne' (by rw [← hgf, h0, map_zero])
  rw [map_inv₀ g f, inv_sub_inv hg0 hf0, map_div₀, map_mul, hgf, Valuation.map_sub_swap,
    map_inv₀ absVal f, div_le_iff₀ (mul_pos hpos hpos)]
  calc absVal (g f - f) ≤ θ * absVal f := hθf
    _ = θ * (absVal f)⁻¹ * (absVal f * absVal f) := by
      rw [mul_assoc, ← mul_assoc (absVal f)⁻¹, inv_mul_cancel₀ hpos.ne', one_mul]

/-- Uniform graded triviality is closed under quotients. -/
theorem IsUnifGradedTrivialAt.div (h₁ : IsUnifGradedTrivialAt L a g f₁)
    (h₂ : IsUnifGradedTrivialAt L a g f₂) (hf₁ : f₁ ∈ L) (hf₂ : f₂ ∈ L) :
    IsUnifGradedTrivialAt L a g (f₁ / f₂) := by
  rw [div_eq_mul_inv]
  exact h₁.mul (h₂.inv hf₂) hf₁ (L.inv_mem hf₂)

/-- A finite set of points of uniform graded triviality has one constant, the largest. -/
theorem exists_isUnifGradedTrivialAt_finset {S : Finset Ω}
    (h : ∀ f ∈ S, IsUnifGradedTrivialAt L a g f) :
    ∃ θ : ℝ≥0, θ < 1 ∧ ∀ f ∈ S, ∀ (Q Q' : Ω → Ω) (a' : Fin N → Ω), Moves L a g Q a' Q' →
      absVal (Q' f - Q f) ≤ θ * absVal f := by
  choose! θ hθ hθf using h
  exact ⟨S.sup θ, (Finset.sup_lt_iff (by simp)).2 hθ, fun f hf Q Q' a' hm =>
    (hθf f hf Q Q' a' hm).trans (mul_le_mul_of_nonneg_right (Finset.le_sup hf) zero_le)⟩

variable {M : ℕ} (c : Fin M → HahnSeries ℝ κ)

/-- **Graded triviality on `R`.** The letter of a non-tight family is uniformly graded trivial at
each `f ∈ R ∩ L`, over every field `L'` containing `f` and every tuple `c`. -/
theorem IsAxisFamily.isUnifGradedTrivialAt_of_mem (hΦ : IsAxisFamily L α R z a i₀ Φ)
    (hα : ∀ f : L, PowerSeries.constantCoeff (α f) = f) {ρ : ℝ≥0}
    (hρ : IsNormNonincreasingAt L α ρ) (hnt : ¬ IsTightAt L α ρ) (hz : absVal z ≤ ρ)
    (ha : absVal (a i₀) ≤ 1) {L' : IntermediateField k Ω} (hfR : f ∈ R) (hfL : f ∈ L)
    (hfL' : f ∈ L') : IsUnifGradedTrivialAt L' c Φ f :=
  isUnifGradedTrivialAt_of_absVal_sub_lt hfL' fun hf0 =>
    hΦ.absVal_sub_lt hα hρ hnt hz ha hfR hfL hf0

/-- **Graded triviality on `L`.** If `R` contains an affine model `A` of `L`, the letter of a
non-tight family is uniformly graded trivial at every `f ∈ L`, over every field `L' ⊇ L`. -/
theorem IsAxisFamily.isUnifGradedTrivialAt (hΦ : IsAxisFamily L α R z a i₀ Φ)
    (hα : ∀ f : L, PowerSeries.constantCoeff (α f) = f) {ρ : ℝ≥0}
    (hρ : IsNormNonincreasingAt L α ρ) (hnt : ¬ IsTightAt L α ρ) (hz : absVal z ≤ ρ)
    (ha : absVal (a i₀) ≤ 1) {A : Subalgebra k Ω} (hA : IsAffineModelIn L A)
    (hAR : (A : Set Ω) ⊆ R) {L' : IntermediateField k Ω} (hLL' : L ≤ L') (hf : f ∈ L) :
    IsUnifGradedTrivialAt L' c Φ f := by
  obtain ⟨p, hp, q, hq, -, rfl⟩ := hA.2.2.1 f hf
  have hpL : p ∈ L := hA.2.1 hp
  have hqL : q ∈ L := hA.2.1 hq
  exact (hΦ.isUnifGradedTrivialAt_of_mem c hα hρ hnt hz ha (hAR hp) hpL (hLL' hpL)).div
    (hΦ.isUnifGradedTrivialAt_of_mem c hα hρ hnt hz ha (hAR hq) hqL (hLL' hqL))
    (hLL' hpL) (hLL' hqL)

/-- **Graded triviality on `L`, for a chart.** The case `R = R_A` of the ring of a chart whose
model is an affine model of `L`. -/
theorem IsAxisFamily.isUnifGradedTrivialAt_of_chart {C : Chart k κ}
    (hΦ : IsAxisFamily L α C.ring z a i₀ Φ) (hα : ∀ f : L, PowerSeries.constantCoeff (α f) = f)
    {ρ : ℝ≥0} (hρ : IsNormNonincreasingAt L α ρ) (hnt : ¬ IsTightAt L α ρ) (hz : absVal z ≤ ρ)
    (ha : absVal (a i₀) ≤ 1) (hC : IsAffineModelIn L C.model) {L' : IntermediateField k Ω}
    (hLL' : L ≤ L') (hf : f ∈ L) : IsUnifGradedTrivialAt L' c Φ f :=
  hΦ.isUnifGradedTrivialAt c hα hρ hnt hz ha hC
    (fun p hp => ⟨p, hp, 1, C.model.one_mem, map_one _, (div_one p).symm⟩) hLL' hf

/-- **The Moves realization of the letter.** A move `Moves L' a Φ Q a' Q'` with `L ≤ L'` and
`z ∈ L'` sends `f ∈ R ∩ L'` to the series of the moved coefficients at the moved parameter:
`Q'(f) = ∑_e Q(coeff_e α(f)) · (Q(z) a'_{i₀})^e`. -/
theorem IsAxisFamily.moves_eq (hΦ : IsAxisFamily L α R z a i₀ Φ) {L' : IntermediateField k Ω}
    (hLL' : L ≤ L') (hzL : z ∈ L') {Q Q' : Ω → Ω} {a' : Fin N → Ω}
    (hm : Moves L' a Φ Q a' Q') (hfR : f ∈ R) (hfL : f ∈ L') :
    ∃ hs : IsSmall fun e => Q (seriesCoeff L α e f) * (Q z * a' i₀) ^ e,
      Q' f = hs.family.hsum := by
  obtain ⟨j, hj, hjQ, hja, hQ'⟩ := hm
  obtain ⟨h, hΦf⟩ := hΦ.1 f hfR
  have hxe : ∀ e, Q (seriesCoeff L α e f) * (Q z * a' i₀) ^ e =
      j (axisTerm L α (z * a i₀) f e) := fun e => by
    rw [axisTerm, map_mul, map_pow, map_mul, hja, hjQ z hzL,
      hjQ _ (hLL' (seriesCoeff_mem L α e f))]
  have hs : IsSmall fun e => Q (seriesCoeff L α e f) * (Q z * a' i₀) ^ e :=
    (h.map hj).mono fun e => (congrArg absVal (hxe e)).le
  refine ⟨hs, ?_⟩
  rw [hQ' f hfL, hΦf, ← h.hsum_map hj]
  exact ((h.map hj).hsum_congr (s := hs.family) fun e => by
    simp only [IsSmall.family_apply]
    exact hxe e).symm

/-- A move of the letter fixes `z`: `Q'(z) = Q(z)` for `z ∈ L'`. -/
theorem IsAxisFamily.moves_apply_self (hΦ : IsAxisFamily L α R z a i₀ Φ)
    {L' : IntermediateField k Ω} (hzL : z ∈ L') {Q Q' : Ω → Ω} {a' : Fin N → Ω}
    (hm : Moves L' a Φ Q a' Q') : Q' z = Q z := by
  obtain ⟨j, -, hjQ, -, hQ'⟩ := hm
  rw [hQ' z hzL, hΦ.2, hjQ z hzL]

end

end Singularity.Charts
