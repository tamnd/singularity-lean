/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.AxisLetter
import Singularity.Charts.Proof.BallPointHensel

/-!
# Letters act on the ball points of a chart Hensel ring

Item E1-L3 of Statement C (issue #1435). Let `g` be an isometric automorphism of `Ω` that fixes
`k` and is stable at the chart `C` with the tuple `a`, so that `g` maps `H(C, a)` onto itself. If
`g` moves every element of `H(C, a)` by less than `1` and each coordinate `z_i` by less than
`|z_i|`, then `π ↦ π ∘ g` maps the ball points of `H(C, a)` to ball points, with the same bound
on `k`. An axis letter `Φ` of a non-tight family on the ring `R` of a regular local chart `C`
meets these conditions on `H(C, a')`, for every tuple `a'` in the closed unit ball that `Φ` moves
by less than `1` and for which `C` keeps `Φ` (`IsStableAt C a' Φ`).

## Main results

* `Charts.nearOneSubring`: the elements `x` with `|x| ≤ 1` and `|g x - x| < 1`, a subring of `Ω`.
* `Charts.isHenselClosed_nearOneSubring`: for isometric `g` it is Hensel closed.
* `Charts.absVal_map_sub_lt_one_of_mem_chartHensel`: an isometric `g` that moves `R` and the
  `a_i` by less than `1` moves all of `H(C, a)` by less than `1`.
* `Charts.IsStableAt.hensRestrict`: a stable `g` as a ring endomorphism of `H(C, a)`.
* `Charts.IsBallPoint.comp_hensRestrict`: `π ∘ g` is a ball point.
* `Charts.IsAxisFamily.isBallPoint_comp`: the case of an axis letter.

## The proofs

For isometric `g`, the root case of Hensel closedness uses only the isometry: if `|ϑ - ϑ₀| < 1`
and `|g ϑ₀ - ϑ₀| < 1`, then `g ϑ - ϑ = g(ϑ - ϑ₀) + (g ϑ₀ - ϑ₀) + (ϑ₀ - ϑ)` has absolute value
less than `1`. Products use `g x g y - x y = g x (g y - y) + (g x - x) y`.

For a coordinate, stability gives `g z_i = q z_i` with `q ∈ H(C, a)` and `|q| = 1`, so
`π(g z_i) - g z_i = π q (π z_i - z_i) + (π q - q) z_i` has absolute value less than `|z_i|`, and
so has `g z_i - z_i`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-! ## The near subring of an automorphism -/

/-- The elements `x` of `Ω` with `|x| ≤ 1` that `g` moves by less than `1`. -/
def nearOneSubring (g : Ω ≃+* Ω) : Subring Ω where
  carrier := {x | absVal x ≤ 1 ∧ absVal (g x - x) < 1}
  zero_mem' := ⟨by simp, by simp⟩
  one_mem' := ⟨by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨absVal.map_add_le hx hy, ?_⟩
    rw [map_add, add_sub_add_comm]
    exact Valuation.map_add_lt _ hx' hy'
  neg_mem' := by
    rintro x ⟨hx, hx'⟩
    refine ⟨by rwa [Valuation.map_neg], ?_⟩
    rw [map_neg, neg_sub_neg, Valuation.map_sub_swap]
    exact hx'
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    have hgx : absVal (g x) ≤ 1 := by
      rw [← sub_add_cancel (g x) x]
      exact absVal.map_add_le hx'.le hx
    refine ⟨by rw [map_mul]; exact mul_le_one' hx hy, ?_⟩
    rw [map_mul, show g x * g y - x * y = g x * (g y - y) + (g x - x) * y by ring]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le hgx).trans_lt hy'
    · rw [map_mul]
      exact (mul_le_of_le_one_right zero_le hy).trans_lt hx'

theorem mem_nearOneSubring {g : Ω ≃+* Ω} {x : Ω} :
    x ∈ nearOneSubring g ↔ absVal x ≤ 1 ∧ absVal (g x - x) < 1 :=
  Iff.rfl

/-- **The near subring is Hensel closed.** For an isometric `g`, the elements `x` with `|x| ≤ 1`
and `|g x - x| < 1` form a Hensel closed subring of `Ω`. -/
theorem isHenselClosed_nearOneSubring {g : Ω ≃+* Ω} (hg : IsIsometric g) :
    IsHenselClosed (nearOneSubring g) := by
  refine ⟨fun s hs hs1 => ?_, fun P _ _ ϑ _ _ hex => ?_⟩
  · have hs' := (mem_nearOneSubring.1 hs).2
    have hs0 : s ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hs1]; exact one_ne_zero)
    have hgs0 : g s ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hg, hs1]; exact one_ne_zero)
    refine mem_nearOneSubring.2 ⟨by rw [map_inv₀, hs1, inv_one], ?_⟩
    rw [map_inv₀, show (g s)⁻¹ - s⁻¹ = (s - g s) * ((g s)⁻¹ * s⁻¹) by
        field_simp, map_mul, map_mul, map_inv₀, map_inv₀, hg, hs1, inv_one, mul_one, mul_one,
      Valuation.map_sub_swap]
    exact hs'
  · obtain ⟨ϑ₀, h0, hlt⟩ := hex
    obtain ⟨hϑ₀, hϑ₀'⟩ := mem_nearOneSubring.1 h0
    refine mem_nearOneSubring.2 ⟨?_, ?_⟩
    · rw [← sub_add_cancel ϑ ϑ₀]
      exact absVal.map_add_le hlt.le hϑ₀
    · rw [show g ϑ - ϑ = g (ϑ - ϑ₀) + (g ϑ₀ - ϑ₀) + (ϑ₀ - ϑ) by rw [map_sub]; ring]
      refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ hϑ₀') ?_
      · rwa [hg]
      · rwa [Valuation.map_sub_swap]

/-- An isometric `g` that moves the elements of `D` by less than `1`, with `|D| ≤ 1`, moves every
element of `Hens(D)` by less than `1`. -/
theorem absVal_map_sub_lt_one_of_mem_hensClosure {g : Ω ≃+* Ω} (hg : IsIsometric g)
    {D : Subring Ω} (hD : ∀ x ∈ D, absVal x ≤ 1 ∧ absVal (g x - x) < 1) {f : Ω}
    (hf : f ∈ hensClosure D) : absVal (g f - f) < 1 :=
  (mem_nearOneSubring.1 (hensClosure_le (H := nearOneSubring g)
    (fun x hx => mem_nearOneSubring.2 (hD x hx)) (isHenselClosed_nearOneSubring hg) hf)).2

/-- **Near on `H(C, a)`.** An isometric `g` that moves each element of the ring `R` of a regular
local chart `C` and each `a_i`, with `|a_i| ≤ 1`, by less than `1` moves every element of
`H(C, a)` by less than `1`. -/
theorem absVal_map_sub_lt_one_of_mem_chartHensel {g : Ω ≃+* Ω} (hg : IsIsometric g)
    {L : IntermediateField k Ω} {C : Chart k κ} (hC : IsRegularLocalChart L C) {N : ℕ}
    {a : Fin N → Ω} (hR : ∀ f ∈ C.ring, absVal (g f - f) < 1)
    (ha : ∀ i, absVal (a i) ≤ 1 ∧ absVal (g (a i) - a i) < 1) {f : Ω}
    (hf : f ∈ chartHensel C a) : absVal (g f - f) < 1 :=
  absVal_map_sub_lt_one_of_mem_hensClosure hg
    (D := Subring.closure ((C.ring : Set Ω) ∪ Set.range a))
    (fun _ hx => mem_nearOneSubring.1 ((Subring.closure_le (t := nearOneSubring g)).2
      (Set.union_subset
        (fun f hf => mem_nearOneSubring.2
          ⟨absVal_le_one_of_mem_localRing hC.model.2.2.2 hf, hR f hf⟩)
        (by rintro _ ⟨i, rfl⟩; exact mem_nearOneSubring.2 (ha i))) hx)) hf

/-! ## Composition with ball points -/

variable {C : Chart k κ} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}

/-- A flow `g` stable at `C` restricts to a ring endomorphism of `H(C, a)`. -/
def IsStableAt.hensRestrict (h : IsStableAt C a g) :
    chartHenselSubring C a →+* chartHenselSubring C a :=
  ((g : Ω →+* Ω).comp (chartHenselSubring C a).subtype).codRestrict _ fun f => by
    have hf : g f ∈ g '' chartHensel C a := Set.mem_image_of_mem _ f.2
    rw [h.1] at hf
    exact hf

@[simp]
theorem IsStableAt.coe_hensRestrict (h : IsStableAt C a g) (f : chartHenselSubring C a) :
    (h.hensRestrict f : Ω) = g f :=
  rfl

/-- **Flows act on ball points.** Let `g` be isometric, fix `k`, be stable at `C`, move every
element of `H(C, a)` by less than `1` and each coordinate `z_i ≠ 0` by less than `|z_i|`. Then
for a ball point `π` of `H(C, a)`, `π ∘ g` is a ball point with the same bound on `k`. -/
theorem IsBallPoint.comp_hensRestrict {η : ℝ≥0} {π : chartHenselSubring C a →+* Ω}
    (hπ : IsBallPoint k (chartHenselSubring C a) C.z η π) (hg : IsIsometric g)
    (hfix : FixesGround k g) (hst : IsStableAt C a g)
    (hnear : ∀ f ∈ chartHensel C a, absVal (g f - f) < 1) (hz : ∀ i, C.z i ≠ 0)
    (hcoord : ∀ i, absVal (g (C.z i) - C.z i) < absVal (C.z i)) :
    IsBallPoint k (chartHenselSubring C a) C.z η (π.comp (IsStableAt.hensRestrict hst)) where
  near f := by
    have h1 := hπ.near (hst.hensRestrict f)
    rw [IsStableAt.coe_hensRestrict] at h1
    rw [RingHom.comp_apply, ← sub_add_sub_cancel _ (g f) (f : Ω)]
    exact Valuation.map_add_lt _ h1 (hnear f f.2)
  coord i h := by
    have hz0 : 0 < absVal (C.z i) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (hz i))
    have hq1 : absVal (g (C.z i) / C.z i) = 1 := by
      rw [map_div₀, hg, div_self (ne_of_gt hz0)]
    have he : hst.hensRestrict ⟨C.z i, h⟩ = ⟨g (C.z i) / C.z i, hst.2 i⟩ * ⟨C.z i, h⟩ :=
      Subtype.ext (by
        change g (C.z i) = g (C.z i) / C.z i * C.z i
        rw [div_mul_cancel₀ _ (hz i)])
    have hπq := hπ.absVal_map_of_absVal_eq_one (f := ⟨_, hst.2 i⟩) hq1
    have h1 : absVal (π (hst.hensRestrict ⟨C.z i, h⟩) - g (C.z i)) < absVal (C.z i) := by
      rw [he, map_mul, show π ⟨g (C.z i) / C.z i, hst.2 i⟩ * π ⟨C.z i, h⟩ - g (C.z i) =
          π ⟨g (C.z i) / C.z i, hst.2 i⟩ * (π ⟨C.z i, h⟩ - C.z i) +
            (π ⟨g (C.z i) / C.z i, hst.2 i⟩ - g (C.z i) / C.z i) * C.z i by
          linear_combination div_mul_cancel₀ (g (C.z i)) (hz i)]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_mul, hπq, one_mul]
        exact hπ.coord i h
      · rw [map_mul]
        exact mul_lt_of_lt_one_left hz0 (hπ.near _)
    rw [RingHom.comp_apply, ← sub_add_sub_cancel _ (g (C.z i)) (C.z i)]
    exact Valuation.map_add_lt _ h1 (hcoord i)
  ground c h := by
    have he : hst.hensRestrict ⟨_, h⟩ = ⟨_, h⟩ := Subtype.ext (hfix c)
    rw [RingHom.comp_apply, he]
    exact hπ.ground c h

/-! ## Axis letters -/

/-- **Axis letters act on ball points.** Let `Φ` be an isometric axis family of a family `α`
that is not tight at `ρ`, on the ring `R` of a regular local chart `C` of `L`, with `|z| ≤ ρ` and
`|a_{i₀}| ≤ 1`, and let `Φ` fix `k`. For a tuple `a'` with `|a'_i| ≤ 1` and `|Φ a'_i - a'_i| < 1`
at which `C` keeps `Φ`, `π ↦ π ∘ Φ` maps the ball points of `H(C, a')` to ball points with the
same bound on `k`. -/
theorem IsAxisFamily.isBallPoint_comp {L : IntermediateField k Ω} {α : L → PowerSeries L}
    {z : Ω} {i₀ : Fin N} {Φ : Ω ≃+* Ω} (hΦ : IsAxisFamily L α C.ring z a i₀ Φ)
    (hα : ∀ f : L, PowerSeries.constantCoeff (α f) = f) {ρ : ℝ≥0}
    (hρ : IsNormNonincreasingAt L α ρ) (hnt : ¬ IsTightAt L α ρ) (hz : absVal z ≤ ρ)
    (ha : absVal (a i₀) ≤ 1) (hC : IsRegularLocalChart L C) (hg : IsIsometric Φ)
    (hfix : FixesGround k Φ) {M : ℕ} {a' : Fin M → Ω} (hst : IsStableAt C a' Φ)
    (ha' : ∀ i, absVal (a' i) ≤ 1 ∧ absVal (Φ (a' i) - a' i) < 1) {η : ℝ≥0}
    {π : chartHenselSubring C a' →+* Ω} (hπ : IsBallPoint k (chartHenselSubring C a') C.z η π) :
    IsBallPoint k (chartHenselSubring C a') C.z η (π.comp (IsStableAt.hensRestrict hst)) := by
  have hsub : ∀ f ∈ C.ring, f ≠ 0 → absVal (Φ f - f) < absVal f := fun f hf hf0 =>
    hΦ.absVal_sub_lt hα hρ hnt hz ha hf (hC.model.localRing_subset hf) hf0
  have hR : ∀ f ∈ C.ring, absVal (Φ f - f) < 1 := fun f hf => by
    by_cases hf0 : f = 0
    · simp [hf0]
    · exact (hsub f hf hf0).trans_le (absVal_le_one_of_mem_localRing hC.model.2.2.2 hf)
  exact hπ.comp_hensRestrict hg hfix hst
    (fun _ hf => absVal_map_sub_lt_one_of_mem_chartHensel hg hC hR ha' hf) hC.z_ne_zero
    fun i => hsub _ (hC.z_mem i) (hC.z_ne_zero i)

end

end Singularity.Charts
