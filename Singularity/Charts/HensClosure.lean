/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.StableChart

/-!
# The Hensel closure

This file proves parts (a) to (c) of Lemma 20.2.6 of Volume 10, about the Hensel closure `Hens(D)` of a subring `D` of the Hahn field `Ω` (Definition 20.2.5, `Charts.hensClosure`).

## Main results

* `Charts.hensClosure_mono`: Lemma 20.2.6(a), `D ⊆ D'` gives `Hens(D) ⊆ Hens(D')`.
* `Charts.map_hensClosure`: Lemma 20.2.6(b), an isometric automorphism `g` of `Ω` has `g(Hens(D)) = Hens(g(D))`.
* `Charts.isHenselClosed_hensClosure`, `Charts.hensClosure_le`, `Charts.IsHenselClosed.hensClosure_eq`, `Charts.hensClosure_hensClosure`: Lemma 20.2.6(c), `Hens(D)` is the smallest Hensel closed subring that contains `D`, and `Hens(H) = H` for `H` Hensel closed.

## The choices

The book takes the intersection over the Hensel closed subrings of the valuation ring `𝒪` of `Ω`, while `Charts.hensClosure` intersects over all Hensel closed subrings of `Ω`. The family is not empty, because `Ω` itself is Hensel closed (`Charts.isHenselClosed_top`). Since `𝒪` is Hensel closed (`Charts.isHenselClosed_integer`), the two intersections agree for `D ⊆ 𝒪`, and then `Hens(D) ⊆ 𝒪` (`Charts.hensClosure_le_integer`). The results here hold for every subring `D` of `Ω`.

Parts (d) and (e) of Lemma 20.2.6, about the henselization `F^h`, are in `Singularity/Charts/Henselization.lean`.
-/

universe u

namespace Singularity

namespace Charts

variable {κ : Type u} [Field κ]

/-- The inverse of an isometric automorphism is isometric. -/
theorem IsIsometric.symm {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : IsIsometric g) :
    IsIsometric g.symm := fun f => by
  rw [← hg (g.symm f), RingEquiv.apply_symm_apply]

/-- The field `Ω` is Hensel closed. -/
theorem isHenselClosed_top : IsHenselClosed (⊤ : Subring (HahnSeries ℝ κ)) :=
  ⟨fun _ _ _ => Subring.mem_top _, fun _ _ _ _ _ _ _ => Subring.mem_top _⟩

/-- An intersection of Hensel closed subrings is Hensel closed. -/
theorem isHenselClosed_sInf {𝒮 : Set (Subring (HahnSeries ℝ κ))}
    (h : ∀ S ∈ 𝒮, IsHenselClosed S) : IsHenselClosed (sInf 𝒮) := by
  refine ⟨fun s hs h1 => Subring.mem_sInf.2 fun S hS =>
    (h S hS).1 s (Subring.mem_sInf.1 hs S hS) h1, ?_⟩
  rintro P hP hc ϑ h0 hd ⟨ϑ₀, hϑ₀, hlt⟩
  exact Subring.mem_sInf.2 fun S hS => (h S hS).2 P hP (fun i => Subring.mem_sInf.1 (hc i) S hS)
    ϑ h0 hd ⟨ϑ₀, Subring.mem_sInf.1 hϑ₀ S hS, hlt⟩

/-- The image of a Hensel closed subring under an isometric automorphism is Hensel closed. -/
theorem IsHenselClosed.map {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : IsIsometric g)
    {H : Subring (HahnSeries ℝ κ)} (hH : IsHenselClosed H) :
    IsHenselClosed (H.map (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ)) := by
  refine ⟨fun s hs h1 => ?_, ?_⟩
  · rw [Subring.mem_map_equiv] at hs ⊢
    rw [map_inv₀]
    exact hH.1 _ hs (by rw [hg.symm, h1])
  · rintro P hP hc ϑ h0 hd ⟨ϑ₀, hϑ₀, hlt⟩
    rw [Subring.mem_map_equiv] at hϑ₀ ⊢
    refine hH.2 (P.map (g.symm : HahnSeries ℝ κ →+* HahnSeries ℝ κ)) (hP.map _) (fun i => ?_)
      (g.symm ϑ) ?_ ?_ ⟨g.symm ϑ₀, hϑ₀, ?_⟩
    · rw [Polynomial.coeff_map]
      exact (Subring.mem_map_equiv).1 (hc i)
    · change Polynomial.eval ((g.symm : HahnSeries ℝ κ →+* HahnSeries ℝ κ) ϑ) _ = 0
      rw [Polynomial.eval_map_apply, h0, map_zero]
    · change absVal (Polynomial.eval ((g.symm : HahnSeries ℝ κ →+* HahnSeries ℝ κ) ϑ) _) = 1
      rw [Polynomial.derivative_map, Polynomial.eval_map_apply]
      change absVal (g.symm _) = 1
      rw [hg.symm, hd]
    · rw [← map_sub]
      rw [hg.symm]
      exact hlt

/-- The valuation ring `𝒪 = {f : |f| ≤ 1}` of `Ω` is Hensel closed: a Hensel root `ϑ` with `|ϑ - ϑ₀| < 1` and `|ϑ₀| ≤ 1` has `|ϑ| ≤ 1`. -/
theorem isHenselClosed_integer : IsHenselClosed (absVal (κ := κ)).integer := by
  refine ⟨fun s _ h1 => ?_, fun _ _ _ ϑ _ _ ⟨ϑ₀, hϑ₀, hlt⟩ => ?_⟩
  · rw [Valuation.mem_integer_iff, map_inv₀, h1, inv_one]
  · rw [Valuation.mem_integer_iff] at hϑ₀ ⊢
    calc absVal ϑ = absVal (ϑ₀ + (ϑ - ϑ₀)) := by rw [add_sub_cancel]
      _ ≤ max (absVal ϑ₀) (absVal (ϑ - ϑ₀)) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le hϑ₀ hlt.le

/-- The ring `D` lies in its Hensel closure. -/
theorem le_hensClosure (D : Subring (HahnSeries ℝ κ)) : D ≤ hensClosure D :=
  le_sInf fun _ hS => hS.1

/-- Lemma 20.2.6(c) of Volume 10: the Hensel closure is Hensel closed. -/
theorem isHenselClosed_hensClosure (D : Subring (HahnSeries ℝ κ)) :
    IsHenselClosed (hensClosure D) :=
  isHenselClosed_sInf fun _ hS => hS.2

/-- Lemma 20.2.6(c) of Volume 10: the Hensel closure of `D` lies in every Hensel closed subring that contains `D`. -/
theorem hensClosure_le {D H : Subring (HahnSeries ℝ κ)} (hDH : D ≤ H) (hH : IsHenselClosed H) :
    hensClosure D ≤ H :=
  sInf_le ⟨hDH, hH⟩

/-- For a Hensel closed `H`, `Hens(D) ⊆ H` exactly when `D ⊆ H`. -/
theorem hensClosure_le_iff {D H : Subring (HahnSeries ℝ κ)} (hH : IsHenselClosed H) :
    hensClosure D ≤ H ↔ D ≤ H :=
  ⟨(le_hensClosure D).trans, fun h => hensClosure_le h hH⟩

/-- If `D ⊆ 𝒪`, then `Hens(D) ⊆ 𝒪`, as in the book, where the Hensel closure is taken inside `𝒪`. -/
theorem hensClosure_le_integer {D : Subring (HahnSeries ℝ κ)} (hD : D ≤ (absVal (κ := κ)).integer) :
    hensClosure D ≤ (absVal (κ := κ)).integer :=
  hensClosure_le hD isHenselClosed_integer

/-- Lemma 20.2.6(a) of Volume 10: `D ⊆ D'` gives `Hens(D) ⊆ Hens(D')`. -/
theorem hensClosure_mono {D D' : Subring (HahnSeries ℝ κ)} (h : D ≤ D') :
    hensClosure D ≤ hensClosure D' :=
  hensClosure_le (h.trans (le_hensClosure D')) (isHenselClosed_hensClosure D')

/-- Lemma 20.2.6(c) of Volume 10: a Hensel closed subring is its own Hensel closure. -/
theorem IsHenselClosed.hensClosure_eq {H : Subring (HahnSeries ℝ κ)} (hH : IsHenselClosed H) :
    hensClosure H = H :=
  le_antisymm (hensClosure_le le_rfl hH) (le_hensClosure H)

/-- Lemma 20.2.6(c) of Volume 10: `Hens(Hens(D)) = Hens(D)`. -/
theorem hensClosure_hensClosure (D : Subring (HahnSeries ℝ κ)) :
    hensClosure (hensClosure D) = hensClosure D :=
  (isHenselClosed_hensClosure D).hensClosure_eq

/-- Lemma 20.2.6(b) of Volume 10: an isometric automorphism `g` of `Ω` has `g(Hens(D)) = Hens(g(D))`. -/
theorem map_hensClosure {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : IsIsometric g)
    (D : Subring (HahnSeries ℝ κ)) :
    (hensClosure D).map (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ) =
      hensClosure (D.map (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ)) := by
  refine le_antisymm (fun x hx => ?_)
    (hensClosure_le (fun _ hx => by
      obtain ⟨d, hd, rfl⟩ := Subring.mem_map.1 hx
      exact Subring.mem_map.2 ⟨d, le_hensClosure D hd, rfl⟩)
      ((isHenselClosed_hensClosure D).map hg))
  rw [Subring.mem_map_equiv] at hx
  have hle : hensClosure D ≤
      (hensClosure (D.map (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ))).map
        (g.symm : HahnSeries ℝ κ →+* HahnSeries ℝ κ) := by
    refine hensClosure_le (fun d hd => ?_) ((isHenselClosed_hensClosure _).map hg.symm)
    rw [Subring.mem_map_equiv, RingEquiv.symm_symm]
    exact le_hensClosure _ (Subring.mem_map.2 ⟨d, hd, rfl⟩)
  have := hle hx
  rwa [Subring.mem_map_equiv, RingEquiv.symm_symm, RingEquiv.apply_symm_apply] at this

end Charts

end Singularity
