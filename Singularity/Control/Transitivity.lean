/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.GaussPoint

/-!
# Transitivity of control

This file proves Proposition 9.3.7 of Volume 10 of the handbook: if `t ▷_w s` and `s ▷_w J`, then `t ▷_w J`.

The book proves it in two steps. The first is the remark after Proposition 9.3.7: if `t ▷_w s` and the local ring of the centre of `w` on `X_s` is log regular, then `|Tc_t(J)|_w ≤ |Tc_s(J)|_w` for every coherent ideal `J` on `X`. Its proof uses the step (Proposition 9.3.5) to replace `t` by a log refinement `t'` on which `s` is principal at the centre, the factorization of `X_{t'} → X` through `X_s` near the centre (Proposition 6.2.5(2)), the invariance of Taylor values under log refinements (Proposition 9.3.3), and the transfer of Taylor coefficients along the inclusion of local rings (Lemma 9.3.6). These rest on the existence of log Taylor maps and their lifting property (Theorem 9.1.4) and on the normalized blowups of Chapter 6, which the package does not prove yet, so this file takes the remark as a named hypothesis, `TaylorValueTransfer`, with the statement of the book. The file `Singularity.Control.ValueTransfer` proves it for an integral normal scheme of finite type over an F-finite field, from inputs of the level of Theorem 9.1.4, Kato's Proposition 9.1.2(c) and the normalized blowups of Chapter 6.

The second step is the chain `|Tc_t(J)|_w ≤ |Tc_s(J)|_w ≤ |J|_w`, which this file proves. It needs that the value of `J` at a point over `w` on any model is the value of `J` at `w` (`BethPoint.LiesOver.norm_pullbackIdealAt`).

## Main definitions

* `IsAdmissible π J`: `V(J) ⊆ V(π)`, the admissible ideals of Section 9.2.
* `TaylorValueLE p f π J w c`: at a point over `w` on the model `f`, with a log chart, a lift of a `p`-basis and a log Taylor map, `|Tc(J)| ≤ c`.
* `TaylorValueTransfer p π`: the remark after Proposition 9.3.7, as a named hypothesis.

## Main results

* `BethPoint.LiesOver.norm_pullbackIdealAt`: `|J 𝒪_Y|_w' = |J|_w` for `w'` over `w`.
* `controls_iff_taylorValueLE`: `f` controls `J` at `w` exactly when `|Tc(J)| ≤ |J|_w` at some point over `w`.
* `controlsAt_trans`: Proposition 9.3.7.
-/

open AlgebraicGeometry IsLocalRing

universe u

namespace Singularity

variable {X Y : Scheme.{u}}

/-- The value of the inverse image of `J` at a point `w'` over `w` is the value of `J` at `w`. -/
theorem BethPoint.LiesOver.norm_pullbackIdealAt {f : Y ⟶ X} {w' : BethPoint Y} {w : BethPoint X}
    (h : w'.LiesOver f w) (J : X.IdealSheafData) :
    w'.norm (pullbackIdealAt f J w'.centre) = w.idealNorm J := by
  obtain ⟨hc, hs⟩ := h
  obtain ⟨c, v, h1, h2⟩ := w
  dsimp only at hc hs ⊢
  subst hc
  have key : ∀ g, w'.seminorm ((f.stalkMap w'.centre).hom g) = v g := by
    intro g
    obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf g
    rw [Scheme.Hom.germ_stalkMap_apply]
    exact hs U hU s
  rw [BethPoint.idealNorm, BethPoint.norm, BethPoint.norm, pullbackIdealAt, Ideal.map,
    seminormIdeal_span_eq_iSup w'.le_one]
  refine le_antisymm (Real.iSup_le (fun g => ?_) (seminormIdeal_nonneg _))
    (seminormIdeal_le fun a ha => ?_)
  · obtain ⟨a, ha, hg⟩ := g.2
    rw [← hg, key]
    exact le_seminormIdeal h1 ha
  · rw [← key]
    exact le_ciSup (f := fun g : ((f.stalkMap w'.centre).hom '' stalkIdeal J (f w'.centre) : Set _) =>
      w'.seminorm g) ⟨1, by rintro _ ⟨g, rfl⟩; exact w'.le_one _⟩ ⟨_, a, ha, rfl⟩

/-- The ideal sheaf `J` is admissible for the boundary `π` (Section 9.2): `V(J) ⊆ V(π)`, that is `π ⊆ √J`. -/
def IsAdmissible (π J : X.IdealSheafData) : Prop :=
  (J.support : Set X) ⊆ π.support

/-- `|Tc(J)| ≤ c` on the model `f : Y ⟶ X` at `w`: there is a point `w'` of `Y` over `w` such that, with `R` the local ring at its centre, `R` has a log chart `C` for `π R`, elements `b` of `R` that lift an absolute `p`-basis of the residue field, and a log Taylor map `τ` for `C` and `b` with `|Tc_R(J R)|_w' ≤ c`. -/
def TaylorValueLE (p : ℕ) (f : Y ⟶ X) (π J : X.IdealSheafData) (w : BethPoint X) (c : ℝ) :
    Prop :=
  ∃ w' : BethPoint Y, w'.LiesOver f w ∧
    ∃ (C : LogChart (Y.presheaf.stalk w'.centre) (pullbackIdealAt f π w'.centre))
      (s : ℕ) (b : Fin s → Y.presheaf.stalk w'.centre),
      (∃ _ : ExpChar (ResidueField (Y.presheaf.stalk w'.centre)) p,
        IsAbsolutePBasis p (fun m => residue _ (b m))) ∧
      ∃ τ, IsLogTaylorMap C b τ ∧ w'.norm (taylorCoeffIdeal τ (pullbackIdealAt f J w'.centre)) ≤ c

/-- Control of `J` at `w` by the model `f` is the bound `|Tc(J)| ≤ |J|_w` at a point over `w`. -/
theorem controls_iff_taylorValueLE {p : ℕ} (f : Y ⟶ X) (π J : X.IdealSheafData)
    (w : BethPoint X) : Controls p f π J w ↔ TaylorValueLE p f π J w (w.idealNorm J) := by
  refine exists_congr fun w' => and_congr_right fun hw => ?_
  rw [hw.norm_pullbackIdealAt J]

variable (p : ℕ) (π : X.IdealSheafData)

/-- The remark after Proposition 9.3.7 of the handbook, taken as a named hypothesis for the pair `(X, π)`: let `t`, `s` and `J` be admissible and `w` a point of the link `L(X, π)`. If `t ▷_w s` and the local ring of the centre of `w` on `X_s` is log regular, then `|Tc_t(J)|_w ≤ |Tc_s(J)|_w`. Here `|Tc_s(J)|_w ≤ c` is `TaylorValueLE p f_s π J w c` for a normalized blowup `f_s` of `s`, and the conclusion is the same bound on a normalized blowup of `t`. The book proves it from the step (Proposition 9.3.5), Proposition 6.2.5(2), Proposition 9.3.3 and Lemma 9.3.6. -/
def TaylorValueTransfer : Prop :=
  ∀ (t s J : X.IdealSheafData) (w : LinkPoint X π), IsAdmissible π t → IsAdmissible π s →
    IsAdmissible π J → ControlsAt p π t s w.toBethPoint →
    ∀ (Z : Scheme.{u}) (g : Z ⟶ X), IsNormalizedBlowup g s → ∀ c : ℝ,
      TaylorValueLE p g π J w.toBethPoint c →
      ∃ (Y : Scheme.{u}) (f : Y ⟶ X), IsNormalizedBlowup f t ∧ TaylorValueLE p f π J w.toBethPoint c

variable {p π}

/-- Proposition 9.3.7 (transitivity of control): if `t ▷_w s` and `s ▷_w J`, then `t ▷_w J`, given the remark after it, `TaylorValueTransfer`, for the pair `(X, π)`. -/
theorem controlsAt_trans (hT : TaylorValueTransfer p π) {t s J : X.IdealSheafData}
    (ht : IsAdmissible π t) (hs : IsAdmissible π s) (hJ : IsAdmissible π J) {w : LinkPoint X π}
    (hts : ControlsAt p π t s w.toBethPoint) (hsJ : ControlsAt p π s J w.toBethPoint) :
    ControlsAt p π t J w.toBethPoint := by
  obtain ⟨Z, g, hg, hc⟩ := hsJ
  rw [controls_iff_taylorValueLE] at hc
  obtain ⟨Y, f, hf, hc'⟩ := hT t s J w ht hs hJ hts Z g hg _ hc
  exact ⟨Y, f, hf, (controls_iff_taylorValueLE f π J _).mpr hc'⟩

end Singularity
