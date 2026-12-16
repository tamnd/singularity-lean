/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.GaussPoint

/-!
# Transitivity of control

This file sets up Proposition 9.3.7 of Volume 10 of the handbook: if `t ▷_w s` and `s ▷_w J`, then `t ▷_w J`.

The book proves it in two steps. The first is the remark after Proposition 9.3.7: if `t ▷_w s` and the local ring of the centre of `w` on `X_s` is log regular, then `|Tc_t(J)|_w ≤ |Tc_s(J)|_w` for every coherent ideal `J` on `X`. Its proof uses the step (Proposition 9.3.5) to replace `t` by a log refinement `t'` on which `s` is principal at the centre, the factorization of `X_{t'} → X` through `X_s` near the centre (Proposition 6.2.5(2)), the invariance of Taylor values under log refinements (Proposition 9.3.3), and the transfer of Taylor coefficients along the inclusion of local rings (Lemma 9.3.6). The file `Singularity.Control.TaylorValueTransfer` proves the remark (`taylorValueTransfer`) for an integral normal Noetherian scheme of finite type over an F-finite field of characteristic `p`, from Appendix A.3.2 (`katoChartNear`), with Proposition 9.1.2(c) in characteristic `p` (`katoLogRefinement_of_field`), and with it Proposition 9.3.7 (`controlsAt_trans_of_finiteType`). This file gives the language of the remark: admissible ideals and the bound `TaylorValueLE` on a model.

The second step is the chain `|Tc_t(J)|_w ≤ |Tc_s(J)|_w ≤ |J|_w`, which reads control as a bound on Taylor values (`controls_iff_taylorValueLE`). It needs that the value of `J` at a point over `w` on any model is the value of `J` at `w` (`BethPoint.LiesOver.norm_pullbackIdealAt`).

## Main definitions

* `IsAdmissible π J`: `V(J) ⊆ V(π)`, the admissible ideals of Section 9.2.
* `TaylorValueLE p f π J w c`: at a point over `w` on the model `f`, with a log chart, a lift of a `p`-basis and a log Taylor map, `|Tc(J)| ≤ c`.

## Main results

* `BethPoint.LiesOver.norm_pullbackIdealAt`: `|J 𝒪_Y|_w' = |J|_w` for `w'` over `w`.
* `controls_iff_taylorValueLE`: `f` controls `J` at `w` exactly when `|Tc(J)| ≤ |J|_w` at some point over `w`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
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

end Singularity
