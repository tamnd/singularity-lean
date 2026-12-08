/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Singularity.Frames.FrameGauss
import Singularity.Link.Separation
import Singularity.Link.ValuationRing

/-!
# One point per orbit

This file proves Proposition 7.3.6(1) and (3) of Volume 10. The group `ℝ_{>0}` acts on `X^beth` by
`(s, w) ↦ w^s`, where `w^s` has the same centre as `w` and the seminorm `f ↦ |f|_w^s`
(`Singularity.BethPoint.rpowPos`).

1. The centre of `w^s` is the centre of `w`, `|J|_(w^s) = |J|_w^s` for every ideal sheaf `J`
   (`BethPoint.idealNorm_rpowPos`), and the action is continuous.
2. Let `B` be the set of points `w` with `0 < |π|_w < 1`. By Proposition 7.1.6(4) it is the set of
   points centred in `V(π)` whose kernel point `ξ_w` is not in `V(π)`.
3. `B` is stable under the action, the normalized link `L(X, π)` meets each orbit in `B` in exactly
   one point, and `r(w) = w^(t(w))` with `t(w) = -1 / log |π|_w` is a continuous retraction of `B`
   onto `L(X, π)`.

`Singularity.BethPoint` records only the points of `X^beth`, and the action is stated there. The
first claim of part (1) of the book, that `w^s ∈ X^beth` if and only if `w ∈ X^beth` for a point `w`
of `X^an`, is about points of `X^an` outside `X^beth`, and is not stated here. The topology is the
topology of `X^beth`, induced by the norms of ideal sheaves.

## Main results

* `Singularity.BethPoint.continuous_rpowPos`: Proposition 7.3.6(1), the action is continuous.
* `Singularity.BethPoint.mem_band_iff`: Proposition 7.3.6(2), the description of `B`.
* `Singularity.BethPoint.rpowPos_mem_band`, `Singularity.BethPoint.existsUnique_rpowPos_mem_link`:
  Proposition 7.3.6(3), `B` is stable and each orbit in `B` meets the link exactly once.
* `Singularity.BethPoint.linkRetraction`, `Singularity.BethPoint.continuous_linkRetraction`,
  `Singularity.BethPoint.linkRetraction_toBethPoint`: Proposition 7.3.6(3), the continuous
  retraction `r`.
-/

open AlgebraicGeometry

universe u

namespace Singularity

namespace BethPoint

variable {X : Scheme.{u}}

@[simp]
theorem rpowPos_centre (w : BethPoint X) (s : ℝ) (hs : 0 < s) :
    (w.rpowPos s hs).centre = w.centre :=
  rfl

theorem rpowPos_seminorm_apply (w : BethPoint X) (s : ℝ) (hs : 0 < s)
    (f : X.presheaf.stalk w.centre) : (w.rpowPos s hs).seminorm f = w.seminorm f ^ s :=
  rfl

/-- `w^1 = w`. -/
theorem rpowPos_eq_self (w : BethPoint X) {s : ℝ} (hs : 0 < s) (h : s = 1) :
    w.rpowPos s hs = w := by
  subst h
  obtain ⟨c, v, h₁, h₂⟩ := w
  simp only [rpowPos, mk.injEq, heq_eq_eq, true_and]
  ext f
  exact Real.rpow_one (v f)

variable [IsLocallyNoetherian X]

/-- **Proposition 7.3.6(1)** of Volume 10: the action `(s, w) ↦ w^s` of `ℝ_{>0}` on `X^beth` is
continuous. -/
theorem continuous_rpowPos :
    Continuous fun p : {s : ℝ // 0 < s} × BethPoint X => p.2.rpowPos p.1.1 p.1.2 := by
  refine isInducing_idealNorm.continuous_iff.mpr (continuous_pi fun J => ?_)
  simp only [Function.comp_apply, idealNorm_rpowPos]
  exact ((continuous_idealNorm J).comp continuous_snd).rpow
    (continuous_subtype_val.comp continuous_fst) fun p => Or.inr p.1.2

/-- The set `B` of Proposition 7.3.6(2): the points `w` of `X^beth` with `0 < |π|_w < 1`. -/
def band (π : X.IdealSheafData) : Set (BethPoint X) :=
  {w | 0 < w.idealNorm π ∧ w.idealNorm π < 1}

variable {π : X.IdealSheafData}

/-- **Proposition 7.3.6(2)** of Volume 10: `B` is the set of points centred in `V(π)` whose kernel
point `ξ_w` is not in `V(π)`. -/
theorem mem_band_iff {w : BethPoint X} :
    w ∈ band π ↔ w.centre ∈ π.support ∧ w.kernelPoint ∉ π.support := by
  rw [← idealNorm_lt_one_iff, ← idealNorm_eq_zero_iff_kernelPoint_mem]
  exact ⟨fun h => ⟨h.2, h.1.ne'⟩,
    fun h => ⟨(idealNorm_nonneg w π).lt_of_ne (Ne.symm h.2), h.1⟩⟩

/-- Proposition 7.3.6(3): `B` is stable under the action. -/
theorem rpowPos_mem_band {w : BethPoint X} (hw : w ∈ band π) {s : ℝ} (hs : 0 < s) :
    w.rpowPos s hs ∈ band π := by
  show 0 < _ ∧ _ < 1
  rw [idealNorm_rpowPos]
  exact ⟨Real.rpow_pos_of_pos hw.1 s, Real.rpow_lt_one hw.1.le hw.2 hs⟩

omit [IsLocallyNoetherian X] in
/-- The exponent `t(w) = -1 / log |π|_w` of Proposition 7.3.6(3). -/
noncomputable def linkExponent (π : X.IdealSheafData) (w : BethPoint X) : ℝ :=
  -1 / Real.log (w.idealNorm π)

omit [IsLocallyNoetherian X] in
theorem linkExponent_pos {w : BethPoint X} (hw : w ∈ band π) : 0 < linkExponent π w :=
  div_pos_of_neg_of_neg (by norm_num) (Real.log_neg hw.1 hw.2)

/-- For `w ∈ B`, the point `w^s` is on the link exactly when `s = t(w)`. -/
theorem idealNorm_rpowPos_eq_exp_iff {w : BethPoint X} (hw : w ∈ band π) {s : ℝ} (hs : 0 < s) :
    (w.rpowPos s hs).idealNorm π = Real.exp (-1) ↔ s = linkExponent π w := by
  have hlog : Real.log (w.idealNorm π) < 0 := Real.log_neg hw.1 hw.2
  rw [idealNorm_rpowPos, Real.rpow_def_of_pos hw.1, Real.exp_eq_exp, linkExponent,
    eq_div_iff hlog.ne]
  constructor <;> intro h <;> linarith

/-- **Proposition 7.3.6(3)** of Volume 10: the normalized link meets the orbit of each point of `B`
in exactly one point. -/
theorem existsUnique_rpowPos_mem_link {w : BethPoint X} (hw : w ∈ band π) :
    ∃! s : ℝ, ∃ hs : 0 < s, (w.rpowPos s hs).idealNorm π = Real.exp (-1) :=
  ⟨linkExponent π w, ⟨linkExponent_pos hw, (idealNorm_rpowPos_eq_exp_iff hw _).2 rfl⟩,
    fun _ ⟨hs, h⟩ => (idealNorm_rpowPos_eq_exp_iff hw hs).1 h⟩

/-- The retraction `r(w) = w^(t(w))` of `B` onto the normalized link (Proposition 7.3.6(3)). -/
noncomputable def linkRetraction (π : X.IdealSheafData) (w : band π) : LinkPoint X π :=
  ⟨w.1.rpowPos (linkExponent π w.1) (linkExponent_pos w.2),
    (idealNorm_rpowPos_eq_exp_iff w.2 _).2 rfl⟩

@[simp]
theorem linkRetraction_toBethPoint_eq (w : band π) :
    (linkRetraction π w).toBethPoint = w.1.rpowPos (linkExponent π w.1) (linkExponent_pos w.2) :=
  rfl

/-- **Proposition 7.3.6(3)** of Volume 10: the retraction `r` is continuous. -/
theorem continuous_linkRetraction : Continuous (linkRetraction π) := by
  refine continuous_induced_rng.2 (continuous_pi fun J => ?_)
  have h : ∀ w : band π,
      (linkRetraction π w).idealNorm J = w.1.idealNorm J ^ linkExponent π w.1 :=
    fun w => idealNorm_rpowPos w.1 (linkExponent_pos w.2) J
  show Continuous fun w : band π => (linkRetraction π w).idealNorm J
  simp only [h]
  have hb : Continuous fun w : band π => w.1.idealNorm π :=
    (continuous_idealNorm π).comp continuous_subtype_val
  have ht : Continuous fun w : band π => linkExponent π w.1 :=
    continuous_const.div (hb.log fun w => w.2.1.ne') fun w => (Real.log_neg w.2.1 w.2.2).ne
  exact ((continuous_idealNorm J).comp continuous_subtype_val).rpow ht
    fun w => Or.inr (linkExponent_pos w.2)

end BethPoint

namespace LinkPoint

variable {X : Scheme.{u}} {π : X.IdealSheafData}

/-- The normalized link lies in `B`. -/
theorem mem_band (w : LinkPoint X π) : w.toBethPoint ∈ BethPoint.band π := by
  refine ⟨?_, w.idealNorm_boundary_lt_one⟩
  rw [w.idealNorm_boundary]
  exact Real.exp_pos _

end LinkPoint

namespace BethPoint

variable {X : Scheme.{u}} [IsLocallyNoetherian X] {π : X.IdealSheafData}

/-- **Proposition 7.3.6(3)** of Volume 10: the retraction `r` is the identity on the normalized
link. -/
theorem linkRetraction_toBethPoint (w : LinkPoint X π) :
    linkRetraction π ⟨w.toBethPoint, w.mem_band⟩ = w := by
  obtain ⟨b, hb⟩ := w
  have h1 : linkExponent π b = 1 := by
    rw [linkExponent, hb, Real.log_exp]
    norm_num
  simp only [linkRetraction, LinkPoint.mk.injEq]
  exact rpowPos_eq_self _ _ h1

end BethPoint

end Singularity
