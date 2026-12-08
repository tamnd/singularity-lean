/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Singularity.Frames.FrameGauss
import Singularity.Link.BethAnSeparated
import Singularity.Link.CentreBijection
import Singularity.Link.CentreOpen

/-!
# The action of the positive reals on `X^an`: Proposition 7.3.6(1)

For a point `w` of `X^an` and a real number `t > 0`, the point `w^t = (ξ_w, |·|_w^t)` of `X^an`
(`Singularity.AnPoint.rpowPos`). It is a point of `X^an` because `|·|_w` is ultrametric, so
`|·|_w^t` is again an ultrametric absolute value (`Singularity.rpowAbsValue`).

This file proves Proposition 7.3.6(1) of Volume 10 on all of `X^an`:

* `w^t ∈ X^beth` if and only if `w ∈ X^beth` (`Singularity.AnPoint.isBeth_rpowPos_iff`), and then
  `red_X(w^t) = red_X(w)` for `X` separated (`Singularity.AnPoint.red_rpowPos`). More precisely, a
  point `x` satisfies the conditions of Proposition 7.1.5(1) for `w^t` if and only if it satisfies
  them for `w` (`Singularity.AnPoint.isCentre_rpowPos_iff`).
* The map `(t, w) ↦ w^t` is continuous on `ℝ_{>0} × X^an`
  (`Singularity.AnPoint.continuous_rpowPos`).
* On `X^beth` it is the action `Singularity.BethPoint.rpowPos` used for parts (1) to (3), through
  `w ↦ (ξ_w, |·|_w)` (`Singularity.BethPoint.toAnPoint_rpowPos`). The equality
  `|J|_{w^t} = |J|_w^t` for ideal sheaves is `Singularity.BethPoint.idealNorm_rpowPos`.

It is an action: `w^1 = w` and `(w^s)^t = w^{st}` (`Singularity.AnPoint.rpowPos_one`,
`Singularity.AnPoint.rpowPos_rpowPos`).
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

section AbsValue

variable {K : Type*} [Semiring K]

/-- The absolute value `x ↦ |x|^s` for an ultrametric absolute value `|·|` and `s > 0`. -/
noncomputable def rpowAbsValue (a : AbsoluteValue K ℝ) (ha : IsNonarchimedean a) {s : ℝ}
    (hs : 0 < s) : AbsoluteValue K ℝ where
  toFun x := a x ^ s
  map_mul' x y := by
    show a (x * y) ^ s = a x ^ s * a y ^ s
    rw [map_mul]
    exact Real.mul_rpow (a.nonneg x) (a.nonneg y)
  nonneg' x := Real.rpow_nonneg (a.nonneg x) s
  eq_zero' x := (Real.rpow_eq_zero (a.nonneg x) hs.ne').trans a.eq_zero
  add_le' x y := by
    show a (x + y) ^ s ≤ a x ^ s + a y ^ s
    have h1 := Real.rpow_le_rpow (a.nonneg _) (ha x y) hs.le
    have := Real.rpow_nonneg (a.nonneg x) s
    have := Real.rpow_nonneg (a.nonneg y) s
    rcases le_total (a x) (a y) with h | h
    · rw [max_eq_right h] at h1
      linarith
    · rw [max_eq_left h] at h1
      linarith

theorem rpowAbsValue_apply (a : AbsoluteValue K ℝ) (ha : IsNonarchimedean a) {s : ℝ}
    (hs : 0 < s) (x : K) : rpowAbsValue a ha hs x = a x ^ s :=
  rfl

/-- `x ↦ |x|^s` is ultrametric. -/
theorem isNonarchimedean_rpowAbsValue (a : AbsoluteValue K ℝ) (ha : IsNonarchimedean a) {s : ℝ}
    (hs : 0 < s) : IsNonarchimedean (rpowAbsValue a ha hs) := fun x y => by
  show a (x + y) ^ s ≤ max (a x ^ s) (a y ^ s)
  rcases le_total (a x) (a y) with h | h
  · rw [max_eq_right (Real.rpow_le_rpow (a.nonneg _) h hs.le)]
    exact Real.rpow_le_rpow (a.nonneg _) ((ha x y).trans (max_eq_right h).le) hs.le
  · rw [max_eq_left (Real.rpow_le_rpow (a.nonneg _) h hs.le)]
    exact Real.rpow_le_rpow (a.nonneg _) ((ha x y).trans (max_eq_left h).le) hs.le

end AbsValue

namespace AnPoint

variable {X : Scheme.{u}}

/-- The point `w^t = (ξ_w, |·|_w^t)` of `X^an` for `t > 0`, before Proposition 7.3.6 of
Volume 10. -/
noncomputable def rpowPos (w : AnPoint X) (t : ℝ) (ht : 0 < t) : AnPoint X where
  point := w.point
  absValue := rpowAbsValue w.absValue w.isNonarchimedean ht
  isNonarchimedean := isNonarchimedean_rpowAbsValue w.absValue w.isNonarchimedean ht

theorem rpowPos_point (w : AnPoint X) (t : ℝ) (ht : 0 < t) : (w.rpowPos t ht).point = w.point :=
  rfl

theorem rpowPos_absValue_apply (w : AnPoint X) (t : ℝ) (ht : 0 < t)
    (z : X.residueField w.point) : (w.rpowPos t ht).absValue z = w.absValue z ^ t :=
  rfl

/-- `|f|_{w^t} = |f|_w^t` for every section `f`. -/
theorem value_rpowPos (w : AnPoint X) (t : ℝ) (ht : 0 < t) {U : X.Opens} (f : Γ(X, U)) :
    (w.rpowPos t ht).value f = w.value f ^ t := by
  by_cases h : w.point ∈ U
  · rw [value_of_mem (w.rpowPos t ht) (show (w.rpowPos t ht).point ∈ U from h),
      value_of_mem w h]
    rfl
  · have h' : ¬ (w.rpowPos t ht).point ∈ U := h
    simp only [value, h, h', ↓reduceDIte, Real.zero_rpow ht.ne']

/-- `w^1 = w`. -/
theorem rpowPos_one (w : AnPoint X) : w.rpowPos 1 one_pos = w := by
  obtain ⟨ξ, a, ha⟩ := w
  exact mk_congr (AbsoluteValue.ext fun z => Real.rpow_one (a z))

/-- `(w^s)^t = w^{st}`. -/
theorem rpowPos_rpowPos (w : AnPoint X) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (w.rpowPos s hs).rpowPos t ht = w.rpowPos (s * t) (mul_pos hs ht) := by
  obtain ⟨ξ, a, ha⟩ := w
  exact mk_congr (AbsoluteValue.ext fun z => (Real.rpow_mul (a.nonneg z) s t).symm)

/-- A point `x` satisfies the conditions of Proposition 7.1.5(1) of Volume 10 for `w^t` if and
only if it satisfies them for `w`: the conditions `|f| ≤ 1` and `|f| < 1` do not change when `|·|`
is raised to the power `t > 0`. -/
theorem isCentre_rpowPos_iff (w : AnPoint X) {t : ℝ} (ht : 0 < t) (x : X) :
    (w.rpowPos t ht).IsCentre x ↔ w.IsCentre x := by
  have hle : ∀ r : ℝ, 0 ≤ r → (r ^ t ≤ 1 ↔ r ≤ 1) := fun r hr => by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_iff hr zero_le_one ht
  have hlt : ∀ r : ℝ, 0 ≤ r → (r ^ t < 1 ↔ r < 1) := fun r hr => by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow_iff hr zero_le_one ht
  exact exists_congr fun h => and_congr (forall_congr' fun f => hle _ (w.absValue.nonneg _))
    (forall_congr' fun f => iff_congr (hlt _ (w.absValue.nonneg _)) Iff.rfl)

/-- **Proposition 7.3.6(1)** of Volume 10: `w^t ∈ X^beth` if and only if `w ∈ X^beth`. -/
theorem isBeth_rpowPos_iff (w : AnPoint X) {t : ℝ} (ht : 0 < t) :
    (w.rpowPos t ht).IsBeth ↔ w.IsBeth := by
  rw [isBeth_iff_exists_isCentre, isBeth_iff_exists_isCentre]
  exact exists_congr fun x => w.isCentre_rpowPos_iff ht x

/-- **Proposition 7.3.6(1)** of Volume 10: `red_X(w^t) = red_X(w)` for `X` separated. -/
theorem red_rpowPos [X.IsSeparated] (w : AnPoint X) {t : ℝ} (ht : 0 < t) (hw : w.IsBeth) :
    (w.rpowPos t ht).red ((w.isBeth_rpowPos_iff ht).2 hw) = w.red hw :=
  ((w.rpowPos t ht).red_eq_iff _ _).2 ((w.isCentre_rpowPos_iff ht _).2 (w.isCentre_red hw))

/-- **Proposition 7.3.6(1)** of Volume 10: the map `ℝ_{>0} × X^an → X^an`, `(t, w) ↦ w^t`, is
continuous. -/
theorem continuous_rpowPos :
    Continuous fun p : {t : ℝ // 0 < t} × AnPoint X => p.2.rpowPos p.1.1 p.1.2 := by
  refine continuous_generateFrom_iff.2 fun S hS => ?_
  rcases hS with ⟨U, rfl⟩ | ⟨U, f, V, hV, rfl⟩
  · exact (isOpen_setOf_point_mem U).preimage continuous_snd
  · have hO : IsOpen {p : {t : ℝ // 0 < t} × AnPoint X | p.2.point ∈ U} :=
      (isOpen_setOf_point_mem U).preimage continuous_snd
    have hc : ContinuousOn (fun p : {t : ℝ // 0 < t} × AnPoint X => p.2.value f ^ p.1.1)
        {p | p.2.point ∈ U} :=
      ((continuousOn_value f).comp continuous_snd.continuousOn fun _ hp => hp).rpow
        (continuous_subtype_val.comp continuous_fst).continuousOn fun p _ => Or.inr p.1.2
    convert hc.isOpen_inter_preimage hO hV using 1
    ext p
    refine ((p.2.rpowPos p.1.1 p.1.2).mem_subbasic_iff f V).trans ?_
    rw [value_rpowPos]
    exact Iff.rfl

end AnPoint

namespace BethPoint

variable {X : Scheme.{u}}

/-- On `X^beth` the action `w ↦ w^t` of Proposition 7.3.6(1) of Volume 10 is the action
`Singularity.BethPoint.rpowPos`: the point `(ξ, |·|^t)` of `X^an` of `w^t` is `(ξ_w, |·|_w)^t`. -/
theorem toAnPoint_rpowPos (b : BethPoint X) {t : ℝ} (ht : 0 < t) :
    (b.rpowPos t ht).toAnPoint = b.toAnPoint.rpowPos t ht := by
  have hc : (b.toAnPoint.rpowPos t ht).IsCentre b.centre :=
    (b.toAnPoint.isCentre_rpowPos_iff ht _).2 b.toAnPoint_isCentre
  have e : (b.toAnPoint.rpowPos t ht).toBethPoint hc = b.rpowPos t ht :=
    ext_of_germ rfl fun _ _ _ => congrArg (· ^ t) (b.absValue_toAnPoint _)
  rw [← e, AnPoint.toBethPoint_toAnPoint]

end BethPoint

end Singularity
