/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.SmallLift
import Singularity.Flows.Proof.Wound.DichotomySplit

/-!
# A curve from a flow that is not visible, through the action on points

This file is part of item F36 of the plan for the proof of Statement F (issue #1434). The open
input `Singularity.Model.CurveOfInvisible` asks for a curve setting together with a restricted
series lift that is not uniformly small and whose arc is moved by less than `1` by every isometry
fixing `η(K)`. Both properties of the lift follow from two properties of the curve setting alone:

* the action of isometries on points of the curve
  (`Singularity.Arc.CurveSetting.HasLiftedAct`) bounds the arc of every lift
  (`Singularity.Arc.CurveSetting.liftArcMovedLe_of_hasLiftedAct`);
* if lifts that are small on the base are small on the unit ball
  (`Singularity.Arc.CurveSetting.SmallLiftsAreSmallOnBall`), no lift is uniformly small on `η(K)`
  (`Singularity.Arc.CurveSetting.liftNotUniformlySmall_of_smallLiftsAreSmallOnBall`).

Restricted series lifts exist for every curve setting (`Singularity.Arc.existsRestrictedSeriesLift`),
so `CurveOfInvisible` reduces to the existence of a curve setting with these two properties.

## Main definitions

* `Singularity.Model.ActingCurveOfInvisible`: a line flow that is not visible, with start data, a
  fibre system and a wound orthonormal flag frame, gives a curve setting with the action on points
  whose small lifts are small on the unit ball, unless `(K, v)` has a separating flow.

## Main results

* `Singularity.Arc.approx_of_hasTensorNorm`: the approximation clause of a curve setting from the
  tensor norm condition for `η(K)` and the field of coefficients.
* `Singularity.Arc.CurveSetting.exists_lift_notUniformlySmall_arcMovedLe`: a curve setting with
  the action on points whose small lifts are small on the unit ball has a restricted series lift
  that is not uniformly small and whose arc is moved by less than `1`.
* `Singularity.Model.curveOfInvisible_of_acting`: `CurveOfInvisible` from
  `ActingCurveOfInvisible`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open PowerSeries NNReal

universe u

namespace Singularity

namespace Arc

section Approx

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {P : Type*} [Field P] [Algebra k P] [CharP P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P)

/-- **The approximation clause from the tensor norm condition.** Let `N` be a subfield of `P`
containing `η(K)` such that for every `n` the Frobenius images `η(K)^(p^n) ⊆ η(K)` and `N^(p^n)`
satisfy the tensor norm condition. If `η(h)` is within `s` of `Z^(p^e)` for some `Z ∈ N`, then
`η(h)` is within `s` of `η(a)^(p^e)` for some `a ∈ K`. This is the clause
`Singularity.Arc.CurveSetting.approx` of a curve setting. -/
theorem approx_of_hasTensorNorm {N : Subfield P} (hKN : η.fieldRange.toSubfield ≤ N)
    (tens : ∀ n, HasTensorNorm w (iterateFrobeniusImage p n η.fieldRange.toSubfield)
      η.fieldRange.toSubfield (iterateFrobeniusImage p n N))
    (h : K) (e : ℕ) (Z : P) (hZ : Z ∈ N) (s : ℝ≥0) (hs : w (η h - Z ^ p ^ e) < s) :
    ∃ a : K, w (η (h - a ^ p ^ e)) < s := by
  set F := η.fieldRange.toSubfield
  have hLF : iterateFrobeniusImage p e F ≤ F := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := Subfield.mem_map.1 hx
    rw [iterateFrobenius_def]
    exact pow_mem hz _
  have hα : η h ^ p ^ 0 ∈ F := by
    rw [pow_zero, pow_one]
    exact (AlgHom.mem_fieldRange (f := η)).2 ⟨h, rfl⟩
  have hy : Z ^ p ^ e ∈ iterateFrobeniusImage p e F ⊔ iterateFrobeniusImage p e N :=
    (le_sup_right : iterateFrobeniusImage p e N ≤ _)
      (Subfield.mem_map.2 ⟨Z, hZ, iterateFrobenius_def _ _ _⟩)
  obtain ⟨x, hx, hlt⟩ := exists_mem_sub_lt_of_hasTensorNorm w hLF hKN le_rfl tens hα hy hs
  obtain ⟨z, hz, rfl⟩ := Subfield.mem_map.1 hx
  obtain ⟨a, rfl⟩ := (AlgHom.mem_fieldRange (f := η)).1 hz
  refine ⟨a, ?_⟩
  rwa [iterateFrobenius_def, ← map_pow, ← map_sub] at hlt

end Approx

namespace CurveSetting

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0} (S : CurveSetting k p v)

/-- **Lifts of a curve setting with the action on points.** If isometries act on the points of
the curve and lifts that are small on the base are small on the unit ball, then some restricted
series lift of `D` is not uniformly small on `η(K)`, and its arc is moved by less than `1` by every
isometry fixing `η(K)`. -/
theorem exists_lift_notUniformlySmall_arcMovedLe (hA : S.HasLiftedAct)
    (hS : S.SmallLiftsAreSmallOnBall) :
    ∃ (φ₀ : S.A →+* PowerSeries S.P) (hφ₀ : IsRestrictedSeriesLift S.w S.K' S.N S.A S.D φ₀),
      S.LiftNotUniformlySmall φ₀ ∧ S.LiftArcMovedLe hφ₀ := by
  obtain ⟨φ₀, hφ₀⟩ := S.exists_lift (existsRestrictedSeriesLift.{u} p)
  exact ⟨φ₀, hφ₀, liftNotUniformlySmall_of_smallLiftsAreSmallOnBall hS hφ₀,
    liftArcMovedLe_of_hasLiftedAct hφ₀ hA⟩

end CurveSetting

end Arc

namespace Model

open Hull

variable (k : Type u) [Field k] (p : ℕ)

/-- **A curve with the action on points from a flow that is not visible** (part of (Inv)); an
**open hypothesis** of the proof of Statement F. A line flow that is not visible, with start data,
a fibre system and a wound orthonormal flag frame, gives a curve setting of `(K, v)` on whose
points the isometries fixing `η(K)` act (`Singularity.Arc.CurveSetting.HasLiftedAct`), and whose
lifts that are small on the base are small on the unit ball
(`Singularity.Arc.CurveSetting.SmallLiftsAreSmallOnBall`), unless `(K, v)` has a separating flow.

This statement is not proved. It asks only for a curve setting, not for a lift: it implies
`Singularity.Model.CurveOfInvisible` (`Singularity.Model.curveOfInvisible_of_acting`). The second
property fails on some curve settings, so the curve setting has to be the one built from the line
flow along the route of `CurveOfInvisible`, on the subring of the constants of a formal flow in one
more variable. -/
def ActingCurveOfInvisible [Fact p.Prime] : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), StateFrame k p v t s → s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ (Y : LevelData p w η t (j + 1) hj .flat)
        (F : OrthonormalFlagFrame Y.T.toTangentSetting),
        Y.T.toTangentSetting.OrthonormalPreserved → F.IsWound →
        ∀ L : LineFlow Y, ¬ L.IsVisible → StartData L → FibreSystem L →
          HasSeparatingFlow k v ∨
            ∃ S : Arc.CurveSetting k p v, S.HasLiftedAct ∧ S.SmallLiftsAreSmallOnBall

variable {k p}

/-- **A curve from a flow that is not visible, from the action on points.** The curve setting of
`Singularity.Model.ActingCurveOfInvisible` has a restricted series lift with both properties that
`Singularity.Model.CurveOfInvisible` asks for
(`Singularity.Arc.CurveSetting.exists_lift_notUniformlySmall_arcMovedLe`). -/
theorem curveOfInvisible_of_acting [Fact p.Prime] (h : ActingCurveOfInvisible k p) :
    CurveOfInvisible k p := by
  intro _ K _ _ _ v n t s j hj hst hsj P _ _ _ w η hη Y F hO hF L hL Z hZ
  obtain hflow | ⟨S, hA, hS⟩ := h K v t s j hj hst hsj P w η hη Y F hO hF L hL Z hZ
  · exact Or.inl hflow
  · obtain ⟨φ₀, hφ₀, hnu, hmv⟩ := S.exists_lift_notUniformlySmall_arcMovedLe hA hS
    exact Or.inr ⟨S, φ₀, hφ₀, hnu, hmv⟩

end Model

end Singularity
