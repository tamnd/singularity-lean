/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BallTubeWitness
import Singularity.Frames.CodimWitnessIntegral
import Singularity.Frames.FlowRatio

/-!
# A visible ball on a ball tube

This file is part of item PC.9, step 3, of the route for Statement P on issue #1432. The ball of a ball tube `C` over `A` (`Singularity.LinkFrame.BallTube`) is visible at a point `z` of `C` if some germ at `z` has a pure ball coefficient of positive degree that is a unit (`Singularity.LinkFrame.BallTube.BallVisible`).

## Main results

* `Singularity.LinkFrame.BallTube.ballVisible_of_ratio`: under the chain conditions on `C`, if `T` vanishes at `z`, `θ^(e)(g) = g s_e` with `s_e` a germ for every index `e`, and `f ∈ (g)` has `θ^(e)(f) = g s` with `s` a unit for some `e ≠ 0`, then the ball is visible at `z`. Otherwise every pure ball coefficient of positive degree of a germ lies in the maximal ideal, the ball flows are coactions of `X + Y` or `X + Y + T X Y` with `T` in the maximal ideal, and `Singularity.LinkFrame.exists_mem_iterCoeff_mul` puts `s` in the maximal ideal.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry

universe u

namespace Singularity

namespace LinkFrame

namespace BallTube

variable {k : Type u} [Field k] {A C : LinkFrame.{u} k} {p : ℕ} [Fact p.Prime]
  [CharP A.X.functionField p] [CharP C.X.functionField p] (Tb : A.BallTube C p)

/-- The ball of the ball tube is visible at `z`: some germ `r` at `z` has a unit pure ball coefficient at an index `e ≠ 0`. -/
def BallVisible (z : C.X) : Prop :=
  ∃ (r : C.X.presheaf.stalk z) (e : Fin Tb.r → ℕ), e ≠ 0 ∧ ∃ g : C.X.presheaf.stalk z, IsUnit g ∧
    algebraMap _ _ g = iterCoeff (fun j => C.flow (ballIdx Tb.hlen j)) e (algebraMap _ _ r)

/-- A check of the definition: a ball tube with no ball is visible nowhere. -/
example (z : C.X) (h : Tb.r = 0) : ¬ Tb.BallVisible z := by
  rintro ⟨_, e, he, _⟩
  exact he (funext fun j => absurd j.isLt (by omega))

/-- The ball flows are coactions of `X + Y + c X Y` with `c` the image of a germ in the maximal ideal at `z`, if `T` vanishes at `z`: `c = 0` for a translation and `c = T` for a log translation. -/
theorem exists_isGroupLawCoaction_ball {z : C.X}
    (hT : Tb.TGerm z ∈ IsLocalRing.maximalIdeal (C.X.presheaf.stalk z)) (j : Fin Tb.r) :
    ∃ c ∈ IsLocalRing.maximalIdeal (C.X.presheaf.stalk z),
      IsGroupLawCoaction (C.flow (ballIdx Tb.hlen j)) (algebraMap _ C.X.functionField c) := by
  have hT' := Tb.ball_t j Tb.iT
  rw [Tb.ball] at hT' ⊢
  cases hb : Tb.isLog j
  · have e : pBasisBall Tb.hxC (Tb.t Tb.iT) false (Sum.inr j) =
        translationFlow Tb.hxC (Tb.t Tb.iT) (Sum.inr j) := rfl
    rw [hb, e] at hT'
    rw [e]
    exact ⟨0, Ideal.zero_mem _, by rw [map_zero]; exact isGroupLawCoaction_translationFlow Tb.hxC hT'⟩
  · have e : pBasisBall Tb.hxC (Tb.t Tb.iT) true (Sum.inr j) =
        logFlow Tb.hxC (Tb.t Tb.iT) (Sum.inr j) := rfl
    rw [hb, e] at hT'
    rw [e]
    refine ⟨Tb.TGerm z, hT, ?_⟩
    rw [TGerm, Tb.algebraMap_tGerm]
    exact isGroupLawCoaction_logFlow Tb.hxC hT'

/-- Under the chain conditions on `C`, the ball flows are integral at level `0`: every pure ball coefficient of a germ at `z` is a germ. -/
theorem exists_iterCoeff_ball (hC : C.ChainConditions) (z : C.X) (x : C.X.presheaf.stalk z)
    (e : Fin Tb.r → ℕ) : ∃ y : C.X.presheaf.stalk z, algebraMap _ C.X.functionField y =
      iterCoeff (fun j => C.flow (ballIdx Tb.hlen j)) e (algebraMap _ _ x) := by
  obtain ⟨a, -, ha⟩ := C.boundary_invertible z
  have hstep : ∀ (j : Fin Tb.r) (h : C.X.functionField) (n : ℕ),
      (∃ y : C.X.presheaf.stalk z, algebraMap _ _ y = h) → ∀ m,
        ∃ y : C.X.presheaf.stalk z, algebraMap _ _ y =
          PowerSeries.coeff m (C.flow (ballIdx Tb.hlen j) h) := by
    rintro j _ - ⟨y, rfl⟩ m
    obtain ⟨N, hN, hint⟩ := hC.integral (ballIdx Tb.hlen j)
    rw [Tb.radius_ball, eq_comm, Real.exp_eq_one_iff, neg_eq_zero, Nat.cast_eq_zero] at hN
    subst hN
    obtain ⟨y', hy'⟩ := hint z (Tb.ball_dom j z) a ha y m
    exact ⟨y', by rw [hy', zero_mul, pow_zero, one_mul]⟩
  exact iterCoeff_induction (P := fun _ h => ∃ y : C.X.presheaf.stalk z, algebraMap _ _ y = h)
    (fun j => C.flow (ballIdx Tb.hlen j)) (fun _ => 0) (fun j h n hh m => hstep j h n hh m) e
    (algebraMap _ _ x) 0 ⟨x, rfl⟩

/-- **VIS.** Under the chain conditions on `C`, let `T` vanish at `z`, let `g ≠ 0` be a germ whose pure ball coefficients are `g s_e` with `s_e` a germ, and let `f ∈ (g)` have a pure ball coefficient `g s` at an index `e ≠ 0` with `s` a unit. Then the ball is visible at `z`. -/
theorem ballVisible_of_ratio (hC : C.ChainConditions) {z : C.X}
    (hT : Tb.TGerm z ∈ IsLocalRing.maximalIdeal (C.X.presheaf.stalk z))
    {g f : C.X.presheaf.stalk z} (hg0 : g ≠ 0)
    (hg : ∀ e, ∃ s : C.X.presheaf.stalk z, algebraMap _ _ (g * s) =
      iterCoeff (fun j => C.flow (ballIdx Tb.hlen j)) e (algebraMap _ _ g))
    (hf : f ∈ Ideal.span {g})
    (he : ∃ e ≠ 0, ∃ s : C.X.presheaf.stalk z, IsUnit s ∧ algebraMap _ _ (g * s) =
      iterCoeff (fun j => C.flow (ballIdx Tb.hlen j)) e (algebraMap _ _ f)) :
    Tb.BallVisible z := by
  by_contra hvis
  have hinj := IsFractionRing.injective (C.X.presheaf.stalk z) C.X.functionField
  have h0 : ∀ (j : Fin Tb.r) f, PowerSeries.constantCoeff (C.flow (ballIdx Tb.hlen j) f) = f :=
    fun j => C.constantCoeff_flow _
  have hinv : ∀ (x : C.X.presheaf.stalk z) (e : Fin Tb.r → ℕ), e ≠ 0 →
      ∃ y ∈ IsLocalRing.maximalIdeal (C.X.presheaf.stalk z), algebraMap _ _ y =
        iterCoeff (fun j => C.flow (ballIdx Tb.hlen j)) e (algebraMap _ _ x) := by
    intro x e he
    obtain ⟨y, hy⟩ := Tb.exists_iterCoeff_ball hC z x e
    exact ⟨y, (IsLocalRing.mem_maximalIdeal y).2 (mem_nonunits_iff.2 fun hu => hvis ⟨x, e, he, y, hu, hy⟩), hy⟩
  have hp : (p : C.X.presheaf.stalk z) = 0 :=
    hinj (by rw [map_natCast, CharP.cast_eq_zero, map_zero])
  have hg0' : algebraMap _ C.X.functionField g ≠ 0 := (map_ne_zero_iff _ hinj).2 hg0
  choose S hS using hg
  have hψ : ∀ (j : Fin Tb.r) m, ∃ s : C.X.presheaf.stalk z,
      (0 < m → s ∈ IsLocalRing.maximalIdeal _) ∧
        algebraMap _ _ (g * s) = PowerSeries.coeff m (C.flow (ballIdx Tb.hlen j) (algebraMap _ _ g)) := by
    intro j m
    have hS' : ∀ m, algebraMap _ C.X.functionField (g * S (Pi.single j m)) =
        PowerSeries.coeff m (C.flow (ballIdx Tb.hlen j) (algebraMap _ _ g)) := fun m => by
      rw [hS, iterCoeff_pi_single _ h0]
    refine ⟨S (Pi.single j m), fun hm => ?_, hS' m⟩
    obtain ⟨c, hc, hθ⟩ := Tb.exists_isGroupLawCoaction_ball hT j
    exact mem_of_isGroupLawCoaction hinj hp (h0 j) hc hθ
      (fun x m hm => by
        obtain ⟨y, hy, hy'⟩ := hinv x (Pi.single j m) fun h => by
          simpa [hm.ne'] using congrFun h j
        exact ⟨y, hy, by rw [hy', iterCoeff_pi_single _ h0]⟩)
      hg0' hS' hm
  obtain ⟨r₀, rfl⟩ := Ideal.mem_span_singleton'.1 hf
  obtain ⟨e, he0, s, hs, hes⟩ := he
  obtain ⟨y, hy, hy'⟩ := exists_mem_iterCoeff_mul hinj _ h0 hinv hψ r₀ e he0
  rw [mul_comm r₀, ← hy'] at hes
  have hsy : s = y := hinj (mul_left_cancel₀ hg0' (by rw [← map_mul, ← map_mul, hes]))
  exact mem_nonunits_iff.1 ((IsLocalRing.mem_maximalIdeal y).1 hy) (hsy ▸ hs)

end BallTube

end LinkFrame

end Singularity
