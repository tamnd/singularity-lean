/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CodimWitnessIntegral
import Singularity.Frames.FramePatching
import Singularity.Frames.StableIntegralClosure

/-!
# The ball ratio of a principal stable ideal

This file is part of item PC.9, step 3, of the route for Statement P on issue #1432. Let `I` be a stable ideal of a frame `A`, and let some flows of the chain have radius `1` (the ball directions). At a point `x` of the boundary where `I` is principal, `I_x = (g)`, the iterated coefficients of every germ of `I_x` along the ball directions lie in `I_x` (`Singularity.LinkFrame.IsStable.iterCoeff_mem_of_radius_eq_one`). If at a point `w` of the link an iterated coefficient of `f ∈ I_x` of positive order reaches the norm `|I|_w`, then it is `g` times a unit (`Singularity.LinkFrame.IsStable.exists_ballRatio`). A boundary monomial in the maximal ideal puts its point in the boundary (`Singularity.LinkFrame.IsBoundaryMonomialAt.boundary_le_maximalIdeal`).

## The proof

* For the radius `1` the test of `Singularity.LinkFrame.isStable_iff_isIntegralOverIdeal` with `a = c = 0` and `b = 1` says that `θ_{i,m}(f)` is a germ integral over `I_x = (g)`. Since `𝒪_{X,x}` is a normal domain and `g ≠ 0`, it lies in `(g)`. Induction along the word (`Singularity.LinkFrame.iterCoeff_induction`) gives every iterated coefficient.
* The iterated coefficient is `g s` with `s` a germ. If `s` is not a unit, then `|s|_w < 1`, so `|g s|_w < |g|_w ≤ |I|_w` (or `|g s|_w = 0 < |I|_w`), which bounds the coefficient below `|I|_w`.
* A boundary monomial is a unit at every prime off the boundary. If the boundary is not in the maximal ideal, the maximal ideal is such a prime, so the monomial is a unit.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry IsLocalRing

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- **A boundary monomial in the maximal ideal lies over the boundary.** If a boundary monomial `n` at `z` is not a unit, the boundary at `z` lies in the maximal ideal: otherwise `n` is a unit at the maximal ideal. -/
theorem IsBoundaryMonomialAt.boundary_le_maximalIdeal {z : A.X} {n : A.X.presheaf.stalk z}
    (hn : A.IsBoundaryMonomialAt z n) (hn𝔪 : n ∈ maximalIdeal (A.X.presheaf.stalk z)) :
    stalkIdeal A.boundary z ≤ maximalIdeal (A.X.presheaf.stalk z) := by
  by_contra h
  obtain ⟨u, hu, hun⟩ := hn
  obtain ⟨v, hv⟩ := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hu (closedPoint _)) h
  obtain ⟨a, s, hs, has⟩ := ((v⁻¹ : _ˣ) : Localization.subalgebra A.X.functionField
    (closedPoint (A.X.presheaf.stalk z)).asIdeal.primeCompl _).2
  have hs0 : algebraMap _ A.X.functionField s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun h0 => hs (h0 ▸ zero_mem _)
  have h1 : (u : A.X.functionField) * ((u⁻¹ : A.X.functionFieldˣ) : A.X.functionField) = 1 :=
    u.mul_inv
  have hinv : ((u⁻¹ : A.X.functionFieldˣ) : A.X.functionField) =
      ((v⁻¹ : _ˣ) : Localization.subalgebra A.X.functionField
        (closedPoint (A.X.presheaf.stalk z)).asIdeal.primeCompl _) := by
    rw [← hv]
    rfl
  rw [hinv, has, IsFractionRing.mk'_eq_div, hun, mul_div_assoc', div_eq_one_iff_eq hs0,
    ← map_mul] at h1
  have hna : IsUnit (n * a) := by
    rw [IsFractionRing.injective _ A.X.functionField h1]
    exact (mem_nonunits_iff.not_left.1 hs)
  exact hn𝔪 (isUnit_of_mul_isUnit_left hna)

/-- A principal stalk of a stable ideal has a nonzero generator: a power of the boundary generator lies in it. -/
theorem IsStable.ne_zero_of_stalkIdeal_eq {I : A.X.IdealSheafData} (hI : A.IsStable I) {x : A.X}
    {g : A.X.presheaf.stalk x} (hg : stalkIdeal I x = Ideal.span {g}) : g ≠ 0 := by
  rintro rfl
  obtain ⟨π, hπ, hπx⟩ := A.boundary_invertible x
  obtain ⟨m, hm⟩ := stalkIdeal_boundary_le_radical hI x (hπx ▸ Ideal.mem_span_singleton_self π)
  rw [hg, Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at hm
  exact nonZeroDivisors.ne_zero hπ (pow_eq_zero_iff'.1 hm).1

/-- **The ball keeps a principal stable ideal.** Let `I` be stable, `x` a point of the boundary with `I_x = (g)`, and let the flows `θ_(ball j)` have radius `1`. Then every iterated coefficient of a germ `f ∈ I_x` along these flows is a germ of `I_x`. -/
theorem IsStable.iterCoeff_mem_of_radius_eq_one {I : A.X.IdealSheafData} (hI : A.IsStable I)
    {r : ℕ} (ball : Fin r → Fin A.chainLength) (hrad : ∀ j, A.radius (ball j) = 1) {x : A.X}
    (hx : stalkIdeal A.boundary x ≤ maximalIdeal (A.X.presheaf.stalk x))
    (hxd : ∀ j, x ∈ A.Dom (ball j))
    {g : A.X.presheaf.stalk x} (hg : stalkIdeal I x = Ideal.span {g})
    {f : A.X.presheaf.stalk x} (hf : f ∈ stalkIdeal I x) (e : Fin r → ℕ) :
    ∃ y ∈ stalkIdeal I x, algebraMap _ A.X.functionField y =
      iterCoeff (fun j => A.flow (ball j)) e (algebraMap _ _ f) := by
  have := A.isIntegrallyClosed x
  have hxs : x ∈ A.boundary.support :=
    stalkIdeal_ne_top_iff.1 (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hx)
  obtain ⟨π, -, hπx⟩ := A.boundary_invertible x
  have hg0 := hI.ne_zero_of_stalkIdeal_eq hg
  have hS := ((isStable_iff_isIntegralOverIdeal A I).1 hI).2.2
  have h := iterCoeff_induction (P := fun _ h => ∃ y ∈ stalkIdeal I x,
      algebraMap _ A.X.functionField y = h) (fun j => A.flow (ball j)) (fun _ => 0) ?_ e
    (algebraMap _ _ f) 0 ⟨f, hf, rfl⟩
  · simpa using h
  rintro j _ n ⟨y, hy, rfl⟩ m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨y, hy, by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, A.constantCoeff_flow]⟩
  obtain ⟨y', hy', hint⟩ := hS (ball j) x hxs (hxd j) π hπx y hy m hm 0 1 0 one_pos (by simp [hrad])
  rw [pow_one, pow_zero, mul_one] at hy'
  rw [pow_one, pow_zero, Ideal.span_singleton_one, Ideal.mul_top, hg] at hint
  have hmem := Algebra.isIntegralOverIdeal_iff_mem_integralClosurePow.1 hint
  rw [Algebra.integralClosurePow_span_singleton hg0, pow_one, ← hg] at hmem
  exact ⟨y', hmem, by simpa using hy'⟩

/-- **The ball ratio** (item PC.9, step 3). Let `I` be stable with `I_z = (g)` at the centre `z` of a point `w` of the link, let the flows `θ_(ball j)` have radius `1`, and let `f ∈ I_z`. If the iterated coefficient of `f` at `e ≠ 0` along these flows is not bounded at `w` by any `c < |I|_w`, then `g ≠ 0`, every iterated coefficient of `g` is a multiple of `g`, `f ∈ (g)`, and the coefficient at `e` is `g` times a unit. -/
theorem IsStable.exists_ballRatio {I : A.X.IdealSheafData} (hI : A.IsStable I) {r : ℕ}
    (ball : Fin r → Fin A.chainLength) (hrad : ∀ j, A.radius (ball j) = 1) (w : A.Link)
    (hwd : ∀ j, w.centre ∈ A.Dom (ball j))
    {g : A.X.presheaf.stalk w.centre} (hg : stalkIdeal I w.centre = Ideal.span {g})
    {f : A.X.presheaf.stalk w.centre} (hf : f ∈ stalkIdeal I w.centre) {e : Fin r → ℕ}
    (he0 : e ≠ 0)
    (hatt : ∀ c < w.idealNorm I,
      ¬ w.NormLE (iterCoeff (fun j => A.flow (ball j)) e (algebraMap _ _ f)) c) :
    g ≠ 0 ∧ (∀ e', ∃ s, algebraMap _ A.X.functionField (g * s) =
        iterCoeff (fun j => A.flow (ball j)) e' (algebraMap _ _ g)) ∧
      f ∈ Ideal.span {g} ∧ ∃ e ≠ 0, ∃ s, IsUnit s ∧ algebraMap _ A.X.functionField (g * s) =
        iterCoeff (fun j => A.flow (ball j)) e (algebraMap _ _ f) := by
  have hx : stalkIdeal A.boundary w.centre ≤ maximalIdeal _ := by
    refine le_maximalIdeal fun htop => ?_
    have hw : seminormIdeal w.seminorm (stalkIdeal A.boundary w.centre) = Real.exp (-1) :=
      w.idealNorm_boundary
    rw [htop, seminormIdeal_top w.le_one] at hw
    exact (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)).ne hw.symm
  have hmul : ∀ y ∈ stalkIdeal I w.centre, ∃ s, y = g * s := fun y hy => by
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 (hg ▸ hy)
    exact ⟨s, mul_comm _ _⟩
  refine ⟨hI.ne_zero_of_stalkIdeal_eq hg, fun e' => ?_, hg ▸ hf, e, he0, ?_⟩
  · obtain ⟨y, hy, hye⟩ := hI.iterCoeff_mem_of_radius_eq_one ball hrad hx hwd hg
      (hg ▸ Ideal.mem_span_singleton_self g) e'
    obtain ⟨s, rfl⟩ := hmul y hy
    exact ⟨s, hye⟩
  obtain ⟨y, hy, hye⟩ := hI.iterCoeff_mem_of_radius_eq_one ball hrad hx hwd hg hf e
  obtain ⟨s, rfl⟩ := hmul y hy
  refine ⟨s, ?_, hye⟩
  by_contra hs
  refine hatt (w.seminorm (g * s)) ?_ ⟨g * s, 1, ?_, ?_, ?_⟩
  · have hpos := idealNorm_pos hI w
    have hle : w.seminorm g ≤ w.idealNorm I := w.toBethPoint.le_norm (hg ▸ Ideal.mem_span_singleton_self g)
    rw [map_mul]
    rcases (apply_nonneg w.seminorm g).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      exact hpos
    · exact (mul_lt_of_lt_one_right h0 (w.lt_one s ((mem_maximalIdeal s).2 hs))).trans_le hle
  · rw [map_one]
    exact one_pos
  · rw [map_one, mul_one, hye]
  · rw [map_one, mul_one]

end LinkFrame

end Singularity
