/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.HenselFun
import Singularity.Charts.Proof.HenselSystemValues

/-!
# Henselian functions under isometries, and their values

Row 4 of route R1 for Statement C (issue #1435). Let `ι : Ω → Ω` be a ring hom that keeps the
absolute value. Then `ι` carries admissible points to admissible points and solutions of a Hensel
system to solutions, so a Henselian function commutes with `ι`: `f (ι ∘ π) = ι (f π)`. The value
of a Henselian function at an admissible point `π` lies in every Hensel closed subring that
contains `π(A)`.

## Main results

* `IsAdmissiblePoint.comp_isometry`, `HenselSystem.IsSolution.comp_isometry`: admissible points
  and solutions are carried along an isometry.
* `HenselFun.IsHenselFun.apply_comp_isometry`: a Henselian function commutes with an isometry.
* `HenselFun.comp_evalPt`, `HenselFun.IsIsometricPt.comp_isometry`,
  `HenselFun.IsGaussPt.comp_isometry`: evaluation, isometric points and Gauss points under an
  isometry.
* `HenselFun.IsHenselFun.apply_mem_of_isHenselClosed`: the value of a Henselian function lies in
  every Hensel closed `S ⊇ π(A)`.

## The proof

At an admissible `π` take a solution `y` (`HenselSystem.exists_isSolution`). Then `ι ∘ y` is a
solution over `ι ∘ π`: `ι` keeps the zeros of the equations and the bounds `|y i - π y₀ i| < 1`.
So `f (ι ∘ π) = z^(ι ∘ π)(ι ∘ y) = ι (z^π(y)) = ι (f π)`. For the values, `f π = z^π(y)` is a
polynomial over `π(A)` in the coordinates `y i`, which lie in `S` by
`HenselSystem.IsSolution.mem_of_isHenselClosed`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

universe u

namespace Singularity.Charts

variable {κ : Type u} [Field κ] {A : Type u} [CommRing A] {I : Ideal A}

/-- An isometry `ι` of `Ω` carries admissible points of `(A, I)` to admissible points. -/
theorem IsAdmissiblePoint.comp_isometry {π : A →+* HahnSeries ℝ κ} (hπ : IsAdmissiblePoint I π)
    (ι : HahnSeries ℝ κ →+* HahnSeries ℝ κ) (hι : ∀ z, absVal (ι z) = absVal z) :
    IsAdmissiblePoint I (ι.comp π) :=
  ⟨fun a => (hι (π a)).trans_le (hπ.1 a), fun a ha => (hι (π a)).trans_lt (hπ.2 a ha)⟩

/-- An isometry `ι` of `Ω` carries a solution `y` over `π` to the solution `ι ∘ y` over
`ι ∘ π`. -/
theorem HenselSystem.IsSolution.comp_isometry {p : HenselSystem A I}
    {π : A →+* HahnSeries ℝ κ} {y : Fin p.m → HahnSeries ℝ κ} (hy : p.IsSolution π y)
    (ι : HahnSeries ℝ κ →+* HahnSeries ℝ κ) (hι : ∀ z, absVal (ι z) = absVal z) :
    p.IsSolution (ι.comp π) (ι ∘ y) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [← eval₂_comp_left, hy.1 i, map_zero]
  · have h := hι (y i - π (p.y₀ i))
    rw [map_sub] at h
    exact h.trans_lt (hy.2 i)

namespace HenselFun

/-- **Equivariance.** A Henselian function commutes with an isometry `ι` of `Ω` at every
admissible point: `f (ι ∘ π) = ι (f π)`. -/
theorem IsHenselFun.apply_comp_isometry {f : (A →+* HahnSeries ℝ κ) → HahnSeries ℝ κ} {a : A}
    (hf : IsHenselFun I f a) (ι : HahnSeries ℝ κ →+* HahnSeries ℝ κ)
    (hι : ∀ z, absVal (ι z) = absVal z) {π : A →+* HahnSeries ℝ κ}
    (hπ : IsAdmissiblePoint I π) : f (ι.comp π) = ι (f π) := by
  obtain ⟨p, z, -, hz⟩ := hf
  obtain ⟨y, hy⟩ := p.exists_isSolution hπ
  rw [hz _ (hπ.comp_isometry ι hι) _ (hy.comp_isometry ι hι), hz π hπ y hy, eval₂_comp_left]

/-- **Values.** The value of a Henselian function at an admissible point `π` lies in every Hensel
closed subring `S` of `Ω` that contains `π(A)`. -/
theorem IsHenselFun.apply_mem_of_isHenselClosed
    {f : (A →+* HahnSeries ℝ κ) → HahnSeries ℝ κ} {a : A} (hf : IsHenselFun I f a)
    {π : A →+* HahnSeries ℝ κ} (hπ : IsAdmissiblePoint I π) {S : Subring (HahnSeries ℝ κ)}
    (hS : IsHenselClosed S) (hπS : ∀ b, π b ∈ S) : f π ∈ S := by
  obtain ⟨p, z, -, hz⟩ := hf
  obtain ⟨y, hy⟩ := p.exists_isSolution hπ
  rw [hz π hπ y hy]
  exact eval₂_mem (fun d _ => hπS (z.coeff d)) (hy.mem_of_isHenselClosed hπ hS hπS)

section Polydisc

variable {k : Type u} [Field k] [Algebra k κ] {L : IntermediateField k (HahnSeries ℝ κ)}
  {R : Subring L} {e : ℕ}

/-- Evaluation followed by a ring hom `ι` is evaluation over `ι ∘ P` at `ι ∘ s`. -/
theorem comp_evalPt (ι : HahnSeries ℝ κ →+* HahnSeries ℝ κ) (P : R →+* HahnSeries ℝ κ)
    (s : Fin e → HahnSeries ℝ κ) : ι.comp (evalPt P s) = evalPt (ι.comp P) (ι ∘ s) :=
  RingHom.ext fun q => eval₂_comp_left ι P s q

/-- An isometric point stays isometric after an isometry of `Ω`. -/
theorem IsIsometricPt.comp_isometry {P : R →+* HahnSeries ℝ κ} (hP : IsIsometricPt P)
    (ι : HahnSeries ℝ κ →+* HahnSeries ℝ κ) (hι : ∀ z, absVal (ι z) = absVal z) :
    IsIsometricPt (ι.comp P) :=
  fun r => (hι (P r)).trans (hP r)

/-- A Gauss point stays a Gauss point after an isometry of `Ω`. -/
theorem IsGaussPt.comp_isometry {P : R →+* HahnSeries ℝ κ} {s : Fin e → HahnSeries ℝ κ}
    (hs : IsGaussPt P s) (ι : HahnSeries ℝ κ →+* HahnSeries ℝ κ)
    (hι : ∀ z, absVal (ι z) = absVal z) : IsGaussPt (ι.comp P) (ι ∘ s) := by
  refine ⟨fun i => (hι (s i)).trans_le (hs.1 i), fun q d => ?_⟩
  rw [← comp_evalPt, RingHom.comp_apply, RingHom.comp_apply, hι, hι]
  exact hs.2 q d

end Polydisc

end HenselFun

end Singularity.Charts
