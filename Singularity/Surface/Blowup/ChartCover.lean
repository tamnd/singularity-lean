/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Blowup.Proj
import Singularity.Surface.Blowup.ReesAwayOverlap
import Mathlib.Tactic.LinearCombination

/-!
# The charts `D₊(x t)` cover the blowup

Handbook: Volume 4, Section 1.1 (Blowups).

Let `A` be a commutative ring and let `I` be an ideal of `A`. The blowup of `Spec A` along `I` is `Proj S` for the Rees algebra `S = ⊕ I^n t^n`, and for `x ∈ I` the open set `D₊(x t)` is the chart `Spec A[I/x]`. This file collects the facts on the charts that the universal property of the blowup uses: the charts cover the blowup, each point of `D₊(x t)` comes from the chart, a point `P` of the chart lies in `D₊(a t)` exactly when `a/x ∉ P`, and `a = x · (a/x)` in `A[I/x]`.

## Main results

* `Singularity.Algebra.exists_mem_blowupSchemeChartOpen`: if `I = (x_i)`, each point of the blowup lies in one of the open sets `D₊(x_i t)`.
* `Singularity.Algebra.exists_mem_blowupSchemeChartOpen_of_ideal`: each point of the blowup lies in `D₊(x t)` for some `x ∈ I`.
* `Singularity.Algebra.exists_blowupSchemeChartι_eq_of_mem`: each point of `D₊(x t)` comes from a point of `Spec A[I/x]`.
* `Singularity.Algebra.blowupSchemeChartι_mem_chartOpen_iff`: a point `P` of `Spec A[I/x]` is in `D₊(a t)` if and only if `a/x ∉ P`.
* `Singularity.Algebra.algebraMap_eq_mul_idealChartDiv`: the image of `a ∈ I` in `A[I/x]` is `x · (a/x)`.

These results are kept apart from `Singularity/Surface/Blowup/Regular.lean` and `Singularity/Surface/Blowup/ExceptionalPoints.lean`, so that the construction of the blowup of a scheme does not import the regularity theory of those files.

## References

* [Har77] R. Hartshorne, Algebraic Geometry, Graduate Texts in Mathematics 52, Springer, 1977, II.7.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open AlgebraicGeometry CategoryTheory

namespace Singularity.Algebra

variable {A : Type u} [CommRing A] {I : Ideal A} {x a : A}

/-- Let `I = (x_i)`. Each point of the blowup of `Spec A` along `I` lies in one of the open sets `D₊(x_i t)`. -/
theorem exists_mem_blowupSchemeChartOpen {ι : Type*} {I : Ideal A} (x : ι → A)
    (hI : Ideal.span (Set.range x) = I) (p : blowupScheme I) :
    ∃ i, ∃ hx : x i ∈ I, p ∈ blowupSchemeChartOpen hx := by
  subst hI
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_blowupSchemeChartOpen_eq_top x).ge (Set.mem_univ p))
  exact ⟨i, _, hi⟩

/-- Each point of `D₊(x t)` comes from a point of the chart `Spec A[I/x]`. -/
theorem exists_blowupSchemeChartι_eq_of_mem (hx : x ∈ I) {p : blowupScheme I}
    (hp : p ∈ blowupSchemeChartOpen hx) :
    ∃ P : PrimeSpectrum (idealChart I x), blowupSchemeChartι hx P = p := by
  rw [← opensRange_blowupSchemeChartι hx] at hp
  exact hp

/-- Each point of the blowup lies in one of the open sets `D₊(x t)` with `x ∈ I`. -/
theorem exists_mem_blowupSchemeChartOpen_of_ideal (p : blowupScheme I) :
    ∃ (x : A) (hx : x ∈ I), p ∈ blowupSchemeChartOpen hx := by
  have h : Set.range (fun z : I => (z : A)) = (I : Set A) :=
    Set.ext fun z => ⟨by rintro ⟨w, rfl⟩; exact w.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
  obtain ⟨_, hx, hp⟩ :=
    exists_mem_blowupSchemeChartOpen (fun z : I => (z : A)) (by rw [h, Ideal.span_eq]) p
  exact ⟨_, hx, hp⟩

/-- A point `P` of the chart `Spec A[I/x]` is in `D₊(a t)` if and only if `a/x ∉ P`. -/
theorem blowupSchemeChartι_mem_chartOpen_iff (ha : a ∈ I) (hx : x ∈ I)
    (P : PrimeSpectrum (idealChart I x)) :
    blowupSchemeChartι hx P ∈ blowupSchemeChartOpen ha ↔ idealChartDiv ha x ∉ P.asIdeal := by
  have h := Proj.awayι_preimage_basicOpen (reesGrade I) (reesDegOne_mem hx) Nat.one_pos
    (reesDegOne_mem ha) Nat.one_pos
  have hP := SetLike.ext_iff.mp h (Spec.map (reesAwayEquivIdealChart hx).toCommRingCatIso.hom P)
  rw [← reesAwayEquivIdealChart_isLocalizationElem hx ha]
  exact hP.trans (PrimeSpectrum.mem_basicOpen _ _)

/-- In the chart `A[I/x]`, the image of `a ∈ I` is `x · (a/x)`. -/
theorem algebraMap_eq_mul_idealChartDiv (ha : a ∈ I) :
    algebraMap A (idealChart I x) a = algebraMap A (idealChart I x) x * idealChartDiv ha x := by
  apply Subtype.ext
  have hxinv := IsLocalization.Away.mul_invSelf (S := Localization.Away x) x
  change algebraMap A (Localization.Away x) a =
    algebraMap A _ x * (algebraMap A _ a * IsLocalization.Away.invSelf x)
  linear_combination (-algebraMap A (Localization.Away x) a) * hxinv

end Singularity.Algebra
