/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Singularity.Statements.Frame

/-!
# Minimal primes over homogeneous ideals

Generic graded algebra for Theorem 7.12 Step 4 of Statement P (item 7d.2a of issue #1432). For a
grading by a linearly ordered cancellative monoid, the homogeneous core of a prime is prime
(`Ideal.IsPrime.homogeneousCore`), so a minimal prime over a homogeneous ideal equals its
homogeneous core and is homogeneous. Ordering `ℤ^r` lexicographically gives this for gradings by
`ℤ^r`, and with `IsLocalization.minimalPrimes_map` a minimal prime of the extension of a homogeneous
ideal to a localization is spanned by the images of the homogeneous elements of its contraction.

## Main results

* `Singularity.eq_span_isHomogeneousElem`: a homogeneous ideal is spanned by its homogeneous
  elements.
* `Singularity.isHomogeneous_of_mem_minimalPrimes`: a minimal prime over a homogeneous ideal is
  homogeneous.
* `Singularity.eq_span_of_mem_minimalPrimes_map`: the same in a localization, as a span of images of
  homogeneous elements.
* `Singularity.IsGradedBy.of_le`: coarsening of a family of weights.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity

section Graded

variable {R : Type*} [CommRing R]

/-- A homogeneous ideal is spanned by its homogeneous elements. -/
theorem eq_span_isHomogeneousElem {ι : Type*} [DecidableEq ι] [AddMonoid ι]
    (𝒜 : ι → AddSubgroup R) [GradedRing 𝒜] {I : Ideal R} (hI : I.IsHomogeneous 𝒜) :
    I = Ideal.span {x | x ∈ I ∧ SetLike.IsHomogeneousElem 𝒜 x} := by
  classical
  refine le_antisymm (fun x hx => ?_) (Ideal.span_le.2 fun x hx => hx.1)
  rw [← DirectSum.sum_support_decompose 𝒜 x]
  exact Ideal.sum_mem _ fun j _ => Ideal.subset_span ⟨hI j hx, j, SetLike.coe_mem _⟩

/-- A minimal prime over a homogeneous ideal is homogeneous, for a grading by a linearly ordered
cancellative monoid: its homogeneous core is a prime between the ideal and itself. -/
theorem isHomogeneous_of_mem_minimalPrimes {ι : Type*} [DecidableEq ι] [AddCommMonoid ι]
    [LinearOrder ι] [IsOrderedCancelAddMonoid ι] (𝒜 : ι → AddSubgroup R) [GradedRing 𝒜]
    {I q : Ideal R} (hI : I.IsHomogeneous 𝒜) (hq : q ∈ I.minimalPrimes) : q.IsHomogeneous 𝒜 := by
  obtain rfl : ‹DecidableEq ι› = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  have hle : I ≤ (q.homogeneousCore 𝒜).toIdeal :=
    hI.toIdeal_homogeneousCore_eq_self ▸ Ideal.homogeneousCore_mono 𝒜 hq.1.2
  rw [Ideal.IsHomogeneous.iff_eq]
  exact le_antisymm (Ideal.toIdeal_homogeneousCore_le 𝒜 q)
    (hq.2 ⟨hq.1.1.homogeneousCore, hle⟩ (Ideal.toIdeal_homogeneousCore_le 𝒜 q))

/-- A minimal prime over a homogeneous ideal is homogeneous, for a grading by `ℤ^r`, ordered
lexicographically. -/
theorem isHomogeneous_of_mem_minimalPrimes_pi {r : ℕ} (𝒜 : (Fin r → ℤ) → AddSubgroup R)
    [GradedRing 𝒜] {I q : Ideal R} (hI : I.IsHomogeneous 𝒜) (hq : q ∈ I.minimalPrimes) :
    q.IsHomogeneous 𝒜 := by
  let _ : GradedRing (ι := Lex (Fin r → ℤ)) 𝒜 := ‹GradedRing 𝒜›
  exact isHomogeneous_of_mem_minimalPrimes (ι := Lex (Fin r → ℤ)) 𝒜 hI hq

/-- A minimal prime of the extension of a homogeneous ideal to a localization is spanned by the
images of the homogeneous elements of its contraction. -/
theorem eq_span_of_mem_minimalPrimes_map {r : ℕ} (𝒜 : (Fin r → ℤ) → AddSubgroup R) [GradedRing 𝒜]
    (M : Submonoid R) {L : Type*} [CommRing L] [Algebra R L] [IsLocalization M L] {I : Ideal R}
    (hI : I.IsHomogeneous 𝒜) {q : Ideal L} (hq : q ∈ (I.map (algebraMap R L)).minimalPrimes) :
    q = Ideal.span (algebraMap R L '' {x | algebraMap R L x ∈ q ∧ SetLike.IsHomogeneousElem 𝒜 x}) := by
  rw [IsLocalization.minimalPrimes_map M L] at hq
  have hP : q.under R = _ :=
    eq_span_isHomogeneousElem 𝒜 (isHomogeneous_of_mem_minimalPrimes_pi 𝒜 hI hq)
  conv_lhs => rw [← IsLocalization.map_under M L q, hP]
  rw [Ideal.map_span]
  rfl

end Graded

/-- Coarsening: if `S` is graded by the `W_ℓ` and every `W_ℓ` lies in `W'_(φ ℓ)`, then `S` is
graded by the `W'_m`. -/
theorem IsGradedBy.of_le {Λ Λ' K : Type*} [AddCommGroup K] {W : Λ → AddSubgroup K}
    {W' : Λ' → AddSubgroup K} (φ : Λ → Λ') (h : ∀ l, W l ≤ W' (φ l)) {T : AddSubgroup K}
    (hT : IsGradedBy W T) : IsGradedBy W' T := by
  refine le_antisymm ?_ (iSup_le fun _ => inf_le_left)
  conv_lhs => rw [hT]
  exact iSup_le fun l => le_iSup_of_le (φ l) (inf_le_inf_left _ (h l))

end Singularity
