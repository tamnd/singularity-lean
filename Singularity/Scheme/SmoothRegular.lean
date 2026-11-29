/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.RegularLocus
import Singularity.Algebra.SmoothRegular
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# A scheme that is smooth over a field is regular

This file proves the first claim of map node SG0000000F: a scheme that is smooth over a field is regular. The field need not be perfect.

The proof is local. Let `U` be an affine open set of `X`. The ring `Γ(X, U)` is a smooth algebra over the field `k`, by the ring form of a smooth morphism (`HasRingHomProperty.appLE`). A smooth algebra over a field is a regular ring (`Singularity.Algebra.regularLocus_eq_univ_of_smooth`). A point of `U` is in the regular locus of `X` if its prime is in the regular locus of `Γ(X, U)` (`Singularity.mem_regularLocus_iff_of_isAffineOpen`).

## Main results

* `Singularity.regularLocus_eq_univ_of_smooth`: each point of a scheme that is smooth over a field is in the regular locus.

## References

* [Mat89] H. Matsumura, *Commutative Ring Theory*, Theorem 30.3.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- Let `X` be a scheme with a smooth morphism `X → Spec k` to the spectrum of a field `k`. Then each point of `X` is in the regular locus of `X`. Thus a scheme that is smooth over a field is regular. The field need not be perfect. -/
theorem regularLocus_eq_univ_of_smooth {k : Type u} [Field k] (X : Scheme.{u})
    (f : X ⟶ Spec (.of k)) [Smooth f] : regularLocus X = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  have e : U ≤ f ⁻¹ᵁ ⊤ := fun _ _ => trivial
  let φ : k →+* Γ(X, U) := (f.appLE ⊤ U e).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  have hφ : φ.Smooth := by
    refine RingHom.Smooth.comp (RingHom.Smooth.of_bijective ?_)
      (HasRingHomProperty.appLE (P := @Smooth) f ‹_› ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ e)
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv)
  let _ : Algebra k Γ(X, U) := φ.toAlgebra
  have : Algebra.Smooth k Γ(X, U) := hφ
  refine (mem_regularLocus_iff_of_isAffineOpen hU ⟨x, hxU⟩).mpr ?_
  rw [Singularity.Algebra.regularLocus_eq_univ_of_smooth (k := k)]
  trivial

end Singularity
