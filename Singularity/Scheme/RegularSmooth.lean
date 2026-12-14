/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.RegularLocus
import Singularity.Scheme.SmoothRegular
import Singularity.Algebra.RegularSmooth
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# A regular scheme over a perfect field is smooth

This file proves the converse claim of map node SG0000000F for schemes. Let `k` be a perfect field and let `X` be a scheme that is locally of finite type over `k`. If `X` is regular, then `X` is smooth over `k`.

The proof is local. Smoothness of a morphism to an affine scheme can be checked on the affine open sets of the source (`HasRingHomProperty.of_iSup_eq_top`). Let `U` be an affine open set of `X`. The ring `Γ(X, U)` is a finitely generated `k`-algebra, by the ring form of a morphism that is locally of finite type. Each prime of `Γ(X, U)` comes from a point of `U`, so `Γ(X, U)` is a regular ring (`Singularity.mem_regularLocus_iff_of_isAffineOpen`). Over a perfect field, a finitely generated algebra that is a regular ring is smooth (`Singularity.Algebra.smooth_of_isRegularRing`).

## Main results

* `Singularity.smooth_of_regularLocus_eq_univ`: a regular scheme that is locally of finite type over a perfect field is smooth.
* `Singularity.smooth_iff_regularLocus_eq_univ`: a scheme that is locally of finite type over a perfect field is smooth if and only if it is regular.

## References

* [Har77] R. Hartshorne, *Algebraic Geometry*, Theorem II.8.8.
* [Mat89] H. Matsumura, *Commutative Ring Theory*, Theorem 30.3.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- Let `k` be a perfect field and let `X` be a scheme with a morphism `f : X → Spec k` that is locally of finite type. If each point of `X` is in the regular locus of `X`, then `f` is smooth. Thus a regular scheme that is locally of finite type over a perfect field is smooth. -/
theorem smooth_of_regularLocus_eq_univ {k : Type u} [Field k] [PerfectField k] (X : Scheme.{u})
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (h : regularLocus X = Set.univ) :
    Smooth f := by
  refine HasRingHomProperty.of_iSup_eq_top (P := @Smooth) (fun V : X.affineOpens => V)
    (iSup_affineOpens_eq_top X) fun V => ?_
  let φ : k →+* Γ(X, V.1) := (f.appLE ⊤ V.1 le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  have hφ : φ.FiniteType := by
    refine RingHom.FiniteType.comp (HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f
      ‹_› ⟨⊤, isAffineOpen_top _⟩ V le_top) ?_
    exact RingHom.FiniteType.of_surjective _ fun y => ⟨(Scheme.ΓSpecIso (.of k)).hom y, by simp⟩
  let _ : Algebra k Γ(X, V.1) := φ.toAlgebra
  have : Algebra.FiniteType k Γ(X, V.1) := hφ
  have : IsNoetherianRing Γ(X, V.1) := Algebra.FiniteType.isNoetherianRing k _
  have : IsRegularRing Γ(X, V.1) := by
    refine { isRegularLocalRing_localization := fun p hp => ?_ }
    have hx := (mem_regularLocus_iff_of_isAffineOpen V.2 (V.2.isoSpec.inv ⟨p, hp⟩)).mp
      (by rw [h]; trivial)
    have hq : V.2.primeIdealOf (V.2.isoSpec.inv ⟨p, hp⟩) = ⟨p, hp⟩ := by
      show (V.2.isoSpec.inv ≫ V.2.isoSpec.hom) ⟨p, hp⟩ = _
      rw [Iso.inv_hom_id]
      rfl
    rw [hq] at hx
    exact Singularity.Algebra.mem_regularLocus.mp hx
  have hs : φ.Smooth := Singularity.Algebra.smooth_of_isRegularRing (k := k) (S := Γ(X, V.1))
  have heq : (f.appLE ⊤ V.1 le_top).hom = φ.comp (Scheme.ΓSpecIso (.of k)).hom.hom := by
    ext x
    simp [φ]
  rw [heq]
  exact RingHom.Smooth.comp
    (RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso _)) hs

/-- Let `k` be a perfect field and let `X` be a scheme with a morphism `f : X → Spec k` that is locally of finite type. Then `f` is smooth if and only if each point of `X` is in the regular locus of `X`. -/
theorem smooth_iff_regularLocus_eq_univ {k : Type u} [Field k] [PerfectField k] (X : Scheme.{u})
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] : Smooth f ↔ regularLocus X = Set.univ :=
  ⟨fun _ => regularLocus_eq_univ_of_smooth X f, smooth_of_regularLocus_eq_univ X f⟩

end Singularity
