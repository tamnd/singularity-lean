/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.ExcellenceCores
import Singularity.Algebra.NormalizationCharP

/-!
# Finiteness of normalization

Handbook: Volume 10, Theorem 6.2.4.

A ring `A` has universally finite normalizations (`Algebra.UniversallyFiniteNormalization A`) if every domain of finite type over `A` has a finite normalization: its integral closure in its field of fractions is a finite module. A field has this property by the theorem of Emmy Noether (`Algebra.UniversallyFiniteNormalization.of_field`), and it passes to algebras of finite type (`Algebra.UniversallyFiniteNormalization.of_finiteType`).

Theorem 6.2.4 of Volume 10 says that the normalization of a reduced quasi-excellent Noetherian scheme is finite, and that a scheme of finite type over a quasi-excellent scheme is quasi-excellent. The book cites it from [EGA4, Scholie 7.8.3] and [Mat, Section 32] and does not prove it. Its consequence for rings, that a domain of finite type over a quasi-excellent ring has a finite normalization, is the named statement `FiniteNormalizationOverQuasiExcellent`, proved in `Singularity.Scheme.FiniteNormalizationNagata`.

A scheme has universally finite normalizations locally (`LocallyUniversallyFiniteNormalization X`) if each point has an affine open neighbourhood whose ring of sections has universally finite normalizations. The property passes to schemes locally of finite type (`LocallyUniversallyFiniteNormalization.of_locallyOfFiniteType`). So it holds for a scheme locally of finite type over a field (`LocallyUniversallyFiniteNormalization.of_field`).

## Main results

* `Singularity.Algebra.UniversallyFiniteNormalization`: every domain of finite type over the ring has a finite normalization.
* `Singularity.FiniteNormalizationOverQuasiExcellent`: Theorem 6.2.4 for rings, a named statement.
* `Singularity.LocallyUniversallyFiniteNormalization`: the local property on a scheme.
* `Singularity.LocallyUniversallyFiniteNormalization.of_field`: a scheme locally of finite type over a field.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- A ring `A` has universally finite normalizations if every domain `B` of finite type over `A` has a finite normalization: the integral closure of `B` in its field of fractions is a finite `B`-module. -/
def Algebra.UniversallyFiniteNormalization (A : Type u) [CommRing A] : Prop :=
  ∀ (B : Type u) [CommRing B] [IsDomain B] [_root_.Algebra A B] [_root_.Algebra.FiniteType A B],
    Module.Finite B (integralClosure B (FractionRing B))

/-- Universally finite normalizations pass along ring maps of finite type. -/
theorem Algebra.UniversallyFiniteNormalization.of_finiteType {A C : Type u} [CommRing A]
    [CommRing C] (h : Algebra.UniversallyFiniteNormalization A) (f : A →+* C)
    (hf : f.FiniteType) : Algebra.UniversallyFiniteNormalization C := by
  intro B _ _ _ _
  have hB : (algebraMap C B).FiniteType := RingHom.finiteType_algebraMap.2 ‹_›
  let _ : _root_.Algebra A B := ((algebraMap C B).comp f).toAlgebra
  have : _root_.Algebra.FiniteType A B := hB.comp hf
  exact h B

/-- A field has universally finite normalizations: a domain of finite type over a field has a finite normalization (Emmy Noether). -/
theorem Algebra.UniversallyFiniteNormalization.of_field (k : Type u) [Field k] :
    Algebra.UniversallyFiniteNormalization k :=
  fun B _ _ _ _ => Algebra.finite_integralClosure k B

/-- **Theorem 6.2.4 of Volume 10** (finiteness of normalization), for rings. Let `A` be a quasi-excellent ring and `B` a domain of finite type over `A`. Then the integral closure of `B` in its field of fractions is a finite `B`-module. The book cites Theorem 6.2.4 from [EGA4, Scholie 7.8.3] and [Mat, Section 32]: `B` is quasi-excellent, and the normalization of a reduced quasi-excellent Noetherian scheme is finite. -/
def FiniteNormalizationOverQuasiExcellent : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [IsDomain B] [_root_.Algebra A B]
    [_root_.Algebra.FiniteType A B], Algebra.IsQuasiExcellent A →
      Module.Finite B (integralClosure B (FractionRing B))

/-- A scheme has universally finite normalizations locally if each point has an affine open neighbourhood whose ring of sections has universally finite normalizations. -/
def LocallyUniversallyFiniteNormalization (X : Scheme.{u}) : Prop :=
  ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ Algebra.UniversallyFiniteNormalization Γ(X, U)

/-- Universally finite normalizations locally pass along morphisms locally of finite type. -/
theorem LocallyUniversallyFiniteNormalization.of_locallyOfFiniteType {X Y : Scheme.{u}}
    (f : X ⟶ Y) [LocallyOfFiniteType f] (h : LocallyUniversallyFiniteNormalization Y) :
    LocallyUniversallyFiniteNormalization X := by
  intro x
  obtain ⟨V, hxV, hV⟩ := h (f x)
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ f ⁻¹ᵁ V.1 from hxV) (f ⁻¹ᵁ V.1).isOpen
  exact ⟨⟨U, hU⟩, hxU, hV.of_finiteType _
    (HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f ‹_› V ⟨U, hU⟩ hUV)⟩

/-- The spectrum of a field has universally finite normalizations locally. -/
theorem LocallyUniversallyFiniteNormalization.spec_field (k : Type u) [Field k] :
    LocallyUniversallyFiniteNormalization (Spec (.of k)) := fun _ =>
  ⟨⟨⊤, isAffineOpen_top _⟩, trivial,
    (Algebra.UniversallyFiniteNormalization.of_field k).of_finiteType
      (Scheme.ΓSpecIso (.of k)).inv.hom (RingHom.FiniteType.of_surjective _ fun y =>
        ⟨(Scheme.ΓSpecIso (.of k)).hom y, by simp⟩)⟩

/-- A scheme locally of finite type over a field has universally finite normalizations locally. -/
theorem LocallyUniversallyFiniteNormalization.of_field {X : Scheme.{u}} {k : Type u} [Field k]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] : LocallyUniversallyFiniteNormalization X :=
  .of_locallyOfFiniteType s (.spec_field k)

end Singularity
