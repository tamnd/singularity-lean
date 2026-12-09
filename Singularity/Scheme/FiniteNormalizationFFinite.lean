/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.FFiniteNagata
import Singularity.Scheme.FiniteNormalization
import Singularity.Scheme.NormalizedBlowupIntegralClosureNormal

/-!
# Finiteness of normalization over an F-finite ring

Handbook: Volume 10, Theorem 6.2.4, and Appendix A.1.7.

This file proves Theorem 6.2.4 of Volume 10 for rings and schemes of finite type over an F-finite Noetherian ring, without the named statement `FiniteNormalizationOverQuasiExcellent`. Let `A` be an F-finite Noetherian ring of characteristic `p`. A domain `B` of finite type over `A` is F-finite (Proposition 3.4.2(c)) and Noetherian, so its integral closure in its field of fractions is a finite `B`-module (`Singularity.Algebra.finite_integralClosure_of_isFFinite`, the theorem of Kunz). So `A` has universally finite normalizations, and so has each scheme locally of finite type over `Spec A`.

Then Propositions 6.2.9(3) and 6.2.10 hold for a Noetherian scheme locally of finite type over `Spec A` whose local rings are integrally closed domains, with no cited input.

## Main results

* `Singularity.Algebra.UniversallyFiniteNormalization.of_isFFinite`: an F-finite Noetherian ring has universally finite normalizations.
* `Singularity.LocallyUniversallyFiniteNormalization.of_isFFinite`: a scheme locally of finite type over the spectrum of an F-finite Noetherian ring has universally finite normalizations locally.
* `Singularity.IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf_of_isFFinite`: Proposition 6.2.9(3) over an F-finite Noetherian ring.
* `Singularity.IsNormalizedBlowup.exists_isNormalizedBlowup_comp_of_isFFinite`: Proposition 6.2.10 over an F-finite Noetherian ring.
-/

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace

universe u

namespace Singularity

/-- **Theorem 6.2.4 of Volume 10 over an F-finite ring.** Let `A` be an F-finite Noetherian ring of characteristic `p`. Then every domain `B` of finite type over `A` has a finite normalization: the integral closure of `B` in its field of fractions is a finite `B`-module. -/
theorem Algebra.UniversallyFiniteNormalization.of_isFFinite {A : Type u} [CommRing A]
    [IsNoetherianRing A] (p : ℕ) [Fact p.Prime] [CharP A p] (h : IsFFinite A p) :
    Algebra.UniversallyFiniteNormalization A := by
  intro B _ _ _ _
  have : CharP B p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
    rw [← map_natCast (algebraMap A B) p, CharP.cast_eq_zero, map_zero])
  have : IsNoetherianRing B := _root_.Algebra.FiniteType.isNoetherianRing A B
  exact Algebra.finite_integralClosure_of_isFFinite (h.of_finiteType (B := B))

/-- The spectrum of an F-finite Noetherian ring has universally finite normalizations locally. -/
theorem LocallyUniversallyFiniteNormalization.spec_isFFinite (A : Type u) [CommRing A]
    [IsNoetherianRing A] (p : ℕ) [Fact p.Prime] [CharP A p] (h : IsFFinite A p) :
    LocallyUniversallyFiniteNormalization (Spec (.of A)) := fun _ =>
  ⟨⟨⊤, isAffineOpen_top _⟩, trivial,
    (Algebra.UniversallyFiniteNormalization.of_isFFinite p h).of_finiteType
      (Scheme.ΓSpecIso (.of A)).inv.hom (RingHom.FiniteType.of_surjective _ fun y =>
        ⟨(Scheme.ΓSpecIso (.of A)).hom y, by simp⟩)⟩

/-- **Theorem 6.2.4 of Volume 10 over an F-finite ring**, for schemes. A scheme locally of finite type over the spectrum of an F-finite Noetherian ring `A` has universally finite normalizations locally. -/
theorem LocallyUniversallyFiniteNormalization.of_isFFinite {X : Scheme.{u}} {A : Type u}
    [CommRing A] [IsNoetherianRing A] (p : ℕ) [Fact p.Prime] [CharP A p] (h : IsFFinite A p)
    (s : X ⟶ Spec (.of A)) [LocallyOfFiniteType s] : LocallyUniversallyFiniteNormalization X :=
  .of_locallyOfFiniteType s (.spec_isFFinite A p h)

/-- **Proposition 6.2.9(3) of Volume 10** over an F-finite ring. Let `A` be an F-finite Noetherian ring of characteristic `p`, and let `X` be a Noetherian scheme locally of finite type over `Spec A`, whose local rings are integrally closed domains. Let `J` be an ideal sheaf whose support is nowhere dense, and let `ρ : Y ⟶ X` be the normalized blowup along `J`. Then there is `e ≥ 1` such that for every `d ≥ e` the morphism `ρ` is the blowup along the integral closure of `J ^ d`, and the inverse image of this ideal sheaf on `Y` is the `d`-th power of the inverse image of `J`. -/
theorem IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf_of_isFFinite
    {X : Scheme.{u}} [IsNoetherian X] {A : Type u} [CommRing A] [IsNoetherianRing A] (p : ℕ)
    [Fact p.Prime] [CharP A p] (hA : IsFFinite A p) (s : X ⟶ Spec (.of A))
    [LocallyOfFiniteType s] (hD : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {J : X.IdealSheafData}
    (hJ : IsNowhereDense (J.support : Set X)) {Y : Scheme.{u}} {ρ : Y ⟶ X}
    (hρ : IsNormalizedBlowup ρ J) :
    ∃ e, 0 < e ∧ ∀ d ≥ e, IsBlowup ρ (integralClosurePowSheaf J d) ∧
      (integralClosurePowSheaf J d).comap ρ = J.comap ρ ^ d :=
  hρ.exists_isBlowup_integralClosurePowSheaf_of_isDomain (.of_isFFinite p hA s) hD hX hJ

/-- **Proposition 6.2.10 of Volume 10** over an F-finite ring. Let `A` be an F-finite Noetherian ring of characteristic `p`, and let `X` be a Noetherian scheme locally of finite type over `Spec A`, whose local rings are integrally closed domains. Let `g : Z ⟶ X` be the normalized blowup along an ideal sheaf `J` with nowhere dense support, and let `J'` be an ideal sheaf on `Z` with nowhere dense support. There is `d₀` such that for each `d ≥ d₀` the ideal sheaf `J''_d = g_*((J 𝒪_Z)^d J')` on `X` has `J''_d 𝒪_{Z,z} = (J 𝒪_{Z,z})^d J'_z` at each point `z` of `Z` and `V(J''_d) ⊆ V(J) ∪ g(V(J'))`, and for each normalized blowup `q : Y' ⟶ Z` along `J'`, the composite `q ≫ g` is the normalized blowup of `X` along `J''_d`. -/
theorem IsNormalizedBlowup.exists_isNormalizedBlowup_comp_of_isFFinite {X Z : Scheme.{u}}
    [IsNoetherian X] {A : Type u} [CommRing A] [IsNoetherianRing A] (p : ℕ) [Fact p.Prime]
    [CharP A p] (hA : IsFFinite A p) (s : X ⟶ Spec (.of A)) [LocallyOfFiniteType s]
    (hD : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {J : X.IdealSheafData}
    (hJ : IsNowhereDense (J.support : Set X)) {g : Z ⟶ X} (hg : IsNormalizedBlowup g J)
    {J' : Z.IdealSheafData} (hJ' : IsNowhereDense (J'.support : Set Z)) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀,
      (∀ z : Z, pullbackIdealAt g (compositeIdeal g J J' d) z =
        pullbackIdealAt g J z ^ d * stalkIdeal J' z) ∧
      ((compositeIdeal g J J' d).support : Set X) ⊆
        (J.support : Set X) ∪ g '' (J'.support : Set Z) ∧
      ∀ (Y' : Scheme.{u}) (q : Y' ⟶ Z), IsNormalizedBlowup q J' →
        IsNormalizedBlowup (q ≫ g) (compositeIdeal g J J' d) :=
  hg.exists_isNormalizedBlowup_comp_of_isDomain (.of_isFFinite p hA s) hD hX hJ hJ'

end Singularity
