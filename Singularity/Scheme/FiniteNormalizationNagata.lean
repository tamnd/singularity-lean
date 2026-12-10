/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CompleteNagata
import Singularity.Algebra.NagataBirational
import Singularity.Algebra.NagataMonogenic
import Singularity.Algebra.NagataQuasiExcellent
import Singularity.Scheme.FiniteNormalization
import Singularity.Scheme.NormalizedBlowupIntegralClosureNormal

/-!
# Finiteness of normalization from the theorem of Nagata

Handbook: Volume 10, Theorem 6.2.4, and Appendix A.1.19.

This file proves the first clause of Theorem 6.2.4 of Volume 10 in all characteristics from the one remaining input of the theorem of Nagata ([Stacks, Tag 0334], [Mat, Theorem 78]), which it takes as a hypothesis: `Singularity.Algebra.CompleteLocalNagataOf 0`, every complete Noetherian local ring is a Nagata ring ([Stacks, Tag 0335]). Given it, a quasi-excellent ring is a Nagata ring (`Singularity.Algebra.IsQuasiExcellent.isNagataRing_of_completeLocalNagata`), the birational case of the theorem of Nagata holds (`Singularity.Algebra.NagataBirationalN1.of_completeLocalNagata`, Step 5 of [Stacks, Tag 0334]), and so every domain of finite type over a quasi-excellent ring is a Nagata ring, hence has a finite normalization. This is the named statement `FiniteNormalizationOverQuasiExcellent` (`Singularity.finiteNormalizationOverQuasiExcellent_of_completeLocalNagata`). With `Singularity.Algebra.completeLocalNagataOf_zero` it is proved (`Singularity.finiteNormalizationOverQuasiExcellent`), so a quasi-excellent ring has universally finite normalizations, and so has a scheme covered by spectra of quasi-excellent rings. So Propositions 6.2.9(3) and 6.2.10 hold for a Noetherian scheme covered by spectra of quasi-excellent rings whose local rings are integrally closed domains.

## Main results

* `Singularity.Algebra.IsQuasiExcellent.isNagataRing_of_completeLocalNagata`: a quasi-excellent ring is a Nagata ring, given that complete local rings are Nagata.
* `Singularity.finiteNormalizationOverQuasiExcellent_of_completeLocalNagata`: Theorem 6.2.4 for rings, given `CompleteLocalNagataOf 0`.
* `Singularity.finiteNormalizationOverQuasiExcellent`: Theorem 6.2.4 for rings, the named statement `FiniteNormalizationOverQuasiExcellent`, with `Singularity.Algebra.completeLocalNagataOf_zero`.
* `Singularity.Algebra.UniversallyFiniteNormalization.of_isQuasiExcellent`: a quasi-excellent ring has universally finite normalizations.
* `Singularity.LocallyUniversallyFiniteNormalization.of_isQuasiExcellent`: a scheme covered by spectra of quasi-excellent rings has universally finite normalizations locally.
* `Singularity.IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf_of_isQuasiExcellent`: Proposition 6.2.9(3) for a quasi-excellent `X`.
* `Singularity.IsNormalizedBlowup.exists_isNormalizedBlowup_comp_of_isQuasiExcellent`: Proposition 6.2.10 for a quasi-excellent `X`.

## References

* [Mat] H. Matsumura, *Commutative ring theory*, 1989.
* [Stacks] The Stacks project authors, *The Stacks project*.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing Topology TopologicalSpace

universe u

namespace Singularity

/-- **A quasi-excellent ring is a Nagata ring, given that complete local rings are Nagata** (Appendix A.1.19, [Mat, Theorem 78]). Let `A` be a quasi-excellent ring, and suppose that every complete Noetherian local ring is a Nagata ring (`CompleteLocalNagataOf 0`). Then `A` is a Nagata ring: for each quotient domain `D` of `A` and maximal ideal `m` of `D`, the completion of `D_m` is a complete Noetherian local ring. -/
theorem Algebra.IsQuasiExcellent.isNagataRing_of_completeLocalNagata
    (h : Algebra.CompleteLocalNagataOf.{u} 0) {A : Type u} [CommRing A]
    (hA : Algebra.IsQuasiExcellent A) : Algebra.IsNagataRing A := by
  have := hA.isNoetherianRing
  refine hA.isNagataRing fun D _ _ _ hsurj m _ => ?_
  have : IsNoetherianRing D := isNoetherianRing_of_surjective A D (algebraMap A D) hsurj
  exact h _ Nat.cast_zero

/-- **Theorem 6.2.4 of Volume 10** for rings, given that complete local rings are Nagata. Suppose that every complete Noetherian local ring is a Nagata ring (`CompleteLocalNagataOf 0`). Then the birational case of the theorem of Nagata holds (`NagataBirationalN1 0`, Step 5 of [Stacks, Tag 0334]). Let `A` be a quasi-excellent ring and `B` a domain of finite type over `A`. Then `A` and `B` are Nagata rings, so the integral closure of `B` in its field of fractions is a finite `B`-module. -/
theorem finiteNormalizationOverQuasiExcellent_of_completeLocalNagata
    (h : Algebra.CompleteLocalNagataOf.{u} 0) :
    FiniteNormalizationOverQuasiExcellent.{u} := fun A B _ _ _ _ _ hA =>
  ((Algebra.NagataBirationalN1.of_completeLocalNagata h).nagataAdjoinJapaneseOf
    |>.isNagataRing_of_finiteType (R := A) (S := B) Nat.cast_zero
      (hA.isNagataRing_of_completeLocalNagata h)).2 B (fun b => ⟨b, rfl⟩) (FractionRing B)

/-- **Theorem 6.2.4 of Volume 10** for rings (finiteness of normalization, [EGA4, Scholie 7.8.3], [Mat, Section 32]). Let `A` be a quasi-excellent ring and `B` a domain of finite type over `A`. Then the integral closure of `B` in its field of fractions is a finite `B`-module. Complete Noetherian local rings are Nagata rings (`completeLocalNagataOf_zero`), so the birational case of the theorem of Nagata holds, and `A` and `B` are Nagata rings. -/
theorem finiteNormalizationOverQuasiExcellent : FiniteNormalizationOverQuasiExcellent.{u} :=
  finiteNormalizationOverQuasiExcellent_of_completeLocalNagata Algebra.completeLocalNagataOf_zero

/-- **Theorem 6.2.4 of Volume 10**, for rings: a quasi-excellent ring has universally finite normalizations. -/
theorem Algebra.UniversallyFiniteNormalization.of_isQuasiExcellent {A : Type u} [CommRing A]
    (hA : Algebra.IsQuasiExcellent A) : Algebra.UniversallyFiniteNormalization A :=
  fun B _ _ _ _ => finiteNormalizationOverQuasiExcellent A B hA

/-- **Theorem 6.2.4 of Volume 10**, for schemes: a scheme covered by affine opens with quasi-excellent rings of sections has universally finite normalizations locally. -/
theorem LocallyUniversallyFiniteNormalization.of_isQuasiExcellent {X : Scheme.{u}}
    (hX : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ Algebra.IsQuasiExcellent Γ(X, U)) :
    LocallyUniversallyFiniteNormalization X := fun x =>
  let ⟨U, hxU, hU⟩ := hX x
  ⟨U, hxU, .of_isQuasiExcellent hU⟩

variable {X Z : Scheme.{u}}

/-- **Proposition 6.2.9(3) of Volume 10** for a quasi-excellent scheme. Let `X` be a Noetherian scheme covered by affine opens with quasi-excellent rings of sections, whose local rings are integrally closed domains, and let `J` be an ideal sheaf whose support is nowhere dense. Let `ρ : Y ⟶ X` be the normalized blowup along `J`. Then there is `e ≥ 1` such that for every `d ≥ e` the morphism `ρ` is the blowup along the integral closure of `J ^ d`, and the inverse image of this ideal sheaf on `Y` is the `d`-th power of the inverse image of `J`. By Theorem 6.2.4 (`finiteNormalizationOverQuasiExcellent`), `X` has universally finite normalizations locally. -/
theorem IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf_of_isQuasiExcellent
    [IsNoetherian X]
    (hQE : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ Algebra.IsQuasiExcellent Γ(X, U))
    (hD : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {J : X.IdealSheafData}
    (hJ : IsNowhereDense (J.support : Set X)) {Y : Scheme.{u}} {ρ : Y ⟶ X}
    (hρ : IsNormalizedBlowup ρ J) :
    ∃ e, 0 < e ∧ ∀ d ≥ e, IsBlowup ρ (integralClosurePowSheaf J d) ∧
      (integralClosurePowSheaf J d).comap ρ = J.comap ρ ^ d :=
  hρ.exists_isBlowup_integralClosurePowSheaf_of_isDomain (.of_isQuasiExcellent hQE) hD hX hJ

/-- **Proposition 6.2.10 of Volume 10** for a quasi-excellent scheme. Let `X` be a Noetherian scheme covered by affine open sets with quasi-excellent rings of sections, whose local rings are integrally closed domains. Let `g : Z ⟶ X` be the normalized blowup along an ideal sheaf `J` with nowhere dense support, and let `J'` be an ideal sheaf on `Z` with nowhere dense support. There is `d₀` such that for each `d ≥ d₀` the ideal sheaf `J''_d = g_*((J 𝒪_Z)^d J')` on `X` (`compositeIdeal g J J' d`, a push forward by `IsNormalizedBlowup.map_compositeIdeal_ideal_of_isDomain`) has `J''_d 𝒪_{Z,z} = (J 𝒪_{Z,z})^d J'_z` at each point `z` of `Z` and `V(J''_d) ⊆ V(J) ∪ g(V(J'))`, and for each normalized blowup `q : Y' ⟶ Z` along `J'`, the composite `q ≫ g` is the normalized blowup of `X` along `J''_d`. By Theorem 6.2.4 (`finiteNormalizationOverQuasiExcellent`), `X` has universally finite normalizations locally. -/
theorem IsNormalizedBlowup.exists_isNormalizedBlowup_comp_of_isQuasiExcellent [IsNoetherian X]
    (hQE : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ Algebra.IsQuasiExcellent Γ(X, U))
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
  hg.exists_isNormalizedBlowup_comp_of_isDomain (.of_isQuasiExcellent hQE) hD hX hJ hJ'

end Singularity
