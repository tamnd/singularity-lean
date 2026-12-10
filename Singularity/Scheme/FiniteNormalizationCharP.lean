/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CompleteNagataCharP
import Singularity.Algebra.NagataBirational
import Singularity.Algebra.NagataMonogenic
import Singularity.Algebra.NagataPermanence
import Singularity.Scheme.FiniteNormalization
import Singularity.Scheme.NormalizedBlowupCompositeNormal
import Singularity.Scheme.NormalizedBlowupIntegralClosureNormal

/-!
# Finiteness of normalization over a quasi-excellent ring of characteristic `p`

Handbook: Volume 10, Theorem 6.2.4, and Appendix A.1.19.

This file proves the first clause of Theorem 6.2.4 of Volume 10 in characteristic `p`. Complete Noetherian local rings of characteristic `p` are Nagata rings (`Singularity.Algebra.completeLocalNagataOf_of_prime`), so the birational case of the theorem of Nagata holds in characteristic `p` (`Singularity.Algebra.nagataBirationalN1_of_prime`, Step 5 of [Stacks, Tag 0334]). Let `A` be a quasi-excellent ring of characteristic `p`. Then `A` is a Nagata ring (`Singularity.Algebra.IsQuasiExcellent.isNagataRing_of_charP`), and every domain `B` of finite type over `A` is a Nagata ring (`Singularity.Algebra.NagataAdjoinJapaneseOf.isNagataRing_of_finiteType`), hence Japanese, so its integral closure in its field of fractions is a finite `B`-module. So `A` has universally finite normalizations, without the named statement `FiniteNormalizationOverQuasiExcellent`, and the same holds for Propositions 6.2.9(3) and 6.2.10 on schemes covered by spectra of quasi-excellent rings of characteristic `p`.

## Main results

* `Singularity.Algebra.nagataBirationalN1_of_prime`: the birational case of the theorem of Nagata in characteristic `p`.
* `Singularity.Algebra.UniversallyFiniteNormalization.of_isQuasiExcellent_of_charP`: a quasi-excellent ring of characteristic `p` has universally finite normalizations.
* `Singularity.LocallyUniversallyFiniteNormalization.of_isQuasiExcellent_of_charP`: the same for schemes.
* `Singularity.IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf_of_isQuasiExcellent_of_charP`: Proposition 6.2.9(3) in characteristic `p`.
* `Singularity.IsNormalizedBlowup.exists_isNormalizedBlowup_comp_of_isQuasiExcellent_of_charP`: Proposition 6.2.10 in characteristic `p`.

## References

* [Mat] H. Matsumura, *Commutative ring theory*, 1989.
* [Stacks] The Stacks project authors, *The Stacks project*.
-/

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace

universe u

namespace Singularity

/-- **The birational case of the theorem of Nagata in characteristic `p`** (Step 5 of [Stacks, Tag 0334]). Let `R` be a normal Nagata domain of characteristic `p` with field of fractions `K`, and `x ∈ K`. Then the integral closure of `R[x]` in `K` is a finite `R[x]`-module. Complete Noetherian local rings of characteristic `p` are Nagata rings (`completeLocalNagataOf_of_prime`). -/
theorem Algebra.nagataBirationalN1_of_prime {p : ℕ} (hp : p.Prime) :
    Algebra.NagataBirationalN1.{u} p :=
  .of_completeLocalNagata (Algebra.completeLocalNagataOf_of_prime hp)

/-- **Theorem 6.2.4 of Volume 10 in characteristic `p`**, for rings. Let `A` be a quasi-excellent ring of characteristic `p`. Then every domain `B` of finite type over `A` is a Nagata ring, so the integral closure of `B` in its field of fractions is a finite `B`-module. -/
theorem Algebra.UniversallyFiniteNormalization.of_isQuasiExcellent_of_charP (p : ℕ)
    [Fact p.Prime] {A : Type u} [CommRing A] [CharP A p]
    (hA : Algebra.IsQuasiExcellent A) : Algebra.UniversallyFiniteNormalization A := by
  intro B _ _ _ _
  have H := Algebra.nagataBirationalN1_of_prime.{u} (Fact.out : p.Prime)
  have hB : Algebra.IsNagataRing B := H.nagataAdjoinJapaneseOf.isNagataRing_of_finiteType
    (CharP.cast_eq_zero A p) (hA.isNagataRing_of_charP p)
  exact hB.2 B (fun b => ⟨b, rfl⟩) (FractionRing B)

/-- **Theorem 6.2.4 of Volume 10 in characteristic `p`**, for schemes. Let `X` be a scheme covered by affine opens whose rings of sections are quasi-excellent of characteristic `p`. Then `X` has universally finite normalizations locally. -/
theorem LocallyUniversallyFiniteNormalization.of_isQuasiExcellent_of_charP {X : Scheme.{u}}
    (p : ℕ) [Fact p.Prime]
    (hX : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ Algebra.IsQuasiExcellent Γ(X, U) ∧
      CharP Γ(X, U) p) :
    LocallyUniversallyFiniteNormalization X := fun x =>
  let ⟨U, hxU, hU, _⟩ := hX x
  ⟨U, hxU, .of_isQuasiExcellent_of_charP p hU⟩

variable {X Z : Scheme.{u}}

/-- **Proposition 6.2.9(3) of Volume 10** for a quasi-excellent scheme of characteristic `p`, without the named statement `FiniteNormalizationOverQuasiExcellent`. Let `X` be a Noetherian scheme covered by affine opens whose rings of sections are quasi-excellent of characteristic `p`, whose local rings are integrally closed domains, and let `J` be an ideal sheaf whose support is nowhere dense. Let `ρ : Y ⟶ X` be the normalized blowup along `J`. Then there is `e ≥ 1` such that for every `d ≥ e` the morphism `ρ` is the blowup along the integral closure of `J ^ d`, and the inverse image of this ideal sheaf on `Y` is the `d`-th power of the inverse image of `J`. -/
theorem IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf_of_isQuasiExcellent_of_charP
    [IsNoetherian X] (p : ℕ) [Fact p.Prime]
    (hQE : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ Algebra.IsQuasiExcellent Γ(X, U) ∧
      CharP Γ(X, U) p)
    (hD : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {J : X.IdealSheafData}
    (hJ : IsNowhereDense (J.support : Set X)) {Y : Scheme.{u}} {ρ : Y ⟶ X}
    (hρ : IsNormalizedBlowup ρ J) :
    ∃ e, 0 < e ∧ ∀ d ≥ e, IsBlowup ρ (integralClosurePowSheaf J d) ∧
      (integralClosurePowSheaf J d).comap ρ = J.comap ρ ^ d :=
  hρ.exists_isBlowup_integralClosurePowSheaf_of_isDomain
    (.of_isQuasiExcellent_of_charP p hQE) hD hX hJ

/-- **Proposition 6.2.10 of Volume 10** for a quasi-excellent scheme of characteristic `p`, without the named statement `FiniteNormalizationOverQuasiExcellent`. Let `X` be a Noetherian scheme covered by affine opens whose rings of sections are quasi-excellent of characteristic `p`, whose local rings are integrally closed domains. Let `g : Z ⟶ X` be the normalized blowup along an ideal sheaf `J` with nowhere dense support, and let `J'` be an ideal sheaf on `Z` with nowhere dense support. There is `d₀` such that for each `d ≥ d₀` the ideal sheaf `J''_d = g_*((J 𝒪_Z)^d J')` on `X` has `J''_d 𝒪_{Z,z} = (J 𝒪_{Z,z})^d J'_z` at each point `z` of `Z` and `V(J''_d) ⊆ V(J) ∪ g(V(J'))`, and for each normalized blowup `q : Y' ⟶ Z` along `J'`, the composite `q ≫ g` is the normalized blowup of `X` along `J''_d`. -/
theorem IsNormalizedBlowup.exists_isNormalizedBlowup_comp_of_isQuasiExcellent_of_charP
    [IsNoetherian X] (p : ℕ) [Fact p.Prime]
    (hQE : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ Algebra.IsQuasiExcellent Γ(X, U) ∧
      CharP Γ(X, U) p)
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
  hg.exists_isNormalizedBlowup_comp_of_isDomain (.of_isQuasiExcellent_of_charP p hQE) hD hX
    hJ hJ'

end Singularity
