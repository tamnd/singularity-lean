/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.NormalModel
import Singularity.Scheme.Projective

/-!
# The normalization of a quasi-projective integral scheme is a blowup

This file proves Proposition 6.2.11(3) of Volume 10 of the handbook from the two results that its
proof cites: Proposition 6.1.9 (Appendix A.2.2, [Liu, Section 8.1], [Har, Theorem II.7.17]), that a
projective birational morphism onto an integral scheme quasi-projective over a Noetherian ring is a
blowup, and the first sentence of Appendix A.2.3 ([EGA II, (6.1.11)]), that a finite morphism is
projective. Both are cited inputs, stated as definitions of propositions. The library proves
neither.

Parts (1) and (2) of Proposition 6.2.11 are in `Singularity/Scheme/FiniteBirationalBlowup.lean`.

The cited inputs need projective morphisms in the global sense. `IsLocallyProjective` of
`Singularity/Scheme/Projective.lean` asks only that the morphism be `Proj` over each affine open set
of the target, and Proposition 6.1.9 is false for it: Hironaka's example [Har, Appendix B] is a
proper birational morphism onto a smooth projective threefold that is projective over each affine
open set but not projective, so it is not a blowup. This file defines `ℙⁿ_S` as the pullback of `ℙⁿ_ℤ = Proj ℤ[T_0, ..., T_n]` to `S`,
a morphism `f : Y ⟶ X` to be projective (`IsProjectiveHom f`) if it is a closed immersion into
`ℙⁿ_X` followed by the projection [Har, II.4], and a scheme to be quasi-projective over a
Noetherian ring (`IsQuasiProjectiveOverNoetherianRing`) if it has an immersion into `ℙⁿ_R` for a
Noetherian ring `R`. A morphism `f` between integral schemes is birational if it is an isomorphism
over a dense open set whose inverse image is dense; this is the form of `IsNormalization`.

EGA calls `f` projective if it is a closed immersion into `ℙ(ℰ)` for a quasi-coherent
`𝒪_X`-module `ℰ` of finite type. In that sense a finite morphism is projective with no hypothesis
on `X` [EGA II, (6.1.11)]. In the sense of `ℙⁿ_X` used here one needs an ample invertible sheaf
on `X`, to make a twist of `ℰ` a quotient of `𝒪_X^{n+1}`. A scheme quasi-projective over a
Noetherian ring has one, so `FiniteIsProjectiveHom` asks that `X` be quasi-projective over a
Noetherian ring. This is the case of Proposition 6.2.11(3).

## Main definitions

* `Singularity.projectiveSpace n S`: the projective space `ℙⁿ_S`.
* `Singularity.IsProjectiveHom f`: `f` is a closed immersion into `ℙⁿ_X` followed by the
  projection.
* `Singularity.IsQuasiProjectiveOverNoetherianRing X`: `X` has an immersion into `ℙⁿ_R` for a
  Noetherian ring `R`.
* `Singularity.ProjectiveBirationalIsBlowup`: Proposition 6.1.9 and Appendix A.2.2, cited.
* `Singularity.FiniteIsProjectiveHom`: Appendix A.2.3, first sentence, cited, over a base
  quasi-projective over a Noetherian ring.

## Main results

* `Singularity.IsNormalization.exists_isBlowup`: Proposition 6.2.11(3), from the two cited
  inputs. The normalization of an integral scheme quasi-projective over a Noetherian ring, when it
  is finite, is the blowup along a nonzero ideal sheaf.

## References

* [EGA II] A. Grothendieck, *Éléments de géométrie algébrique II*, (5.5.2) and (6.1.11).
* [Har] R. Hartshorne, *Algebraic Geometry*, II.4, Theorem II.7.17 and Appendix B.
* [Liu] Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 8.1.
-/

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Singularity

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The projective space `ℙⁿ_ℤ = Proj ℤ[T_0, ..., T_n]`, graded by total degree. -/
noncomputable def projectiveSpaceZ (n : ℕ) : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))

/-- The projective space `ℙⁿ_S = S ×_ℤ ℙⁿ_ℤ` over a scheme `S`. Its first projection is the
structure morphism `ℙⁿ_S ⟶ S`. -/
noncomputable def projectiveSpace (n : ℕ) (S : Scheme.{u}) : Scheme.{u} :=
  pullback (terminal.from S) (terminal.from (projectiveSpaceZ.{u} n))

/-- **Projective morphisms [Har, II.4].** The morphism `f : Y ⟶ X` is projective if it factors as
a closed immersion `i : Y ⟶ ℙⁿ_X` followed by the projection `ℙⁿ_X ⟶ X`. -/
def IsProjectiveHom {X Y : Scheme.{u}} (f : Y ⟶ X) : Prop :=
  ∃ (n : ℕ) (i : Y ⟶ projectiveSpace n X),
    IsClosedImmersion i ∧ i ≫ pullback.fst (terminal.from X) (terminal.from _) = f

/-- **Quasi-projective over a Noetherian ring.** The scheme `X` has an immersion into `ℙⁿ_R` for a
Noetherian ring `R`. -/
def IsQuasiProjectiveOverNoetherianRing (X : Scheme.{u}) : Prop :=
  ∃ (R : CommRingCat.{u}) (_ : IsNoetherianRing R) (n : ℕ) (i : X ⟶ projectiveSpace n (Spec R)),
    IsImmersion i

/-- **Proposition 6.1.9 of Volume 10 and Appendix A.2.2, cited ([Liu, Section 8.1]; for varieties
over an algebraically closed field, [Har, Theorem II.7.17]).** Let `X` be an integral scheme which
is quasi-projective over a Noetherian ring, `Y` an integral scheme and `f : Y ⟶ X` a projective
birational morphism: `f` is an isomorphism over a dense open set `U` of `X` whose inverse image is
dense. Then there is an ideal sheaf `J ≠ 0` on `X` such that `f` is the blowup along `J`. On the
Noetherian scheme `X` every ideal sheaf is coherent.

This is a definition of a proposition. The library does not prove it. -/
def ProjectiveBirationalIsBlowup : Prop :=
  ∀ (X Y : Scheme.{u}) [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X),
    IsQuasiProjectiveOverNoetherianRing X → IsProjectiveHom f →
    (∃ U : X.Opens, Dense (U : Set X) ∧ Dense ((f ⁻¹ᵁ U : Y.Opens) : Set Y) ∧ IsIso (f ∣_ U)) →
      ∃ J : X.IdealSheafData, J ≠ ⊥ ∧ IsBlowup f J

/-- **Appendix A.2.3 of Volume 10, first sentence, cited ([EGA II, (6.1.11)]): a finite morphism is
projective.** Here projective means a closed immersion into `ℙⁿ_X` followed by the projection
(`IsProjectiveHom`), and the base `X` is quasi-projective over a Noetherian ring, as in
Proposition 6.2.11(3). EGA proves that a finite morphism is a closed immersion into `ℙ(ℰ)` for a
quasi-coherent module `ℰ` of finite type, and on such an `X` a twist of `ℰ` by an ample invertible
sheaf is a quotient of `𝒪_X^{n+1}`, which embeds `ℙ(ℰ)` into `ℙⁿ_X`.

This is a definition of a proposition. The library does not prove it. -/
def FiniteIsProjectiveHom : Prop :=
  ∀ (X Y : Scheme.{u}) (f : Y ⟶ X),
    IsQuasiProjectiveOverNoetherianRing X → IsFinite f → IsProjectiveHom f

variable {X Y : Scheme.{u}}

/-- **Proposition 6.2.11(3) of Volume 10, from the cited inputs `ProjectiveBirationalIsBlowup`
(Proposition 6.1.9) and `FiniteIsProjectiveHom` (Appendix A.2.3).** Let `X` be an integral scheme,
quasi-projective over a Noetherian ring, with finite normalization `ν : Y ⟶ X`. Then `ν` is the
blowup of `X` along a nonzero ideal sheaf. The proof is the one of the book: `ν` is finite, hence
projective, and birational, and `Y` is integral (`IsNormalization.isIntegral`), so
Proposition 6.1.9 applies. -/
theorem IsNormalization.exists_isBlowup (H : ProjectiveBirationalIsBlowup.{u})
    (H' : FiniteIsProjectiveHom.{u}) [IsIntegral X] (hX : IsQuasiProjectiveOverNoetherianRing X)
    {ν : Y ⟶ X} (hν : IsNormalization ν) : ∃ J : X.IdealSheafData, J ≠ ⊥ ∧ IsBlowup ν J := by
  have := hν.isIntegral
  exact H X Y ν hX (H' X Y ν hX hν.isFinite) hν.birational

end Singularity
