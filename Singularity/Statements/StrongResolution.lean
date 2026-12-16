/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Blowup
import Singularity.Statements.FFinite
import Singularity.Statements.Main

/-!
# Resolution by one blowup

The main theorem is proved in a strong form: a variety `X` has a resolution that is one blowup `π : W ⟶ X` along an ideal sheaf `J` supported in the singular locus, with `W` regular and the preimage of the center a divisor with simple normal crossings. This file states that form, and the forms of `ResolutionInDim` restricted to F-finite fields, to perfect fields and to integral varieties, which are the steps of the proof.

## Main definitions

* `IsStrongResolution π J`: `π` is the blowup along `J`, the support of `J` lies in the singular locus, `W` is regular, `π` is proper and the preimage of the support of `J` is the support of a divisor with simple normal crossings.
* `StrongResolutionInDim p n`: every variety of dimension at most `n` over a field of characteristic `p` has a strong resolution.
* `IntegralStrongResolutionFFiniteInDim p n`: the same for integral varieties over F-finite fields.
* `ResolutionFFiniteInDim p n` and `ResolutionPerfectInDim p n`: `ResolutionInDim p n` for F-finite and for perfect fields.

## Main results

* `isStrongResolution_id_top`: the identity of a regular locally Noetherian scheme is a strong resolution, the blowup along the unit ideal. This checks that `IsStrongResolution` can hold.

## The choices

A blowup is projective, so proper, but the library does not prove that a morphism with the universal property of `IsBlowup` is proper. So `IsStrongResolution` asks for properness explicitly.

The divisor with simple normal crossings is asked for on the support only: some ideal sheaf `E` on `W` with the same support as the preimage of `J` is a divisor with simple normal crossings. This is the reduced exceptional divisor. The ideal sheaf `J` itself need not be reduced.

The F-finite and perfect forms are stated for a prime `p`, given as an instance of `Fact p.Prime`, so that `CharP k p` gives the Frobenius of `k`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- The morphism `π : W ⟶ X` is a strong resolution of `X` with center `J`.

The five conditions are:
* `π` is the blowup of `X` along `J`;
* the support of `J` lies in the singular locus of `X`;
* `W` is regular;
* `π` is proper;
* the preimage of the support of `J` is the support of a divisor with simple normal crossings on `W`. -/
structure IsStrongResolution {X W : Scheme.{u}} (π : W ⟶ X) (J : X.IdealSheafData) : Prop where
  isBlowup : IsBlowup π J
  support_subset : (J.support : Set X) ⊆ (regularLocus X)ᶜ
  regular : IsRegularScheme W
  proper : IsProper π
  snc : ∃ E : W.IdealSheafData,
    (E.support : Set W) = π.base ⁻¹' (J.support : Set X) ∧ IsSncDivisor E

/-- Every variety of dimension at most `n` over a field of characteristic `p` has a strong resolution. -/
def StrongResolutionInDim (p n : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f],
    topologicalKrullDim X ≤ n →
      ∃ (W : Scheme.{u}) (π : W ⟶ X) (J : X.IdealSheafData), IsStrongResolution π J

/-- Every integral variety of dimension at most `n` over an F-finite field of characteristic `p` has a strong resolution. -/
def IntegralStrongResolutionFFiniteInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f] [IsIntegral X],
      topologicalKrullDim X ≤ n →
        ∃ (W : Scheme.{u}) (π : W ⟶ X) (J : X.IdealSheafData), IsStrongResolution π J

/-- `ResolutionInDim p n` for F-finite fields: every variety of dimension at most `n` over an F-finite field of characteristic `p` has a resolution. -/
def ResolutionFFiniteInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f],
      topologicalKrullDim X ≤ n → ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsResolution π

/-- `ResolutionInDim p n` for perfect fields: every variety of dimension at most `n` over a perfect field of characteristic `p` has a resolution. -/
def ResolutionPerfectInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f],
      topologicalKrullDim X ≤ n → ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsResolution π

/-- The identity of a regular locally Noetherian scheme is a strong resolution with the unit ideal as center: the blowup along the unit ideal is the identity, the support of the unit ideal is empty, and the unit ideal on `X` is a divisor with simple normal crossings with empty support. -/
theorem isStrongResolution_id_top {X : Scheme.{u}} [IsLocallyNoetherian X]
    (hX : IsRegularScheme X) : IsStrongResolution (𝟙 X) (⊤ : X.IdealSheafData) where
  isBlowup := isBlowup_id_top
  support_subset := by simp [Scheme.IdealSheafData.support_top]
  regular := hX
  proper := inferInstance
  snc := ⟨⊤, by simp [Scheme.IdealSheafData.support_top], fun z => by
    have := hX z
    rw [stalkIdeal_top]
    exact isSncAt_top⟩

end Singularity
