/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.AllFields.FU
import Singularity.Scheme.PatchedResolution

/-!
# From F-finite fields to the fields of class (FU)

The field `allFields` of `PatchedKernelsInDim` passes from resolution over F-finite fields to resolution over every field of characteristic `p`. This file proves it over the fields of class (FU), with Theorem 23.2.2(a) of Volume 10 of the handbook and the cited Appendices A.6.1 to A.6.5. With the other four fields of `PatchedKernelsInDim`, it gives resolution of singularities in dimension `n` over every field of class (FU), with no use of the field `allFields`.

## Main definitions

* `FFiniteToAllFieldsInDim p n`: the field `allFields` over the fields of class (FU). Strong resolution of integral varieties of dimension at most `n` over F-finite fields of characteristic `p` gives a resolution of each variety of dimension at most `n` over each field of characteristic `p` of class (FU).

## Main results

* `integralStrongResolution_of_FU`: strong resolution of integral varieties over F-finite fields gives strong resolution of integral varieties over each field of class (FU).
* `fFiniteToAllFieldsInDim`: `FFiniteToAllFieldsInDim p n` holds.
* `resolution_of_FU_of_linkInputs`: the inputs at the link and the field `linkPatching` give a resolution of each variety of dimension at most `n` over each field of class (FU).

## The choices

The field `allFields` takes resolution over F-finite fields as its input. Theorem 23.2.2(a) needs a strong resolution over the F-finite subfield `K₀`, because Theorem 23.1.4 carries strong resolutions, not resolutions, along the separable extension `K / K₀`. So `FFiniteToAllFieldsInDim` takes strong resolution of integral varieties over F-finite fields as its input, which is the output of the field `linkPatching`. The proof runs the proof of Theorem 23.2.2(a) for an integral variety `X` over `K`: the model `X₀` over `K₀` is integral, because the projection `X → X₀` is surjective. The reduction to integral varieties then gives a resolution of each variety.

## What is not here

The fields outside class (FU). By Theorem 23.3.7 (`resolution_iff_ownHull_infinite`) they reduce to the own-hull fields of infinite `p`-degree, and resolution over these is Question 23.3.8 (`QuestionOwnHull`), which is open. So the field `allFields` holds over every field of characteristic `p` only once Question 23.3.8 is answered.
-/

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Singularity

/-- **The field `allFields` over the fields of class (FU).** Strong resolution of integral varieties of dimension at most `n` over F-finite fields of characteristic `p`, the output of the field `linkPatching` of `PatchedKernelsInDim`, gives a resolution of each variety of dimension at most `n` over each field of characteristic `p` of class (FU) (Definition 23.2.1). -/
def FFiniteToAllFieldsInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  IntegralStrongResolutionFFiniteInDim.{u} p n →
    ∀ (K : Type u) [Field K] [CharP K p], IsFU p K →
      ∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of K)) [IsVariety X f], topologicalKrullDim X ≤ n →
        ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsResolution π

variable {p n : ℕ} [Fact p.Prime]

/-- Theorem 23.2.2(a) for integral varieties. If every integral variety of dimension at most `n` over an F-finite field of characteristic `p` has a strong resolution, then so does every integral variety of dimension at most `n` over a field `K` of characteristic `p` of class (FU). Appendices A.6.1, A.6.2 and A.6.4, used for Proposition 23.1.3, are the hypotheses `hmod`, `hsep` and `hdim`, and Appendices A.6.3 and A.6.5, used for Theorem 23.1.4, are the hypotheses `hreg` and `hbl`. -/
theorem integralStrongResolution_of_FU (hmod : SchemeOverFilteredUnion.{u})
    (hsep : FpqcDescentSeparated.{u}) (hdim : KrullDimBaseChangeField.{u})
    (hreg : SeparableGeometricallyRegular.{u}) (hbl : BlowupFlatBaseChange.{u})
    (h : IntegralStrongResolutionFFiniteInDim.{u} p n) {K : Type u} [Field K] [CharP K p]
    (hK : IsFU p K) (X : Scheme.{u}) (f : X ⟶ Spec (.of K)) [IsVariety X f] [IsIntegral X]
    (hX : topologicalKrullDim X ≤ n) :
    ∃ (W : Scheme.{u}) (π : W ⟶ X) (J : X.IdealSheafData), IsStrongResolution π J := by
  obtain ⟨S, hS⟩ := exists_model_over_subfield hmod X f
  obtain ⟨K₀, hSK₀, hF, hK₀⟩ := hK S
  obtain ⟨X₀, f₀, q, _, _, hq⟩ := hS K₀ hSK₀
  obtain ⟨_, hdim₀⟩ := isVariety_of_isPullback_specOfSubfield hdim hsep hq
  have : Surjective q :=
    MorphismProperty.of_isPullback hq.flip (specOfSubfield_faithfullyFlat K₀).1.1
  have : IrreducibleSpace X₀ := q.surjective.irreducibleSpace q.continuous
  have : IsReduced X₀ := IsVariety.reduced (f := f₀)
  have : IsIntegral X₀ := isIntegral_of_irreducibleSpace_of_isReduced X₀
  obtain ⟨W₀, π₀, J₀, hJ₀⟩ := h K₀ hF X₀ f₀ (hdim₀ ▸ hX)
  exact ⟨_, _, _, strongResolution_baseChange_of_separable hreg hbl hK₀ hq hJ₀
    (IsPullback.of_hasPullback π₀ q)⟩

/-- **The field `allFields` over the fields of class (FU)** holds, from Theorem 23.2.2(a) and the reduction to integral varieties. The hypotheses `hmod`, `hsep`, `hdim`, `hreg` and `hbl` are those of `integralStrongResolution_of_FU`. -/
theorem fFiniteToAllFieldsInDim (hmod : SchemeOverFilteredUnion.{u})
    (hsep : FpqcDescentSeparated.{u}) (hdim : KrullDimBaseChangeField.{u})
    (hreg : SeparableGeometricallyRegular.{u}) (hbl : BlowupFlatBaseChange.{u}) :
    FFiniteToAllFieldsInDim.{u} p n := fun h K _ _ hK X f _ hX =>
  Reduction.resolution_of_integralResolution (fun Y g _ _ hY => by
    obtain ⟨W, π, J, hπ⟩ := integralStrongResolution_of_FU hmod hsep hdim hreg hbl h hK Y g hY
    have : IsNoetherian Y := Reduction.isNoetherian_of_isVariety g
    exact ⟨W, π, hπ.isResolution⟩) X f hX

/-- **Resolution over the fields of class (FU) from four fields of `PatchedKernelsInDim`.** The inputs at the link (the fields `monomialization`, `flows` and `charts`) and the field `linkPatching` give a resolution of each variety of dimension at most `n` over each field of characteristic `p` of class (FU). The field `allFields` is not used. The hypotheses `hmod`, `hsep`, `hdim`, `hreg` and `hbl` are those of `integralStrongResolution_of_FU`. -/
theorem resolution_of_FU_of_linkInputs (hmod : SchemeOverFilteredUnion.{u})
    (hsep : FpqcDescentSeparated.{u}) (hdim : KrullDimBaseChangeField.{u})
    (hreg : SeparableGeometricallyRegular.{u}) (hbl : BlowupFlatBaseChange.{u})
    (hin : LinkInputsFFinite.{u} p n)
    (hlink : LinkInputsFFinite.{u} p n → IntegralStrongResolutionFFiniteInDim.{u} p n)
    {K : Type u} [Field K] [CharP K p] (hK : IsFU p K) (X : Scheme.{u})
    (f : X ⟶ Spec (.of K)) [IsVariety X f] (hX : topologicalKrullDim X ≤ n) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsResolution π :=
  fFiniteToAllFieldsInDim hmod hsep hdim hreg hbl (hlink hin) K hK X f hX

end Singularity
