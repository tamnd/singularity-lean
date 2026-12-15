/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.LogPBasisStalk
import Singularity.Control.StepConstruction
import Singularity.Frames.WallStableGauss
import Singularity.Frames.WallTranslationPoint

/-!
# The local hypotheses of the rescaled translation

This file supplies the local hypotheses of
`LinkFrame.CubeFrame.coeffsIn_integralClosurePow_translation` (part (A) of item PC.4s.3c of issue
#1432, comment 7649392215) for a cube frame over an F-finite field `k` of characteristic `p`, at a
point `z` of a normalized blowup `ρ : Z ⟶ X_T` along a stable ideal where the image `G` of the
generator of the boundary is not a unit:

* the stalk `𝒪_{Z,z}` is Noetherian and normal (`IsNormalizedBlowup.isLocallyNoetherian`,
  `IsNormalizedBlowup.isNormal`) and has characteristic `p` (`natCast_eq_zero_stalk`);
* every log chart of `π_T 𝒪_{Z,z}` has the lifting property for all lifts of an absolute
  `p`-basis, since `Z` is of finite type over `k` (`hasLogLifting_stalk`);
* the rescaled flow is integral (`LinkFrame.IsIntegralFlow.coeffsIn_top_lift`);
* the stable bound for the Gauss values holds at every monomial valuation, with the base field
  `𝔽_p` (`LinkFrame.IsStable.gaussValue_coeff_rescale_le`), since `π_T 𝒪_{Z,z}` lies in the
  radical of `G` (`LinkFrame.CubeFrame.pullbackIdealAt_cubeBoundary_le_radical`) and no
  generator of the boundary at `ρ z` maps to a unit.

## Main results

* `Singularity.LinkFrame.CubeFrame.coeffsIn_integralClosurePow_translation_of_not_isUnit`: the
  rescaled translation keeps the integral closure of the Taylor coefficient ideal of `J 𝒪_{Z,z}`
  for a stable `J` at every point where `G` is not a unit.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {T : Finset Patching.Var}
  {Z : Scheme.{u}} [IsIntegral Z]

/-- **The rescaled translation keeps the integral closure of the Taylor coefficient ideals away
from the units** (item PC.4s.3c (A)). Let `k` be F-finite of characteristic `p`, `A_T` a cube
frame over `A`, `s` and `J` stable ideals of `X_T`, `ρ : Z ⟶ X_T` a normalized blowup along `s`
with `Z` integral, `ι : K_T → K(Z)` compatible with the maps of stalks, `v ∈ T`, let the
translation `∂/∂t_v` be integral of level `N`, and let `θ^Z` extend it along `ι` with constant
term the identity. Let `z ∈ Z` have a log chart `L` for `π_T 𝒪_{Z,z}`, lifts `b` of an absolute
`p`-basis of the residue field and a log Taylor map `τ`, and let `g` generate the boundary `π` at
`ρ z` with image `G` in `𝒪_{Z,z}` not a unit. Then the rescaled flow `∑ G^(N m) θ^Z_m T^m` maps
the integral closure of `Tc_τ(J 𝒪_{Z,z})` into series with coefficients in it. -/
theorem coeffsIn_integralClosurePow_translation_of_not_isUnit {p : ℕ} [Fact p.Prime] [CharP k p]
    (hk : IsFFiniteField k p) (C : A.CubeFrame T) {s J : C.frame.X.IdealSheafData}
    (hs : C.frame.IsStable s) (hJ : C.frame.IsStable J) {ρ : Z ⟶ C.frame.X}
    (hρ : IsNormalizedBlowup ρ s) (ι : C.frame.X.functionField →+* Z.functionField)
    (hι : ∀ z f, ι (algebraMap (C.frame.X.presheaf.stalk (ρ z)) _ f) =
      algebraMap _ Z.functionField ((ρ.stalkMap z).hom f)) (v : T) {N : ℕ}
    (hN : C.frame.IsIntegralFlow
      (Fin.cast C.chainLength_eq.symm (Fin.natAdd A.chainLength (C.order v))) N)
    (θ : Z.functionField →+* PowerSeries Z.functionField)
    (hθ : ∀ x, θ (ι x) = PowerSeries.map ι
      (C.frame.flow (Fin.cast C.chainLength_eq.symm (Fin.natAdd A.chainLength (C.order v))) x))
    (hθ0 : ∀ x, PowerSeries.constantCoeff (θ x) = x) (z : Z)
    (L : LogChart (Z.presheaf.stalk z) (pullbackIdealAt ρ C.cubeBoundary z)) {n : ℕ}
    {b : Fin n → Z.presheaf.stalk z}
    (hb : ∃ _ : ExpChar (ResidueField (Z.presheaf.stalk z)) p,
      IsAbsolutePBasis p (fun m => residue _ (b m)))
    {τ : Z.presheaf.stalk z →+* MvPowerSeries (L.TaylorVars n) (Z.presheaf.stalk z)}
    (hτ : IsLogTaylorMap L b τ) (g : C.frame.X.presheaf.stalk (ρ z))
    (hg : stalkIdeal C.frame.boundary (ρ z) = Ideal.span {g})
    (hGu : ¬IsUnit ((ρ.stalkMap z).hom g)) {F : Z.presheaf.stalk z}
    (hF : F ∈ Algebra.integralClosurePow (taylorCoeffIdeal τ (pullbackIdealAt ρ J z)) 1) :
    CoeffsIn (Algebra.integralClosurePow (taylorCoeffIdeal τ (pullbackIdealAt ρ J z)) 1)
      (PowerSeries.rescale (algebraMap _ Z.functionField ((ρ.stalkMap z).hom g) ^ N)
        (θ (algebraMap _ Z.functionField F))) := by
  have : LocallyOfFiniteType C.frame.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian Z := hρ.isLocallyNoetherian
  have := hρ.isProper
  have : IsDomain (Z.presheaf.stalk z) := (hρ.isNormal z).1
  have : IsIntegrallyClosed (Z.presheaf.stalk z) := (hρ.isNormal z).2
  have hpz : (p : Z.presheaf.stalk z) = 0 := natCast_eq_zero_stalk k (ρ ≫ C.frame.toBase) z
  have : CharP (Z.presheaf.stalk z) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hpz
  let : Algebra (ZMod p) (Z.presheaf.stalk z) := ZMod.algebra _ _
  have hnorm := LocallyUniversallyFiniteNormalization.of_field C.frame.toBase
  have hint (g' : C.frame.X.presheaf.stalk (ρ z))
      (hg' : stalkIdeal C.frame.boundary (ρ z) = Ideal.span {g'}) (F' : Z.presheaf.stalk z) :=
    hN.coeffsIn_top_lift hnorm hs hρ z (mem_dom_iff.2 (C.inDom_translation v (ρ z))) hg' ι
      (hι z) θ hθ hθ0 F'
  -- No generator of the boundary at `ρ z` maps to a unit.
  have hu (g' : C.frame.X.presheaf.stalk (ρ z))
      (hg' : stalkIdeal C.frame.boundary (ρ z) = Ideal.span {g'}) :
      ¬IsUnit ((ρ.stalkMap z).hom g') := fun h => by
    have h' : Ideal.span {g} = ⊤ := by
      rw [← hg, hg', Ideal.span_singleton_eq_top]
      exact (isUnit_map_iff (ρ.stalkMap z).hom g').1 h
    exact hGu ((Ideal.span_singleton_eq_top.1 h').map _)
  refine C.coeffsIn_integralClosurePow_translation hs hρ ι hι v θ hθ hθ0 z N hint (ZMod p) hpz
    (fun L' _ b' hb' => hasLogLifting_stalk k hk (ρ ≫ C.frame.toBase) z L' b' hb') L hb hτ _
    (fun g' hg' L' _ b' τ' hτ' ℓ hℓ f hf j x hx => hJ.gaussValue_coeff_rescale_le ρ ι hι hN.1 θ
      hθ z (mem_dom_iff.2 (C.inDom_translation v (ρ z))) hg' (hint g' hg') L' (ZMod p) hτ' hℓ
      (C.pullbackIdealAt_cubeBoundary_le_radical ρ z hg') (hu g' hg') hf j hx) g hg hF

end LinkFrame.CubeFrame

end Singularity
