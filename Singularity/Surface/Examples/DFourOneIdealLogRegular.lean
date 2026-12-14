/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.LogRegular
import Singularity.Link.ToricResolutionSnc
import Singularity.Reduction.Snc
import Singularity.Scheme.IdealComap
import Singularity.Scheme.SncLogRegular
import Singularity.Surface.Examples.DFourOneIdealResolution

/-!
# Step 5 of Example 2.5.1: `X_1` is log regular for `𝔪` away from `q_0, q_1, q_2`

Handbook: Volume 10, Example 2.5.1, Step 5.

Let `k` be a field of characteristic 2 with `ω^2 + ω + 1 = 0` in `k`, let
`A = k[x, y, z]/(z^2 + x^3 + y^3)`, and let `p : X_1 ⟶ X` be the blowup of `X = Spec A` along
`𝔪 = (x, y, z)`. Step 5 says that at the centre on `X_1` of a point of `C` the pair
`(X_1, 𝔪 𝒪_{X_1})` is log regular: `X_1` is regular there and `𝔪 𝒪_{X_1}` is a monomial in a
regular parameter. By Step 4 these centres are the points of `E_red` other than `q_0, q_1, q_2`,
the points of the support of `I_Q` (`Singularity.DFourOneIdeal.idealQ`). This file proves that
`(X_1, 𝔪 𝒪_{X_1})` is log regular at every point outside the support of `I_Q`.

The proof goes through the resolution `W` of Proposition 2.5.2. A point is log regular for `π`
with a free monoid exactly when the local ring is regular and `√π` is snc there (Proposition 6.3.4,
`Singularity.exists_logChart_free_iff`). So an snc pair is log regular at every point
(`Singularity.IsSncPair.isLogRegularAt`), and `(W, 𝔪 𝒪_W)` is an snc pair
(`Singularity.DFourOneIdeal.isSncPair_comap_maxIdeal`). The blowup `q : W ⟶ X_1` along `I_Q` is an
isomorphism over the complement of the support of `I_Q`, and `𝔪 𝒪_W` is the pullback of
`𝔪 𝒪_{X_1}`, so at such a point the local ring of `X_1` with the stalk of `𝔪 𝒪_{X_1}` is
isomorphic to a local ring of `W` with the stalk of `𝔪 𝒪_W`.

## Main results

* `Singularity.IsSncPair.isLogRegularAt`: an snc pair `(X, π)` is log regular at every point.
* `Singularity.DFourOneIdeal.isLogRegularAt_comap_maxIdeal`: `(W, 𝔪 𝒪_W)` is log regular at every
  point.
* `Singularity.DFourOneIdeal.isLogRegularAt_blowupScheme_maxIdeal`: **Step 5 of Example 2.5.1**,
  `(X_1, 𝔪 𝒪_{X_1})` is log regular at every point outside the support of `I_Q`.
-/

open AlgebraicGeometry CategoryTheory MvPolynomial Ideal Singularity.Algebra

universe u

namespace Singularity

/-- **An snc pair is log regular.** If `(X, π)` is an snc pair, then `X` is log regular for `π`
at every point: the local ring is regular and `√π` is snc there, so Proposition 6.3.4
(`Singularity.exists_logChart_free_iff`) gives a log chart with a free monoid. -/
theorem IsSncPair.isLogRegularAt {X : Scheme.{u}} {π : X.IdealSheafData} (h : IsSncPair π)
    (x : X) : IsLogRegularAt π x := by
  have : IsRegularLocalRing (X.presheaf.stalk x) := h.isRegularScheme x
  have hsnc := h.isSncDivisor x
  rw [Scheme.IdealSheafData.vanishingIdeal_support, Fan.stalkIdeal_radical] at hsnc
  obtain ⟨C, -⟩ := exists_logChart_free_iff.2 ⟨inferInstance, hsnc⟩
  exact ⟨C⟩

namespace DFourOneIdeal

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A]
  {x y z : A}

/-- **The resolution `W` is log regular for `𝔪 𝒪_W`.** Let `k` have characteristic 2 and contain
`ω` with `ω^2 + ω + 1 = 0`, let `A = k[x, y, z]/(z^2 + x^3 + y^3)` and let `w : W ⟶ Spec A` be the
blowup along `𝔪 J`. Then `W` is log regular for `𝔪 𝒪_W` at every point. -/
theorem isLogRegularAt_comap_maxIdeal (hP : IsCubicPresentation k x y z)
    (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0) (h2 : (2 : k) = 0) {W : Scheme.{u}}
    {w : W ⟶ Spec (CommRingCat.of A)}
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z))) {ω : k}
    (hω : ω ^ 2 + ω + 1 = 0) (P : W) :
    IsLogRegularAt ((specIdealSheaf (maxIdeal x y z)).comap w) P :=
  (isSncPair_comap_maxIdeal hP hf h2 hw hω).isLogRegularAt P

/-- **Step 5 of Example 2.5.1.** Let `k` have characteristic 2 and contain `ω` with
`ω^2 + ω + 1 = 0`, let `A = k[x, y, z]/(z^2 + x^3 + y^3)` and let `X_1` be the blowup of `Spec A`
along `𝔪`. Then `X_1` is log regular for `𝔪 𝒪_{X_1}` at every point outside the support of `I_Q`,
which are the points other than `q_0, q_1, q_2`. -/
theorem isLogRegularAt_blowupScheme_maxIdeal (hP : IsCubicPresentation k x y z)
    (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0) (h2 : (2 : k) = 0) {ω : k} (hω : ω ^ 2 + ω + 1 = 0)
    (P : blowupScheme (maxIdeal x y z)) (hPQ : P ∉ (idealQ hf).support) :
    IsLogRegularAt ((specIdealSheaf (maxIdeal x y z)).comap (blowupSchemeToSpec _)) P := by
  obtain ⟨Z, q, hq, hqw⟩ := exists_isBlowup_idealQ hf
  have := isLocallyNoetherian_blowupScheme (maxIdeal x y z)
  have := hq.isIso_restrict_supportCompl
  obtain ⟨⟨P', hP'⟩, hP'P⟩ := (q ∣_ supportCompl (idealQ hf)).surjective ⟨P, hPQ⟩
  have hqP' : q P' = P := by
    have := congrArg Subtype.val hP'P
    exact (morphismRestrict_base_coe q _ ⟨P', hP'⟩).symm.trans this
  subst hqP'
  have := Reduction.isIso_stalkMap_of_isIso_restrict q (supportCompl (idealQ hf)) P' hP'
  have hpair := isSncPair_comap_maxIdeal hP hf h2 hqw hω
  have hreg : IsRegularLocalRing (Z.presheaf.stalk P') := hpair.isRegularScheme P'
  have hsnc := hpair.isSncDivisor P'
  rw [Scheme.IdealSheafData.vanishingIdeal_support, Fan.stalkIdeal_radical,
    Scheme.IdealSheafData.comap_comp, stalkIdeal_comap, pullbackIdealAt] at hsnc
  let e := (asIso (q.stalkMap P')).commRingCatIsoToRingEquiv
  have : IsRegularLocalRing ((blowupScheme (maxIdeal x y z)).presheaf.stalk (q P')) :=
    IsRegularLocalRing.of_ringEquiv e.symm
  have hsnc' := hsnc.map_ringEquiv e.symm
  have hmap : ((stalkIdeal ((specIdealSheaf (maxIdeal x y z)).comap (blowupSchemeToSpec _))
      (q P')).map (q.stalkMap P').hom).radical.map e.symm =
      (stalkIdeal ((specIdealSheaf (maxIdeal x y z)).comap (blowupSchemeToSpec _)) (q P')).radical := by
    rw [Ideal.map_symm, Ideal.comap_radical]
    congr 1
    have hb : Function.Bijective (q.stalkMap P').hom := e.bijective
    exact Ideal.comap_map_of_bijective _ hb
  rw [hmap] at hsnc'
  obtain ⟨C, -⟩ := exists_logChart_free_iff.2 ⟨inferInstance, hsnc'⟩
  exact ⟨C⟩

end DFourOneIdeal

end Singularity
