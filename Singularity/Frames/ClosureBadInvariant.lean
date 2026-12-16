/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BadLocusStable
import Singularity.Frames.ClosureBadIdeal

/-!
# Flows preserve the bad ideal of the closure of a point

For Statement P (node SG0V10110G), leaf L9 of the closure frames, on issue #1432. Let `A` be a link frame over an F-finite field `k` of characteristic `p`, `ξ` a point of `X`, `Y` its closure and `b` the bad ideal of `Y`. Let `Θ` be a flow on the local ring `𝒪_{X,x}` that moves the boundary into its radical and keeps the stalk of the ideal of `Y`. Then `Θ` keeps the stalk of `b` at `x`.

The stalk of `b` is radical, so it is enough to show that each minimal prime `q` over it is invariant. The prime `q` is the prime of a point `y` of the bad set with no other point of the bad set specializing to `y`. If `q` is not invariant, the generic translate of the flow induced on `𝒪_{X,y}` is the prime of a point `y' ≠ y` specializing to `y`. The stalk of the ideal of `Y` at `y` is invariant and proper, so it lies in the generic translate, and `y'` lies on `Y`. By minimality `y'` is not in the bad set, so the boundary is the unit ideal at `y'` and `Y` is regular at `y'`. If `y` is on the boundary, the radical of the boundary at `y` is invariant and proper, so `y'` is on the boundary as well, which is absurd. Otherwise `Y` is not regular at `y`, but regularity of `𝒪_{X,y} / I_{Y,y}` descends from the localization at the generic translate, which is `𝒪_{X,y'} / I_{Y,y'}` (`Algebra.isRegularLocalRing_quotient_of_translate`).

## Main results

* `Singularity.LinkFrame.isFlowInvariant_stalkIdeal_closureBadIdeal`: a flow on `𝒪_{X,x}` that moves the boundary into its radical and keeps the stalk of the ideal of the closure of `ξ` keeps the stalk of the bad ideal.
* `Singularity.LinkFrame.coeffsIn_stalkIdeal_closureBadIdeal`: the same for a map `K(X) → K(X)⟦T⟧` that keeps the local ring, the boundary and the ideal of the closure at `x`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing PowerSeries

universe u

namespace Singularity

/-- Equal primes give the same quotient of the localization. -/
private theorem isRegularLocalRing_quotient_map_of_eq {R : Type*} [CommRing R] {I P P' : Ideal R}
    [P.IsPrime] [P'.IsPrime] (e : P = P')
    (h : IsRegularLocalRing (Localization.AtPrime P ⧸ I.map (algebraMap R (Localization.AtPrime P)))) :
    IsRegularLocalRing
      (Localization.AtPrime P' ⧸ I.map (algebraMap R (Localization.AtPrime P'))) := by
  subst e
  exact h

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k) {p : ℕ} [Fact p.Prime] [CharP k p]

/-- **The minimal primes of the bad ideal of the closure are invariant.** Let `Θ` be a flow on the local ring at `x` that moves the boundary into its radical and keeps the stalk of the ideal of the closure of `ξ`. Each minimal prime over the stalk of the bad ideal of the closure at `x` is invariant under `Θ`. -/
theorem isFlowInvariant_of_mem_minimalPrimes_stalkIdeal_closureBadIdeal
    (hk : IsFFiniteField k p) {ξ x : A.X}
    {Θ : A.X.presheaf.stalk x →+* PowerSeries (A.X.presheaf.stalk x)}
    (hΘ : ∀ f, constantCoeff (Θ f) = f)
    (hπ : ∀ f ∈ stalkIdeal A.boundary x, ∀ n, coeff n (Θ f) ∈ (stalkIdeal A.boundary x).radical)
    (hY : Algebra.IsFlowInvariant Θ (stalkIdeal (componentIdeal {ξ}) x))
    {q : Ideal (A.X.presheaf.stalk x)}
    (hq : q ∈ (stalkIdeal (A.closureBadIdeal ξ) x).minimalPrimes) :
    Algebra.IsFlowInvariant Θ q := by
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.toBase
  have := hq.1.1
  obtain ⟨y, hyx, rfl⟩ := exists_generizationPrime_eq x q
  obtain ⟨hyb, hmax⟩ := (generizationPrime_mem_minimalPrimes_iff _ hyx).1 hq
  let := (A.X.presheaf.stalkSpecializes hyx).hom.toAlgebra
  have := isLocalization_stalkSpecializes hyx
  rw [← Algebra.translatePrime_flowLocalization_eq_maximalIdeal_iff
    (S := A.X.presheaf.stalk y) hΘ]
  by_contra hne
  set Θy := Algebra.flowLocalization Θ (generizationPrime hyx) (A.X.presheaf.stalk y) hΘ
  have hΘy : ∀ f, constantCoeff (Θy f) = f := Algebra.constantCoeff_flowLocalization hΘ
  obtain ⟨y', hy'y, e⟩ := exists_generizationPrime_eq y (Algebra.translatePrime Θy)
  have hy' : y' ≠ y := by
    rintro rfl
    apply hne
    rw [← e]
    ext g
    simp only [generizationPrime, Ideal.mem_comap, TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  -- The point `y` lies in the bad set, and `y'` does not.
  rw [← SetLike.mem_coe, coe_support_closureBadIdeal] at hyb
  have hy'b : y' ∉ A.closureBadSet ξ := fun h =>
    hy' (hmax y' (by rwa [← SetLike.mem_coe, coe_support_closureBadIdeal]) hy'y)
  -- The stalk of the ideal of the closure at `y` lies in the generic translate, so `y'` is on `Y`.
  have hEinv : Algebra.IsFlowInvariant Θy (stalkIdeal (componentIdeal {ξ}) y) := by
    rw [stalkIdeal_eq_map_stalkSpecializes _ hyx]
    exact hY.map_flowLocalization hΘ
  have hEtop : stalkIdeal (componentIdeal {ξ}) y ≠ ⊤ := by
    rw [stalkIdeal_ne_top_iff, ← SetLike.mem_coe, coe_support_componentIdeal_singleton]
    exact hyb.1
  have hy'Y : y' ∈ closure {ξ} := by
    rw [← coe_support_componentIdeal_singleton, SetLike.mem_coe,
      ← stalkIdeal_le_generizationPrime_iff _ hy'y, e]
    exact hEinv.le_translatePrime hEtop
  have hy'π : y' ∉ A.boundary.support := fun h => hy'b ⟨hy'Y, Or.inl h⟩
  have hy'reg : IsRegularLocalRing (A.X.presheaf.stalk y' ⧸ stalkIdeal (componentIdeal {ξ}) y') :=
    not_not.1 fun h => hy'b ⟨hy'Y, Or.inr h⟩
  rcases hyb.2 with hyπ | hyreg
  · -- On the boundary, the radical of the boundary at `y` lies in the generic translate.
    apply hy'π
    have hrad : Algebra.IsFlowInvariant Θy (stalkIdeal A.boundary y).radical := by
      refine Algebra.IsFlowInvariant.radical_of_coeff_mem_radical hΘy ?_
      rw [stalkIdeal_eq_map_stalkSpecializes A.boundary hyx]
      exact Algebra.coeff_flowLocalization_mem_radical_map hΘ hπ
    have hradtop : (stalkIdeal A.boundary y).radical ≠ ⊤ := by
      rw [Ne, Ideal.radical_eq_top, ← Ne, stalkIdeal_ne_top_iff]
      exact hyπ
    rw [← stalkIdeal_le_generizationPrime_iff _ hy'y, e]
    exact Ideal.le_radical.trans (hrad.le_translatePrime hradtop)
  · -- Off the boundary, `Y` is regular at `y`, since it is regular at `y'`.
    apply hyreg
    have : CharP (A.X.presheaf.stalk y) p := charP_stalk k A.toBase y
    refine Algebra.isRegularLocalRing_quotient_of_translate (isFFinite_stalk k A.toBase hk y)
      hΘy hEinv hEtop (isRegularLocalRing_quotient_map_of_eq e ?_)
    have hcomp : (A.X.presheaf.stalkSpecializes hy'y).hom =
        (generizationEquiv hy'y : Localization.AtPrime (generizationPrime hy'y) →+* _).comp
          (algebraMap _ _) :=
      RingHom.ext fun g => (generizationEquiv_algebraMap hy'y g).symm
    have hE' : stalkIdeal (componentIdeal {ξ}) y' =
        ((stalkIdeal (componentIdeal {ξ}) y).map
          (algebraMap _ (Localization.AtPrime (generizationPrime hy'y)))).map
            (generizationEquiv hy'y : Localization.AtPrime (generizationPrime hy'y) →+* _) := by
      rw [stalkIdeal_eq_map_stalkSpecializes _ hy'y, hcomp, Ideal.map_map]
    exact IsRegularLocalRing.of_ringEquiv
      (Ideal.quotientEquiv _ _ (generizationEquiv hy'y) hE').symm

/-- **Flows preserve the bad ideal of the closure.** Let `Θ` be a flow on the local ring at `x` that moves the boundary into its radical and keeps the stalk of the ideal of the closure of `ξ`. Then `Θ` keeps the stalk of the bad ideal of the closure at `x`: it is radical, so it is the intersection of its minimal primes. -/
theorem isFlowInvariant_stalkIdeal_closureBadIdeal (hk : IsFFiniteField k p) {ξ x : A.X}
    {Θ : A.X.presheaf.stalk x →+* PowerSeries (A.X.presheaf.stalk x)}
    (hΘ : ∀ f, constantCoeff (Θ f) = f)
    (hπ : ∀ f ∈ stalkIdeal A.boundary x, ∀ n, coeff n (Θ f) ∈ (stalkIdeal A.boundary x).radical)
    (hY : Algebra.IsFlowInvariant Θ (stalkIdeal (componentIdeal {ξ}) x)) :
    Algebra.IsFlowInvariant Θ (stalkIdeal (A.closureBadIdeal ξ) x) := by
  have h : (stalkIdeal (A.closureBadIdeal ξ) x).IsRadical := isRadical_stalkIdeal_vanishingIdeal _ x
  rw [← h.radical, ← Ideal.sInf_minimalPrimes]
  exact Algebra.IsFlowInvariant.sInf fun q hq =>
    A.isFlowInvariant_of_mem_minimalPrimes_stalkIdeal_closureBadIdeal hk hΘ hπ hY hq

/-- **Maps on the function field preserve the bad ideal of the closure.** Let `Θ : K(X) → K(X)⟦T⟧` have constant term the identity and send `𝒪_{X,x}`, the stalk of the boundary and the stalk of the ideal of the closure of `ξ` at `x` into themselves. Then `Θ` sends the stalk of the bad ideal of the closure at `x` into itself. -/
theorem coeffsIn_stalkIdeal_closureBadIdeal (hk : IsFFiniteField k p) {ξ x : A.X}
    (Θ : A.X.functionField →+* PowerSeries A.X.functionField)
    (hΘ0 : ∀ q, constantCoeff (Θ q) = q)
    (htop : ∀ r : A.X.presheaf.stalk x,
      CoeffsIn (⊤ : Ideal (A.X.presheaf.stalk x)) (Θ (algebraMap _ _ r)))
    (hπ : ∀ a ∈ stalkIdeal A.boundary x,
      CoeffsIn (stalkIdeal A.boundary x) (Θ (algebraMap _ _ a)))
    (hY : ∀ a ∈ stalkIdeal (componentIdeal {ξ}) x,
      CoeffsIn (stalkIdeal (componentIdeal {ξ}) x) (Θ (algebraMap _ _ a)))
    {F : A.X.presheaf.stalk x} (hF : F ∈ stalkIdeal (A.closureBadIdeal ξ) x) :
    CoeffsIn (stalkIdeal (A.closureBadIdeal ξ) x) (Θ (algebraMap _ _ F)) := by
  have hinj : Function.Injective (algebraMap (A.X.presheaf.stalk x) A.X.functionField) :=
    IsFractionRing.injective _ _
  obtain ⟨Ψ, hΨ⟩ := exists_ringHom_map_eq hinj Θ htop
  have hc : ∀ r n, algebraMap _ A.X.functionField (coeff n (Ψ r)) =
      coeff n (Θ (algebraMap _ _ r)) := fun r n => by rw [← hΨ, coeff_map]
  have hΨ0 : ∀ r, constantCoeff (Ψ r) = r := fun r => hinj (by
    rw [← coeff_zero_eq_constantCoeff_apply, hc, coeff_zero_eq_constantCoeff_apply, hΘ0])
  have hpull : ∀ {I : Ideal (A.X.presheaf.stalk x)} {a : A.X.presheaf.stalk x} {n : ℕ},
      CoeffsIn I (Θ (algebraMap _ _ a)) → coeff n (Ψ a) ∈ I := fun {I a n} h => by
    obtain ⟨y, hy, he⟩ := h n
    rw [← hc] at he
    rwa [← hinj he]
  have hπ' : ∀ a ∈ stalkIdeal A.boundary x, ∀ n,
      coeff n (Ψ a) ∈ (stalkIdeal A.boundary x).radical := fun a ha n =>
    Ideal.le_radical (hpull (hπ a ha))
  have hY' : Algebra.IsFlowInvariant Ψ (stalkIdeal (componentIdeal {ξ}) x) := fun a ha n =>
    hpull (hY a ha)
  exact fun n => ⟨_, A.isFlowInvariant_stalkIdeal_closureBadIdeal hk hΨ0 hπ' hY' F hF n, hc F n⟩

end LinkFrame

end Singularity
