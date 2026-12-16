/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BadLocus
import Singularity.Scheme.StalkIdealGeneralization
import Singularity.Scheme.StalkFiniteType
import Singularity.Algebra.GenericTranslateLocalize
import Singularity.Algebra.GenericTranslateSnc
import Singularity.Algebra.FrobeniusPushforward
import Singularity.Link.ToricResolutionSnc

/-!
# The bad ideal is invariant under the flows at a point

For Statement P (node SG0V10110G), item pbad-C2b, on issue #1432. Let `A` be a link frame over an F-finite field of characteristic `p`, `x` a point and `Θ` a flow on the local ring at `x` that moves the boundary into its radical. Then the stalk of the bad ideal at `x` is invariant under `Θ`. This is the local half of Lemma 11.1(d) of Volume 10 of the handbook.

The stalk is radical, so it is the intersection of its minimal primes, and it is enough to show that each minimal prime `q` is invariant. The prime `q` is the prime of a bad point `y` that has no strict bad generization. The flow extends to the local ring at `y`, and `q` is invariant exactly when the generic translate of the extended flow is the maximal ideal. If it is not, it is the prime of a strict generization `y'` of `y`, which is not bad. The boundary at `y` is principal, so the descent of the snc property along the generic translate makes `y` snc, a contradiction.

## Main results

* `Singularity.charP_stalk`, `Singularity.isFFinite_stalk`: the local rings of a scheme locally of finite type over an F-finite field of characteristic `p` have characteristic `p` and are F-finite.
* `Singularity.Algebra.coeff_flowLocalization_mem_map`: the flow on a localization moves the extension of an ideal into the extension of an ideal that the flow moves it into.
* `Singularity.LinkFrame.isFlowInvariant_of_mem_minimalPrimes_stalkIdeal_badIdeal`: the minimal primes of the bad ideal at `x` are invariant.
* `Singularity.LinkFrame.isFlowInvariant_stalkIdeal_badIdeal`: the bad ideal at `x` is invariant.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing PowerSeries Topology

universe u

namespace Singularity

section Stalk

variable {p : ℕ} (k : Type u) [Field k] [CharP k p] {W : Scheme.{u}} (f : W ⟶ Spec (.of k))
include f

/-- The local rings of a scheme over a field of characteristic `p` have characteristic `p`. -/
theorem charP_stalk (x : W) : CharP (W.presheaf.stalk x) p :=
  charP_of_injective_ringHom
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ W.presheaf.germ ⊤ x trivial).hom.injective p

/-- The local rings of a scheme locally of finite type over an F-finite field are F-finite. -/
theorem isFFinite_stalk [Fact p.Prime] (hk : IsFFiniteField k p) [LocallyOfFiniteType f] (x : W)
    [CharP (W.presheaf.stalk x) p] : IsFFinite (W.presheaf.stalk x) p := by
  let _ := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ W.presheaf.germ ⊤ x trivial).hom.toAlgebra
  have : Algebra.EssFiniteType k (W.presheaf.stalk x) := by
    rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
    exact essFiniteType_stalk k f x
  exact Algebra.finite_frobeniusPushforward_of_isFFiniteField k hk

end Stalk

namespace Algebra

variable {R : Type*} [CommRing R] {Θ : R →+* PowerSeries R} {q : Ideal R} [q.IsPrime]
  {S : Type*} [CommRing S] [Algebra R S] [IsLocalization.AtPrime S q]
  (hΘ : ∀ a, constantCoeff (Θ a) = a)
include hΘ

/-- If `Θ` moves `I` into `K`, the flow `Θ_q` on the localization moves the extension of `I` into the extension of `K`: the elements of `S` all of whose coefficients under `Θ_q` lie in the extension of `K` form an ideal, which contains the image of `I`. -/
theorem coeff_flowLocalization_mem_map {I K : Ideal R} (h : ∀ f ∈ I, ∀ n, coeff n (Θ f) ∈ K) :
    ∀ g ∈ I.map (algebraMap R S), ∀ n,
      coeff n (flowLocalization Θ q S hΘ g) ∈ K.map (algebraMap R S) := by
  let J : Ideal S :=
    { carrier := {g | ∀ n, coeff n (flowLocalization Θ q S hΘ g) ∈ K.map (algebraMap R S)}
      add_mem' := fun ha hb n => by
        rw [map_add, map_add]
        exact add_mem (ha n) (hb n)
      zero_mem' := fun n => by
        rw [map_zero, map_zero]
        exact zero_mem _
      smul_mem' := fun c {g} hg n => by
        rw [smul_eq_mul, map_mul, coeff_mul]
        exact sum_mem fun p _ => Ideal.mul_mem_left _ _ (hg p.2) }
  have hle : I.map (algebraMap R S) ≤ J := Ideal.map_le_iff_le_comap.2 fun f hf n => by
    change coeff n (flowLocalization Θ q S hΘ (algebraMap R S f)) ∈ _
    rw [coeff_flowLocalization_algebraMap]
    exact Ideal.mem_map_of_mem _ (h f hf n)
  exact fun g hg n => hle hg n

/-- If `Θ` moves `I` into its radical, `Θ_q` moves the extension of `I` into its radical. -/
theorem coeff_flowLocalization_mem_radical_map {I : Ideal R}
    (h : ∀ f ∈ I, ∀ n, coeff n (Θ f) ∈ I.radical) :
    ∀ g ∈ I.map (algebraMap R S), ∀ n,
      coeff n (flowLocalization Θ q S hΘ g) ∈ (I.map (algebraMap R S)).radical :=
  fun g hg n => Ideal.map_radical_le (algebraMap R S) (coeff_flowLocalization_mem_map hΘ h g hg n)

end Algebra

/-- Equal primes give the same localization. -/
private theorem isSncAt_map_localization_of_eq {R : Type*} [CommRing R] {I P P' : Ideal R}
    [P.IsPrime] [P'.IsPrime] (e : P = P')
    (h : IsSncAt (I.map (algebraMap R (Localization.AtPrime P)))) :
    IsSncAt (I.map (algebraMap R (Localization.AtPrime P'))) := by
  subst e
  exact h

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k) {p : ℕ} [Fact p.Prime] [CharP k p]

/-- The stalk of the reduced boundary is the radical of the stalk of the boundary. -/
private theorem stalkIdeal_vanishingIdeal_support (x : A.X) :
    stalkIdeal (Scheme.IdealSheafData.vanishingIdeal A.boundary.support) x =
      (stalkIdeal A.boundary x).radical := by
  rw [Scheme.IdealSheafData.vanishingIdeal_support, Fan.stalkIdeal_radical]

/-- **The minimal primes of the bad ideal are invariant** (Lemma 11.1(d) of Volume 10, local form). Let `Θ` be a flow on the local ring at `x` that moves the boundary into its radical. Each minimal prime over the stalk of the bad ideal at `x` is invariant under `Θ`. -/
theorem isFlowInvariant_of_mem_minimalPrimes_stalkIdeal_badIdeal (hk : IsFFiniteField k p)
    {x : A.X} {Θ : A.X.presheaf.stalk x →+* PowerSeries (A.X.presheaf.stalk x)}
    (hΘ : ∀ f, constantCoeff (Θ f) = f)
    (hπ : ∀ f ∈ stalkIdeal A.boundary x, ∀ n, coeff n (Θ f) ∈ (stalkIdeal A.boundary x).radical)
    {q : Ideal (A.X.presheaf.stalk x)} (hq : q ∈ (stalkIdeal A.badIdeal x).minimalPrimes) :
    Algebra.IsFlowInvariant Θ q := by
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.toBase
  have := hq.1.1
  obtain ⟨y, hyx, rfl⟩ := exists_generizationPrime_eq x q
  obtain ⟨hyb, hmax⟩ := (generizationPrime_mem_minimalPrimes_iff A.badIdeal hyx).1 hq
  let := (A.X.presheaf.stalkSpecializes hyx).hom.toAlgebra
  have := isLocalization_stalkSpecializes hyx
  rw [← Algebra.translatePrime_flowLocalization_eq_maximalIdeal_iff
    (S := A.X.presheaf.stalk y) hΘ]
  by_contra hne
  set Θy := Algebra.flowLocalization Θ (generizationPrime hyx) (A.X.presheaf.stalk y) hΘ
  obtain ⟨y', hy'y, e⟩ := exists_generizationPrime_eq y (Algebra.translatePrime Θy)
  have hy' : y' ≠ y := by
    rintro rfl
    apply hne
    rw [← e]
    ext g
    simp only [generizationPrime, Ideal.mem_comap, TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  have hsnc' : IsSncPointOf A.boundary y' :=
    A.isSncPointOf_of_notMem_support_badIdeal fun h => hy' (hmax y' h hy'y)
  obtain ⟨a, ha, hay⟩ := A.boundary_invertible y
  have : CharP (A.X.presheaf.stalk y) p := charP_stalk k A.toBase y
  have hcomp : (A.X.presheaf.stalkSpecializes hy'y).hom =
      (generizationEquiv hy'y : Localization.AtPrime (generizationPrime hy'y) →+* _).comp
        (algebraMap _ _) :=
    RingHom.ext fun g => (generizationEquiv_algebraMap hy'y g).symm
  have hy : IsSncPointOf A.boundary y := by
    rw [IsSncPointOf, A.stalkIdeal_vanishingIdeal_support, hay]
    refine Algebra.isSncAt_radical_of_translate (Θ := Θy) (hF := isFFinite_stalk k A.toBase hk y)
      (hΘ := Algebra.constantCoeff_flowLocalization hΘ) (ha := nonZeroDivisors.ne_zero ha)
      (hπ := ?_) (h := ?_)
    · rw [← hay, stalkIdeal_eq_map_stalkSpecializes A.boundary hyx]
      exact Algebra.coeff_flowLocalization_mem_radical_map hΘ hπ
    · refine isSncAt_map_localization_of_eq e ?_
      have h' := hsnc'.map_ringEquiv (generizationEquiv hy'y).symm
      rw [stalkIdeal_eq_map_stalkSpecializes _ hy'y, A.stalkIdeal_vanishingIdeal_support, hay,
        hcomp, ← Ideal.map_map] at h'
      convert h' using 1
      exact (Ideal.map_of_equiv (generizationEquiv hy'y)).symm
  have hbad : y ∈ A.badLocus := by
    rw [← coe_support_badIdeal]
    exact hyb
  exact hbad hy

/-- **The bad ideal is invariant** (Lemma 11.1(d) of Volume 10, local form). Let `Θ` be a flow on the local ring at `x` that moves the boundary into its radical. The stalk of the bad ideal at `x` is invariant under `Θ`: it is radical, so it is the intersection of its minimal primes. -/
theorem isFlowInvariant_stalkIdeal_badIdeal (hk : IsFFiniteField k p) {x : A.X}
    {Θ : A.X.presheaf.stalk x →+* PowerSeries (A.X.presheaf.stalk x)}
    (hΘ : ∀ f, constantCoeff (Θ f) = f)
    (hπ : ∀ f ∈ stalkIdeal A.boundary x, ∀ n, coeff n (Θ f) ∈ (stalkIdeal A.boundary x).radical) :
    Algebra.IsFlowInvariant Θ (stalkIdeal A.badIdeal x) := by
  have h : (stalkIdeal A.badIdeal x).IsRadical := isRadical_stalkIdeal_vanishingIdeal _ x
  rw [← h.radical, ← Ideal.sInf_minimalPrimes]
  exact Algebra.IsFlowInvariant.sInf fun q hq =>
    A.isFlowInvariant_of_mem_minimalPrimes_stalkIdeal_badIdeal hk hΘ hπ hq

end LinkFrame

end Singularity
