/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ClassCorrection
import Singularity.Frames.LinkCover
import Singularity.Frames.MaximalExtension
import Singularity.Link.SkeletonClosed
import Singularity.Link.SncLocalEquations
import Singularity.Link.StratumCellFace
import Singularity.Reduction.Snc

/-!
# The ideals of the components of the boundary are stable

This file is item PC.8 fix (b), PR 9c, part 1, of Statement P on issue #1432. Let `A` be a link frame whose flows are all integral, and `D` a component of the boundary `V(π)`, with reduced ideal `E_D = componentIdeal D`. Then `E_D` is a stable ideal of `A`, and so is the product `∏ E_D` over the finitely many components.

The argument is one algebraic lemma used twice. Let `R → K` be injective and `Θ : K → K⟦T⟧` a ring map with constant term the identity that sends `R` into `R⟦T⟧` and an ideal `I` into `I⟦T⟧`. Then `Θ` sends every minimal prime `P` over `I` into `P⟦T⟧` (`coeffsIn_of_mem_minimalPrimes`): the map `R → (R ⧸ P)⟦T⟧` has prime kernel, which contains `I` and lies in `P` by the constant term, so it is `P`.

At a point `x` of `D` the stalk of `E_D` is the prime of the generic point of `D`, and it is a minimal prime over `π_x` (`stalkIdeal_componentIdeal_mem_minimalPrimes`): a prime between `π_x` and it defines a point of `V(π)` whose closure is irreducible and contains `D`, so it is `D`. Off `D` the stalk is the unit ideal. The axes of a torus expansion preserve `π_x`, so they preserve the stalks of `E_D`, and `E_D` is invariant (`IsTorusExpansion.isInvariant_map` for the identity of `X`). The rescaled flows `∑ g^(N m) θ_{i,m} T^m`, with `π_x = (g)`, send `g` into `g 𝒪_{X,x}` since the boundary is stable and `𝒪_{X,x}` is normal, so they preserve the stalks of `E_D`, and `E_D` is stable (`isStable_of_coeffsIn_lift` for the identity of `X`).

## Main definitions

* `Singularity.LinkFrame.boundaryComponentSet`: the components of the boundary, as a finite set.
* `Singularity.LinkFrame.boundaryProduct`: the product `∏ E_D` of their ideals.

## Main results

* `Singularity.coeffsIn_of_mem_minimalPrimes`: a ring map that preserves an ideal preserves its minimal primes.
* `Singularity.stalkIdeal_componentIdeal_mem_minimalPrimes`: the stalk of the ideal of a component is a minimal prime over the stalk of `π`.
* `Singularity.LinkFrame.isInvariant_componentIdeal`, `Singularity.LinkFrame.isStable_componentIdeal`: the ideal of a component of the boundary is invariant, and stable when the flows are integral.
* `Singularity.LinkFrame.isStable_boundaryProduct`: the product `∏ E_D` is stable.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory PowerSeries

universe u

namespace Singularity

/-- **Minimal primes are preserved.** Let `R → K` be injective and `Θ : K → K⟦T⟧` a ring map with constant term the identity that sends `R` into `R⟦T⟧` and the ideal `I` into `I⟦T⟧`. Then `Θ` sends every minimal prime `P` over `I` into `P⟦T⟧`. The map `R → (R ⧸ P)⟦T⟧` has prime kernel, which contains `I` and lies in `P` by the constant term, so it is `P`. -/
theorem coeffsIn_of_mem_minimalPrimes {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (hinj : Function.Injective (algebraMap R K)) (Θ : K →+* PowerSeries K)
    (hΘ0 : ∀ q, constantCoeff (Θ q) = q)
    (hΘ : ∀ r : R, CoeffsIn (⊤ : Ideal R) (Θ (algebraMap R K r))) {I : Ideal R}
    (hI : ∀ a ∈ I, CoeffsIn I (Θ (algebraMap R K a))) {P : Ideal R} (hP : P ∈ I.minimalPrimes)
    {F : R} (hF : F ∈ P) : CoeffsIn P (Θ (algebraMap R K F)) := by
  obtain ⟨Ψ, hΨ⟩ := exists_ringHom_map_eq hinj Θ hΘ
  have hc : ∀ r n, algebraMap R K (coeff n (Ψ r)) = coeff n (Θ (algebraMap R K r)) :=
    fun r n => by rw [← hΨ, coeff_map]
  have hPp : P.IsPrime := hP.1.1
  let ψ : R →+* PowerSeries (R ⧸ P) := (PowerSeries.map (Ideal.Quotient.mk P)).comp Ψ
  have hψ : ∀ r n, coeff n (ψ r) = Ideal.Quotient.mk P (coeff n (Ψ r)) :=
    fun r n => by rw [RingHom.comp_apply, coeff_map]
  have hle : RingHom.ker ψ ≤ P := fun r hr => by
    have h0 : coeff 0 (Ψ r) = r := hinj (by
      rw [hc, coeff_zero_eq_constantCoeff_apply, hΘ0])
    have h := congrArg (coeff 0) (RingHom.mem_ker.1 hr)
    rw [hψ, h0, map_zero] at h
    exact Ideal.Quotient.eq_zero_iff_mem.1 h
  have hIle : I ≤ RingHom.ker ψ := fun a ha => by
    refine RingHom.mem_ker.2 (PowerSeries.ext fun n => ?_)
    obtain ⟨y, hy, e⟩ := hI a ha n
    rw [hψ, map_zero, ← hinj (e.trans (hc a n).symm)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hP.1.2 hy)
  have hker : P ≤ RingHom.ker ψ := hP.2 ⟨RingHom.ker_isPrime ψ, hIle⟩ hle
  intro n
  refine ⟨coeff n (Ψ F), ?_, hc F n⟩
  have h := congrArg (coeff n) (RingHom.mem_ker.1 (hker hF))
  rw [hψ, map_zero] at h
  exact Ideal.Quotient.eq_zero_iff_mem.1 h

/-- **The stalk of the ideal of a component is a minimal prime.** Let `D` be a component of the support of `π` and `x ∈ D`. The stalk at `x` of the ideal of `D` is the prime of the generic point `η` of `D` in `𝒪_{X,x}`, and it is minimal over the stalk of `π`: a prime between the two defines a point of the support of `π` that specializes to `η`, its closure is irreducible and contains `D`, so it is `D`. -/
theorem stalkIdeal_componentIdeal_mem_minimalPrimes {X : Scheme.{u}} {π : X.IdealSheafData}
    {D : Set X} (hD : D ∈ boundaryComponents π) {x : X} (hx : x ∈ D) :
    stalkIdeal (componentIdeal D) x ∈ (stalkIdeal π x).minimalPrimes := by
  have hDm : Maximal (fun Z : Set X => IsIrreducible Z ∧ Z ⊆ π.support) D := hD
  have hDc : IsClosed D := isClosed_of_mem_boundaryComponents hD
  have hI : ((componentIdeal D).support : Set X) = D := by
    rw [componentIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact hDc.closure_eq
  set F := X.fromSpecStalk x
  obtain ⟨η, hη⟩ : ∃ η, closure {η} = D :=
    ⟨_, (hDm.prop.1.isGenericPoint_genericPoint hDc).def⟩
  obtain ⟨qη, hqη⟩ : η ∈ Set.range F := by
    rw [Scheme.range_fromSpecStalk]
    exact specializes_iff_mem_closure.mpr (hη ▸ hx)
  have hηD : F qη ∈ D := by
    rw [hqη, ← hη]
    exact subset_closure (Set.mem_singleton _)
  -- A point of `D` is a specialization of `η`, so its prime contains the prime of `η`.
  have hge : ∀ q : Spec (X.presheaf.stalk x), F q ∈ D → qη.asIdeal ≤ q.asIdeal := fun q hq => by
    rw [← hη, ← specializes_iff_mem_closure, ← hqη] at hq
    exact (PrimeSpectrum.le_iff_specializes qη q).mpr
      (F.isEmbedding.isInducing.specializes_iff.mp hq)
  have hJ : stalkIdeal (componentIdeal D) x = qη.asIdeal := by
    refine le_antisymm ((fromSpecStalk_mem_support_iff _ qη).mp ?_) ?_
    · rw [← SetLike.mem_coe, hI]
      exact hηD
    · have hrad : (stalkIdeal (componentIdeal D) x).radical = stalkIdeal (componentIdeal D) x :=
        (isRadical_stalkIdeal_vanishingIdeal ⟨closure D, isClosed_closure⟩ x).radical
      rw [← hrad, Ideal.radical_eq_sInf]
      refine le_sInf fun P ⟨hP, hPp⟩ => ?_
      refine hge ⟨P, hPp⟩ ?_
      rw [← hI]
      exact (fromSpecStalk_mem_support_iff _ _).mpr hP
  rw [hJ]
  refine ⟨⟨qη.isPrime, (fromSpecStalk_mem_support_iff π qη).mp (hDm.prop.2 hηD)⟩, ?_⟩
  rintro q ⟨hq, hπq⟩ hqle
  let q' : Spec (X.presheaf.stalk x) := ⟨q, hq⟩
  have hq'π : F q' ∈ (π.support : Set X) := (fromSpecStalk_mem_support_iff π q').mpr hπq
  have hsp : F q' ⤳ F qη :=
    F.base.hom.map_specializes ((PrimeSpectrum.le_iff_specializes q' qη).mp hqle)
  have hDq : D = closure {F q'} := hDm.eq_of_subset
    ⟨isIrreducible_singleton.closure, closure_minimal (Set.singleton_subset_iff.mpr hq'π)
      π.support.isClosed⟩ (by
        rw [← hη, ← hqη]
        exact specializes_iff_closure_subset.mp hsp)
  exact hge q' (hDq ▸ subset_closure (Set.mem_singleton _))

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k)

/-- **The ideal of a component of the boundary is invariant.** At a point of `D` its stalk is a minimal prime over the stalk of `π`, which the axes of a torus expansion preserve (`coeffsIn_of_mem_minimalPrimes`, with `IsTorusExpansion.coeffsIn_stalkIdeal` for the invariant boundary); off `D` it is the unit ideal. Push-forwards along the identity of preserved ideals are invariant (`IsTorusExpansion.isInvariant_map`). -/
theorem isInvariant_componentIdeal {D : Set A.X} (hD : D ∈ boundaryComponents A.boundary) :
    A.IsInvariant (componentIdeal D) := by
  obtain ⟨τ, hτ⟩ := A.exists_isTorusExpansion
  have hI : ∀ (i : Fin A.rank) (z : A.X), ∀ F ∈ stalkIdeal (componentIdeal D) z,
      CoeffsIn (stalkIdeal (componentIdeal D) z)
        ((torusAxis i).comp τ (algebraMap _ A.X.functionField F)) := fun i z F hF => by
    by_cases hz : z ∈ D
    · exact coeffsIn_of_mem_minimalPrimes (IsFractionRing.injective _ _) _
        (hτ.constantCoeff_axis i) (hτ.coeffsIn_top_stalk i z)
        (fun a ha => hτ.coeffsIn_stalkIdeal A.isStable_boundary.1 i z ha)
        (stalkIdeal_componentIdeal_mem_minimalPrimes hD hz) hF
    · rw [stalkIdeal_componentIdeal_eq_top (isClosed_of_mem_boundaryComponents hD) hz]
      exact hτ.coeffsIn_top_stalk i z F
  have h := hτ.isInvariant_map (ρ := 𝟙 A.X) (RingHom.id _)
    (fun z f => by erw [stalkMap_id_apply]; rfl) (fun i => (torusAxis i).comp τ)
    (fun i q => by rw [PowerSeries.map_id]; rfl) (componentIdeal D) hI
  rwa [Scheme.IdealSheafData.map_id] at h

variable {A}

/-- The rescaled flows preserve the stalks of the ideal of a component of the boundary. Let the flow `θ_i` be integral of level `N` and read at `x`, and `π_x = (g)`. For every `F` in the stalk of `E_D` at `x`, the series `∑ g^(N m) θ_{i,m}(F) T^m` has coefficients in that stalk. It sends `𝒪_{X,x}` into `𝒪_{X,x}⟦T⟧` and `g` into `g 𝒪_{X,x}⟦T⟧`, since the boundary is stable and `𝒪_{X,x}` is normal; at a point of `D` the stalk of `E_D` is a minimal prime over `(g)` (`coeffsIn_of_mem_minimalPrimes`), and off `D` it is the unit ideal. -/
theorem coeffsIn_rescale_componentIdeal {D : Set A.X} (hD : D ∈ boundaryComponents A.boundary)
    {i : Fin A.chainLength} {N : ℕ} (hN : A.IsIntegralFlow i N) (x : A.X) (hxi : x ∈ A.Dom i)
    {g : A.X.presheaf.stalk x} (hg : stalkIdeal A.boundary x = Ideal.span {g})
    {F : A.X.presheaf.stalk x} (hF : F ∈ stalkIdeal (componentIdeal D) x) :
    CoeffsIn (stalkIdeal (componentIdeal D) x)
      (rescale (algebraMap _ A.X.functionField g ^ N) (A.flow i (algebraMap _ _ F))) := by
  set Θ := (rescale (algebraMap (A.X.presheaf.stalk x) A.X.functionField g ^ N)).comp
    (A.flow i)
  have hc : ∀ q k, coeff k (Θ q) = algebraMap _ _ g ^ (N * k) * coeff k (A.flow i q) :=
    fun q k => by rw [RingHom.comp_apply, coeff_rescale, ← pow_mul]
  have htop : ∀ r, CoeffsIn (⊤ : Ideal (A.X.presheaf.stalk x)) (Θ (algebraMap _ _ r)) :=
    fun r k => by
      obtain ⟨y, hy⟩ := hN.2 x (mem_dom_iff.1 hxi) g hg r k
      exact ⟨y, Submodule.mem_top, by rw [hc, hy]⟩
  change CoeffsIn _ (Θ (algebraMap _ _ F))
  by_cases hx : x ∈ D
  · have hgg : CoeffsIn (Ideal.span {g}) (Θ (algebraMap _ _ g)) := by
      intro m
      rcases m.eq_zero_or_pos with rfl | hm
      · exact ⟨g, Ideal.mem_span_singleton_self g, by
          rw [hc, Nat.mul_zero, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply,
            A.constantCoeff_flow]⟩
      have := A.isIntegrallyClosed x
      obtain ⟨y, hy, hyi⟩ := hN.exists_isIntegralOverIdeal_coeff A.isStable_boundary hxi hg
        (hg ▸ Ideal.mem_span_singleton_self g) hm
      have hmem := Algebra.isIntegralOverIdeal_iff_mem_integralClosurePow.1 hyi
      rw [hg, Algebra.integralClosurePow_span_singleton (ne_zero_of_stalkIdeal_boundary_eq hg),
        pow_one] at hmem
      exact ⟨y, hmem, by rw [hc, hy]⟩
    refine coeffsIn_of_mem_minimalPrimes (IsFractionRing.injective _ _) Θ
      (constantCoeff_rescale_comp _ _ (A.constantCoeff_flow i)) htop
      (I := stalkIdeal A.boundary x) (fun a ha => ?_)
      (stalkIdeal_componentIdeal_mem_minimalPrimes hD hx) hF
    rw [hg] at ha ⊢
    refine coeffsIn_span_of_forall Θ htop (fun μ hμ => ?_) ha
    rw [Set.mem_singleton_iff.1 hμ]
    exact hgg
  · rw [stalkIdeal_componentIdeal_eq_top (isClosed_of_mem_boundaryComponents hD) hx]
    exact htop F

/-- **The ideal of a component of the boundary is stable.** Let every flow of `A` be integral and `D` a component of the boundary. The ideal `E_D` is invariant (`isInvariant_componentIdeal`), its support `D` lies in the boundary, and the rescaled flows preserve its stalks (`coeffsIn_rescale_componentIdeal`), so `isStable_of_coeffsIn_lift` applies to the identity of `X`, the normalized blowup along the unit ideal. -/
theorem isStable_componentIdeal (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) {D : Set A.X}
    (hD : D ∈ boundaryComponents A.boundary) : A.IsStable (componentIdeal D) := by
  have hDm : Maximal (fun Z : Set A.X => IsIrreducible Z ∧ Z ⊆ A.boundary.support) D := hD
  have hpb : ∀ z, pullbackIdealAt (𝟙 A.X) (componentIdeal D) z =
      stalkIdeal (componentIdeal D) z := fun z => by
    rw [pullbackIdealAt, Scheme.Hom.stalkMap_id]
    erw [CommRingCat.hom_id, Ideal.map_id]
    rfl
  have hsupp : ((componentIdeal D).support : Set A.X) ⊆ A.boundary.support := by
    rw [componentIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact closure_minimal hDm.prop.2 A.boundary.support.isClosed
  refine isStable_of_coeffsIn_lift A.isStable_top A.isNormalizedBlowup_id_top (RingHom.id _)
    (fun z => RingHom.ext fun f => by
      rw [RingHom.comp_apply, RingHom.comp_apply]
      erw [stalkMap_id_apply]
      rfl)
    A.flow (fun i q => by rw [PowerSeries.map_id]; rfl) (A.isInvariant_componentIdeal hD) hsupp
    fun i => ?_
  obtain ⟨N, hN⟩ := hint i
  refine ⟨N, hN, fun z hz g hg F hF => ?_⟩
  rw [hpb] at hF ⊢
  erw [stalkMap_id_apply]
  exact coeffsIn_rescale_componentIdeal hD hN z hz hg hF

variable (A)

/-- The components of the boundary, as a finite set: the boundary of a link frame lies in a Noetherian space. -/
noncomputable def boundaryComponentSet : Finset (Set A.X) :=
  haveI := A.noetherianSpace
  (finite_boundaryComponents (π := A.boundary)).toFinset

theorem mem_boundaryComponentSet {D : Set A.X} :
    D ∈ A.boundaryComponentSet ↔ D ∈ boundaryComponents A.boundary :=
  Set.Finite.mem_toFinset _

/-- The product `∏ E_D` of the ideals of the components of the boundary. -/
noncomputable def boundaryProduct : A.X.IdealSheafData :=
  ∏ D ∈ A.boundaryComponentSet, componentIdeal D

/-- **The boundary product is stable**, as a finite product of stable ideals (`isStable_componentIdeal`). -/
theorem isStable_boundaryProduct (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) :
    A.IsStable A.boundaryProduct :=
  IsStable.prod _ fun _ hD => isStable_componentIdeal hint (A.mem_boundaryComponentSet.1 hD)

end LinkFrame

end Singularity
