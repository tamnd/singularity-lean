/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BadLocusInvariant
import Singularity.Frames.BoundaryComponentStable

/-!
# The bad ideal is stable

This file is item pbad-C2c of Statement P on issue #1432 (Lemma 11.1(d) of Volume 10). Let `A` be a link frame over an F-finite field `k` of characteristic `p`. The bad ideal of `A`, the reduced ideal of the points where the boundary is not snc, is invariant, and it is stable when the flows of `A` are integral.

Let `Θ : K(X) → K(X)⟦T⟧` have constant term the identity, send the local ring `𝒪_{X,x}` into `𝒪_{X,x}⟦T⟧` and the stalk of the boundary into itself. Then `Θ` comes from a flow on `𝒪_{X,x}` (`exists_ringHom_map_eq`), which preserves the stalk of the bad ideal (`LinkFrame.isFlowInvariant_stalkIdeal_badIdeal`). The axes of a torus expansion are such maps, and so are the rescaled flows `∑ g^(N m) θ_{i,m} T^m` with `π_x = (g)`, as in the proof that the ideals of the components of the boundary are stable. So the bad ideal is invariant (`IsTorusExpansion.isInvariant_map`) and stable (`isStable_of_coeffsIn_lift`), both for the identity of `X`.

## Main results

* `Singularity.LinkFrame.coeffsIn_stalkIdeal_badIdeal`: a map `K(X) → K(X)⟦T⟧` that preserves the local ring and the boundary at `x` preserves the stalk of the bad ideal at `x`.
* `Singularity.LinkFrame.isInvariant_badIdeal`, `Singularity.LinkFrame.isStable_badIdeal`: the bad ideal is invariant, and stable when the flows are integral.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory PowerSeries

universe u

namespace Singularity.LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k) {p : ℕ} [Fact p.Prime] [CharP k p]

/-- **Flows preserve the stalks of the bad ideal.** Let `Θ : K(X) → K(X)⟦T⟧` have constant term the identity, send `𝒪_{X,x}` into `𝒪_{X,x}⟦T⟧` and the stalk of the boundary at `x` into itself. Then `Θ` sends the stalk of the bad ideal at `x` into itself. It restricts to a flow on `𝒪_{X,x}`, to which `isFlowInvariant_stalkIdeal_badIdeal` applies. -/
theorem coeffsIn_stalkIdeal_badIdeal (hk : IsFFiniteField k p) {x : A.X}
    (Θ : A.X.functionField →+* PowerSeries A.X.functionField)
    (hΘ0 : ∀ q, constantCoeff (Θ q) = q)
    (htop : ∀ r : A.X.presheaf.stalk x,
      CoeffsIn (⊤ : Ideal (A.X.presheaf.stalk x)) (Θ (algebraMap _ _ r)))
    (hπ : ∀ a ∈ stalkIdeal A.boundary x,
      CoeffsIn (stalkIdeal A.boundary x) (Θ (algebraMap _ _ a)))
    {F : A.X.presheaf.stalk x} (hF : F ∈ stalkIdeal A.badIdeal x) :
    CoeffsIn (stalkIdeal A.badIdeal x) (Θ (algebraMap _ _ F)) := by
  have hinj : Function.Injective (algebraMap (A.X.presheaf.stalk x) A.X.functionField) :=
    IsFractionRing.injective _ _
  obtain ⟨Ψ, hΨ⟩ := exists_ringHom_map_eq hinj Θ htop
  have hc : ∀ r n, algebraMap _ A.X.functionField (coeff n (Ψ r)) =
      coeff n (Θ (algebraMap _ _ r)) := fun r n => by rw [← hΨ, coeff_map]
  have hΨ0 : ∀ r, constantCoeff (Ψ r) = r := fun r => hinj (by
    rw [← coeff_zero_eq_constantCoeff_apply, hc, coeff_zero_eq_constantCoeff_apply, hΘ0])
  have hπ' : ∀ a ∈ stalkIdeal A.boundary x, ∀ n,
      coeff n (Ψ a) ∈ (stalkIdeal A.boundary x).radical := fun a ha n => by
    obtain ⟨y, hy, he⟩ := hπ a ha n
    rw [← hc] at he
    rw [← hinj he]
    exact Ideal.le_radical hy
  exact fun n => ⟨_, A.isFlowInvariant_stalkIdeal_badIdeal hk hΨ0 hπ' F hF n, hc F n⟩

/-- **The bad ideal is invariant** (Lemma 11.1(d) of Volume 10). The axes of a torus expansion preserve the local rings and the boundary, so they preserve the stalks of the bad ideal (`coeffsIn_stalkIdeal_badIdeal`), and push-forwards along the identity of preserved ideals are invariant (`IsTorusExpansion.isInvariant_map`). -/
theorem isInvariant_badIdeal (hk : IsFFiniteField k p) : A.IsInvariant A.badIdeal := by
  obtain ⟨τ, hτ⟩ := A.exists_isTorusExpansion
  have hI : ∀ (i : Fin A.rank) (z : A.X), ∀ F ∈ stalkIdeal A.badIdeal z,
      CoeffsIn (stalkIdeal A.badIdeal z)
        ((torusAxis i).comp τ (algebraMap _ A.X.functionField F)) := fun i z F hF =>
    A.coeffsIn_stalkIdeal_badIdeal hk _ (hτ.constantCoeff_axis i) (hτ.coeffsIn_top_stalk i z)
      (fun a ha => hτ.coeffsIn_stalkIdeal A.isStable_boundary.1 i z ha) hF
  have h := hτ.isInvariant_map (ρ := 𝟙 A.X) (RingHom.id _)
    (fun z f => by erw [stalkMap_id_apply]; rfl) (fun i => (torusAxis i).comp τ)
    (fun i q => by rw [PowerSeries.map_id]; rfl) A.badIdeal hI
  rwa [Scheme.IdealSheafData.map_id] at h

variable {A}

/-- The rescaled flows preserve the stalks of the bad ideal. Let the flow `θ_i` be integral of level `N` and read at `x`, and `π_x = (g)`. For every `F` in the stalk of the bad ideal at `x`, the series `∑ g^(N m) θ_{i,m}(F) T^m` has coefficients in that stalk. It sends `𝒪_{X,x}` into `𝒪_{X,x}⟦T⟧` and `g` into `g 𝒪_{X,x}⟦T⟧`, since the boundary is stable and `𝒪_{X,x}` is normal, so `coeffsIn_stalkIdeal_badIdeal` applies. -/
theorem coeffsIn_rescale_badIdeal (hk : IsFFiniteField k p) {i : Fin A.chainLength} {N : ℕ}
    (hN : A.IsIntegralFlow i N) (x : A.X) (hx : x ∈ A.Dom i) {g : A.X.presheaf.stalk x}
    (hg : stalkIdeal A.boundary x = Ideal.span {g}) {F : A.X.presheaf.stalk x}
    (hF : F ∈ stalkIdeal A.badIdeal x) :
    CoeffsIn (stalkIdeal A.badIdeal x)
      (rescale (algebraMap _ A.X.functionField g ^ N) (A.flow i (algebraMap _ _ F))) := by
  set Θ := (rescale (algebraMap (A.X.presheaf.stalk x) A.X.functionField g ^ N)).comp
    (A.flow i)
  have hc : ∀ q m, coeff m (Θ q) = algebraMap _ _ g ^ (N * m) * coeff m (A.flow i q) :=
    fun q m => by rw [RingHom.comp_apply, coeff_rescale, ← pow_mul]
  have htop : ∀ r, CoeffsIn (⊤ : Ideal (A.X.presheaf.stalk x)) (Θ (algebraMap _ _ r)) :=
    fun r m => by
      obtain ⟨y, hy⟩ := hN.2 x (mem_dom_iff.1 hx) g hg r m
      exact ⟨y, Submodule.mem_top, by rw [hc, hy]⟩
  have hgg : CoeffsIn (Ideal.span {g}) (Θ (algebraMap _ _ g)) := by
    intro m
    rcases m.eq_zero_or_pos with rfl | hm
    · exact ⟨g, Ideal.mem_span_singleton_self g, by
        rw [hc, Nat.mul_zero, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply,
          A.constantCoeff_flow]⟩
    have := A.isIntegrallyClosed x
    obtain ⟨y, hy, hyi⟩ := hN.exists_isIntegralOverIdeal_coeff A.isStable_boundary hx hg
      (hg ▸ Ideal.mem_span_singleton_self g) hm
    have hmem := Algebra.isIntegralOverIdeal_iff_mem_integralClosurePow.1 hyi
    rw [hg, Algebra.integralClosurePow_span_singleton (ne_zero_of_stalkIdeal_boundary_eq hg),
      pow_one] at hmem
    exact ⟨y, hmem, by rw [hc, hy]⟩
  change CoeffsIn _ (Θ (algebraMap _ _ F))
  refine A.coeffsIn_stalkIdeal_badIdeal hk Θ
    (constantCoeff_rescale_comp _ _ (A.constantCoeff_flow i)) htop (fun a ha => ?_) hF
  rw [hg] at ha ⊢
  refine coeffsIn_span_of_forall Θ htop (fun μ hμ => ?_) ha
  rw [Set.mem_singleton_iff.1 hμ]
  exact hgg

/-- **The bad ideal is stable** (Lemma 11.1(d) of Volume 10). Let every flow of `A` be integral. The bad ideal is invariant (`isInvariant_badIdeal`), its support, the bad locus, lies in the boundary (`badLocus_subset_boundary`), and the rescaled flows preserve its stalks (`coeffsIn_rescale_badIdeal`), so `isStable_of_coeffsIn_lift` applies to the identity of `X`, the normalized blowup along the unit ideal. -/
theorem isStable_badIdeal (hk : IsFFiniteField k p) (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) :
    A.IsStable A.badIdeal := by
  have hpb : ∀ z, pullbackIdealAt (𝟙 A.X) A.badIdeal z = stalkIdeal A.badIdeal z := fun z => by
    rw [pullbackIdealAt, Scheme.Hom.stalkMap_id]
    erw [CommRingCat.hom_id, Ideal.map_id]
    rfl
  have hsupp : (A.badIdeal.support : Set A.X) ⊆ A.boundary.support := by
    rw [coe_support_badIdeal]
    exact A.badLocus_subset_boundary
  refine isStable_of_coeffsIn_lift A.isStable_top A.isNormalizedBlowup_id_top (RingHom.id _)
    (fun z => RingHom.ext fun f => by
      rw [RingHom.comp_apply, RingHom.comp_apply]
      erw [stalkMap_id_apply]
      rfl)
    A.flow (fun i q => by rw [PowerSeries.map_id]; rfl) (A.isInvariant_badIdeal hk) hsupp
    fun i => ?_
  obtain ⟨N, hN⟩ := hint i
  refine ⟨N, hN, fun z hz g hg F hF => ?_⟩
  rw [hpb] at hF ⊢
  erw [stalkMap_id_apply]
  exact coeffsIn_rescale_badIdeal hk hN z hz hg hF

end Singularity.LinkFrame
