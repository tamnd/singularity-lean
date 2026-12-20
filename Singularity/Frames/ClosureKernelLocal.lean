/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ClosureBadIdeal
import Singularity.Frames.ClosureLogResolution
import Singularity.Frames.MaxGaussFlow

/-!
# The kernel point on the local frame of the closure step

For Statement P (node SG0V10110G), step (6t) of leaf L6 of the closure frames, on issue #1432. Let `m` be a point of the link of `A` that is maximal in its level fibre, with kernel point `ξ`. Leaves L2 and L3 show that the closure of `ξ` is invariant and that the flows of `A` induce flows on a residue field of `ξ`. The closure frame is built on the frame `A_V` of the closure step rather than on `A`, so we need the same two facts at a point `ξ_V` of `V` over `ξ`. Both proofs use the maximality of `m` only through two facts: the axes of a torus expansion and the flows keep the local ring `𝒪_ξ` and its maximal ideal. We split them off for any point. If the axes keep the maximal ideal at `ξ`, then the ideal of the closure of `ξ` is invariant: a section of that ideal on a chart vanishes at `ξ`, the coefficients of its axes are sections of the chart, and their germs at `ξ` lie in the maximal ideal. If `θ : K → K⟦T⟧` keeps `𝒪_ξ` and its maximal ideal, it restricts to `𝒪_ξ → 𝒪_ξ⟦T⟧` and descends to every field quotient of `𝒪_ξ`. The map `V ⟶ X` is an isomorphism over the complement of the boundary, which contains `ξ`. So the map of local rings at `ξ_V` is onto, the isomorphism `K(X) ≅ K(V)` extends it, and the axes and the flows of `A_V` are those of `A` carried along this isomorphism. A map of local rings sends the maximal ideal into the maximal ideal, so the two facts carry over from `ξ` to `ξ_V`. This avoids asking whether the point of the link of `A_V` over `m` is maximal in its own fibre.

## Main results

* `Singularity.LinkFrame.isInvariant_componentIdeal_of_coeffsIn`: the invariance of the closure of any point at which the axes keep the maximal ideal.
* `Singularity.stalkFlow`: the flow induced on a field quotient of a local ring kept by a map `K → K⟦T⟧`.
* `Singularity.LinkFrame.IsStableLogResolution.isInvariant_componentIdeal_localFrame`, `coeffsIn_top_flow_localFrame` and `coeffsIn_maximalIdeal_flow_localFrame`: the two facts at `ξ_V`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory PowerSeries

universe u

namespace Singularity

section Descent

variable {X : Scheme.{u}} [IsIntegral X]

/-- A series over `𝒪_{X,x}` is determined by its image in `K⟦T⟧`, since `𝒪_{X,x} → K` is injective. -/
noncomputable def stalkSeriesEquiv (x : X) :
    PowerSeries (X.presheaf.stalk x) ≃+*
      (PowerSeries.map (algebraMap (X.presheaf.stalk x) X.functionField)).range :=
  RingEquiv.ofBijective
    (PowerSeries.map (algebraMap (X.presheaf.stalk x) X.functionField)).rangeRestrict
    ⟨fun _ _ h => PowerSeries.map_injective _ (IsFractionRing.injective _ _)
      (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩

variable {x : X} (θ : X.functionField →+* PowerSeries X.functionField)
  (htop : ∀ F : X.presheaf.stalk x, CoeffsIn (⊤ : Ideal (X.presheaf.stalk x))
    (θ (algebraMap (X.presheaf.stalk x) X.functionField F)))

/-- **A map that keeps the local ring.** If the coefficients of `θ(F)` lie in `𝒪_{X,x}` for every `F ∈ 𝒪_{X,x}`, then `θ` restricts to a ring map `Θ : 𝒪_{X,x} → 𝒪_{X,x}⟦T⟧`. -/
noncomputable def stalkFlowLift : X.presheaf.stalk x →+* PowerSeries (X.presheaf.stalk x) :=
  (stalkSeriesEquiv x).symm.toRingHom.comp
    ((θ.comp (algebraMap (X.presheaf.stalk x) X.functionField)).codRestrict _
      fun F => coeffsIn_top_iff.1 (htop F))

theorem map_stalkFlowLift (F : X.presheaf.stalk x) :
    PowerSeries.map (algebraMap (X.presheaf.stalk x) X.functionField) (stalkFlowLift θ htop F) =
      θ (algebraMap (X.presheaf.stalk x) X.functionField F) :=
  congrArg Subtype.val ((stalkSeriesEquiv x).apply_symm_apply _)

theorem algebraMap_coeff_stalkFlowLift (F : X.presheaf.stalk x) (n : ℕ) :
    algebraMap (X.presheaf.stalk x) X.functionField (coeff n (stalkFlowLift θ htop F)) =
      coeff n (θ (algebraMap (X.presheaf.stalk x) X.functionField F)) := by
  rw [← map_stalkFlowLift θ htop, coeff_map]

/-- If `θ` has constant term the identity, so has `Θ`. -/
theorem constantCoeff_stalkFlowLift (h0 : ∀ q, constantCoeff (θ q) = q)
    (F : X.presheaf.stalk x) : constantCoeff (stalkFlowLift θ htop F) = F :=
  IsFractionRing.injective _ X.functionField (by
    rw [← coeff_zero_eq_constantCoeff_apply, algebraMap_coeff_stalkFlowLift,
      coeff_zero_eq_constantCoeff_apply, h0])

variable (hmax : ∀ F : X.presheaf.stalk x, F ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) →
    CoeffsIn (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
      (θ (algebraMap (X.presheaf.stalk x) X.functionField F)))
  {L : Type*} [Field L] (φ : X.presheaf.stalk x →+* L) (hφ : Function.Surjective φ)

/-- **The induced map on a field quotient.** If `θ` also keeps the maximal ideal of `𝒪_{X,x}`, then for an onto map `φ` from `𝒪_{X,x}` to a field `L`, whose kernel is the maximal ideal, `Θ` descends to `θ^L : L → L⟦T⟧` with `θ^L ∘ φ = φ ∘ Θ`. -/
noncomputable def stalkFlow : L →+* PowerSeries L :=
  RingHom.liftOfSurjective φ hφ ⟨(PowerSeries.map φ).comp (stalkFlowLift θ htop), fun F hF => by
    have hk := IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective φ hφ)
    rw [hk] at hF
    rw [RingHom.mem_ker, RingHom.comp_apply]
    ext n
    obtain ⟨G, hG, e⟩ := hmax F hF n
    rw [← algebraMap_coeff_stalkFlowLift θ htop] at e
    rw [coeff_map, map_zero, ← RingHom.mem_ker, hk,
      ← IsFractionRing.injective _ X.functionField e]
    exact hG⟩

theorem stalkFlow_apply (F : X.presheaf.stalk x) :
    stalkFlow θ htop hmax φ hφ (φ F) = PowerSeries.map φ (stalkFlowLift θ htop F) :=
  RingHom.liftOfSurjective_comp_apply φ hφ _ F

/-- If `θ` has constant term the identity, so has `θ^L`. -/
theorem constantCoeff_stalkFlow (h0 : ∀ q, constantCoeff (θ q) = q) (c : L) :
    constantCoeff (stalkFlow θ htop hmax φ hφ c) = c := by
  obtain ⟨F, rfl⟩ := hφ c
  rw [stalkFlow_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_stalkFlowLift θ htop h0]

end Descent

section Transport

variable {R R' K K' : Type*} [CommRing R] [CommRing R'] [CommRing K] [CommRing K'] [Algebra R K]
  [Algebra R' K'] {φ : R →+* R'} {ι : K →+* K'}
  (hι : ∀ a, ι (algebraMap R K a) = algebraMap R' K' (φ a))
  {θ : K →+* PowerSeries K} {θ' : K' →+* PowerSeries K'}
  (hθ : ∀ q, θ' (ι q) = PowerSeries.map ι (θ q))
include hι hθ

/-- **Carrying coefficients along a map of rings.** Let `ι` extend `φ : R → R'` and let `θ' ∘ ι = ι ∘ θ`. If `θ(F)` has coefficients in an ideal `I`, then `θ'(φ F)` has coefficients in any ideal that contains the image of `I`. -/
theorem coeffsIn_map_of_comm {I : Ideal R} {I' : Ideal R'} (hI : ∀ G ∈ I, φ G ∈ I') {F : R}
    (hF : CoeffsIn I (θ (algebraMap R K F))) : CoeffsIn I' (θ' (algebraMap R' K' (φ F))) :=
  fun n => by
    obtain ⟨G, hG, e⟩ := hF n
    exact ⟨_, hI G hG, by rw [← hι G, ← hι F, e, hθ, coeff_map]⟩

/-- If `θ` keeps `R` and `φ` is onto, then `θ'` keeps `R'`. -/
theorem coeffsIn_top_of_surjective (hφ : Function.Surjective φ)
    (htop : ∀ F : R, CoeffsIn (⊤ : Ideal R) (θ (algebraMap R K F))) (F' : R') :
    CoeffsIn (⊤ : Ideal R') (θ' (algebraMap R' K' F')) := by
  obtain ⟨F, rfl⟩ := hφ F'
  exact coeffsIn_map_of_comm hι hθ (fun _ _ => Submodule.mem_top) (htop F)

/-- If `R`, `R'` are local, `φ` is a local map onto `R'` and `θ` keeps the maximal ideal of `R`, then `θ'` keeps the maximal ideal of `R'`: an element whose image is not a unit is not a unit, and `φ` sends nonunits to nonunits. -/
theorem coeffsIn_maximalIdeal_of_surjective [IsLocalRing R] [IsLocalRing R'] [IsLocalHom φ]
    (hφ : Function.Surjective φ) (hmax : ∀ F : R, F ∈ IsLocalRing.maximalIdeal R →
      CoeffsIn (IsLocalRing.maximalIdeal R) (θ (algebraMap R K F)))
    {F' : R'} (hF' : F' ∈ IsLocalRing.maximalIdeal R') :
    CoeffsIn (IsLocalRing.maximalIdeal R') (θ' (algebraMap R' K' F')) := by
  obtain ⟨F, rfl⟩ := hφ F'
  exact coeffsIn_map_of_comm hι hθ (map_nonunit φ) (hmax F fun hu => hF' (hu.map φ))

end Transport

namespace LinkFrame

variable {k : Type u} [Field k]

/-- **Axes that keep the maximal ideal at `ξ` make the closure of `ξ` invariant.** Let `θ_i` satisfy the axis relation `θ_i(f) (1 + T)^((-ℓ_i)⁺) = f (1 + T)^((ℓ_i)⁺)` for `f ∈ K_ℓ` and keep the maximal ideal of `𝒪_ξ`. Let `a` be a section of the ideal of `Y = closure {ξ}` on a chart `U_x`, so `a` vanishes at `ξ`. The coefficients of `θ_i(a)` are sections `t` of `U_x`, since the sections of the chart are graded. If `t` did not vanish at `ξ`, then `ξ` would lie in `U_x`, the germ of `a` would lie in the maximal ideal at `ξ`, and so would the germ of `t`. So `t` lies in the ideal of `Y`, and `isGradedBy_of_forall_coeff` gives the grading. -/
theorem isInvariant_componentIdeal_of_coeffsIn {B : LinkFrame.{u} k}
    (θ : Fin B.rank → B.X.functionField →+* PowerSeries B.X.functionField)
    (hθ : ∀ i ℓ f, f ∈ B.weight ℓ →
      θ i f * (1 + PowerSeries.X) ^ (-ℓ i).toNat = C f * (1 + PowerSeries.X) ^ (ℓ i).toNat)
    (ξ : B.X) (hξ : ∀ i, ∀ F ∈ IsLocalRing.maximalIdeal (B.X.presheaf.stalk ξ),
      CoeffsIn (IsLocalRing.maximalIdeal (B.X.presheaf.stalk ξ))
        (θ i (algebraMap _ B.X.functionField F))) :
    B.IsInvariant (componentIdeal {ξ}) := fun x => by
  refine isGradedBy_of_forall_coeff θ hθ (stableSections_le_iSup _ x) ?_
  rintro i _ ⟨a, ha, rfl⟩ n
  obtain ⟨t, ht⟩ := coeff_mem_of_isGradedBy (θ i) i (hθ i) (B.graded x) ⟨a, rfl⟩ n
  refine ⟨t, ?_, ht⟩
  change t ∈ (componentIdeal {ξ}).ideal (B.stableOpen x)
  rw [componentIdeal_singleton_eq, mem_vanishingIdeal_closure_singleton_iff]
  intro hξt
  have hξx : ξ ∈ (B.stableOpen x : B.X.Opens) := B.X.basicOpen_le t hξt
  have haξ : (B.X.presheaf.germ _ ξ hξx).hom a ∈ IsLocalRing.maximalIdeal _ := by
    have h := (mem_vanishingIdeal_closure_singleton_iff ξ _ a).1 ha
    rw [Scheme.mem_basicOpen _ _ _ hξx] at h
    exact (IsLocalRing.mem_maximalIdeal _).2 h
  obtain ⟨s, hs, e⟩ := hξ i _ haξ n
  have hst : s = (B.X.presheaf.germ _ ξ hξx).hom t :=
    IsFractionRing.injective _ B.X.functionField (by
      rw [e]
      change coeff n (θ i (sectionsToFunctionField _ _ hξx a)) = sectionsToFunctionField _ _ hξx t
      rw [← sectionsToFunctionField_eq_of_mem _ (B.mem_stableOpen x) hξx]
      exact ht.symm)
  rw [Scheme.mem_basicOpen _ _ _ hξx] at hξt
  exact (IsLocalRing.mem_maximalIdeal _).1 (hst ▸ hs) hξt

variable {A : LinkFrame.{u} k} {J b I : A.X.IdealSheafData} {M : ℕ} {Y : Scheme.{u}}
  {g : Y ⟶ A.X} (hLR : A.IsStableLogResolution (J * (b ⊔ A.boundary ^ M)) I g)
  (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) (hbinv : A.IsInvariant b) (hb0 : ∃ x, x ∉ b.support)
include hLR

/-- The map `V ⟶ X`: the inclusion of `V` into `Y`, followed by the resolution `g`. -/
noncomputable def IsStableLogResolution.localMap : (hLR.localFrame hint hbinv hb0).X ⟶ A.X :=
  (hLR.localOpen hint hbinv hb0).U.ι ≫ g

/-- The isomorphism `K(X) ≅ K(V)`: the isomorphism `K(X) ≅ K(Y)` of the normalized blowup, followed by `K(Y) ≅ K(V)`. -/
noncomputable def IsStableLogResolution.localFieldEquiv :
    A.X.functionField ≃+* (hLR.localFrame hint hbinv hb0).X.functionField :=
  haveI := hLR.isIntegral
  (blowupFieldEquiv hLR.isStable hLR.isNormalizedBlowup).trans
    (hLR.localOpen hint hbinv hb0).fieldEquiv

/-- The isomorphism `K(X) ≅ K(V)` extends the maps of local rings along `V ⟶ X`. -/
theorem IsStableLogResolution.localFieldEquiv_algebraMap (y : (hLR.localFrame hint hbinv hb0).X)
    (a : A.X.presheaf.stalk (hLR.localMap hint hbinv hb0 y)) :
    hLR.localFieldEquiv hint hbinv hb0 (algebraMap _ A.X.functionField a) =
      algebraMap ((hLR.localFrame hint hbinv hb0).X.presheaf.stalk y)
        (hLR.localFrame hint hbinv hb0).X.functionField
        (((hLR.localMap hint hbinv hb0).stalkMap y).hom a) := by
  have := hLR.isIntegral
  exact ((congrArg (hLR.localOpen hint hbinv hb0).fieldEquiv (blowupFieldEquiv_algebraMap
    hLR.isStable hLR.isNormalizedBlowup ((hLR.localOpen hint hbinv hb0).U.ι y) a)).trans
    ((hLR.localOpen hint hbinv hb0).fieldEquiv_algebraMap y _)).trans
    (congrArg _ (ConcreteCategory.congr_hom
      (Scheme.Hom.stalkMap_comp (hLR.localOpen hint hbinv hb0).U.ι g y) a).symm)

/-- The flows of `A_V` are those of `A` carried along `K(X) ≅ K(V)`. -/
theorem IsStableLogResolution.flow_localFrame_apply (i : Fin A.chainLength)
    (q : A.X.functionField) :
    (hLR.localFrame hint hbinv hb0).flow i (hLR.localFieldEquiv hint hbinv hb0 q) =
      PowerSeries.map (hLR.localFieldEquiv hint hbinv hb0).toRingHom (A.flow i q) := by
  have := hLR.isIntegral
  exact (liftSeries_apply (hLR.localOpen hint hbinv hb0).fieldEquiv
    (liftSeries (blowupFieldEquiv hLR.isStable hLR.isNormalizedBlowup) (A.flow i))
    (blowupFieldEquiv hLR.isStable hLR.isNormalizedBlowup q)).trans
    (congrArg (PowerSeries.map (hLR.localOpen hint hbinv hb0).fieldEquiv.toRingHom)
      (liftSeries_apply (blowupFieldEquiv hLR.isStable hLR.isNormalizedBlowup) (A.flow i) q))

/-- The axes of a torus expansion of `A`, carried along `K(X) ≅ K(V)`, satisfy the axis relation for the weights of `A_V`. -/
theorem IsStableLogResolution.liftSeries_axis_localFrame
    {τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField}
    (hτ : A.IsTorusExpansion τ) (i : Fin A.rank) (ℓ : Fin A.rank → ℤ)
    (f : (hLR.localFrame hint hbinv hb0).X.functionField)
    (hf : f ∈ (hLR.localFrame hint hbinv hb0).weight ℓ) :
    liftSeries (hLR.localFieldEquiv hint hbinv hb0) ((torusAxis i).comp τ) f *
        (1 + PowerSeries.X) ^ (-ℓ i).toNat = C f * (1 + PowerSeries.X) ^ (ℓ i).toNat := by
  obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hf
  have h := congrArg (PowerSeries.map (hLR.localFieldEquiv hint hbinv hb0).toRingHom)
    (hτ.axis i ℓ a ha)
  simp only [map_mul, map_pow, map_add, map_one, map_X, map_C] at h
  exact (congrArg (· * _) (liftSeries_apply _ _ a)).trans h

/-- **Points of `V` over the complement of the boundary.** A point `x` of `X` off the boundary and off the support of `b` is the image of a point of `V`: the resolution is an isomorphism over the complement of the boundary, and the points over the complement of the support of `b` lie in `V`. -/
theorem IsStableLogResolution.exists_localMap_eq (hJ : A.IsStable J)
    (hbM : A.IsStable (b ⊔ A.boundary ^ M)) {x : A.X} (hx : x ∉ A.boundary.support)
    (hxb : x ∉ b.support) : ∃ y, hLR.localMap hint hbinv hb0 y = x := by
  have := hLR.isIso_restrict_boundary hJ hbM
  obtain ⟨w, hw⟩ := (g ∣_ supportCompl A.boundary).surjective ⟨x, hx⟩
  have hgw : g w.1 = x := by rw [← morphismRestrict_base_coe g (supportCompl A.boundary) w, hw]
  exact ⟨(⟨w.1, hLR.mem_localOpen_of_notMem hint hbinv hb0 (by rw [hgw]; exact hxb)⟩ :
    (hLR.localOpen hint hbinv hb0).U), hgw⟩

/-- At a point of `V` over the complement of the boundary, the map of local rings along `V ⟶ X` is onto: the resolution is an isomorphism there, and `V` is open in `Y`. -/
theorem IsStableLogResolution.surjective_stalkMap_localMap (hJ : A.IsStable J)
    (hbM : A.IsStable (b ⊔ A.boundary ^ M)) {y : (hLR.localFrame hint hbinv hb0).X}
    (hy : hLR.localMap hint hbinv hb0 y ∉ A.boundary.support) :
    Function.Surjective ((hLR.localMap hint hbinv hb0).stalkMap y).hom := by
  have := hLR.isIso_restrict_boundary hJ hbM
  have := Reduction.isIso_stalkMap_of_isIso_restrict g (supportCompl A.boundary)
    ((hLR.localOpen hint hbinv hb0).U.ι y) hy
  intro c
  obtain ⟨c, rfl⟩ := (fun z : (hLR.localOpen hint hbinv hb0).U.toScheme =>
    (ConcreteCategory.bijective_of_isIso ((hLR.localOpen hint hbinv hb0).U.ι.stalkMap z)).2) y c
  obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (g.stalkMap ((hLR.localOpen hint hbinv hb0).U.ι y))).2 c
  exact ⟨a, ConcreteCategory.congr_hom (Scheme.Hom.stalkMap_comp _ g y) a⟩

variable (hJ : A.IsStable J) (hbM : A.IsStable (b ⊔ A.boundary ^ M)) {m : A.Link}
  {y : (hLR.localFrame hint hbinv hb0).X} (hy : hLR.localMap hint hbinv hb0 y = m.kernelPoint)
include hJ hbM hy

/-- **The closure of `ξ_V` is invariant** (step (6t) for leaf L2). Let `m` be maximal in its level fibre and `ξ_V` a point of `V` over its kernel point `ξ`. The axes of a torus expansion of `A` keep the maximal ideal at `ξ` (`IsMaximalInFibre.coeffsIn_maximalIdeal`). Carried along `K(X) ≅ K(V)`, they satisfy the axis relation for `A_V` and keep the maximal ideal at `ξ_V`, as the map of local rings at `ξ_V` is onto. So the ideal of the closure of `ξ_V` is invariant for `A_V`. -/
theorem IsStableLogResolution.isInvariant_componentIdeal_localFrame (hm : IsMaximalInFibre m) :
    (hLR.localFrame hint hbinv hb0).IsInvariant (componentIdeal {y}) := by
  obtain ⟨τ, hτ⟩ := A.exists_isTorusExpansion
  refine isInvariant_componentIdeal_of_coeffsIn
    (fun i => liftSeries (hLR.localFieldEquiv hint hbinv hb0) ((torusAxis i).comp τ))
    (fun i => hLR.liftSeries_axis_localFrame hint hbinv hb0 hτ i) y fun i F hF => ?_
  exact coeffsIn_maximalIdeal_of_surjective (ι := (hLR.localFieldEquiv hint hbinv hb0).toRingHom)
    (hLR.localFieldEquiv_algebraMap hint hbinv hb0 y)
    (liftSeries_apply (hLR.localFieldEquiv hint hbinv hb0) _)
    (hLR.surjective_stalkMap_localMap hint hbinv hb0 hJ hbM
      (by rw [hy]; exact kernelPoint_notMem_boundary m))
    (hy ▸ fun _ hF => hm.coeffsIn_maximalIdeal hτ i hF) hF

/-- **The flows of `A_V` keep the local ring at `ξ_V`** (step (6t) for leaf L3). The flows of `A` keep the local ring at `ξ` (`coeffsIn_top_flow_kernelPoint`), and the map of local rings at `ξ_V` is onto. -/
theorem IsStableLogResolution.coeffsIn_top_flow_localFrame (i : Fin A.chainLength)
    (F : (hLR.localFrame hint hbinv hb0).X.presheaf.stalk y) :
    CoeffsIn (⊤ : Ideal ((hLR.localFrame hint hbinv hb0).X.presheaf.stalk y))
      ((hLR.localFrame hint hbinv hb0).flow i (algebraMap _ _ F)) := by
  exact coeffsIn_top_of_surjective (ι := (hLR.localFieldEquiv hint hbinv hb0).toRingHom)
    (hLR.localFieldEquiv_algebraMap hint hbinv hb0 y) (hLR.flow_localFrame_apply hint hbinv hb0 i)
    (hLR.surjective_stalkMap_localMap hint hbinv hb0 hJ hbM
      (by rw [hy]; exact kernelPoint_notMem_boundary m))
    (hy ▸ coeffsIn_top_flow_kernelPoint m i) F

/-- **At a maximal point the flows of `A_V` keep the maximal ideal at `ξ_V`** (step (6t) for leaf L3). The flows of `A` keep the maximal ideal at `ξ` (`IsMaximalInFibre.coeffsIn_maximalIdeal_flow`), and the map of local rings at `ξ_V` is a local map onto. -/
theorem IsStableLogResolution.coeffsIn_maximalIdeal_flow_localFrame (hm : IsMaximalInFibre m)
    (i : Fin A.chainLength) {F : (hLR.localFrame hint hbinv hb0).X.presheaf.stalk y}
    (hF : F ∈ IsLocalRing.maximalIdeal ((hLR.localFrame hint hbinv hb0).X.presheaf.stalk y)) :
    CoeffsIn (IsLocalRing.maximalIdeal ((hLR.localFrame hint hbinv hb0).X.presheaf.stalk y))
      ((hLR.localFrame hint hbinv hb0).flow i (algebraMap _ _ F)) := by
  exact coeffsIn_maximalIdeal_of_surjective (ι := (hLR.localFieldEquiv hint hbinv hb0).toRingHom)
    (hLR.localFieldEquiv_algebraMap hint hbinv hb0 y) (hLR.flow_localFrame_apply hint hbinv hb0 i)
    (hLR.surjective_stalkMap_localMap hint hbinv hb0 hJ hbM
      (by rw [hy]; exact kernelPoint_notMem_boundary m))
    (hy ▸ fun _ hF => hm.coeffsIn_maximalIdeal_flow i hF) hF

end LinkFrame

end Singularity
