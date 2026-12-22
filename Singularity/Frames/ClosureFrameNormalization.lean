/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ClosureFrameConstraints
import Singularity.Frames.MaximalExtension
import Singularity.Frames.NonValuativePatching
import Singularity.Frames.NormalizationCharts
import Singularity.Frames.NormalizationFlowWeight
import Singularity.Frames.NormalizationRegular
import Singularity.Frames.NormalizationWeightGerm
import Singularity.Frames.PropertyRCases

/-!
# The closure frame of step L6

For Statement P (node SG0V10110G), leaf L6 of the closure frames, on issue #1432. Let `m` be a point of the link of `A` that is maximal in its level fibre and not valuative, `ξ` its kernel point, `V` the open set of a stable log resolution of the bad ideal of the closure of `ξ`, and `u` a point of the link of `A_V` over `m`. Its kernel point `η` lies over `ξ`. Let `Z` be the closure of `η` with its reduced structure and `ν : Ỹ ⟶ Z` a normalization. Write `f : Ỹ ⟶ V` for `ν` followed by the inclusion of `Z`.

The closure of a point with its reduced structure is integral: its local rings are quotients by radical ideals, and it is the closure of one point. The image of its generic point is that point.

The frame `Z_Ỹ` on `Ỹ` has the boundary `π 𝒪_Ỹ`, the weights `k(Z)_ℓ` carried to `K(Ỹ)`, the flows `θ^Ỹ` induced by the flows of `A_V`, and the radii of `A_V`. The flows of `A_V` keep the local ring at `η` and its maximal ideal, since `m` is maximal in its level fibre, so `θ^Ỹ` is defined; `η` is off the boundary, so `π 𝒪_Ỹ` is invertible; and `Ỹ` is regular off the boundary, since the closure of `ξ` is regular off its bad ideal. The charts of `Ỹ` along `f` are graded for the carried weights, as the closure of `η` is invariant for `A_V`.

The closure frame of `A_V` is `Z_Ỹ` with `ν`. The closure of `η` is not all of `V`: otherwise `η`, and so `ξ`, is a generic point, and `m` is valuative. It meets the boundary at the centre of `u`. The flow `i` of `Z_Ỹ` is induced by the flow `i` of `A_V` on the inverse image of its domain, with the same radius, and the boundary of `Z_Ỹ` is the inverse image of that of `A_V`, so the closure frame satisfies the constraints of step L6.

## Main definitions

* `Singularity.LinkFrame.normalizationFrame`: the frame `Z_Ỹ` on the normalization of an integral closed subscheme.
* `Singularity.LinkFrame.IsStableLogResolution.closureChartCover`: the graded charts of `Ỹ`.
* `Singularity.LinkFrame.IsStableLogResolution.closureFrame`: the closure frame of `A_V` at `u`.

## Main results

* `Singularity.isIntegral_subscheme_componentIdeal_singleton`: the closure of a point is integral.
* `Singularity.LinkFrame.closedPoint_componentIdeal_singleton`: the image of the generic point of the closure of `η` is `η`.
* `Singularity.LinkFrame.IsStableLogResolution.l6Constraints_closureFrame`: the closure frame satisfies the constraints of step L6.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory PowerSeries

universe u

namespace Singularity

/-- **The closure of a point is integral.** The local ring of the closed subscheme at a point is the quotient of the local ring of `X` by the stalk of the ideal, which is radical, and the closed subscheme is homeomorphic to the closure of the point, which is irreducible. -/
instance isIntegral_subscheme_componentIdeal_singleton {X : Scheme.{u}} (η : X) :
    IsIntegral (componentIdeal {η}).subscheme := by
  have (z : (componentIdeal {η}).subscheme) :
      _root_.IsReduced ((componentIdeal {η}).subscheme.presheaf.stalk z) := by
    have : _root_.IsReduced (X.presheaf.stalk ((componentIdeal {η}).subschemeι z) ⧸
        stalkIdeal (componentIdeal {η}) ((componentIdeal {η}).subschemeι z)) :=
      (Ideal.isRadical_iff_quotient_reduced _).1 (isRadical_stalkIdeal_vanishingIdeal _ _)
    exact isReduced_of_injective (stalkSubschemeEquiv _ z).symm.toRingHom
      (stalkSubschemeEquiv _ z).symm.injective
  have := isReduced_of_isReduced_stalk (componentIdeal {η}).subscheme
  have hirr : IsIrreducible (Set.range (componentIdeal {η}).subschemeι) := by
    rw [Scheme.IdealSheafData.range_subschemeι, coe_support_componentIdeal_singleton]
    exact isIrreducible_singleton.closure
  have : IrreducibleSpace (componentIdeal {η}).subscheme :=
    (componentIdeal {η}).subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph.irreducibleSpace_iff.2
      (Subtype.irreducibleSpace hirr)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

namespace LinkFrame

variable {k : Type u} [Field k]

/-- The image in `X` of the generic point of the closure of `η` is `η`: both are generic points of the closure of `η`. -/
theorem closedPoint_componentIdeal_singleton {A : LinkFrame.{u} k} (η : A.X) :
    A.closedPoint (componentIdeal {η}) = η := by
  have h := (genericPoint_spec (componentIdeal {η}).subscheme).image
    (componentIdeal {η}).subschemeι.continuous
  rw [Set.image_univ, Scheme.IdealSheafData.range_subschemeι,
    coe_support_componentIdeal_singleton, closure_closure] at h
  exact h.eq isGenericPoint_closure

section Normalization

variable {A : LinkFrame.{u} k} {I : A.X.IdealSheafData} [IsIntegral I.subscheme] {Y : Scheme.{u}}
  [IsIntegral Y] {ν : Y ⟶ I.subscheme} (hν : IsNormalization ν)

/-- **The frame on the normalization of an invariant closed subscheme.** Let `Z = V(I)` be integral and invariant, `ξ` the image of its generic point, off the boundary, `ν : Ỹ ⟶ Z` a normalization regular off the boundary `π 𝒪_Ỹ`, and let the flows of `A` be integral and keep `𝒪_{X,ξ}` and its maximal ideal. Given a cover of `Ỹ` by charts graded for the carried weights, `Z_Ỹ` is `Ỹ` with the boundary `π 𝒪_Ỹ`, the carried weights, the induced flows `θ^Ỹ` on the inverse images of the domains, and the radii of `A`. -/
noncomputable def normalizationFrame (hint : ∀ i, ∃ N, A.IsIntegralFlow i N)
    (htop : ∀ i (F : A.X.presheaf.stalk (A.closedPoint I)),
      CoeffsIn (⊤ : Ideal (A.X.presheaf.stalk (A.closedPoint I)))
        (A.flow i (algebraMap _ A.X.functionField F)))
    (hmax : ∀ i (F : A.X.presheaf.stalk (A.closedPoint I)),
      F ∈ IsLocalRing.maximalIdeal (A.X.presheaf.stalk (A.closedPoint I)) →
        CoeffsIn (IsLocalRing.maximalIdeal (A.X.presheaf.stalk (A.closedPoint I)))
          (A.flow i (algebraMap _ A.X.functionField F)))
    (hξ : A.closedPoint I ∉ A.boundary.support) (hI : A.IsInvariant I)
    (hreg : ((A.boundary.comap (ν ≫ I.subschemeι)).support : Set Y)ᶜ ⊆ regularLocus Y)
    (C : GradedChartCover (A.normalizationWeight I hν) (A.boundary.comap (ν ≫ I.subschemeι))) :
    LinkFrame.{u} k where
  X := Y
  toBase := ν ≫ I.subschemeι ≫ A.toBase
  isVariety := by
    have := hν.isFinite
    rw [← Category.assoc]
    exact Reduction.isVariety_comp A.toBase (ν ≫ I.subschemeι)
  isIntegral := inferInstance
  isIntegrallyClosed := hν.isIntegrallyClosed
  boundary := A.boundary.comap (ν ≫ I.subschemeι)
  boundary_invertible := boundary_invertible_comap_normalization hν hξ
  regular_off_boundary := hreg
  rank := A.rank
  weight := A.normalizationWeight I hν
  mul_mem_weight _ _ _ _ := (A.isWeightFamily_normalizationWeight I hν).mul_mem
  inv_mem_weight _ _ := (A.isWeightFamily_normalizationWeight I hν).inv_mem
  base_mem_weight := toFunctionField_mem_normalizationWeight hν
  independent := A.iSupIndep_normalizationWeight I hν hI
  stableOpen := C.V
  mem_stableOpen := C.mem
  graded := C.graded
  boundary_graded := C.boundary_graded
  chainLength := A.chainLength
  flow i := closureFlow hν i (htop i) (hmax i)
  radius := A.radius
  radius_pos := A.radius_pos
  flowDomain i := ⇑(ν ≫ I.subschemeι) ⁻¹' A.flowDomain i
  isOpen_flowDomain i := (A.isOpen_flowDomain i).preimage (ν ≫ I.subschemeι).continuous
  constantCoeff_flow i := constantCoeff_closureFlow hν i (htop i) (hmax i)
  flow_weight i := closureFlow_weight hν i (htop i) (hmax i)
  flow_boundary := OnDomain.of_mem fun i w hw G hG m _ =>
    closureFlow_boundary hν (htop i) (hmax i) (hint i).choose_spec w ((inDom_preimage rfl).1 hw)
      G hG m

end Normalization

section Closure

variable {A : LinkFrame.{u} k} {J I : A.X.IdealSheafData} {M : ℕ} {Y : Scheme.{u}} {g : Y ⟶ A.X}
  {m : A.Link} (hLR : A.IsStableLogResolution (J * (A.closureBadIdeal m.kernelPoint ⊔ A.boundary ^ M)) I g)
  (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) (hbinv : A.IsInvariant (A.closureBadIdeal m.kernelPoint))
  (hb0 : ∃ x, x ∉ (A.closureBadIdeal m.kernelPoint).support) (hJ : A.IsStable J)
  (hbM : A.IsStable (A.closureBadIdeal m.kernelPoint ⊔ A.boundary ^ M)) (hm : IsMaximalInFibre m)
  (hval : ¬ m.IsValuative) {u : (hLR.localFrame hint hbinv hb0).Link}
  (hu : u.toBethPoint.LiesOver (hLR.localMap hint hbinv hb0) m.toBethPoint)
  {Z : Scheme.{u}} [IsIntegral Z] {ν : Z ⟶ (componentIdeal {u.kernelPoint}).subscheme}
  (hν : IsNormalization ν)

include hJ hbM hm hu in
/-- **The graded charts of `Ỹ`.** The closure of `η` is invariant for `A_V`, so the carried weights are independent, and the charts of `Ỹ` along `f` are graded. -/
noncomputable def IsStableLogResolution.closureChartCover :
    GradedChartCover ((hLR.localFrame hint hbinv hb0).normalizationWeight _ hν)
      ((hLR.localFrame hint hbinv hb0).boundary.comap (ν ≫ (componentIdeal {u.kernelPoint}).subschemeι)) :=
  normalizationChartCover hν (isWeightFamily_normalizationWeight _ _ hν)
    (iSupIndep_normalizationWeight _ _ hν
      (hLR.isInvariant_componentIdeal_localFrame hint hbinv hb0 hJ hbM hu.map_kernelPoint hm))
    (exists_mul_mem_iSup_normalizationWeight _ _ hν) (hcompat_normalizationWeight _ _ hν)

variable (u) in
include hJ hbM hm hval hu in
/-- **The closure frame of step L6** at a point `u` of the link of `A_V` over a maximal non-valuative point `m`: the closure of the kernel point `η` of `u`, with the frame `Z_Ỹ` on a normalization `ν : Ỹ ⟶ Z`, given graded charts of `Ỹ`. The flow `i` of `Z_Ỹ` is induced by the flow `i` of `A_V`. -/
noncomputable def IsStableLogResolution.closureFrame
    (C : GradedChartCover ((hLR.localFrame hint hbinv hb0).normalizationWeight _ hν)
      ((hLR.localFrame hint hbinv hb0).boundary.comap (ν ≫ (componentIdeal {u.kernelPoint}).subschemeι))) :
    (hLR.localFrame hint hbinv hb0).ClosureFrame :=
  have hI := hLR.isInvariant_componentIdeal_localFrame hint hbinv hb0 hJ hbM hu.map_kernelPoint hm
  have hint' : ∀ i, ∃ N, (hLR.localFrame hint hbinv hb0).IsIntegralFlow i N := fun i =>
    haveI := hLR.isIntegral
    (hint i).imp fun _ hN => (hLR.localOpen hint hbinv hb0).isIntegralFlow_restrictOpen
      (isIntegralFlow_blowupFrameOf hint hLR.isStable hLR.isNormalizedBlowup _ hN)
  have hc := closedPoint_componentIdeal_singleton (A := hLR.localFrame hint hbinv hb0) u.kernelPoint
  have htop : ∀ i (F : (hLR.localFrame hint hbinv hb0).X.presheaf.stalk
      ((hLR.localFrame hint hbinv hb0).closedPoint (componentIdeal {u.kernelPoint}))),
      CoeffsIn ⊤ ((hLR.localFrame hint hbinv hb0).flow i (algebraMap _ _ F)) := by
    rw [hc]
    exact hLR.coeffsIn_top_flow_localFrame hint hbinv hb0 hJ hbM hu.map_kernelPoint
  have hmax : ∀ i (F : (hLR.localFrame hint hbinv hb0).X.presheaf.stalk
      ((hLR.localFrame hint hbinv hb0).closedPoint (componentIdeal {u.kernelPoint}))),
      F ∈ IsLocalRing.maximalIdeal _ → CoeffsIn (IsLocalRing.maximalIdeal _)
        ((hLR.localFrame hint hbinv hb0).flow i (algebraMap _ _ F)) := by
    rw [hc]
    exact fun i _ => hLR.coeffsIn_maximalIdeal_flow_localFrame hint hbinv hb0 hJ hbM
      hu.map_kernelPoint hm i
  { ideal := componentIdeal {u.kernelPoint}
    isInvariant := hI
    support_ne_univ := by
      rw [coe_support_componentIdeal_singleton]
      intro h
      refine hval (m.isValuative_of_kernelPoint_eq_genericPoint ?_)
      have := hLR.isIntegral
      have hk : u.kernelPoint = genericPoint (hLR.localFrame hint hbinv hb0).X :=
        (show IsGenericPoint u.kernelPoint ⊤ from h).eq (genericPoint_spec _)
      rw [← hu.map_kernelPoint, hk]
      exact (congrArg g (hLR.localOpen hint hbinv hb0).ι_genericPoint).trans
        (apply_genericPoint_of_preservesGenericPoints hLR.isNormalizedBlowup.preservesGenericPoints)
    meets_boundary := ⟨u.centre, by
      rw [coe_support_componentIdeal_singleton]
      exact specializes_iff_mem_closure.1 u.kernelPoint_specializes,
      centre_mem_boundary_support _ u⟩
    frame := normalizationFrame hν hint' htop hmax (by rw [hc]; exact kernelPoint_notMem_boundary u) hI
      (hLR.regular_off_boundary_closure hint hbinv hb0 hJ hbM hu.map_kernelPoint hν) C
    ν := ν
    isNormalization := hν
    toBase_eq := rfl
    rank_eq := rfl
    weight_stalkMap z _ g hg := stalkMap_mem_normalizationWeight hν z g hg
    boundary_support _ _ hz := (mem_support_comap _ _ _).2 hz
    flowIndex := id
    radius_le _ := le_rfl
    flow_mem i _ hz _ ha hπ _ hs n := (hint' i).choose_spec.coeff_mem_awayOfField hz ha hπ hs n
    flow_map i z hz _ ha hπ ρ hρ s n :=
      coeff_closureFlow_awayOfField hν (htop i) (hmax i) (hint' i).choose_spec z hz ha hπ ρ hρ s n
    flow_dom _ _ hz := hz }

variable (u) in
include hJ hbM hm hval hu in
/-- **The closure frame satisfies the constraints of step L6.** Its flow `i` is the flow induced by the flow `i` of `A_V`, on the inverse image of its domain, with the same radius; its boundary is the inverse image of the boundary of `A_V`; and the domains are the whole of `Ỹ` at its generic point. -/
theorem IsStableLogResolution.l6Constraints_closureFrame
    (C : GradedChartCover ((hLR.localFrame hint hbinv hb0).normalizationWeight _ hν)
      ((hLR.localFrame hint hbinv hb0).boundary.comap (ν ≫ (componentIdeal {u.kernelPoint}).subschemeι))) :
    (hLR.closureFrame hint hbinv hb0 hJ hbM hm hval u hu hν C).L6Constraints where
  hlen := rfl
  flowIndex_eq := rfl
  flowDomain_eq _ := rfl
  radius_eq _ := rfl
  boundary_eq := stalkIdeal_comap (hLR.localFrame hint hbinv hb0).boundary
    (ν ≫ (componentIdeal {u.kernelPoint}).subschemeι)
  genericPoint_inDom _ := trivial

end Closure

end LinkFrame

end Singularity
