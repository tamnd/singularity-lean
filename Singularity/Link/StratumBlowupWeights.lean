/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.StratumBlowupComponents
import Singularity.Link.StratumCellFace
import Singularity.Scheme.BlowupStratumGowardLocal

/-!
# The weights of a point of the link of the blowup of a stratum

Let `(X, π)` be an snc pair, `η` the generic point of a stratum `S` with at least two components of the boundary through it, and `ρ : W ⟶ X` the blowup of `X` along `S`, with exceptional divisor `E = ρ⁻¹(S)` and strict transforms `D'` of the components `D` of the boundary of `X`. This file computes the coordinates of a point `v` of the link of `W`, seen as a point `u = ρ(v)` of the link of `X`, as in the proof of Proposition 7.6.5(3) of Volume 10 (node SG0V100712):
`α_D(u) = α_{D'}(v) + α_E(v)` for `D ∋ η`, and `α_D(u) = α_{D'}(v)` otherwise.

* The pullback `I_D 𝒪_W` lies in `I_{D'}`, and in `I_E` when `D ∋ η`. As `I_{D'} ∩ I_E = I_{D'} I_E` on the snc pair `W`, this gives `α_D(u) ≥ α_{D'}(v) + α_E(v)`.
* The multiplicities of `W` at the centre `y` of `v` are `m_E = ∑_{D ∋ η} m_D` and `m_{D'} = m_D`, read at `ρ y`. So `∑_D m_D (α_{D'}(v) + [D ∋ η] α_E(v)) = ∑_{Z ∋ y} m_Z α_Z(v) = 1 = ∑_D m_D α_D(u)`, and all the inequalities are equalities.

Finally, a point of `E` lies off the strict transform of some component through `η`: near a point `y` of `E` the blowup is a chart `R[(z)/z_j]`, in which the ideal of `S` becomes the ideal of the local equation `z_j` of a component `D_j ∋ η`; if `y` were on `D_j'`, the generic point of `D_j'` would lie on `E`.

## Main results

* `Singularity.IsBlowup.componentWeight_comap`: `α_D(ρ(v)) = α_{D'}(v) + [D ∋ η] α_E(v)`.
* `Singularity.IsBlowup.exists_notMem_strictTransform`: a point of `E` lies off the strict transform of some component through `η`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

section Comap

variable {X Y : Scheme.{u}}

/-- The support of the pullback of the ideal of a set `Z` is the preimage of the closure of `Z`. -/
theorem coe_support_comap_componentIdeal (g : Y ⟶ X) (Z : Set X) :
    (((componentIdeal Z).comap g).support : Set Y) = g.base ⁻¹' closure Z := by
  rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage, componentIdeal,
    Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

/-- If `Z'` lies over `Z`, then the pullback of the ideal of `Z` lies in the ideal of `Z'`. -/
theorem comap_componentIdeal_le (g : Y ⟶ X) {Z : Set X} {Z' : Set Y} (h : Z' ⊆ g.base ⁻¹' Z) :
    (componentIdeal Z).comap g ≤ componentIdeal Z' := by
  refine Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp fun y hy => ?_
  have hy' : y ∈ closure Z' := hy
  rw [← SetLike.mem_coe, coe_support_comap_componentIdeal]
  exact closure_minimal (h.trans (Set.preimage_mono subset_closure))
    (isClosed_closure.preimage g.base.hom.continuous) hy'

/-- The weight of a point of the link along a closed set off its centre is `0`. -/
theorem LinkPoint.componentWeight_eq_zero_of_notMem {π : X.IdealSheafData} (w : LinkPoint X π)
    {Z : Set X} (hZ : IsClosed Z) (hw : w.centre ∉ Z) : w.componentWeight Z = 0 := by
  rw [LinkPoint.componentWeight, idealNorm_componentIdeal_of_notMem _ hZ hw, Real.log_one, neg_zero]

end Comap

variable {X : Scheme.{u}} {π : X.IdealSheafData} [IsLocallyNoetherian X] {W : Scheme.{u}}
  {ρ : W ⟶ X} {η : X}

/-- The blowup of a stratum is onto: the stratum is nowhere dense, as it lies in the support of the invertible ideal `π`. -/
theorem IsBlowup.surjective_of_isStratumPoint (hπ : IsSncPair π) (hη : IsStratumPoint π η)
    (hρ : IsBlowup ρ (componentIdeal {η})) : Function.Surjective ρ.base := by
  obtain ⟨D, hD, hηD⟩ := hη.1
  have hηπ : closure {η} ⊆ (π.support : Set X) :=
    π.support.isClosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr (hD.1.2 hηD))
  have hJ : IsNowhereDense ((componentIdeal {η}).support : Set X) := by
    refine (isNowhereDense_support_of_isInvertibleInverseImage_id hπ.invertible).mono ?_
    rw [componentIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact hηπ
  exact hρ.surjective_of_isNowhereDense hJ

omit [IsLocallyNoetherian X] in
/-- The strict transform `D'` of a component `D` lies over `D`. -/
theorem strictTransform_subset_preimage {D : Set X} (hD : D ∈ boundaryComponents π) :
    closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η}) ⊆ ρ.base ⁻¹' D :=
  closure_minimal Set.sdiff_subset
    ((isClosed_of_mem_boundaryComponents hD).preimage ρ.base.hom.continuous)

/-- The strict transform `D'` of a component `D` of the boundary has a point off `E`. -/
theorem IsBlowup.exists_mem_strictTransform_notMem (hπ : IsSncPair π) (hη : IsStratumPoint π η)
    (hη2 : 2 ≤ (componentsThrough π η).ncard) (hρ : IsBlowup ρ (componentIdeal {η})) {D : Set X}
    (hD : D ∈ boundaryComponents π) :
    ∃ w ∈ closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η}), w ∉ ρ.base ⁻¹' closure {η} := by
  obtain ⟨x, hxD, hx⟩ := Set.not_subset.mp (not_subset_closure_of_mem_boundaryComponents hη2 hD)
  obtain ⟨w, rfl⟩ := hρ.surjective_of_isStratumPoint hπ hη x
  exact ⟨w, subset_closure ⟨hxD, hx⟩, hx⟩

/-- A component `D` of the boundary lies in the closure of the image of its strict transform: `D` is irreducible and meets the complement of the stratum, over which `ρ` is onto. -/
theorem IsBlowup.subset_closure_image_strictTransform (hπ : IsSncPair π) (hη : IsStratumPoint π η)
    (hη2 : 2 ≤ (componentsThrough π η).ncard) (hρ : IsBlowup ρ (componentIdeal {η})) {D : Set X}
    (hD : D ∈ boundaryComponents π) :
    D ⊆ closure (ρ.base '' closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) := by
  obtain ⟨x, hxD, hx⟩ := Set.not_subset.mp (not_subset_closure_of_mem_boundaryComponents hη2 hD)
  refine (subset_closure_inter_of_isPreirreducible_of_isOpen hD.1.1.2 isClosed_closure.isOpen_compl
    ⟨x, hxD, hx⟩).trans (closure_mono fun x' hx' => ?_)
  obtain ⟨w, rfl⟩ := hρ.surjective_of_isStratumPoint hπ hη x'
  exact ⟨w, subset_closure hx', rfl⟩

/-- Distinct components of the boundary have distinct strict transforms. -/
theorem IsBlowup.injOn_strictTransform (hπ : IsSncPair π) (hη : IsStratumPoint π η)
    (hη2 : 2 ≤ (componentsThrough π η).ncard) (hρ : IsBlowup ρ (componentIdeal {η})) :
    Set.InjOn (fun D => closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) (boundaryComponents π) :=
  fun D₁ h₁ D₂ h₂ h => by
    have hsub : D₁ ⊆ D₂ := by
      refine (hρ.subset_closure_image_strictTransform hπ hη hη2 h₁).trans ?_
      refine closure_minimal ?_ (isClosed_of_mem_boundaryComponents h₂)
      rintro _ ⟨w, hw, rfl⟩
      have h' : closure (ρ.base ⁻¹' D₁ \ ρ.base ⁻¹' closure {η}) =
          closure (ρ.base ⁻¹' D₂ \ ρ.base ⁻¹' closure {η}) := h
      exact strictTransform_subset_preimage h₂ (h' ▸ hw)
    exact (show Maximal (fun Z : Set X => IsIrreducible Z ∧ Z ⊆ π.support) D₁ from h₁).eq_of_subset
      h₂.1 hsub

/-- The strict transform of a component of the boundary of `X` is a component of the boundary of `W`. -/
theorem IsBlowup.strictTransform_mem_boundaryComponents (hπ : IsSncPair π)
    (hη : IsStratumPoint π η) (hη2 : 2 ≤ (componentsThrough π η).ncard)
    (hρ : IsBlowup ρ (componentIdeal {η})) {D : Set X} (hD : D ∈ boundaryComponents π) :
    closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η}) ∈ boundaryComponents (π.comap ρ) := by
  rw [hρ.boundaryComponents_comap hπ hη hη2]
  exact Set.mem_insert_of_mem _ ⟨D, hD, rfl⟩

/-- **The multiplicity of `E`.** At every point `y` of `E`, `m_E = ∑_{D ∋ η} m_D`, read at `ρ y`. -/
theorem IsBlowup.boundaryMultiplicity_exceptional (hπ : IsSncPair π) (hη : IsStratumPoint π η)
    (hρ : IsBlowup ρ (componentIdeal {η})) {y : W} (hy : y ∈ ρ.base ⁻¹' closure {η}) :
    boundaryMultiplicity (π.comap ρ) y (ρ.base ⁻¹' closure {η}) =
      ∑ᶠ D ∈ componentsThrough π η, boundaryMultiplicity π (ρ.base y) D := by
  have := hρ.locallyNoetherian
  have hπW := hρ.isSncPair_comap_of_isStratumPoint hπ hη
  have hE := hρ.preimage_closure_mem_boundaryComponents hπ hη
  have hcl : IsClosed (ρ.base ⁻¹' closure {η}) := isClosed_closure.preimage ρ.base.hom.continuous
  have hξ : IsGenericPoint hE.1.1.genericPoint (ρ.base ⁻¹' closure {η}) := by
    have := hE.1.1.isGenericPoint_genericPoint_closure
    rwa [hcl.closure_eq] at this
  rw [← boundaryMultiplicity_eq_of_specializes hπW (hξ.specializes hy) ⟨hE, hξ.mem⟩,
    hρ.boundaryMultiplicity_preimage_closure hπ hη hξ]
  exact finsum_mem_congr rfl fun D hD =>
    boundaryMultiplicity_eq_of_specializes hπ (specializes_iff_mem_closure.mpr hy) hD

/-- **The multiplicity of a strict transform.** At every point `y` of the strict transform `D'` of a component `D`, `m_{D'} = m_D`, read at `ρ y`. -/
theorem IsBlowup.boundaryMultiplicity_strictTransform (hπ : IsSncPair π) (hη : IsStratumPoint π η)
    (hη2 : 2 ≤ (componentsThrough π η).ncard) (hρ : IsBlowup ρ (componentIdeal {η})) {D : Set X}
    (hD : D ∈ boundaryComponents π) {y : W}
    (hy : y ∈ closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) :
    boundaryMultiplicity (π.comap ρ) y (closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) =
      boundaryMultiplicity π (ρ.base y) D := by
  have := hρ.locallyNoetherian
  have hπW := hρ.isSncPair_comap_of_isStratumPoint hπ hη
  have hsD := hρ.strictTransform_mem_boundaryComponents hπ hη hη2 hD
  have hξ : IsGenericPoint hsD.1.1.genericPoint
      (closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) := by
    have := hsD.1.1.isGenericPoint_genericPoint_closure
    rwa [isClosed_closure.closure_eq] at this
  rw [← boundaryMultiplicity_eq_of_specializes hπW (hξ.specializes hy) ⟨hsD, hξ.mem⟩,
    (hρ.stratumBlowup_part_one hπ hη hη2).2.2.2.2 D hD _ hξ]
  exact boundaryMultiplicity_eq_of_specializes hπ
    ((hξ.specializes hy).map ρ.base.hom.continuous) ⟨hD, strictTransform_subset_preimage hD hξ.mem⟩

/-- The pullback of the ideal of a component `D` lies in the ideal of its strict transform `D'`, and in the ideal of `E` when `D ∋ η`; as `I_{D'} ∩ I_E = I_{D'} I_E`, this gives `α_D(ρ(v)) ≥ α_{D'}(v) + [D ∋ η] α_E(v)`. -/
theorem IsBlowup.componentWeight_comap_ge (hπ : IsSncPair π) (hη : IsStratumPoint π η)
    (hη2 : 2 ≤ (componentsThrough π η).ncard) (hρ : IsBlowup ρ (componentIdeal {η}))
    (v : LinkPoint W (π.comap ρ)) {D : Set X} (hD : D ∈ boundaryComponents π) :
    v.componentWeight (closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) +
        (componentsThrough π η).indicator
          (fun _ => v.componentWeight (ρ.base ⁻¹' closure {η})) D ≤
      (LinkPoint.comap ρ v).componentWeight D := by
  have := hρ.locallyNoetherian
  have hπW := hρ.isSncPair_comap_of_isStratumPoint hπ hη
  have hE := hρ.preimage_closure_mem_boundaryComponents hπ hη
  have hsD := hρ.strictTransform_mem_boundaryComponents hπ hη hη2 hD
  have h1 : (componentIdeal D).comap ρ ≤
      componentIdeal (closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) :=
    comap_componentIdeal_le ρ (strictTransform_subset_preimage hD)
  have hc := LinkPoint.idealNorm_componentIdeal_pos hπ (LinkPoint.comap ρ v) hD
  have ha := LinkPoint.idealNorm_componentIdeal_pos hπW v hsD
  have hb := LinkPoint.idealNorm_componentIdeal_pos hπW v hE
  simp only [LinkPoint.componentWeight]
  by_cases hDη : D ∈ componentsThrough π η
  · rw [Set.indicator_of_mem hDη]
    have h2 : (componentIdeal D).comap ρ ≤ componentIdeal (ρ.base ⁻¹' closure {η}) :=
      comap_componentIdeal_le ρ (Set.preimage_mono (closure_minimal
        (Set.singleton_subset_iff.mpr hDη.2) (isClosed_of_mem_boundaryComponents hD)))
    have hle : (LinkPoint.comap ρ v).idealNorm (componentIdeal D) ≤
        v.idealNorm (componentIdeal (closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η}))) *
          v.idealNorm (componentIdeal (ρ.base ⁻¹' closure {η})) := by
      rw [LinkPoint.idealNorm_comap, ← BethPoint.idealNorm_mul]
      simp only [BethPoint.idealNorm, BethPoint.norm, stalkIdeal_mul]
      exact seminormIdeal_mono v.le_one
        ((le_inf (stalkIdeal_mono h1 _) (stalkIdeal_mono h2 _)).trans
        (stalkIdeal_componentIdeal_inf_le_mul hπW hsD hE
          (fun h => (hρ.exists_mem_strictTransform_notMem hπ hη hη2 hD).elim
            fun w hw => hw.2 (h ▸ hw.1)) _))
    rw [← neg_add, neg_le_neg_iff, ← Real.log_mul ha.ne' hb.ne']
    exact Real.log_le_log hc hle
  · rw [Set.indicator_of_notMem hDη, add_zero, neg_le_neg_iff]
    refine Real.log_le_log hc ?_
    rw [LinkPoint.idealNorm_comap]
    exact v.toBethPoint.idealNorm_mono h1

/-- **The weights of a point of the link of the blowup of a stratum** (Proposition 7.6.5(3) of Volume 10). Let `v` be a point of the link of `W`, and `u = ρ(v)` the corresponding point of the link of `X`. For every component `D` of the boundary of `X`, with strict transform `D'`, `α_D(u) = α_{D'}(v) + α_E(v)` if `D ∋ η`, and `α_D(u) = α_{D'}(v)` otherwise.

With `y` the centre of `v`, the inequalities `α_D(u) ≥ α_{D'}(v) + [D ∋ η] α_E(v)` become equalities after summing them with the weights `m_D(ρ y) ≥ 1` over the components through `ρ y`: both sides sum to `1`, since `m_E(y) = ∑_{D ∋ η} m_D(ρ y)` and `m_{D'}(y) = m_D(ρ y)`. Off the centre all the weights are `0`. -/
theorem IsBlowup.componentWeight_comap (hπ : IsSncPair π) (hη : IsStratumPoint π η)
    (hη2 : 2 ≤ (componentsThrough π η).ncard) (hρ : IsBlowup ρ (componentIdeal {η}))
    (v : LinkPoint W (π.comap ρ)) {D : Set X} (hD : D ∈ boundaryComponents π) :
    (LinkPoint.comap ρ v).componentWeight D =
      v.componentWeight (closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) +
        (componentsThrough π η).indicator
          (fun _ => v.componentWeight (ρ.base ⁻¹' closure {η})) D := by
  classical
  have := hρ.locallyNoetherian
  have hπW := hρ.isSncPair_comap_of_isStratumPoint hπ hη
  have hE := hρ.preimage_closure_mem_boundaryComponents hπ hη
  have hsW : ∀ D ∈ boundaryComponents π,
      closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η}) ∈ boundaryComponents (π.comap ρ) :=
    fun D hD => hρ.strictTransform_mem_boundaryComponents hπ hη hη2 hD
  have hsub : ∀ D ∈ boundaryComponents π,
      closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η}) ⊆ ρ.base ⁻¹' D := fun D hD =>
    strictTransform_subset_preimage hD
  have hzW : ∀ Z ∈ boundaryComponents (π.comap ρ), v.centre ∉ Z → v.componentWeight Z = 0 :=
    fun Z hZ hyZ => v.componentWeight_eq_zero_of_notMem (isClosed_of_mem_boundaryComponents hZ) hyZ
  -- local equations at the centre `y` of `v` and at `ρ y`
  obtain ⟨Tx, zx, hzx⟩ := hπ.exists_isLocalEquations (ρ.base v.centre)
  obtain ⟨Ty, zy, hzy⟩ := hπW.exists_isLocalEquations v.centre
  have hTx : ∀ D, D ∈ Tx ↔ D ∈ componentsThrough π (ρ.base v.centre) := fun D => by
    rw [← Finset.mem_coe, hzx.1]
  have hTy : ∀ Z, Z ∈ Ty ↔ Z ∈ componentsThrough (π.comap ρ) v.centre := fun Z => by
    rw [← Finset.mem_coe, hzy.1]
  -- `∑_{Z ∋ y} m_Z α_Z(v) = 1` and `∑_{D ∋ ρ y} m_D α_D(u) = 1`
  have h1 : ∑ Z ∈ Ty, (boundaryMultiplicity (π.comap ρ) v.centre Z : ℝ) * v.componentWeight Z =
      1 :=
    (Finset.sum_coe_sort Ty fun Z =>
      (boundaryMultiplicity (π.comap ρ) v.centre Z : ℝ) * v.componentWeight Z).symm.trans
      (LinkPoint.componentWeight_mem_stratumSimplex hπW v hzy).2.2
  have h2 : ∑ D ∈ Tx, (boundaryMultiplicity π (ρ.base v.centre) D : ℝ) *
      (LinkPoint.comap ρ v).componentWeight D = 1 :=
    (Finset.sum_coe_sort Tx fun D => (boundaryMultiplicity π (ρ.base v.centre) D : ℝ) *
      (LinkPoint.comap ρ v).componentWeight D).symm.trans
      (LinkPoint.componentWeight_mem_stratumSimplex hπ (LinkPoint.comap ρ v) hzx).2.2
  -- the components through `y` are `E` and strict transforms of components through `ρ y`
  have hTyE : Ty ⊆ insert (ρ.base ⁻¹' closure {η})
      (Tx.image fun D => closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) := fun Z hZ => by
    obtain ⟨hZW, hyZ⟩ := (hTy Z).mp hZ
    rw [hρ.boundaryComponents_comap hπ hη hη2] at hZW
    rcases hZW with rfl | ⟨D, hD, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ((hTx D).mpr ⟨hD, hsub D hD hyZ⟩))
  have hEnot : (ρ.base ⁻¹' closure {η}) ∉
      Tx.image fun D => closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η}) := fun h => by
    obtain ⟨D, hD, hDE⟩ := Finset.mem_image.mp h
    obtain ⟨w, hw, hwE⟩ := hρ.exists_mem_strictTransform_notMem hπ hη hη2 ((hTx D).mp hD).1
    exact hwE (hDE ▸ hw)
  have hsum : ∑ Z ∈ insert (ρ.base ⁻¹' closure {η})
      (Tx.image fun D => closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})),
      (boundaryMultiplicity (π.comap ρ) v.centre Z : ℝ) * v.componentWeight Z = 1 := by
    rw [← h1]
    refine (Finset.sum_subset hTyE fun Z hZ hZy => ?_).symm
    have hZW : Z ∈ boundaryComponents (π.comap ρ) := by
      rcases Finset.mem_insert.mp hZ with rfl | hZ
      · exact hE
      · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hZ
        exact hsW D ((hTx D).mp hD).1
    rw [hzW Z hZW fun hyZ => hZy ((hTy Z).mpr ⟨hZW, hyZ⟩), mul_zero]
  rw [Finset.sum_insert hEnot, Finset.sum_image fun D₁ h₁ D₂ h₂ h =>
    hρ.injOn_strictTransform hπ hη hη2 ((hTx D₁).mp h₁).1 ((hTx D₂).mp h₂).1 h] at hsum
  -- the term of `E`
  have hEterm : (boundaryMultiplicity (π.comap ρ) v.centre (ρ.base ⁻¹' closure {η}) : ℝ) *
      v.componentWeight (ρ.base ⁻¹' closure {η}) =
      ∑ D ∈ Tx, (boundaryMultiplicity π (ρ.base v.centre) D : ℝ) *
        (componentsThrough π η).indicator
          (fun _ => v.componentWeight (ρ.base ⁻¹' closure {η})) D := by
    by_cases hyE : v.centre ∈ ρ.base ⁻¹' closure {η}
    · have hcT : (↑(Tx.filter (· ∈ componentsThrough π η)) : Set (Set X)) =
          componentsThrough π η := by
        ext D
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨(hTx D).mpr ⟨h.1,
          closure_minimal (Set.singleton_subset_iff.mpr h.2)
            (isClosed_of_mem_boundaryComponents h.1) hyE⟩, h⟩⟩
      have hfin : ∑ᶠ D ∈ componentsThrough π η, boundaryMultiplicity π (ρ.base v.centre) D =
          ∑ D ∈ Tx.filter (· ∈ componentsThrough π η),
            boundaryMultiplicity π (ρ.base v.centre) D := by
        rw [← finsum_mem_coe_finset, hcT]
      rw [hρ.boundaryMultiplicity_exceptional hπ hη hyE, hfin, Nat.cast_sum, Finset.sum_mul,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun D _ => ?_
      by_cases hDη : D ∈ componentsThrough π η
      · simp [Set.indicator, hDη]
      · simp [Set.indicator, hDη]
    · have hc0 : v.componentWeight (ρ.base ⁻¹' closure {η}) = 0 := hzW _ hE hyE
      rw [hc0, mul_zero]
      refine (Finset.sum_eq_zero fun D _ => ?_).symm
      by_cases hDη : D ∈ componentsThrough π η
      · rw [Set.indicator_of_mem hDη, mul_zero]
      · rw [Set.indicator_of_notMem hDη, mul_zero]
  -- the terms of the strict transforms
  have hDterm : ∀ D ∈ Tx, (boundaryMultiplicity (π.comap ρ) v.centre
      (closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) : ℝ) *
      v.componentWeight (closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) =
        (boundaryMultiplicity π (ρ.base v.centre) D : ℝ) *
          v.componentWeight (closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) := fun D hD => by
    by_cases hyD : v.centre ∈ closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})
    · rw [hρ.boundaryMultiplicity_strictTransform hπ hη hη2 ((hTx D).mp hD).1 hyD]
    · rw [hzW _ (hsW D ((hTx D).mp hD).1) hyD, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl hDterm, hEterm] at hsum
  have h3 : ∑ D ∈ Tx, (boundaryMultiplicity π (ρ.base v.centre) D : ℝ) *
      (v.componentWeight (closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) +
        (componentsThrough π η).indicator
          (fun _ => v.componentWeight (ρ.base ⁻¹' closure {η})) D) = 1 := by
    rw [← hsum, add_comm]
    simp only [mul_add, Finset.sum_add_distrib]
  -- all the inequalities are equalities
  have hzero : ∑ D ∈ Tx, (boundaryMultiplicity π (ρ.base v.centre) D : ℝ) *
      ((LinkPoint.comap ρ v).componentWeight D -
        (v.componentWeight (closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) +
          (componentsThrough π η).indicator
            (fun _ => v.componentWeight (ρ.base ⁻¹' closure {η})) D)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [h2, h3, sub_self]
  by_cases hDx : D ∈ Tx
  · have h := (Finset.sum_eq_zero_iff_of_nonneg fun D' hD' => mul_nonneg (Nat.cast_nonneg _)
      (sub_nonneg.mpr (hρ.componentWeight_comap_ge hπ hη hη2 v ((hTx D').mp hD').1))).mp
      hzero D hDx
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h (Nat.cast_ne_zero.mpr
        (Nat.one_le_iff_ne_zero.mp (hzx.one_le_boundaryMultiplicity hπ ⟨D, hDx⟩)))
    · exact sub_eq_zero.mp h
  · -- off the centre all the weights are `0`
    have hyD : ρ.base v.centre ∉ D := fun h => hDx ((hTx D).mpr ⟨hD, h⟩)
    rw [(LinkPoint.comap ρ v).componentWeight_eq_zero_of_notMem
      (isClosed_of_mem_boundaryComponents hD) hyD,
      hzW _ (hsW D hD) fun h => hyD (hsub D hD h), zero_add]
    by_cases hDη : D ∈ componentsThrough π η
    · rw [Set.indicator_of_mem hDη, hzW _ hE fun hyE => hyD (closure_minimal
        (Set.singleton_subset_iff.mpr hDη.2) (isClosed_of_mem_boundaryComponents hD) hyE)]
    · rw [Set.indicator_of_notMem hDη]

/-- **A point of `E` lies off the strict transform of a component through `η`** (Proposition 7.6.5(3) of Volume 10). Near a point `y` of `E`, the blowup is a localization of a chart `R[(z)/z_j]`, where the `z_i` are the local equations of the components `D_i ∋ η` at `ρ y`. There the ideal of `S` becomes `(z_j) 𝒪_{W,y}`, which is the stalk of `I_{D_j} 𝒪_W`. If `y` lay on the strict transform `D_j'`, the generic point `ξ` of `D_j'` would lie on `ρ⁻¹(D_j)`, so the stalk of `I_S 𝒪_W` at `ξ` would be a proper ideal, and `ξ` would lie on `E`. But `D_j'` has points off the closed set `E`. -/
theorem IsBlowup.exists_notMem_strictTransform (hπ : IsSncPair π) (hη : IsStratumPoint π η)
    (hη2 : 2 ≤ (componentsThrough π η).ncard) (hρ : IsBlowup ρ (componentIdeal {η})) {y : W}
    (hy : y ∈ ρ.base ⁻¹' closure {η}) :
    ∃ D ∈ componentsThrough π η, y ∉ closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η}) := by
  classical
  have := hρ.locallyNoetherian
  obtain ⟨Tx, zx, hzx⟩ := hπ.exists_isLocalEquations (ρ y)
  obtain ⟨-, -, σ, -, -, hassoc, -, hS⟩ := hzx.stalkIdeal_componentIdeal_of_isStratumPoint hπ hη hy
  set z : {i : Tx | η ∈ i.1} → X.presheaf.stalk (ρ y) := fun i => σ i.1
  have hJ : stalkIdeal (componentIdeal {η}) (ρ y) = Ideal.span (Set.range z) := by
    rw [hS, Set.image_eq_range]
  obtain ⟨j, Q, _, φ, -, -, hφ⟩ := hρ.exists_isLocalization_stalkMap y z hJ
  have hD : j.1.1 ∈ componentsThrough π η := ⟨(hzx.mem_componentsThrough j.1).1, j.2⟩
  refine ⟨j.1.1, hD, fun hyD => ?_⟩
  -- the stalk at `y` of `I_S 𝒪_W` lies in the stalk of `I_{D_j} 𝒪_W`
  have hle : stalkIdeal ((componentIdeal {η}).comap ρ) y ≤
      stalkIdeal ((componentIdeal j.1.1).comap ρ) y := by
    rw [stalkIdeal_comap, stalkIdeal_comap, pullbackIdealAt, pullbackIdealAt, hJ, hzx.2 j.1]
    have e : (Ideal.span (Set.range z)).map (ρ.stalkMap y).hom =
        Ideal.span {(ρ.stalkMap y).hom (z j)} := by
      rw [← hφ, ← Ideal.map_map, map_idealChart_eq_span (Ideal.subset_span (Set.mem_range_self j)),
        Ideal.map_span, Set.image_singleton, RingHom.comp_apply]
    rw [e, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_span_singleton]
    exact map_dvd _ (hassoc j.1).dvd
  -- the generic point of `D_j'` would lie on `E`
  have hsD := hρ.strictTransform_mem_boundaryComponents hπ hη hη2 hD.1
  have hξ : IsGenericPoint hsD.1.1.genericPoint
      (closure (ρ.base ⁻¹' j.1.1 \ ρ.base ⁻¹' closure {η})) := by
    have := hsD.1.1.isGenericPoint_genericPoint_closure
    rwa [isClosed_closure.closure_eq] at this
  have hξy := hξ.specializes hyD
  have hleξ : stalkIdeal ((componentIdeal {η}).comap ρ) hsD.1.1.genericPoint ≤
      stalkIdeal ((componentIdeal j.1.1).comap ρ) hsD.1.1.genericPoint := by
    rw [stalkIdeal_eq_map_stalkSpecializes _ hξy, stalkIdeal_eq_map_stalkSpecializes _ hξy]
    exact Ideal.map_mono hle
  have hDξ : hsD.1.1.genericPoint ∈ ((componentIdeal j.1.1).comap ρ).support := by
    rw [← SetLike.mem_coe, coe_support_comap_componentIdeal]
    exact Set.preimage_mono subset_closure (strictTransform_subset_preimage hD.1 hξ.mem)
  have hEξ := stalkIdeal_ne_top_iff.mp (ne_top_of_le_ne_top (stalkIdeal_ne_top_iff.mpr hDξ) hleξ)
  rw [← SetLike.mem_coe, coe_support_comap_componentIdeal] at hEξ
  obtain ⟨w, hw, hwE⟩ := hρ.exists_mem_strictTransform_notMem hπ hη hη2 hD.1
  rw [← hξ.def] at hw
  exact hwE (closure_minimal (Set.singleton_subset_iff.mpr hEξ)
    (isClosed_closure.preimage ρ.base.hom.continuous) hw)

end Singularity
