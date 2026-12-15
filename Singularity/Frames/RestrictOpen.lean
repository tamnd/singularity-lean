/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ChainConditionsOpen
import Singularity.Frames.StableDescent
import Singularity.Link.Restrict
import Singularity.Scheme.Reduction

/-!
# Restriction of a link frame to a torus stable open set

For Statement P (node SG0V10110G), item PC.9c, step 3. Let `A = (X, π, c)` be a link frame and `W` a torus stable open set of `X`: a nonempty open set `U` with, around each of its points, an affine open set inside `U` whose ring of sections is graded and on which every invariant ideal sheaf of `A` has graded sections. The restriction `A|W` is the frame on the open subscheme `U` with the boundary `π 𝒪_U`, the grading and the chain of `A` carried along the isomorphism `e : K(X) ≅ K(U)` of function fields, and the same radii.

## The proof

The open subscheme `U` is a variety, integral since it is a nonempty open set of an integral scheme, and its local rings are those of `X` (`Scheme.Opens.stalkIso`). So the local conditions on `X` and on `π` carry over to `U` and `π 𝒪_U`. The torus stable affine open set of `A|W` at `z` is the chart of `W` at `z`. It lies in `U`, so its ring of sections is that of `X`, and the map to `K(U)` is the map to `K(X)` followed by `e`. Hence the sections of `𝒪` and of every invariant ideal on it are graded for the carried weights. A point of the link of `A|W` restricts to a point of the link of `A` with the same values (`LinkPoint.comap`), and condition (C3) of `A` there gives condition (C3) of `A|W`.

## Main definitions

* `LinkFrame.StableOpen A`: a torus stable open set of `A`.
* `LinkFrame.StableOpen.fieldEquiv W`: the isomorphism `K(X) ≅ K(U)` of function fields.
* `LinkFrame.restrictOpen A W`: the restriction `A|W`.

## Main results

* `LinkFrame.chainConditions_restrictOpen`: `A|W` has the chain conditions if `A` has them.
* `LinkFrame.n_restrictOpen`, `LinkFrame.j_restrictOpen`: `n(A|W) = n(A)` and `j(A|W) = j(A)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory PowerSeries

universe u

namespace Singularity

/-- A graded additive subgroup stays graded when it and the weights are carried along an additive isomorphism. -/
theorem IsGradedBy.map {Λ K L : Type*} [AddCommGroup K] [AddCommGroup L]
    {weight : Λ → AddSubgroup K} {S : AddSubgroup K} (h : IsGradedBy weight S) (f : K ≃+ L) :
    IsGradedBy (fun ℓ => (weight ℓ).map f.toAddMonoidHom) (S.map f.toAddMonoidHom) := by
  unfold IsGradedBy at h ⊢
  conv_lhs => rw [h]
  rw [AddSubgroup.map_iSup]
  exact iSup_congr fun ℓ => AddSubgroup.map_inf _ _ _ f.injective

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k)

/-- A torus stable open set of `A`: a nonempty open set `U` with, around each of its points `x`, an affine open set inside `U` whose ring of sections is graded and on which every invariant ideal sheaf of `A` has graded sections. -/
structure StableOpen where
  /-- The open set. -/
  U : A.X.Opens
  nonempty : (U : Set A.X).Nonempty
  /-- The torus stable affine chart around a point of `U`. -/
  chart : ∀ x ∈ U, A.X.affineOpens
  chart_le : ∀ x hx, (chart x hx : A.X.Opens) ≤ U
  mem_chart : ∀ x hx, x ∈ (chart x hx : A.X.Opens)
  graded : ∀ x hx, IsGradedBy A.weight
    (sectionsToFunctionField (chart x hx : A.X.Opens) x (mem_chart x hx)).range.toAddSubgroup
  graded_of_isInvariant : ∀ J : A.X.IdealSheafData, A.IsInvariant J → ∀ x hx,
    IsGradedBy A.weight ((J.ideal (chart x hx)).toAddSubgroup.map
      (sectionsToFunctionField (chart x hx : A.X.Opens) x (mem_chart x hx)).toAddMonoidHom)

namespace StableOpen

variable {A} (W : A.StableOpen)

instance nonempty_toScheme : Nonempty W.U.toScheme :=
  (Scheme.Opens.nonempty_iff W.U).2 W.nonempty

instance isIntegral_toScheme : IsIntegral W.U.toScheme :=
  isIntegral_of_isOpenImmersion W.U.ι

/-- The inclusion of `U` maps the generic point of `U` to the generic point of `X`. -/
theorem ι_genericPoint : W.U.ι (genericPoint W.U.toScheme) = genericPoint A.X :=
  genericPoint_eq_of_isOpenImmersion W.U.ι

/-- The isomorphism `e : K(X) ≅ K(U)` of function fields. -/
noncomputable def fieldEquiv : A.X.functionField ≃+* W.U.toScheme.functionField :=
  RingEquiv.ofBijective (functionFieldMap W.ι_genericPoint) (bijective_functionFieldMap _)

/-- The isomorphism of function fields extends the maps of local rings. -/
theorem fieldEquiv_comp_algebraMap (z : W.U.toScheme) :
    (W.fieldEquiv : A.X.functionField →+* W.U.toScheme.functionField).comp
        (algebraMap (A.X.presheaf.stalk (W.U.ι z)) A.X.functionField) =
      (algebraMap (W.U.toScheme.presheaf.stalk z) _).comp (W.U.ι.stalkMap z).hom :=
  functionFieldMap_comp_algebraMap W.ι_genericPoint z

/-- The isomorphism of function fields extends the maps of local rings, elementwise. -/
theorem fieldEquiv_algebraMap (z : W.U.toScheme) (f : A.X.presheaf.stalk (W.U.ι z)) :
    W.fieldEquiv (algebraMap _ _ f) = algebraMap _ _ ((W.U.ι.stalkMap z).hom f) :=
  functionFieldMap_algebraMap W.ι_genericPoint z f

/-- The isomorphism of function fields is compatible with the maps from `k`. -/
theorem fieldEquiv_toFunctionField (c : k) :
    W.fieldEquiv (toFunctionField A.toBase c) = toFunctionField (W.U.ι ≫ A.toBase) c := by
  have h : ∀ (hx : genericPoint A.X ∈ (⊤ : A.X.Opens))
      (hy : genericPoint W.U.toScheme ∈ W.U.ι ⁻¹ᵁ (⊤ : A.X.Opens)),
      A.X.presheaf.germ ⊤ (genericPoint A.X) hx ≫
        A.X.presheaf.stalkSpecializes (specializes_of_eq W.ι_genericPoint) ≫
          W.U.ι.stalkMap (genericPoint W.U.toScheme) =
        W.U.ι.app ⊤ ≫ W.U.toScheme.presheaf.germ (W.U.ι ⁻¹ᵁ ⊤) (genericPoint W.U.toScheme) hy := by
    intro hx hy
    rw [TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]
  simp only [fieldEquiv, RingEquiv.ofBijective_apply, functionFieldMap, toFunctionField,
    Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
  exact ConcreteCategory.congr_hom (h trivial trivial) _

/-- On an open set `V ⊆ U`, the sections of `U` are the sections of `X`. -/
theorem surjective_app {V : A.X.Opens} (hV : V ≤ W.U) : Function.Surjective (W.U.ι.app V).hom := by
  have := Scheme.Hom.isIso_app W.U.ι V (by rwa [Scheme.Opens.opensRange_ι])
  exact (ConcreteCategory.bijective_of_isIso (W.U.ι.app V)).2

/-- The map from the sections of `U` on `V` to `K(U)` is the map from the sections of `X` to `K(X)` followed by `e`. -/
theorem sectionsToFunctionField_comp_app {V : A.X.Opens} (z : W.U.toScheme) (hz : W.U.ι z ∈ V) :
    (sectionsToFunctionField (W.U.ι ⁻¹ᵁ V) z hz).comp (W.U.ι.app V).hom =
      (W.fieldEquiv : A.X.functionField →+* _).comp (sectionsToFunctionField V (W.U.ι z) hz) := by
  ext s
  simp only [sectionsToFunctionField, RingHom.comp_apply, RingHom.coe_coe]
  rw [← Scheme.Hom.germ_stalkMap_apply, fieldEquiv_algebraMap]

/-- On an open set `V ⊆ U`, the image of the sections of `U` in `K(U)` is the image under `e` of the image of the sections of `X` in `K(X)`. -/
theorem range_sectionsToFunctionField {V : A.X.Opens} (hV : V ≤ W.U) {V' : W.U.toScheme.Opens}
    (hV' : V' = W.U.ι ⁻¹ᵁ V) (z : W.U.toScheme) (hz : W.U.ι z ∈ V) (hz' : z ∈ V') :
    (sectionsToFunctionField V' z hz').range.toAddSubgroup =
      (sectionsToFunctionField V (W.U.ι z) hz).range.toAddSubgroup.map
        W.fieldEquiv.toAddEquiv.toAddMonoidHom := by
  subst hV'
  have h := W.sectionsToFunctionField_comp_app z hz
  ext y
  simp only [Subring.mem_toAddSubgroup, RingHom.mem_range, AddSubgroup.mem_map,
    Subring.mem_toAddSubgroup, RingHom.mem_range]
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨t, rfl⟩ := W.surjective_app hV s
    exact ⟨_, ⟨t, rfl⟩, (RingHom.congr_fun h t).symm⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨_, RingHom.congr_fun h t⟩

/-- On an affine open set `V ⊆ U`, the image in `K(U)` of the sections of `J 𝒪_U` is the image under `e` of the image in `K(X)` of the sections of `J`. -/
theorem map_ideal_comap (J : A.X.IdealSheafData) (V : A.X.affineOpens) (hV : (V : A.X.Opens) ≤ W.U)
    (V' : W.U.toScheme.affineOpens) (hV' : (V' : W.U.toScheme.Opens) = W.U.ι ⁻¹ᵁ (V : A.X.Opens))
    (z : W.U.toScheme) (hz : W.U.ι z ∈ (V : A.X.Opens)) (hz' : z ∈ (V' : W.U.toScheme.Opens)) :
    ((J.comap W.U.ι).ideal V').toAddSubgroup.map
        (sectionsToFunctionField (V' : W.U.toScheme.Opens) z hz').toAddMonoidHom =
      ((J.ideal V).toAddSubgroup.map
        (sectionsToFunctionField (V : A.X.Opens) (W.U.ι z) hz).toAddMonoidHom).map
          W.fieldEquiv.toAddEquiv.toAddMonoidHom := by
  obtain ⟨V', hV'a⟩ := V'
  simp only at hV' hz'
  subst hV'
  have h := W.sectionsToFunctionField_comp_app z hz
  rw [ideal_comap J W.U.ι V ⟨_, hV'a⟩ le_rfl, ← Scheme.Hom.app_eq_appLE]
  ext y
  simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨t, ht, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (W.surjective_app hV)).1 hs
    exact ⟨_, ⟨t, ht, rfl⟩, (RingHom.congr_fun h t).symm⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨_, Ideal.mem_map_of_mem _ ht, RingHom.congr_fun h t⟩

/-- The open subscheme `U` is a variety over `k`. -/
theorem isVariety : IsVariety W.U.toScheme (W.U.ι ≫ A.toBase) := by
  have := Reduction.isNoetherian_of_isVariety A.toBase
  have := IsVariety.reduced (f := A.toBase)
  have := IsVariety.finiteType (f := A.toBase)
  have := IsVariety.quasiCompact (f := A.toBase)
  have := IsVariety.separated (f := A.toBase)
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- The boundary `π 𝒪_U` is invertible. -/
theorem boundary_invertible (z : W.U.toScheme) :
    ∃ a ∈ nonZeroDivisors (W.U.toScheme.presheaf.stalk z),
      stalkIdeal (A.boundary.comap W.U.ι) z = Ideal.span {a} := by
  obtain ⟨a, ha, h⟩ := A.boundary_invertible (W.U.ι z)
  refine ⟨(W.U.ι.stalkMap z).hom a, mem_nonZeroDivisors_of_ne_zero fun h0 =>
    nonZeroDivisors.ne_zero ha ?_, ?_⟩
  · exact (ConcreteCategory.bijective_of_isIso (W.U.ι.stalkMap z)).1 (h0.trans (map_zero _).symm)
  · rw [stalkIdeal_comap, pullbackIdealAt, h, Ideal.map_span, Set.image_singleton]

/-- A point of `U` lies in `U`. -/
theorem ι_mem (z : W.U.toScheme) : W.U.ι z ∈ W.U :=
  z.2

/-- The torus stable affine chart of the restriction at `z`: the chart of `W` at `z`. -/
noncomputable def chartRestrict (z : W.U.toScheme) : W.U.toScheme.affineOpens :=
  ⟨W.U.ι ⁻¹ᵁ (W.chart (W.U.ι z) (W.ι_mem z) : A.X.Opens),
    (W.chart _ _).2.preimage_of_isOpenImmersion W.U.ι
      (by rw [Scheme.Opens.opensRange_ι]; exact W.chart_le _ _)⟩

theorem mem_chartRestrict (z : W.U.toScheme) : z ∈ (W.chartRestrict z : W.U.toScheme.Opens) :=
  W.mem_chart _ _

/-- The sections of `U` on the chart of the restriction at `z` are graded for the carried weights. -/
theorem graded_chartRestrict (z : W.U.toScheme) :
    IsGradedBy (fun ℓ => (A.weight ℓ).map W.fieldEquiv.toAddEquiv.toAddMonoidHom)
      (sectionsToFunctionField (W.chartRestrict z : W.U.toScheme.Opens) z
        (W.mem_chartRestrict z)).range.toAddSubgroup := by
  rw [W.range_sectionsToFunctionField (W.chart_le _ (W.ι_mem z))
    (V' := (W.chartRestrict z : W.U.toScheme.Opens)) rfl z (W.mem_chart _ _)]
  exact (W.graded _ _).map _

/-- The sections of `π 𝒪_U` on the chart of the restriction at `z` are graded for the carried weights. -/
theorem boundary_graded_chartRestrict (z : W.U.toScheme) :
    IsGradedBy (fun ℓ => (A.weight ℓ).map W.fieldEquiv.toAddEquiv.toAddMonoidHom)
      (((A.boundary.comap W.U.ι).ideal (W.chartRestrict z)).toAddSubgroup.map
        (sectionsToFunctionField (W.chartRestrict z : W.U.toScheme.Opens) z
          (W.mem_chartRestrict z)).toAddMonoidHom) := by
  rw [W.map_ideal_comap A.boundary _ (W.chart_le _ (W.ι_mem z)) (W.chartRestrict z) rfl z
    (W.mem_chart _ _)]
  exact (W.graded_of_isInvariant _ A.boundary_graded _ _).map _

/-- Condition (C3) for the carried chain, where `θ_i` is read at the image of the centre: a point of the link of the restriction restricts to a point of the link of `A` with the same values. -/
theorem flow_boundary (i : Fin A.chainLength) (w : LinkPoint W.U.toScheme (A.boundary.comap W.U.ι))
    (hw : W.U.ι w.centre ∈ A.Dom i) (g) (hg : g ∈ stalkIdeal (A.boundary.comap W.U.ι) w.centre)
    (m : ℕ) (hm : 0 < m) :
    w.NormLE (coeff m (liftSeries W.fieldEquiv (A.flow i) (algebraMap _ _ g)))
      (w.idealNorm (A.boundary.comap W.U.ι) / A.radius i ^ m) := by
  rw [stalkIdeal_comap, pullbackIdealAt] at hg
  obtain ⟨g', hg', rfl⟩ := (Ideal.mem_map_iff_of_surjective _
    (ConcreteCategory.bijective_of_isIso (W.U.ι.stalkMap w.centre)).2).1 hg
  rw [← W.fieldEquiv_algebraMap, liftSeries_apply, coeff_map, ← LinkPoint.idealNorm_comap]
  exact BethPoint.NormLE.comap (W.fieldEquiv_comp_algebraMap w.centre)
    (A.flow_boundary.apply (w := LinkPoint.comap W.U.ι w) (mem_dom_iff.1 hw) g' hg' m hm)

end StableOpen

/-- The restriction `A|W` of the frame `A` to a torus stable open set `W`: the open subscheme `U` with the boundary `π 𝒪_U`, the grading and the chain of `A` carried along `e : K(X) ≅ K(U)`, the same radii, and the charts of `W` as torus stable affine open sets. -/
noncomputable def restrictOpen (W : A.StableOpen) : LinkFrame.{u} k where
  X := W.U
  toBase := W.U.ι ≫ A.toBase
  isVariety := W.isVariety
  isIntegral := inferInstance
  isIntegrallyClosed z :=
    have := A.isIntegrallyClosed (W.U.ι z)
    IsIntegrallyClosed.of_equiv (asIso (W.U.ι.stalkMap z)).commRingCatIsoToRingEquiv
  boundary := A.boundary.comap W.U.ι
  boundary_invertible := W.boundary_invertible
  regular_off_boundary z hz := (Reduction.mem_regularLocus_opens_iff W.U z).2
    (A.regular_off_boundary fun h => hz ((mem_support_comap W.U.ι A.boundary z).2 h))
  rank := A.rank
  weight ℓ := (A.weight ℓ).map W.fieldEquiv.toAddEquiv.toAddMonoidHom
  mul_mem_weight := by
    rintro ℓ m _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, A.mul_mem_weight ℓ m a b ha hb, map_mul W.fieldEquiv a b⟩
  inv_mem_weight := by
    rintro ℓ _ ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, A.inv_mem_weight ℓ a ha, map_inv₀ W.fieldEquiv a⟩
  base_mem_weight c := ⟨_, A.base_mem_weight c, W.fieldEquiv_toFunctionField c⟩
  independent := A.independent.map_orderIso W.fieldEquiv.toAddEquiv.mapAddSubgroup
  stableOpen := W.chartRestrict
  mem_stableOpen := W.mem_chartRestrict
  graded := W.graded_chartRestrict
  boundary_graded := W.boundary_graded_chartRestrict
  chainLength := A.chainLength
  flow i := liftSeries W.fieldEquiv (A.flow i)
  radius := A.radius
  radius_pos := A.radius_pos
  flowDomain i := W.U.ι ⁻¹' A.flowDomain i
  isOpen_flowDomain i := (A.isOpen_flowDomain i).preimage W.U.ι.continuous
  constantCoeff_flow i := constantCoeff_liftSeries _ (A.constantCoeff_flow i)
  flow_weight i := by
    obtain ⟨χ, hχ⟩ := A.flow_weight i
    refine ⟨χ, ?_⟩
    rintro ℓ _ m ⟨g, hg, rfl⟩
    refine ⟨_, hχ ℓ g m hg, ?_⟩
    change _ = coeff m (liftSeries W.fieldEquiv (A.flow i) (W.fieldEquiv g))
    rw [liftSeries_apply, coeff_map]
    rfl
  flow_boundary := OnDomain.of_mem fun i w hw =>
    W.flow_boundary i w (mem_dom_iff.2 ((inDom_preimage rfl).1 hw))

variable {A}

/-- The flow `θ_i` of `A|W` is read at a point of `U` exactly when the flow `θ_i` of `A` is read at its image in `X`. -/
theorem dom_restrictOpen (W : A.StableOpen) (i : Fin A.chainLength) :
    (A.restrictOpen W).Dom i = W.U.ι ⁻¹' A.Dom i :=
  rfl

/-- **The chain conditions on a torus stable open set.** If `A` has the chain conditions then so has `A|W`. -/
theorem chainConditions_restrictOpen (hA : A.ChainConditions) (W : A.StableOpen) :
    (A.restrictOpen W).ChainConditions := by
  have hι : IsOpenImmersion (W.U.ι : (A.restrictOpen W).X ⟶ A.X) :=
    inferInstanceAs (IsOpenImmersion W.U.ι)
  exact @ChainConditions.of_isOpenImmersion k _ A (A.restrictOpen W) hA W.U.ι hι
    W.fieldEquiv.toRingHom W.fieldEquiv_comp_algebraMap rfl (fun i g => liftSeries_apply _ _ g)
    (fun z => (stalkIdeal_comap A.boundary W.U.ι z).le) (fun _ => rfl)
    fun _ _ hz => (inDom_preimage rfl).1 hz

/-- The effective dimension does not change: `n(A|W) = n(A)`, since `e` maps `K^T` of `A` onto `K^T` of `A|W` over `k`. -/
theorem n_restrictOpen (W : A.StableOpen) : (A.restrictOpen W).n = A.n := by
  let g : A.invariantField ≃+* (A.restrictOpen W).invariantField :=
    { toFun x := ⟨W.fieldEquiv x, show W.fieldEquiv x ∈ (A.weight 0).map
        W.fieldEquiv.toAddEquiv.toAddMonoidHom from AddSubgroup.mem_map.2 ⟨x, x.2, rfl⟩⟩
      invFun y := ⟨W.fieldEquiv.symm y.1, by
        obtain ⟨x, hx, h⟩ := AddSubgroup.mem_map.1 (show y.1 ∈
          (A.weight 0).map W.fieldEquiv.toAddEquiv.toAddMonoidHom from y.2)
        have e : W.fieldEquiv.symm y.1 = x := by
          rw [← h]
          exact W.fieldEquiv.symm_apply_apply x
        rw [e]
        exact hx⟩
      left_inv x := Subtype.ext (W.fieldEquiv.symm_apply_apply x.1)
      right_inv y := Subtype.ext (W.fieldEquiv.apply_symm_apply y.1)
      map_mul' x y := Subtype.ext (map_mul W.fieldEquiv x.1 y.1)
      map_add' x y := Subtype.ext (map_add W.fieldEquiv x.1 y.1) }
  let f : A.invariantField ≃ₐ[k] (A.restrictOpen W).invariantField :=
    AlgEquiv.ofRingEquiv (f := g) fun c => Subtype.ext (W.fieldEquiv_toFunctionField c)
  rw [n, n, f.trdeg_eq]

/-- The torus rank does not change: `j(A|W) = j(A)`, since `e` is injective, so a weight space of `A|W` is zero if and only if that of `A` is. -/
theorem j_restrictOpen (W : A.StableOpen) : (A.restrictOpen W).j = A.j := by
  have h (ℓ : Fin A.rank → ℤ) :
      (A.weight ℓ).map W.fieldEquiv.toAddEquiv.toAddMonoidHom = ⊥ ↔ A.weight ℓ = ⊥ :=
    AddSubgroup.map_eq_bot_iff_of_injective _ W.fieldEquiv.injective
  show Module.finrank ℤ (Submodule.span ℤ {ℓ : Fin A.rank → ℤ |
    (A.weight ℓ).map W.fieldEquiv.toAddEquiv.toAddMonoidHom ≠ ⊥}) = _
  exact congrArg (fun s => Module.finrank ℤ (Submodule.span ℤ s)) (Set.ext fun ℓ => (h ℓ).not)

end LinkFrame

end Singularity
