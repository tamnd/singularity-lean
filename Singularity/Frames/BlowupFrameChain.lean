/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.IntegralClosureInvertible
import Singularity.Frames.BlowupFrameCharts
import Singularity.Frames.ChainConditionsOpen

/-!
# The chain conditions on the frame of a normalized blowup

This file is item PC.10g of Statement P on issue #1432 (P6, Question 11.4.9). Let `A` be a link frame, `J` a stable ideal and `f : Y ⟶ X` the normalized blowup along `J`, with `e : K(X) ≅ K(Y)`. The frame `A_Y` on `Y` (`LinkFrame.blowupFrameOf`, `LinkFrame.blowupFrame`) carries the grading and the chain of `A` along `e`, with the same radii. Here `A_Y` has the chain conditions when `A` has, and the same effective dimension and torus rank, and the inverse image `I 𝒪_Y` of a stable ideal `I` of `A` is a stable ideal of `A_Y`.

Every frame has a torus expansion. A flow of `A_Y` is a flow of `A` carried along `e`, so it is a coaction of the law `X + Y + e(c) X Y` when the flow of `A` is one for `X + Y + c X Y`, and `e(c)` is regular at `y` when `c` is regular at `f y`, since `e` extends the maps of local rings. A flow of `A` integral of level `N` lifts to a flow of `A_Y` integral of the same level after scaling by the image `G` of a generator of `π` at `f y` (`IsIntegralFlow.flow_lift`, item PC.4s.1d); a generator of `π 𝒪_Y` at `y` is `G` times a unit. The invariant field of `A_Y` is the image of that of `A` under `e`, and a weight space of `A_Y` is zero exactly when that of `A` is.

For a stable ideal `I` of `A`, the carried axes preserve the stalks of `I 𝒪_Y`, so `I 𝒪_Y` is invariant by item PC.10d. A germ of `I 𝒪_Y` at `y` is a sum of products `u ρ(a)` with `a` a germ of `I` at `f y`. Rescaled by `G^N`, the flow of `ρ(a)` has coefficients of positive degree integral over `I 𝒪_{Y,y}`, since `I` is stable (`IsIntegralFlow.exists_isIntegralOverIdeal_coeff`), and the flow of `u` has coefficients in `𝒪_{Y,y}`. So the coefficients of positive degree of the rescaled flow of every germ of `I 𝒪_Y` are integral over `I 𝒪_{Y,y}`, which is the stability bound in norm form (`IsIntegralFlow.normLE_coeff_lift_of_isIntegralOverIdeal`).

## Main results

* `Singularity.LinkFrame.isIntegralFlow_blowupFrameOf`: the lifted flows are integral of the same level.
* `Singularity.LinkFrame.chainConditions_blowupFrameOf`: the chain conditions pass to the frame of the normalized blowup.
* `Singularity.LinkFrame.n_blowupFrameOf`, `Singularity.LinkFrame.j_blowupFrameOf`: the effective dimension and the torus rank do not change.
* `Singularity.LinkFrame.coeffsIn_rescale_comap`: the rescaled lifted flow has coefficients integral over the inverse image of a stable ideal.
* `Singularity.LinkFrame.isStable_comap_blowupFrameOf`: the inverse image of a stable ideal is stable on the frame of the normalized blowup.
* `Singularity.LinkFrame.chainConditions_blowupFrame`, `Singularity.LinkFrame.n_blowupFrame`, `Singularity.LinkFrame.j_blowupFrame`, `Singularity.LinkFrame.isStable_comap_blowupFrame`: the same for `LinkFrame.blowupFrame`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry PowerSeries

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {J : A.X.IdealSheafData} {Y : Scheme.{u}}
  {f : Y ⟶ A.X} [IsIntegral Y]

/-- **The lifted flows are integral of the same level** (item PC.10g). If the flow `θ_i` of `A` is integral of level `N`, so is the flow of `A_Y`: the radius is the same, and at `y` the scaling by a generator of `π 𝒪_{Y,y}` differs from the scaling by the image of a generator of `π` at `f y` by a unit (`IsIntegralFlow.flow_lift`). -/
theorem isIntegralFlow_blowupFrameOf (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) (hJ : A.IsStable J)
    (hf : IsNormalizedBlowup f J) (C : GradedChartCover (blowupWeight hJ hf) (A.boundary.comap f))
    {i : Fin A.chainLength} {N : ℕ} (hN : A.IsIntegralFlow i N) :
    (blowupFrameOf hint hJ hf C).IsIntegralFlow i N := by
  set e := blowupFieldEquiv hJ hf
  have hθ : ∀ q, liftSeries e (A.flow i) ((e : A.X.functionField →+* Y.functionField) q) =
      PowerSeries.map (e : A.X.functionField →+* Y.functionField) (A.flow i q) :=
    fun q => liftSeries_apply e _ q
  refine ⟨hN.1, fun (y : Y) hy (a : Y.presheaf.stalk y) ha (F : Y.presheaf.stalk y) m => ?_⟩
  have ha : stalkIdeal (A.boundary.comap f) y = Ideal.span {a} := ha
  obtain ⟨g, -, hg⟩ := A.boundary_invertible (f y)
  have hY := stalkIdeal_boundary_comap y hg
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  obtain ⟨t, ht⟩ := (mem_range_map_iff _ _).1 (hN.flow_lift (.of_field A.toBase) hJ hf y
    (mem_dom_iff.2 ((inDom_preimage rfl).1 hy)) hg
    (e : A.X.functionField →+* Y.functionField) (blowupFieldEquiv_algebraMap hJ hf y)
    (liftSeries e (A.flow i)) hθ (constantCoeff_liftSeries e (A.constantCoeff_flow i)) F) m
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1 (ha.symm.trans hY)
  refine ⟨(↑u⁻¹ : Y.presheaf.stalk y) ^ (N * m) * t, ?_⟩
  have ha' : algebraMap _ Y.functionField a = algebraMap _ Y.functionField
      ((f.stalkMap y).hom g) * algebraMap _ Y.functionField (↑u⁻¹ : Y.presheaf.stalk y) := by
    rw [← hu, map_mul, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  change algebraMap (Y.presheaf.stalk y) Y.functionField ((↑u⁻¹ : Y.presheaf.stalk y) ^ (N * m) * t) =
    algebraMap (Y.presheaf.stalk y) Y.functionField a ^ (N * m) *
      coeff m (liftSeries e (A.flow i) (algebraMap _ Y.functionField F))
  rw [map_mul, map_pow, ht, coeff_rescale, ha', mul_pow, ← pow_mul]
  ring

/-- **The chain conditions on the frame of a normalized blowup** (item PC.10g). Let `A` have the chain conditions, `J` be a stable ideal and `f` the normalized blowup along `J`. Then the frame `A_Y` on `Y` has the chain conditions, with the same levels of integrality. -/
theorem chainConditions_blowupFrameOf (hA : A.ChainConditions)
    (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J)
    (C : GradedChartCover (blowupWeight hJ hf) (A.boundary.comap f)) :
    (blowupFrameOf hint hJ hf C).ChainConditions := by
  set e := blowupFieldEquiv hJ hf
  have hι : ∀ y, (e : A.X.functionField →+* Y.functionField).comp
      (algebraMap (A.X.presheaf.stalk (f y)) A.X.functionField) =
        (algebraMap (Y.presheaf.stalk y) Y.functionField).comp (f.stalkMap y).hom :=
    blowupFieldEquiv_comp_algebraMap hJ hf
  have hθ : ∀ i q, liftSeries e (A.flow i) ((e : A.X.functionField →+* Y.functionField) q) =
      PowerSeries.map (e : A.X.functionField →+* Y.functionField) (A.flow i q) :=
    fun i q => liftSeries_apply e _ q
  refine ⟨(blowupFrameOf hint hJ hf C).exists_isTorusExpansion, fun i => ?_, fun i => ?_⟩
  · obtain ⟨c, hc, hlaw⟩ := hA.groupLaw i
    have hgen : Subfield.closure (Set.range (e : A.X.functionField →+* Y.functionField)) = ⊤ := by
      rw [show Set.range (e : A.X.functionField →+* Y.functionField) = Set.univ from
        e.surjective.range_eq, Subfield.closure_univ]
    refine ⟨e c, fun y => isRegularRatAt_map (B := blowupFrameOf hint hJ hf C) f
      (e : A.X.functionField →+* Y.functionField) y (hι y) (hc (f y)),
      isGroupLawCoaction_of_closure hgen ?_⟩
    rintro _ ⟨q, rfl⟩
    exact iterFlow_map (e : A.X.functionField →+* Y.functionField) hlaw (hθ i) q
  · obtain ⟨N, hN⟩ := hA.integral i
    exact ⟨N, isIntegralFlow_blowupFrameOf hint hJ hf C hN⟩

/-- The effective dimension does not change: `n(A_Y) = n(A)`, since `e` maps `K^T` of `A` onto `K^T` of `A_Y` over `k`. -/
theorem n_blowupFrameOf (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) (hJ : A.IsStable J)
    (hf : IsNormalizedBlowup f J) (C : GradedChartCover (blowupWeight hJ hf) (A.boundary.comap f)) :
    (blowupFrameOf hint hJ hf C).n = A.n := by
  set e := blowupFieldEquiv hJ hf
  let g : A.invariantField ≃+* (blowupFrameOf hint hJ hf C).invariantField :=
    { toFun x := ⟨e x, show e x ∈ (A.weight 0).map e.toAddEquiv.toAddMonoidHom from
        AddSubgroup.mem_map.2 ⟨x, x.2, rfl⟩⟩
      invFun y := ⟨e.symm y.1, by
        obtain ⟨x, hx, h⟩ := AddSubgroup.mem_map.1
          (show y.1 ∈ (A.weight 0).map e.toAddEquiv.toAddMonoidHom from y.2)
        have h' : e.symm y.1 = x := by
          rw [← h]
          exact e.symm_apply_apply x
        rw [h']
        exact hx⟩
      left_inv x := Subtype.ext (e.symm_apply_apply x.1)
      right_inv y := Subtype.ext (e.apply_symm_apply y.1)
      map_mul' x y := Subtype.ext (map_mul e x.1 y.1)
      map_add' x y := Subtype.ext (map_add e x.1 y.1) }
  let φ : A.invariantField ≃ₐ[k] (blowupFrameOf hint hJ hf C).invariantField :=
    AlgEquiv.ofRingEquiv (f := g) fun c => Subtype.ext (blowupFieldEquiv_toFunctionField hJ hf c)
  rw [n, n, φ.trdeg_eq]

/-- The torus rank does not change: `j(A_Y) = j(A)`, since `e` is injective, so a weight space of `A_Y` is zero if and only if that of `A` is. -/
theorem j_blowupFrameOf (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) (hJ : A.IsStable J)
    (hf : IsNormalizedBlowup f J) (C : GradedChartCover (blowupWeight hJ hf) (A.boundary.comap f)) :
    (blowupFrameOf hint hJ hf C).j = A.j := by
  have h (ℓ : Fin A.rank → ℤ) : blowupWeight hJ hf ℓ = ⊥ ↔ A.weight ℓ = ⊥ :=
    AddSubgroup.map_eq_bot_iff_of_injective _ (blowupFieldEquiv hJ hf).injective
  show Module.finrank ℤ (Submodule.span ℤ {ℓ : Fin A.rank → ℤ | blowupWeight hJ hf ℓ ≠ ⊥}) = _
  exact congrArg (fun s => Module.finrank ℤ (Submodule.span ℤ s)) (Set.ext fun ℓ => (h ℓ).not)

/-- The carried axes preserve the stalks of the inverse image of an invariant ideal. -/
theorem coeffsIn_comap_blowupAxis (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J)
    {τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField}
    (hτ : A.IsTorusExpansion τ) {I : A.X.IdealSheafData} (hI : A.IsInvariant I) (i : Fin A.rank)
    (z : Y) (F : Y.presheaf.stalk z) (hF : F ∈ stalkIdeal (I.comap f) z) :
    CoeffsIn (stalkIdeal (I.comap f) z) (blowupAxis hJ hf τ i (algebraMap _ _ F)) := by
  rw [stalkIdeal_comap] at hF ⊢
  exact hτ.coeffsIn_pullbackIdealAt_lift hI
    (blowupFieldEquiv hJ hf : A.X.functionField →+* Y.functionField)
    (blowupFieldEquiv_algebraMap hJ hf z) _ (blowupAxis_apply hJ hf i)
    (coeffsIn_top_blowupAxis hJ hf hτ i z) hF

/-- The inverse image of an invariant ideal of `A` is an invariant ideal of `A_Y`. -/
theorem isInvariant_comap_blowupFrameOf (hint : ∀ i, ∃ N, A.IsIntegralFlow i N)
    (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J)
    (C : GradedChartCover (blowupWeight hJ hf) (A.boundary.comap f)) {I : A.X.IdealSheafData}
    (hI : A.IsInvariant I) : (blowupFrameOf hint hJ hf C).IsInvariant (I.comap f) := by
  obtain ⟨τ, hτ⟩ := A.exists_isTorusExpansion
  intro y
  show IsGradedBy (blowupWeight hJ hf) (((I.comap f).ideal (C.V y)).toAddSubgroup.map
    (sectionsToFunctionField (C.V y : Y.Opens) y (C.mem y)).toAddMonoidHom)
  exact isGradedBy_ideal_of_coeffsIn (blowupAxis hJ hf τ) (blowupAxis_weight hJ hf hτ)
    (fun i z F hF => coeffsIn_comap_blowupAxis hJ hf hτ hI i z F hF) (C.V y) (C.mem y)
    (C.graded y)

/-- **The rescaled lifted flow on the inverse image of a stable ideal** (item PC.10g). Let the flow `θ_i` of `A` be integral of level `N` and `I` a stable ideal of `A`. Let `z ∈ Y` with `π_{f z} = (g)` and `G` the image of `g`. For every germ `F` of `I 𝒪_Y` at `z`, the coefficients of `∑ G^(N m) θ^Y_m(F) T^m` are integral over `I 𝒪_{Y,z}`. A germ of `I 𝒪_Y` is a sum of products `u ρ(a)` with `a` a germ of `I`; the coefficients for `ρ(a)` come from `IsIntegralFlow.exists_isIntegralOverIdeal_coeff`, and those for `u` lie in `𝒪_{Y,z}` (`IsIntegralFlow.flow_lift`). -/
theorem coeffsIn_rescale_comap (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J)
    {i : Fin A.chainLength} {N : ℕ} (hN : A.IsIntegralFlow i N) {I : A.X.IdealSheafData}
    (hI : A.IsStable I) (z : Y) (hz : f z ∈ A.Dom i) {g : A.X.presheaf.stalk (f z)}
    (hg : stalkIdeal A.boundary (f z) = Ideal.span {g}) {F : Y.presheaf.stalk z}
    (hF : F ∈ stalkIdeal (I.comap f) z) :
    CoeffsIn (Algebra.integralClosurePow (stalkIdeal (I.comap f) z) 1)
      (rescale (algebraMap _ Y.functionField ((f.stalkMap z).hom g) ^ N)
        (liftSeries (blowupFieldEquiv hJ hf) (A.flow i) (algebraMap _ _ F))) := by
  set e := blowupFieldEquiv hJ hf
  set θ := liftSeries e (A.flow i)
  have hι := blowupFieldEquiv_algebraMap hJ hf z
  have hθ : ∀ q, θ ((e : A.X.functionField →+* Y.functionField) q) =
      PowerSeries.map (e : A.X.functionField →+* Y.functionField) (A.flow i q) :=
    fun q => liftSeries_apply e _ q
  have hθ0 : ∀ q, constantCoeff (θ q) = q := constantCoeff_liftSeries e (A.constantCoeff_flow i)
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have hspan : stalkIdeal (I.comap f) z =
      Ideal.span ((f.stalkMap z).hom '' (stalkIdeal I (f z) : Set _)) := by
    rw [stalkIdeal_comap]
    rfl
  set G := algebraMap _ Y.functionField ((f.stalkMap z).hom g) ^ N
  rw [hspan] at hF ⊢
  induction hF using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a, ha, rfl⟩ := h
    intro j
    rcases j.eq_zero_or_pos with rfl | hj
    · refine ⟨(f.stalkMap z).hom a, Algebra.le_integralClosurePow_one _
        (Ideal.subset_span ⟨a, ha, rfl⟩), ?_⟩
      rw [coeff_rescale, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply, hθ0]
    · obtain ⟨t, ht, hti⟩ := hN.exists_isIntegralOverIdeal_coeff hI hz hg ha hj
      exact ⟨(f.stalkMap z).hom t, Algebra.map_integralClosurePow_le _ _ 1
        (Ideal.mem_map_of_mem _ (Algebra.isIntegralOverIdeal_iff_mem_integralClosurePow.1 hti)),
        coeff_rescale_lift (e : A.X.functionField →+* Y.functionField) hι θ hθ ht⟩
  | zero => exact fun j => ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    intro j
    obtain ⟨a, ha, hxa⟩ := hx j
    obtain ⟨b, hb, hyb⟩ := hy j
    exact ⟨a + b, add_mem ha hb, by simp only [map_add, hxa, hyb]⟩
  | smul u x _ hx =>
    intro j
    have hprod : rescale G (θ (algebraMap _ Y.functionField (u • x))) =
        rescale G (θ (algebraMap _ _ x)) * rescale G (θ (algebraMap _ _ u)) := by
      rw [smul_eq_mul, map_mul (algebraMap _ _), map_mul θ, map_mul (rescale G), mul_comm]
    rw [hprod]
    exact exists_mem_coeff_mul_of_mem_ideal _ hx
      (hN.flow_lift (.of_field A.toBase) hJ hf z hz hg
        (e : A.X.functionField →+* Y.functionField) hι θ hθ hθ0 u) j

/-- **Stable ideals pull back to stable ideals** (item PC.10g). Let every flow of `A` be integral, `J` a stable ideal and `f` the normalized blowup along `J`. For a stable ideal `I` of `A`, the inverse image `I 𝒪_Y` is a stable ideal of the frame `A_Y`. -/
theorem isStable_comap_blowupFrameOf (hint : ∀ i, ∃ N, A.IsIntegralFlow i N)
    (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J)
    (C : GradedChartCover (blowupWeight hJ hf) (A.boundary.comap f)) {I : A.X.IdealSheafData}
    (hI : A.IsStable I) : (blowupFrameOf hint hJ hf C).IsStable (I.comap f) := by
  refine ⟨isInvariant_comap_blowupFrameOf hint hJ hf C hI.1, fun y hy => ?_,
    OnDomain.of_mem fun i (w : LinkPoint Y (A.boundary.comap f)) hw
      (F : Y.presheaf.stalk w.centre) hF m hm => ?_⟩
  · exact (mem_support_comap f A.boundary y).2 (hI.2.1 ((mem_support_comap f I y).1 hy))
  obtain ⟨N, hN⟩ := hint i
  set θ := liftSeries (blowupFieldEquiv hJ hf) (A.flow i)
  obtain ⟨g, -, hg⟩ := A.boundary_invertible (f w.centre)
  have hgZ := stalkIdeal_boundary_comap w.centre hg
  show w.NormLE (coeff m (θ (algebraMap (Y.presheaf.stalk w.centre) Y.functionField F)))
    (w.idealNorm (I.comap f) / A.radius i ^ m)
  rw [hN.1]
  refine IsIntegralFlow.normLE_coeff_lift_of_isIntegralOverIdeal (A := A) w hgZ θ (I.comap f)
    (fun F hF m _ => ?_) hF hm
  obtain ⟨t, ht, hteq⟩ :=
    coeffsIn_rescale_comap hJ hf hN hI w.centre (mem_dom_iff.2 ((inDom_preimage rfl).1 hw)) hg hF m
  rw [coeff_rescale, ← pow_mul] at hteq
  exact ⟨t, hteq, Algebra.isIntegralOverIdeal_iff_mem_integralClosurePow.2 ht⟩

/-- **The chain conditions on the frame of a normalized blowup** (item PC.10g), for the graded charts of `blowupChartCover`. -/
theorem chainConditions_blowupFrame (hA : A.ChainConditions) (hJ : A.IsStable J)
    (hf : IsNormalizedBlowup f J) : (blowupFrame hA.integral hJ hf).ChainConditions :=
  chainConditions_blowupFrameOf hA hA.integral hJ hf _

/-- The effective dimension of the frame of a normalized blowup: `n(A_Y) = n(A)`. -/
theorem n_blowupFrame (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) (hJ : A.IsStable J)
    (hf : IsNormalizedBlowup f J) : (blowupFrame hint hJ hf).n = A.n :=
  n_blowupFrameOf hint hJ hf _

/-- The torus rank of the frame of a normalized blowup: `j(A_Y) = j(A)`. -/
theorem j_blowupFrame (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) (hJ : A.IsStable J)
    (hf : IsNormalizedBlowup f J) : (blowupFrame hint hJ hf).j = A.j :=
  j_blowupFrameOf hint hJ hf _

/-- **Stable ideals pull back to stable ideals** (item PC.10g), for `LinkFrame.blowupFrame`. -/
theorem isStable_comap_blowupFrame (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) (hJ : A.IsStable J)
    (hf : IsNormalizedBlowup f J) {I : A.X.IdealSheafData} (hI : A.IsStable I) :
    (blowupFrame hint hJ hf).IsStable (I.comap f) :=
  isStable_comap_blowupFrameOf hint hJ hf _ hI

end LinkFrame

end Singularity
