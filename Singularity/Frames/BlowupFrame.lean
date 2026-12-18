/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeLink
import Singularity.Frames.NormalModel
import Singularity.Frames.RestrictOpen
import Singularity.Scheme.FiniteNormalization

/-!
# The frame on a normalized blowup along a stable ideal

For Statement P (node SG0V10110Y), item PC.10. Let `A = (X, π, c)` be a link frame whose flows `θ_i` are all integral (`LinkFrame.IsIntegralFlow`), let `J` be a stable ideal of `A` and `f : Y ⟶ X` the normalized blowup along `J`. Given a cover of `Y` by affine open sets whose rings of sections and whose sections of `π 𝒪_Y` are graded for the weights carried along the isomorphism `e : K(X) ≅ K(Y)`, the frame `A_Y` is `Y` with the boundary `π 𝒪_Y`, the grading and the chain of `A` carried along `e`, and the same radii.

## The proof

The scheme `Y` is an integral normal variety, regular off the support of `π 𝒪_Y` (`IsNormalizedBlowup.normalVariety`), since `J` has nowhere dense support inside that of `π`. The map `f` is an isomorphism off the support of `J`, so it induces `e`, compatibly with the local rings. The boundary `π 𝒪_Y` is generated at `y` by the image of a generator `a` of `π` at `f y`, which is nonzero since `e` is injective.

Condition (C3) on `Y` holds at the same radius `e^(-N)`. Let `G` be a germ of `π 𝒪_Y` at `y`, so `G = u f^*(a)`. Rescaling by `f^*(a)^N` is a ring map, so the rescaled series of `θ^Y(G)` is the product of the rescaled series of `θ^Y(u)` and of `θ^Y(f^*(a))`. The first has coefficients in `𝒪_{Y,y}`, by the lift of integral flows along normalized blowups along stable ideals (`LinkFrame.IsIntegralFlow.flow_lift`). The second has coefficients in `(f^*(a))`, since the boundary is stable and `𝒪_{X,f y}` is normal. So the product has coefficients in `(f^*(a))`, which gives the bound `|θ^Y_m(G)|_w e^(-N m) ≤ |π 𝒪_Y|_w`.

## Main definitions

* `LinkFrame.blowupFieldEquiv`: the isomorphism `e : K(X) ≅ K(Y)`.
* `LinkFrame.GradedChartCover`: a cover by affine open sets with graded sections.
* `LinkFrame.blowupFrameOf`: the frame `A_Y`.

## Main results

* `LinkFrame.normalVariety_of_isNormalizedBlowup`: `Y` is an integral normal variety, regular off `π 𝒪_Y`.
* `LinkFrame.blowup_boundary_invertible`: `π 𝒪_Y` is invertible.
* `LinkFrame.blowup_flow_boundary`: condition (C3) for the carried chain.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory PowerSeries

universe u

namespace Singularity

/-- A map that preserves generic points is compatible with the maps from `k` into the function fields. -/
theorem functionFieldMap_toFunctionField {X Z : Scheme.{u}} [IsIntegral X] [IsIntegral Z]
    {k : Type u} [Field k] (s : X ⟶ Spec (.of k)) {ρ : Z ⟶ X}
    (h : ρ (genericPoint Z) = genericPoint X) (c : k) :
    functionFieldMap h (toFunctionField s c) = toFunctionField (ρ ≫ s) c := by
  have key : ∀ (hx : genericPoint X ∈ (⊤ : X.Opens)) (hy : genericPoint Z ∈ ρ ⁻¹ᵁ (⊤ : X.Opens)),
      X.presheaf.germ ⊤ (genericPoint X) hx ≫ X.presheaf.stalkSpecializes (specializes_of_eq h) ≫
        ρ.stalkMap (genericPoint Z) = ρ.app ⊤ ≫ Z.presheaf.germ (ρ ⁻¹ᵁ ⊤) (genericPoint Z) hy := by
    intro hx hy
    rw [TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]
  simp only [functionFieldMap, toFunctionField, Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
    RingHom.comp_apply]
  exact ConcreteCategory.congr_hom (key trivial trivial) _

/-- Let `φ : R → K`. If every coefficient of `P` is the image of an element of the ideal `I` and `Q` has coefficients in the image of `φ`, then every coefficient of `P Q` is the image of an element of `I`. -/
theorem exists_mem_coeff_mul_of_mem_ideal {R K : Type*} [CommRing R] [CommRing K] (φ : R →+* K)
    {I : Ideal R} {P Q : PowerSeries K} (hP : ∀ m, ∃ a ∈ I, φ a = coeff m P)
    (hQ : Q ∈ (PowerSeries.map φ).range) (m : ℕ) : ∃ a ∈ I, φ a = coeff m (P * Q) := by
  choose a ha hPa using hP
  obtain ⟨Q', rfl⟩ := hQ
  have hP' : P = PowerSeries.map φ (PowerSeries.mk a) := by
    ext j
    rw [coeff_map, coeff_mk, hPa]
  refine ⟨coeff m (PowerSeries.mk a * Q'), ?_, by rw [hP', ← map_mul, coeff_map]⟩
  rw [coeff_mul]
  exact Ideal.sum_mem _ fun p _ => Ideal.mul_mem_right _ _ (by rw [coeff_mk]; exact ha p.1)

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- Let the flow `θ_i` be integral of level `N`, let `ρ : Z ⟶ X` and `z ∈ Z` with `θ_i` read at `ρ z` and `π_{ρ z} = (g)`, and let `θ^Z` extend `θ_i` along `ι : K(X) → K(Z)`, compatible with the stalk map at `z`, with constant term the identity. Then `G^(N m) θ^Z_m(G)` lies in `(G)` for the image `G` of `g` and every `m`. The boundary is stable, so for `m ≥ 1` the function `g^(N m) θ_{i,m}(g)` is integral over `(g)`, hence lies in `(g)` since `𝒪_{X,ρ z}` is normal. -/
theorem IsIntegralFlow.exists_mem_span_coeff_lift_boundary {Z : Scheme.{u}} [IsIntegral Z]
    {i : Fin A.chainLength} {N : ℕ} (hN : A.IsIntegralFlow i N) {ρ : Z ⟶ A.X} {z : Z}
    (hz : ρ z ∈ A.Dom i) {g : A.X.presheaf.stalk (ρ z)}
    (hg : stalkIdeal A.boundary (ρ z) = Ideal.span {g})
    (ι : A.X.functionField →+* Z.functionField)
    (hι : ∀ f, ι (algebraMap _ _ f) = algebraMap _ Z.functionField ((ρ.stalkMap z).hom f))
    (θ : Z.functionField →+* PowerSeries Z.functionField)
    (hθ : ∀ q, θ (ι q) = PowerSeries.map ι (A.flow i q)) (hθ0 : ∀ q, constantCoeff (θ q) = q)
    (m : ℕ) : ∃ y ∈ Ideal.span {(ρ.stalkMap z).hom g}, algebraMap _ Z.functionField y =
      algebraMap _ _ ((ρ.stalkMap z).hom g) ^ (N * m) *
        coeff m (θ (algebraMap _ _ ((ρ.stalkMap z).hom g))) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · exact ⟨_, Ideal.mem_span_singleton_self _, by
      rw [Nat.mul_zero, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply, hθ0]⟩
  have := A.isIntegrallyClosed (ρ z)
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨a, ha, hag⟩ := A.boundary_invertible (ρ z)
    rw [hg, Ideal.span_singleton_eq_bot.2 rfl] at hag
    exact nonZeroDivisors.ne_zero ha (Ideal.span_singleton_eq_bot.1 hag.symm)
  obtain ⟨y, hy, hyi⟩ := hN.exists_isIntegralOverIdeal_coeff A.isStable_boundary hz hg
    (hg ▸ Ideal.mem_span_singleton_self g) hm
  have hmem := Algebra.isIntegralOverIdeal_iff_mem_integralClosurePow.1 hyi
  rw [hg, Algebra.integralClosurePow_span_singleton hg0, pow_one] at hmem
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hmem
  refine ⟨(ρ.stalkMap z).hom (a * g), Ideal.mem_span_singleton'.2
    ⟨(ρ.stalkMap z).hom a, by rw [map_mul]⟩, ?_⟩
  rw [coeff_rescale_lift ι hι θ hθ hy, coeff_rescale, pow_mul]

/-- The support of a stable ideal is nowhere dense: it lies in the support of the invertible boundary. -/
theorem isNowhereDense_support_of_isStable {J : A.X.IdealSheafData} (hJ : A.IsStable J) :
    IsNowhereDense (J.support : Set A.X) :=
  (isNowhereDense_support_of_invertible A.boundary_invertible).mono hJ.2.1

variable {J : A.X.IdealSheafData} {Y : Scheme.{u}} {f : Y ⟶ A.X}

/-- The normalized blowup `Y` along a stable ideal is an integral variety over `k` with integrally closed local rings, regular off the support of `π 𝒪_Y`. -/
theorem normalVariety_of_isNormalizedBlowup (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J) :
    IsIntegral Y ∧ IsVariety Y (f ≫ A.toBase) ∧ (∀ y, IsIntegrallyClosed (Y.presheaf.stalk y)) ∧
      ((A.boundary.comap f).support : Set Y)ᶜ ⊆ regularLocus Y :=
  have h := hf.normalVariety A.toBase A.isIntegrallyClosed (A.isNowhereDense_support_of_isStable hJ)
    hJ.2.1 A.regular_off_boundary
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

/-- The normalized blowup along a stable ideal is integral. -/
theorem isIntegral_of_isNormalizedBlowup (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J) :
    IsIntegral Y :=
  (normalVariety_of_isNormalizedBlowup hJ hf).1

variable [IsIntegral Y]

/-- The isomorphism `e : K(X) ≅ K(Y)` of function fields along the normalized blowup along a stable ideal. -/
noncomputable def blowupFieldEquiv (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J) :
    A.X.functionField ≃+* Y.functionField :=
  hf.functionFieldEquiv A.isIntegrallyClosed (A.isNowhereDense_support_of_isStable hJ)

/-- The isomorphism of function fields extends the maps of local rings. -/
theorem blowupFieldEquiv_comp_algebraMap (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J)
    (y : Y) : (blowupFieldEquiv hJ hf : A.X.functionField →+* Y.functionField).comp
        (algebraMap (A.X.presheaf.stalk (f y)) A.X.functionField) =
      (algebraMap (Y.presheaf.stalk y) Y.functionField).comp (f.stalkMap y).hom :=
  hf.functionFieldEquiv_comp_algebraMap _ _ y

/-- The isomorphism of function fields extends the maps of local rings, elementwise. -/
theorem blowupFieldEquiv_algebraMap (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J) (y : Y)
    (a : A.X.presheaf.stalk (f y)) :
    blowupFieldEquiv hJ hf (algebraMap _ _ a) = algebraMap _ _ ((f.stalkMap y).hom a) :=
  hf.functionFieldEquiv_algebraMap _ _ y a

/-- The isomorphism of function fields is compatible with the maps from `k`. -/
theorem blowupFieldEquiv_toFunctionField (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J)
    (c : k) : blowupFieldEquiv hJ hf (toFunctionField A.toBase c) =
      toFunctionField (f ≫ A.toBase) c :=
  functionFieldMap_toFunctionField A.toBase hf.apply_genericPoint c

omit [IsIntegral Y] in
/-- The boundary `π 𝒪_Y` is generated at `y` by the image of a generator of `π` at `f y`. -/
theorem stalkIdeal_boundary_comap (y : Y) {a : A.X.presheaf.stalk (f y)}
    (ha : stalkIdeal A.boundary (f y) = Ideal.span {a}) :
    stalkIdeal (A.boundary.comap f) y = Ideal.span {(f.stalkMap y).hom a} := by
  rw [stalkIdeal_comap, pullbackIdealAt, ha, Ideal.map_span, Set.image_singleton]

/-- The boundary `π 𝒪_Y` is invertible: the image of a generator of `π` is nonzero, since `e` is injective. -/
theorem blowup_boundary_invertible (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J) (y : Y) :
    ∃ a ∈ nonZeroDivisors (Y.presheaf.stalk y),
      stalkIdeal (A.boundary.comap f) y = Ideal.span {a} := by
  obtain ⟨a, ha, h⟩ := A.boundary_invertible (f y)
  refine ⟨(f.stalkMap y).hom a, mem_nonZeroDivisors_of_ne_zero fun h0 =>
    nonZeroDivisors.ne_zero ha ?_, stalkIdeal_boundary_comap y h⟩
  have h1 := blowupFieldEquiv_algebraMap hJ hf y a
  rw [h0, map_zero, map_eq_zero_iff _ (blowupFieldEquiv hJ hf).injective] at h1
  exact (map_eq_zero_iff _ (IsFractionRing.injective _ A.X.functionField)).1 h1

/-- Condition (C3) for the chain carried to the normalized blowup along a stable ideal, at the same radii, if every flow of `A` is integral, at the points over the domain of `θ_i`. -/
theorem blowup_flow_boundary (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) (hJ : A.IsStable J)
    (hf : IsNormalizedBlowup f J) (i : Fin A.chainLength) (w : LinkPoint Y (A.boundary.comap f))
    (hw : f w.centre ∈ A.Dom i) (G) (hG : G ∈ stalkIdeal (A.boundary.comap f) w.centre) (m : ℕ) :
    w.NormLE (coeff m (liftSeries (blowupFieldEquiv hJ hf) (A.flow i) (algebraMap _ _ G)))
      (w.idealNorm (A.boundary.comap f) / A.radius i ^ m) := by
  obtain ⟨N, hN⟩ := hint i
  set e := blowupFieldEquiv hJ hf
  set θ := liftSeries e (A.flow i)
  obtain ⟨a, -, ha⟩ := A.boundary_invertible (f w.centre)
  have hY := stalkIdeal_boundary_comap w.centre ha
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.1 (hY ▸ hG)
  have hι : ∀ b, (e : A.X.functionField →+* Y.functionField) (algebraMap _ _ b) =
      algebraMap _ Y.functionField ((f.stalkMap w.centre).hom b) :=
    blowupFieldEquiv_algebraMap hJ hf w.centre
  have hθ : ∀ q, θ ((e : A.X.functionField →+* Y.functionField) q) =
      PowerSeries.map (e : A.X.functionField →+* Y.functionField) (A.flow i q) :=
    fun q => liftSeries_apply e _ q
  have hθ0 : ∀ q, constantCoeff (θ q) = q := constantCoeff_liftSeries e (A.constantCoeff_flow i)
  set c := algebraMap _ Y.functionField ((f.stalkMap w.centre).hom a) ^ N
  have hP : ∀ j, ∃ y ∈ Ideal.span {(f.stalkMap w.centre).hom a},
      algebraMap _ Y.functionField y =
        coeff j (rescale c (θ (algebraMap _ _ ((f.stalkMap w.centre).hom a)))) := by
    intro j
    obtain ⟨y, hy, hyeq⟩ := hN.exists_mem_span_coeff_lift_boundary hw ha _ hι θ hθ hθ0 j
    exact ⟨y, hy, by rw [hyeq, coeff_rescale, pow_mul]⟩
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have hQ := hN.flow_lift (.of_field A.toBase) hJ hf w.centre hw ha _ hι θ hθ hθ0 u
  obtain ⟨y, hy, hyeq⟩ := exists_mem_coeff_mul_of_mem_ideal _ hP hQ m
  have hprod : rescale c (θ (algebraMap _ _ (u * (f.stalkMap w.centre).hom a))) =
      rescale c (θ (algebraMap _ _ ((f.stalkMap w.centre).hom a))) *
        rescale c (θ (algebraMap _ _ u)) := by
    rw [map_mul (algebraMap _ _), map_mul θ, map_mul (rescale c), mul_comm]
  rw [← hprod, coeff_rescale, ← pow_mul] at hyeq
  rw [hN.1]
  exact w.normLE_of_isIntegralOverIdeal_mul_pow hY _ hyeq (isIntegralOverIdeal_of_mem (hY ▸ hy))

/-- A cover of the integral scheme `Y` by affine open sets `V_y ∋ y` whose rings of sections and whose sections of `π` are graded for the weights `K_ℓ ⊆ K(Y)`. -/
structure GradedChartCover {Λ : Type*} (weight : Λ → AddSubgroup Y.functionField)
    (π : Y.IdealSheafData) where
  /-- The affine open set around a point. -/
  V : Y → Y.affineOpens
  mem : ∀ y, y ∈ (V y : Y.Opens)
  graded : ∀ y, IsGradedBy weight
    (sectionsToFunctionField (V y : Y.Opens) y (mem y)).range.toAddSubgroup
  boundary_graded : ∀ y, IsGradedBy weight ((π.ideal (V y)).toAddSubgroup.map
    (sectionsToFunctionField (V y : Y.Opens) y (mem y)).toAddMonoidHom)

/-- The weights of `A` carried to `K(Y)` along `e`. -/
noncomputable def blowupWeight (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J)
    (ℓ : Fin A.rank → ℤ) : AddSubgroup Y.functionField :=
  (A.weight ℓ).map (blowupFieldEquiv hJ hf).toAddEquiv.toAddMonoidHom

/-- **The frame on a normalized blowup along a stable ideal** (item PC.10). Let every flow of `A` be integral, `J` a stable ideal and `f : Y ⟶ X` the normalized blowup along `J`. Given a cover of `Y` by affine open sets with graded sections for the carried weights, `A_Y` is `Y` with the boundary `π 𝒪_Y`, the grading and the chain of `A` carried along `e : K(X) ≅ K(Y)`, and the same radii. -/
noncomputable def blowupFrameOf (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) (hJ : A.IsStable J)
    (hf : IsNormalizedBlowup f J) (C : GradedChartCover (blowupWeight hJ hf) (A.boundary.comap f)) :
    LinkFrame.{u} k where
  X := Y
  toBase := f ≫ A.toBase
  isVariety := (normalVariety_of_isNormalizedBlowup hJ hf).2.1
  isIntegral := inferInstance
  isIntegrallyClosed := (normalVariety_of_isNormalizedBlowup hJ hf).2.2.1
  boundary := A.boundary.comap f
  boundary_invertible := blowup_boundary_invertible hJ hf
  regular_off_boundary := (normalVariety_of_isNormalizedBlowup hJ hf).2.2.2
  rank := A.rank
  weight := blowupWeight hJ hf
  mul_mem_weight := by
    rintro ℓ m _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, A.mul_mem_weight ℓ m a b ha hb, map_mul (blowupFieldEquiv hJ hf) a b⟩
  inv_mem_weight := by
    rintro ℓ _ ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, A.inv_mem_weight ℓ a ha, map_inv₀ (blowupFieldEquiv hJ hf) a⟩
  base_mem_weight c := ⟨_, A.base_mem_weight c, blowupFieldEquiv_toFunctionField hJ hf c⟩
  independent := A.independent.map_orderIso (blowupFieldEquiv hJ hf).toAddEquiv.mapAddSubgroup
  stableOpen := C.V
  mem_stableOpen := C.mem
  graded := C.graded
  boundary_graded := C.boundary_graded
  chainLength := A.chainLength
  flow i := liftSeries (blowupFieldEquiv hJ hf) (A.flow i)
  radius := A.radius
  radius_pos := A.radius_pos
  flowDomain i := f ⁻¹' A.flowDomain i
  isOpen_flowDomain i := (A.isOpen_flowDomain i).preimage f.continuous
  constantCoeff_flow i := constantCoeff_liftSeries _ (A.constantCoeff_flow i)
  flow_weight i := by
    obtain ⟨χ, hχ⟩ := A.flow_weight i
    refine ⟨χ, ?_⟩
    rintro ℓ _ m ⟨g, hg, rfl⟩
    refine ⟨_, hχ ℓ g m hg, ?_⟩
    change _ = coeff m (liftSeries (blowupFieldEquiv hJ hf) (A.flow i) (blowupFieldEquiv hJ hf g))
    rw [liftSeries_apply, coeff_map]
    rfl
  flow_boundary := OnDomain.of_mem fun i w hw G hG m _ =>
    blowup_flow_boundary hint hJ hf i w (mem_dom_iff.2 ((inDom_preimage rfl).1 hw)) G hG m

/-- The flow `θ_i` of `A_Y` is read at a point `y` of `Y` exactly when the flow `θ_i` of `A` is read at `f y`. -/
theorem dom_blowupFrameOf (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) (hJ : A.IsStable J)
    (hf : IsNormalizedBlowup f J) (C : GradedChartCover (blowupWeight hJ hf) (A.boundary.comap f))
    (i : Fin A.chainLength) : (blowupFrameOf hint hJ hf C).Dom i = f ⁻¹' A.Dom i :=
  rfl

end LinkFrame

end Singularity
