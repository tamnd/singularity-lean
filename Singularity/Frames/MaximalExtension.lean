/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BlowupFrameStable
import Singularity.Frames.ChainConditionsIntegral
import Singularity.Frames.FlowSaturation
import Singularity.Frames.InvariantIntegralClosure
import Singularity.Frames.RestrictOpen
import Singularity.Frames.StableIntegralClosurePow
import Singularity.Frames.StableStepConstruction
import Singularity.Scheme.NormalizedBlowupProduct

/-!
# The maximal extension of a stable ideal from a torus stable open set

This file is item PC.9c, steps E1, E2 and X0, of Statement P on issue #1432 (Question 11.4.6). Let `A` be a link frame whose flows are all integral, `V` a torus stable open set of `A` with inclusion `j : U ⟶ X`, and `σ` a stable ideal of the restriction `A|V` (`LinkFrame.restrictOpen`). The maximal extension of `σ` is the push-forward `j_* σ̄` of the integral closure of `σ`. Its stalk at a point of `U` is the integral closure of the stalk of `σ`, and at any point `x` of `X` it is the set of germs whose restriction to `U` near `x` is integral over `σ`.

The maximal extension is a stable ideal of `A`. Its support is the closure of the support of `σ`, which lies in the support of `π`. For the flows, stability is tested on `X` itself, the normalized blowup of `X` along the unit ideal (`LinkFrame.isStable_of_coeffsIn_lift`): at every point `x` of the domain of the flow with `π_x = (g)`, the rescaled flow `∑ g^(N m) θ_m(F) T^m` must have coefficients in the stalk of `j_* σ̄` for every `F` in it. At a point of `U` this is Lemma SS for `A|V`: the coefficient `g^(N m) θ_m(F)` is integral over `σ̄`, hence lies in it, since `σ̄` is stable and integrally closed. The saturation argument (`LinkFrame.IsIntegralFlow.coeffsIn_map_lift_of_forall`) carries this to every point of `X` in the domain.

The maximal extension is invariant: the closure `σ̄` is invariant on `A|V`, the axes of a torus expansion of `A` carried to `K(U)` preserve its stalks, and push-forwards of preserved ideals are invariant (`LinkFrame.IsTorusExpansion.isInvariant_map`).

Step E2 applies this to the frame `A_Y` of the normalized blowup `f : Y ⟶ X` along a stable ideal `J` of `A`. For a stable ideal `σ` of `A_Y|V`, the ideals `K_d = f_*((J 𝒪_Y)^d j_* σ̄)` are stable ideals of `A` for every large `d` (`LinkFrame.isStable_compositeIdeal`), with pull-back `(J 𝒪_Y)^d j_* σ̄` and with `q ≫ f` the normalized blowup along `K_d` for every normalized blowup `q` along `j_* σ̄` (Proposition 6.2.10). Step X0 reads off the norms: at the image `u` of a point `w` of `U^beth`, `|K_d|_u = |J|_u^d |σ|_w`.

## Main definitions

* `Singularity.LinkFrame.StableOpen.maxExt`: the maximal extension `j_* σ̄`.

## Main results

* `Singularity.LinkFrame.StableOpen.isIntegralFlow_restrictOpen`: a flow of level `N` stays integral of level `N` on `A|V`.
* `Singularity.LinkFrame.StableOpen.stalkIdeal_maxExt`: the stalk at a point of `U` is the integral closure of the stalk of `σ`.
* `Singularity.LinkFrame.StableOpen.support_maxExt_subset`: the support lies in the support of `π`.
* `Singularity.LinkFrame.StableOpen.isInvariant_maxExt`: the maximal extension is invariant.
* `Singularity.LinkFrame.StableOpen.coeffsIn_maxExt`: the rescaled flows preserve the stalks of the maximal extension at every point of `X` in the domain of the flow.
* `Singularity.LinkFrame.StableOpen.isStable_maxExt`: the maximal extension is a stable ideal of `A`.
* `Singularity.LinkFrame.exists_isStable_compositeIdeal_maxExt`: for the frame of a normalized blowup along a stable ideal `J`, the push-forwards `f_*((J 𝒪_Y)^d j_* σ̄)` are stable for large `d`, with the pull-back (P1) and the composite blowup (P3) (step E2).
* `Singularity.LinkFrame.idealNorm_comap_compositeIdeal_maxExt`: the norms `|K_d|_u = |J|_u^d |σ|_w` (step X0).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory PowerSeries

universe u

namespace Singularity

/-- The map of local rings of the identity is the identity. -/
theorem stalkMap_id_apply {X : Scheme.{u}} (z : X) (f : X.presheaf.stalk z) :
    ((𝟙 X : X ⟶ X).stalkMap z).hom f = f := by
  rw [Scheme.Hom.stalkMap_id]
  rfl

namespace BethPoint

/-- **Norms of a composite ideal** (item PC.9c, step X0). Let `p : Y ⟶ X` and let the pull-back of `K_d = compositeIdeal p J J' d` to every point `z` of `Y` be `(J 𝒪_{Y,z})^d J'_z`. Then at the image of every point `w` of `Y^beth`, `|K_d| = |J|^d |J'|_w`. Both sides are norms of pull-backs to the centre of `w` (`BethPoint.idealNorm_comap`), and the norm is multiplicative (Proposition 7.1.6(2)). -/
theorem idealNorm_comap_compositeIdeal {X Y : Scheme.{u}} {p : Y ⟶ X} {J : X.IdealSheafData}
    {J' : Y.IdealSheafData} {d : ℕ}
    (hP : ∀ z, pullbackIdealAt p (compositeIdeal p J J' d) z =
      pullbackIdealAt p J z ^ d * stalkIdeal J' z) (w : BethPoint Y) :
    (w.comap p).idealNorm (compositeIdeal p J J' d) =
      (w.comap p).idealNorm J ^ d * w.idealNorm J' := by
  rw [idealNorm_comap, idealNorm_comap, ← w.idealNorm_pow, ← w.idealNorm_mul]
  simp only [idealNorm, norm]
  rw [stalkIdeal_comap, hP, stalkIdeal_mul, stalkIdeal_pow, stalkIdeal_comap]

end BethPoint

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- The identity of the scheme of a link frame is the normalized blowup along the unit ideal. -/
theorem isNormalizedBlowup_id_top (A : LinkFrame.{u} k) : IsNormalizedBlowup (𝟙 A.X) ⊤ := by
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.toBase
  exact isNormalizedBlowup_id (fun x => ⟨inferInstance, A.isIntegrallyClosed x⟩) fun x =>
    ⟨1, one_mem _, by rw [stalkIdeal_top, Ideal.map_top, Ideal.span_singleton_one]⟩

namespace StableOpen

variable (V : A.StableOpen)

/-- **Integral flows restrict.** A flow of `A` integral of level `N` is integral of level `N` on the restriction `A|V`, since the maps of local rings along the inclusion are isomorphisms and the boundary of `A|V` is the inverse image of the boundary of `A`. -/
theorem isIntegralFlow_restrictOpen {i : Fin A.chainLength} {N : ℕ} (hN : A.IsIntegralFlow i N) :
    (A.restrictOpen V).IsIntegralFlow i N :=
  ⟨hN.1, fun (z : V.U.toScheme) hz => isScaledIntegralAt_of_map (B := A.restrictOpen V) V.U.ι V.fieldEquiv.toRingHom
    (V.fieldEquiv_comp_algebraMap z) (ConcreteCategory.bijective_of_isIso (V.U.ι.stalkMap z)).2
    (stalkIdeal_comap A.boundary V.U.ι z).le (fun g => liftSeries_apply _ _ g)
    (hN.2 _ ((inDom_preimage rfl).1 hz))⟩

/-- The maximal extension `j_* σ̄` of an ideal sheaf `σ` on the open set `U` of `V`: the push-forward of its integral closure along the inclusion `j : U ⟶ X`. -/
noncomputable def maxExt (σ : V.U.toScheme.IdealSheafData) : A.X.IdealSheafData :=
  (integralClosurePowSheaf σ 1).map V.U.ι

/-- At a point of `U`, the stalk of the maximal extension is the integral closure of the stalk of `j_* σ`. -/
theorem stalkIdeal_maxExt (σ : V.U.toScheme.IdealSheafData) (u : V.U.toScheme) :
    stalkIdeal (V.maxExt σ) (V.U.ι u) =
      Algebra.integralClosurePow (stalkIdeal (σ.map V.U.ι) (V.U.ι u)) 1 :=
  stalkIdeal_map_integralClosurePowSheaf _ σ 1 u

/-- At a point `u` of `U`, the stalk of the maximal extension is carried by the isomorphism of local rings onto the integral closure of the stalk of `σ`. -/
theorem map_stalkIdeal_maxExt (σ : V.U.toScheme.IdealSheafData) (u : V.U.toScheme) :
    (stalkIdeal (V.maxExt σ) (V.U.ι u)).map (V.U.ι.stalkMap u).hom =
      Algebra.integralClosurePow (stalkIdeal σ u) 1 :=
  (stalkIdeal_map_of_isOpenImmersion V.U.ι _ u).symm.trans
    (stalkIdeal_integralClosurePowSheaf σ 1 u)

/-- **The support of the maximal extension** lies in the support of `π` if the support of `σ` lies in the support of `π 𝒪_U`. The support of a push-forward is the closure of the image of the support, and the integral closure has the same support as `σ`. -/
theorem support_maxExt_subset {σ : V.U.toScheme.IdealSheafData}
    (hσ : (σ.support : Set V.U.toScheme) ⊆ (A.boundary.comap V.U.ι).support) :
    ((V.maxExt σ).support : Set A.X) ⊆ A.boundary.support := by
  refine support_map_subset _ _ A.boundary.support.isClosed fun u hu => ?_
  rw [support_integralClosurePowSheaf σ one_ne_zero] at hu
  exact (mem_support_comap V.U.ι A.boundary u).1 (hσ hu)

/-- **The rescaled flows preserve the maximal extension at the points of `U`** (Lemma SS for `A|V`). Let `σ` be stable for `A|V`, let the flow `θ_i` be integral of level `N`, and let `u` be a point of `U` such that `θ_i` is read at `j u` and `π` is generated by `g` at `j u`. Then for every `F` in the stalk of `j_* σ̄` at `j u`, the series `∑ g^(N m) θ_{i,m}(F) T^m` has coefficients in that stalk. Through the isomorphism of local rings at `u`, the coefficient `g^(N m) θ_{i,m}(F)` is integral over the stalk of `σ̄`, which is stable for `A|V`, so it lies in the stalk of `σ̄`. -/
theorem coeffsIn_maxExt_of_mem {σ : V.U.toScheme.IdealSheafData}
    (hσ : (A.restrictOpen V).IsStable σ) {i : Fin A.chainLength} {N : ℕ}
    (hN : A.IsIntegralFlow i N) (u : V.U.toScheme) (hu : V.U.ι u ∈ A.Dom i)
    {g : A.X.presheaf.stalk (V.U.ι u)} (hg : stalkIdeal A.boundary (V.U.ι u) = Ideal.span {g})
    {F : A.X.presheaf.stalk (V.U.ι u)} (hF : F ∈ stalkIdeal (V.maxExt σ) (V.U.ι u)) :
    CoeffsIn (stalkIdeal (V.maxExt σ) (V.U.ι u))
      (rescale (algebraMap _ A.X.functionField g ^ N) (A.flow i (algebraMap _ _ F))) := by
  set e := (V.U.ι.stalkMap u).hom with he
  have hbij : Function.Bijective e := ConcreteCategory.bijective_of_isIso (V.U.ι.stalkMap u)
  have hmem : ∀ y, e y ∈ Algebra.integralClosurePow (stalkIdeal σ u) 1 →
      y ∈ stalkIdeal (V.maxExt σ) (V.U.ι u) := fun y hy => by
    rw [← V.map_stalkIdeal_maxExt σ u, ← Ideal.mem_comap,
      Ideal.comap_map_of_bijective _ hbij] at hy
    exact hy
  have hgC : stalkIdeal (A.restrictOpen V).boundary u = Ideal.span {e g} := by
    change stalkIdeal (A.boundary.comap V.U.ι) u = _
    rw [stalkIdeal_comap, pullbackIdealAt, hg, Ideal.map_span, Set.image_singleton]
  have hFC : e F ∈ stalkIdeal (integralClosurePowSheaf σ 1) u := by
    rw [stalkIdeal_integralClosurePowSheaf, ← V.map_stalkIdeal_maxExt σ u]
    exact Ideal.mem_map_of_mem _ hF
  intro m
  rcases m.eq_zero_or_pos with rfl | hm
  · refine ⟨F, hF, ?_⟩
    rw [coeff_rescale, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply,
      A.constantCoeff_flow]
  obtain ⟨y, hy, hyi⟩ := (V.isIntegralFlow_restrictOpen hN).exists_isIntegralOverIdeal_coeff
    (isStable_integralClosurePowSheaf hσ 1) (by rw [dom_restrictOpen]; exact hu) hgC hFC hm
  obtain ⟨y, rfl⟩ := hbij.2 y
  replace hyi : e y ∈ Algebra.integralClosurePow
      (Algebra.integralClosurePow (stalkIdeal σ u) 1) 1 := by
    rw [← stalkIdeal_integralClosurePowSheaf σ 1 u,
      ← Algebra.isIntegralOverIdeal_iff_mem_integralClosurePow]
    exact hyi
  refine ⟨y, hmem y (Algebra.integralClosurePow_le_of_le le_rfl 1 hyi), ?_⟩
  apply V.fieldEquiv.injective
  rw [V.fieldEquiv_algebraMap]
  refine hy.trans ?_
  rw [coeff_rescale, ← pow_mul, map_mul, map_pow, V.fieldEquiv_algebraMap]
  congr 1
  change coeff m (liftSeries V.fieldEquiv (A.flow i)
    (algebraMap _ V.U.toScheme.functionField (e F))) = _
  rw [← V.fieldEquiv_algebraMap, liftSeries_apply, coeff_map]
  rfl

/-- **The rescaled flows preserve the maximal extension** at every point of `X` in the domain of the flow. Let `σ` be stable for `A|V` and let the flow `θ_i` be integral of level `N`. At a point `x` of the domain of `θ_i` with `π_x = (g)`, the series `∑ g^(N m) θ_{i,m}(F) T^m` has coefficients in the stalk of `j_* σ̄` at `x` for every `F` in it. At the points of `U` this is `StableOpen.coeffsIn_maxExt_of_mem`; the saturation argument `IsIntegralFlow.coeffsIn_map_lift_of_forall`, for the identity of `X` as the normalized blowup along the unit ideal, does the rest. -/
theorem coeffsIn_maxExt {σ : V.U.toScheme.IdealSheafData}
    (hσ : (A.restrictOpen V).IsStable σ) {i : Fin A.chainLength} {N : ℕ}
    (hN : A.IsIntegralFlow i N) (x : A.X) (hx : x ∈ A.Dom i) {g : A.X.presheaf.stalk x}
    (hg : stalkIdeal A.boundary x = Ideal.span {g}) {F : A.X.presheaf.stalk x}
    (hF : F ∈ stalkIdeal (V.maxExt σ) x) :
    CoeffsIn (stalkIdeal (V.maxExt σ) x)
      (rescale (algebraMap _ A.X.functionField g ^ N) (A.flow i (algebraMap _ _ F))) := by
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have h := hN.coeffsIn_map_lift_of_forall (.of_field A.toBase) A.isStable_top
    A.isNormalizedBlowup_id_top (RingHom.id _) (fun z f => by erw [stalkMap_id_apply]; rfl)
    (A.flow i) (fun q => by rw [PowerSeries.map_id]; rfl) (A.constantCoeff_flow i) V.U.ι
    (integralClosurePowSheaf σ 1) (fun u hu gu hgu F' hF' => by
      erw [stalkMap_id_apply]
      exact V.coeffsIn_maxExt_of_mem hσ hN u hu hgu hF') x hx hg hF
  erw [stalkMap_id_apply] at h
  exact h

/-- The axes of a torus expansion, carried to `K(U)`, satisfy the axis relation for the weights of `A|V`: `θ(f) (1 + T)^((-ℓ_i)⁺) = f (1 + T)^((ℓ_i)⁺)` for `f` in the image of `K_ℓ`. This is the relation for `A` (`IsTorusExpansion.axis`) mapped along `K(X) ≅ K(U)`. -/
theorem liftSeries_axis_weight
    {τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField}
    (hτ : A.IsTorusExpansion τ) (i : Fin A.rank) (ℓ : Fin A.rank → ℤ)
    (f : V.U.toScheme.functionField) (hf : f ∈ (A.restrictOpen V).weight ℓ) :
    liftSeries V.fieldEquiv ((torusAxis i).comp τ) f * (1 + PowerSeries.X) ^ (-ℓ i).toNat =
      C f * (1 + PowerSeries.X) ^ (ℓ i).toNat := by
  obtain ⟨a, ha, rfl⟩ := hf
  have h := congrArg
    (PowerSeries.map (V.fieldEquiv : A.X.functionField →+* V.U.toScheme.functionField))
    (hτ.axis i ℓ a ha)
  rw [map_mul, map_mul, map_pow, map_pow, map_add, map_one, map_X, map_C] at h
  exact (congrArg (· * (1 + PowerSeries.X) ^ (-ℓ i).toNat) (liftSeries_apply _ _ a)).trans h

/-- **The maximal extension is invariant** (item PC.9c, step E1). Let `σ` be an invariant ideal of `A|V`. Then `j_* σ̄` is an invariant ideal of `A`. The closure `σ̄` is invariant (`IsInvariant.integralClosurePowSheaf`), so the axes of a torus expansion, carried to `K(U)`, preserve its stalks (`IsInvariant.coeffsIn_stalkIdeal_of_axis`), and the push-forward is invariant (`IsTorusExpansion.isInvariant_map`). -/
theorem isInvariant_maxExt {σ : V.U.toScheme.IdealSheafData}
    (hσ : (A.restrictOpen V).IsInvariant σ) : A.IsInvariant (V.maxExt σ) := by
  obtain ⟨τ, hτ⟩ := A.exists_isTorusExpansion
  have hσ' := hσ.integralClosurePowSheaf 1
  exact hτ.isInvariant_map (V.fieldEquiv : A.X.functionField →+* V.U.toScheme.functionField)
    (fun z f => V.fieldEquiv_algebraMap z f)
    (fun i => liftSeries V.fieldEquiv ((torusAxis i).comp τ)) (fun i q => liftSeries_apply _ _ q)
    _ fun i z F hF => hσ'.coeffsIn_stalkIdeal_of_axis i _ (V.liftSeries_axis_weight hτ i)
      (constantCoeff_liftSeries _ (hτ.constantCoeff_axis i)) z hF

/-- **The maximal extension is stable** (item PC.9c, step E1). Let every flow of `A` be integral and let `σ` be a stable ideal of the restriction `A|V`. Then the maximal extension `j_* σ̄` is a stable ideal of `A`. It is invariant by `StableOpen.isInvariant_maxExt`, the support is `StableOpen.support_maxExt_subset`, and the bound for the flows is `LinkFrame.isStable_of_coeffsIn_lift` for the identity of `X`, with `StableOpen.coeffsIn_maxExt`. -/
theorem isStable_maxExt (hint : ∀ i, ∃ N, A.IsIntegralFlow i N)
    {σ : V.U.toScheme.IdealSheafData} (hσ : (A.restrictOpen V).IsStable σ) :
    A.IsStable (V.maxExt σ) := by
  have hpb : ∀ z, pullbackIdealAt (𝟙 A.X) (V.maxExt σ) z = stalkIdeal (V.maxExt σ) z :=
    fun z => by
      rw [pullbackIdealAt, Scheme.Hom.stalkMap_id]
      erw [CommRingCat.hom_id, Ideal.map_id]
      rfl
  refine isStable_of_coeffsIn_lift A.isStable_top A.isNormalizedBlowup_id_top (RingHom.id _)
    (fun z => RingHom.ext fun f => by
      rw [RingHom.comp_apply, RingHom.comp_apply]
      erw [stalkMap_id_apply]
      rfl)
    A.flow (fun i q => by rw [PowerSeries.map_id]; rfl) (V.isInvariant_maxExt hσ.1)
    (V.support_maxExt_subset hσ.2.1)
    fun i => ?_
  obtain ⟨N, hN⟩ := hint i
  refine ⟨N, hN, fun z hz g hg F hF => ?_⟩
  rw [hpb] at hF ⊢
  erw [stalkMap_id_apply]
  exact V.coeffsIn_maxExt hσ hN z hz hg hF

/-- **The maximal extension has the norms of `σ`** (item PC.9c, step X0). At the image in `X` of a point `w` of `U^beth`, the norm of `j_* σ̄` is `|σ|_w`: the pull-back of `j_* σ̄` to the centre of `w` is the integral closure of the stalk of `σ`, which has the same norm (Proposition 7.1.6(3)). -/
theorem idealNorm_comap_maxExt (σ : V.U.toScheme.IdealSheafData) (w : BethPoint V.U.toScheme) :
    (w.comap V.U.ι).idealNorm (V.maxExt σ) = w.idealNorm σ := by
  rw [BethPoint.idealNorm_comap, ← pow_one (w.idealNorm σ),
    ← w.idealNorm_integralClosurePowSheaf σ 1]
  simp only [BethPoint.idealNorm, BethPoint.norm]
  rw [stalkIdeal_comap, pullbackIdealAt, V.map_stalkIdeal_maxExt,
    stalkIdeal_integralClosurePowSheaf]

end StableOpen

variable {J : A.X.IdealSheafData} {Y : Scheme.{u}} {f : Y ⟶ A.X} [IsIntegral Y]

/-- **Stable ideals from the maximal extension** (item PC.9c, step E2). Let every flow of `A` be integral, `J` a stable ideal of `A`, `f : Y ⟶ X` the normalized blowup along `J`, `V` a torus stable open set of the frame `A_Y` (`LinkFrame.blowupFrame`) and `σ` a stable ideal of `A_Y|V`. Then for every large `d` the ideal `K_d = f_*((J 𝒪_Y)^d j_* σ̄)` is a stable ideal of `A`, its pull-back to every point `z` of `Y` is `(J 𝒪_{Y,z})^d (j_* σ̄)_z` (P1), and for every normalized blowup `q` along `j_* σ̄` the composite `q ≫ f` is the normalized blowup along `K_d` (P3). The maximal extension is a stable ideal of `A_Y` (`StableOpen.isStable_maxExt`, whose flows are integral by `isIntegralFlow_blowupFrameOf`), so `isStable_compositeIdeal` applies; (P1) and (P3) are Proposition 6.2.10 (`IsNormalizedBlowup.exists_isNormalizedBlowup_comp`). -/
theorem exists_isStable_compositeIdeal_maxExt (hint : ∀ i, ∃ N, A.IsIntegralFlow i N)
    (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J) (V : (blowupFrame hint hJ hf).StableOpen)
    {σ : V.U.toScheme.IdealSheafData}
    (hσ : ((blowupFrame hint hJ hf).restrictOpen V).IsStable σ) :
    ∃ d₀, ∀ d ≥ d₀, A.IsStable (compositeIdeal f J (V.maxExt σ) d) ∧
      (∀ z, pullbackIdealAt f (compositeIdeal f J (V.maxExt σ) d) z =
        pullbackIdealAt f J z ^ d * stalkIdeal (Z := Y) (V.maxExt σ) z) ∧
      ∀ (Y' : Scheme.{u}) (q : Y' ⟶ Y), IsNormalizedBlowup q (V.maxExt σ) →
        IsNormalizedBlowup (q ≫ f) (compositeIdeal f J (V.maxExt σ) d) := by
  have hJ' := V.isStable_maxExt (fun i => (hint i).imp fun N hN =>
    isIntegralFlow_blowupFrameOf hint hJ hf (blowupChartCover hJ hf) hN) hσ
  obtain ⟨d₁, hd₁⟩ := isStable_compositeIdeal hint hJ hf hJ'
  have := A.isVariety
  have : IsNoetherian A.X := Reduction.isNoetherian_of_isVariety A.toBase
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  obtain ⟨d₂, hd₂⟩ := hf.exists_isNormalizedBlowup_comp (.of_field A.toBase)
    A.isIntegrallyClosed
    ((isNowhereDense_support_of_invertible A.boundary_invertible).mono hJ.2.1)
    ((isNowhereDense_support_of_invertible
      (blowupFrame hint hJ hf).boundary_invertible).mono hJ'.2.1)
  exact ⟨max d₁ d₂, fun d hd => ⟨hd₁ d (le_of_max_le_left hd),
    (hd₂ d (le_of_max_le_right hd)).1, (hd₂ d (le_of_max_le_right hd)).2.2⟩⟩

/-- **The norms of the extended ideal** (item PC.9c, step X0). In the setting of `exists_isStable_compositeIdeal_maxExt`, let `d` satisfy (P1). Then at the image `u` in `X` of a point `w` of `U^beth`, `|K_d|_u = |J|_u^d |σ|_w`. This is `BethPoint.idealNorm_comap_compositeIdeal` with `StableOpen.idealNorm_comap_maxExt`. -/
theorem idealNorm_comap_compositeIdeal_maxExt (hint : ∀ i, ∃ N, A.IsIntegralFlow i N)
    (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J) (V : (blowupFrame hint hJ hf).StableOpen)
    {σ : V.U.toScheme.IdealSheafData} {d : ℕ}
    (hP : ∀ z, pullbackIdealAt f (compositeIdeal f J (V.maxExt σ) d) z =
      pullbackIdealAt f J z ^ d * stalkIdeal (Z := Y) (V.maxExt σ) z)
    (w : BethPoint V.U.toScheme) :
    ((w.comap V.U.ι).comap f).idealNorm (compositeIdeal f J (V.maxExt σ) d) =
      ((w.comap V.U.ι).comap f).idealNorm J ^ d * w.idealNorm σ := by
  exact (BethPoint.idealNorm_comap_compositeIdeal hP (w.comap V.U.ι)).trans
    (congrArg (_ * ·) (V.idealNorm_comap_maxExt σ w))

end LinkFrame

end Singularity
