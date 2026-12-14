/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.SkeletonCover

/-!
# The retraction onto the skeleton

This file proves that the retraction `r` of Definition 7.5.2 of Volume 10 is defined at every point of the link of an snc pair over a field, the first step of Theorem 7.5.3(2). Let `w` be a point of the link with centre `x`, and `z_i`, `i ∈ T_x`, local equations at `x` of the components through `x`. The `z_i` are, up to units, part of a regular system of parameters of `𝒪_{X,x}`, so they generate a prime `𝔭`. Its point `η` of `X` is the generic point of the stratum `S_x` through `x` of `D_{T_x}`: the components through `η` are the components through `x`, the images of the `z_i` are local equations at `η` that generate its maximal ideal, and the multiplicities of the boundary along the components are the same at `η` and at `x`. The weights `α_i(w) = -log |z_i|_w` lie in the simplex `Δ_{S_x}`, since `e^{-1} = |π|_w = ∏ |z_i|_w^{m_i}`. So `r(w) = Φ_{S_x}(α(w))` exists.

The retraction also keeps the coordinates along the components of the boundary: `α_Z(r(w)) = α_Z(w)` for every component `Z`.

## Main results

* `Singularity.IsLocalEquations.boundaryMultiplicity_eq`: the multiplicities of the boundary along the components through `x` are the exponents of any expression `π_x = (∏ z_i^{e_i})` in local equations.
* `Singularity.IsLocalEquations.exists_isStratumPoint`: the generic point `η` of the stratum through `x` of `D_{T_x}`, with local equations and multiplicities at `η`.
* `Singularity.LinkPoint.seminorm_pos`: a point of the link has `|z_i| > 0` on local equations at its centre.
* `Singularity.LinkPoint.exists_isRetraction`: Definition 7.5.2, the retraction `r(w)` exists.
* `Singularity.LinkPoint.IsRetraction.componentWeight_eq`: Theorem 7.5.3(2), `α_Z(r(w)) = α_Z(w)` for every component `Z` of the boundary.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace

universe u

namespace Singularity

variable {X : Scheme.{u}} {π : X.IdealSheafData}

namespace IsLocalEquations

variable [IsLocallyNoetherian X] {x : X} {T : Finset (Set X)} {z : T → X.presheaf.stalk x}

/-- If `π_x = (∏ z_i^{e_i})` in local equations `z_i` at `x` of an snc pair, then `e_i` is the multiplicity of the boundary along the component `D_i`. The `z_i` are, up to units, distinct members of a regular system of parameters, so they are primes and none divides another. -/
theorem boundaryMultiplicity_eq (hπ : IsSncPair π) (hz : IsLocalEquations π x T z) {e : T → ℕ}
    (he : stalkIdeal π x = Ideal.span {∏ i, z i ^ e i}) (i : T) :
    boundaryMultiplicity π x i.1 = e i := by
  classical
  obtain ⟨s, hs, σ, hinj, hσs, hassoc, -⟩ := hz.exists_isRegularSystemOfParameters hπ
  have := isRegularLocalRing_of_isRegularSystemOfParameters hs
  have := Algebra.isDomain_of_isRegularLocalRing (X.presheaf.stalk x)
  have hp : Prime (z i) := (hassoc i).symm.prime (hs.prime (hσs i))
  have hrest : ¬ z i ∣ ∏ j ∈ Finset.univ.erase i, z j ^ e j := by
    rw [hp.dvd_finsetProd_iff]
    rintro ⟨j, hj, hdvd⟩
    have h1 : σ i ∣ σ j := by
      rw [← (hassoc i).dvd_iff_dvd_left, ← (hassoc j).dvd_iff_dvd_right]
      exact hp.dvd_of_dvd_pow hdvd
    exact hs.not_dvd_of_ne (hσs i) (hσs j) (hinj.ne (Finset.ne_of_mem_erase hj).symm) h1
  have hset : {n | stalkIdeal π x ≤ stalkIdeal (componentIdeal i.1) x ^ n} = Set.Iic (e i) := by
    ext n
    rw [Set.mem_ofPred_eq, Set.mem_Iic, he, hz.2 i, Ideal.span_singleton_pow,
      Ideal.span_singleton_le_span_singleton,
      ← Finset.mul_prod_erase Finset.univ (fun j => z j ^ e j) (Finset.mem_univ i)]
    constructor
    · intro h
      exact (pow_dvd_pow_iff hp.ne_zero hp.not_isUnit).mp (hp.pow_dvd_of_dvd_mul_right n hrest h)
    · intro h
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ h) _
  rw [boundaryMultiplicity, hset, csSup_Iic]

/-- The generic point of the stratum through `x`: let `z_i`, `i ∈ T_x`, be local equations at `x` of the components through `x` of an snc pair, with `T_x` nonempty. The `z_i` generate a prime of `𝒪_{X,x}`, whose point `η` of `X` is the generic point of a stratum. The components through `η` are the components through `x`, the images of the `z_i` are local equations at `η`, and the multiplicities of the boundary along them are the same at `η` and at `x`. -/
theorem exists_isStratumPoint [NoetherianSpace X] (hπ : IsSncPair π)
    (hz : IsLocalEquations π x T z) (hT : T.Nonempty) :
    ∃ (η : X) (h : η ⤳ x), IsStratumPoint π η ∧ componentsThrough π η = componentsThrough π x ∧
      IsLocalEquations π η T (fun i => (X.presheaf.stalkSpecializes h).hom (z i)) ∧
      ∀ i : T, boundaryMultiplicity π η i.1 = boundaryMultiplicity π x i.1 := by
  classical
  obtain ⟨s, hs, σ, -, hσs, hassoc, -⟩ := hz.exists_isRegularSystemOfParameters hπ
  have := isRegularLocalRing_of_isRegularSystemOfParameters hs
  have := Algebra.isDomain_of_isRegularLocalRing (X.presheaf.stalk x)
  -- the ideal `𝔭` generated by the `z_i` is prime
  have hPσ : Ideal.span (Set.range z) = Ideal.span (Set.range σ) := by
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self i))
        (Ideal.mem_span_singleton.mpr (hassoc i).symm.dvd)
    · rintro _ ⟨i, rfl⟩
      exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self i))
        (Ideal.mem_span_singleton.mpr (hassoc i).dvd)
  have hP : (Ideal.span (Set.range z)).IsPrime := by
    have himg : (fun a : s => (a : X.presheaf.stalk x)) ''
        {a : s | (a : X.presheaf.stalk x) ∈ Set.range σ} = Set.range σ := by
      ext b
      refine ⟨fun ⟨a, ha, hab⟩ => hab ▸ ha, fun hb => ⟨⟨b, ?_⟩, hb, rfl⟩⟩
      obtain ⟨i, rfl⟩ := hb
      exact hσs i
    have hrange : Ideal.span (Set.range fun a : s => (a : X.presheaf.stalk x)) =
        maximalIdeal (X.presheaf.stalk x) := by
      rw [← hs.1]
      congr 1
      ext b
      simp
    have hcard : ringKrullDim (X.presheaf.stalk x) = Fintype.card s := by
      rw [Fintype.card_coe]
      exact hs.2.symm
    rw [hPσ, ← himg]
    exact (Algebra.isPrime_and_height_span_image _ hrange hcard _).1
  -- its point `η`
  obtain ⟨η, h, hc, -, -⟩ := exists_specializes_comap_maximalIdeal x (Ideal.span (Set.range z))
  set φ := (X.presheaf.stalkSpecializes h).hom with hφ
  set z' : T → X.presheaf.stalk η := fun i => φ (z i) with hz'
  have hcη : X.fromSpecStalk x (Spec.map (X.presheaf.stalkSpecializes h)
      (closedPoint (X.presheaf.stalk η))) = η :=
    (congrArg (fun g : Spec (X.presheaf.stalk η) ⟶ X => g (closedPoint _))
      (Scheme.SpecMap_stalkSpecializes_fromSpecStalk h)).trans Scheme.fromSpecStalk_closedPoint
  have hmem : ∀ i : T, η ∈ i.1 := fun i => by
    rw [← hcη, hz.fromSpecStalk_mem_iff]
    change z i ∈ (maximalIdeal (X.presheaf.stalk η)).comap φ
    rw [hc]
    exact Ideal.subset_span ⟨i, rfl⟩
  have hcomp : componentsThrough π η = componentsThrough π x := by
    ext Z
    refine ⟨fun hZ => ⟨hZ.1, h.mem_closed (isClosed_of_mem_boundaryComponents hZ.1) hZ.2⟩,
      fun hZ => ⟨hZ.1, ?_⟩⟩
    have hZT : Z ∈ T := by
      rw [← Finset.mem_coe, hz.1]
      exact hZ
    exact hmem ⟨Z, hZT⟩
  have hz'loc : IsLocalEquations π η T z' := by
    refine ⟨hz.1.trans hcomp.symm, fun i => ?_⟩
    rw [stalkIdeal_eq_map_stalkSpecializes _ h, hz.2 i, Ideal.map_span, Set.image_singleton]
  -- the images of the `z_i` generate the maximal ideal at `η`
  have hspan : Ideal.span (Set.range z') = maximalIdeal (X.presheaf.stalk η) := by
    let := φ.toAlgebra
    have := isLocalization_atPrime_stalkSpecializes h _ hc
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span (Set.range z))
      (X.presheaf.stalk η), Ideal.map_span, ← Set.range_comp]
    rfl
  have hm : ∀ i : T, boundaryMultiplicity π η i.1 = boundaryMultiplicity π x i.1 := by
    refine hz'loc.boundaryMultiplicity_eq hπ (e := fun i => boundaryMultiplicity π x i.1) ?_
    rw [stalkIdeal_eq_map_stalkSpecializes _ h, hz.stalkIdeal_eq_span_prod_pow hπ, Ideal.map_span,
      Set.image_singleton, map_prod]
    exact congrArg (fun a => Ideal.span {a}) (Finset.prod_congr rfl fun i _ => map_pow φ (z i) _)
  exact ⟨η, h, hz'loc.isStratumPoint hπ hT hspan, hcomp, hz'loc, hm⟩

end IsLocalEquations

namespace LinkPoint

variable [IsLocallyNoetherian X]

omit [IsLocallyNoetherian X] in
/-- The norm `|I_Z|_w` of the ideal of a component `Z` through the centre of a point `w` of the beth space is the value `|z|_w` of a local equation of `Z`. -/
theorem idealNorm_componentIdeal (w : BethPoint X) {T : Finset (Set X)}
    {z : T → X.presheaf.stalk w.centre} (hz : IsLocalEquations π w.centre T z) (i : T) :
    w.idealNorm (componentIdeal i.1) = w.seminorm (z i) := by
  rw [BethPoint.idealNorm, hz.2 i]
  exact seminormIdeal_span_singleton w.le_one (z i)

omit [IsLocallyNoetherian X] in
/-- The norm `|I_Z|_w` of the ideal of a closed set `Z` is `1` if the centre of `w` is not on `Z`. -/
theorem idealNorm_componentIdeal_of_notMem (w : BethPoint X) {Z : Set X} (hZ : IsClosed Z)
    (hw : w.centre ∉ Z) : w.idealNorm (componentIdeal Z) = 1 := by
  have hs : w.centre ∉ (componentIdeal Z).support := by
    rw [componentIdeal_eq_vanishingIdeal hZ, ← SetLike.mem_coe,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact hw
  rw [BethPoint.idealNorm, stalkIdeal_eq_top_of_notMem hs]
  exact seminormIdeal_top w.le_one

/-- At the centre `x` of a point `w` of the link, with local equations `z_i`, `e^{-1} = |π|_w = ∏ |z_i|_w^{m_i}`, with `m_i` the multiplicities of the boundary. -/
theorem exp_neg_one_eq_prod (hπ : IsSncPair π) (w : LinkPoint X π) {T : Finset (Set X)}
    {z : T → X.presheaf.stalk w.centre} (hz : IsLocalEquations π w.centre T z) :
    Real.exp (-1) = ∏ i, w.seminorm (z i) ^ boundaryMultiplicity π w.centre i.1 := by
  rw [← w.idealNorm_boundary, BethPoint.idealNorm, hz.stalkIdeal_eq_span_prod_pow hπ,
    BethPoint.norm, seminormIdeal_span_singleton w.le_one, map_prod]
  exact Finset.prod_congr rfl fun i _ => map_pow w.seminorm (z i) _

/-- At the centre `x` of a point `w` of the link, local equations `z_i` have `|z_i|_w > 0`: `e^{-1} = ∏ |z_i|_w^{m_i}` with every `m_i ≥ 1`. -/
theorem seminorm_pos (hπ : IsSncPair π) (w : LinkPoint X π) {T : Finset (Set X)}
    {z : T → X.presheaf.stalk w.centre} (hz : IsLocalEquations π w.centre T z) (i : T) :
    0 < w.seminorm (z i) := by
  classical
  have hπw := exp_neg_one_eq_prod hπ w hz
  refine (apply_nonneg w.seminorm (z i)).lt_of_ne fun h0 => ?_
  have h1 := hz.one_le_boundaryMultiplicity hπ i
  have : ∏ j, w.seminorm (z j) ^ boundaryMultiplicity π w.centre j.1 = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by rw [← h0]; exact zero_pow (by omega))
  rw [this] at hπw
  exact (Real.exp_pos _).ne' hπw

/-- At the centre `x` of a point `w` of the link, with local equations `z_i`, the weights `α_i(w) = -log |z_i|_w` lie in the simplex `Δ`: `e^{-1} = |π|_w = ∏ |z_i|_w^{m_i}` with every `m_i ≥ 1`. The set `T_x` is nonempty, since `|π|_w < 1`. -/
theorem componentWeight_mem_stratumSimplex (hπ : IsSncPair π) (w : LinkPoint X π)
    {T : Finset (Set X)} {z : T → X.presheaf.stalk w.centre}
    (hz : IsLocalEquations π w.centre T z) :
    T.Nonempty ∧ (fun i : T => w.componentWeight i.1) ∈ stratumSimplex π w.centre T := by
  classical
  have hπw := exp_neg_one_eq_prod hπ w hz
  have hpos := seminorm_pos hπ w hz
  have hw : ∀ i : T, w.componentWeight i.1 = -Real.log (w.seminorm (z i)) := fun i => by
    rw [componentWeight, idealNorm_componentIdeal w.toBethPoint hz i]
  refine ⟨?_, fun i => ?_, ?_⟩
  · by_contra hT
    rw [Finset.not_nonempty_iff_eq_empty] at hT
    have : IsEmpty T := ⟨fun i => by simpa [hT] using i.2⟩
    rw [Finset.univ_eq_empty, Finset.prod_empty] at hπw
    exact (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)).ne hπw
  · show 0 ≤ w.componentWeight i.1
    rw [hw i, neg_nonneg]
    exact Real.log_nonpos (apply_nonneg _ _) (w.le_one _)
  · have hlog := congrArg Real.log hπw
    rw [Real.log_exp, Real.log_prod (fun i _ => (pow_pos (hpos i) _).ne')] at hlog
    simp only [Real.log_pow] at hlog
    simp only [hw, mul_neg, Finset.sum_neg_distrib]
    linarith

/-- Definition 7.5.2, the retraction is defined: for an snc pair `(X, π)` over a field `k`, every point `w` of the link has an image `r(w)`, the point `Φ_{S_x}(α(w))` at the generic point of the stratum `S_x` through the centre `x` of `w`. -/
theorem exists_isRetraction [NoetherianSpace X] {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    (hπ : IsSncPair π) (w : LinkPoint X π) : ∃ u : LinkPoint X π, w.IsRetraction u := by
  obtain ⟨T, z, hz⟩ := hπ.exists_isLocalEquations w.centre
  obtain ⟨hT, h0, hsum⟩ := componentWeight_mem_stratumSimplex hπ w hz
  obtain ⟨η, h, hη, hcomp, hz', hm⟩ := hz.exists_isStratumPoint hπ hT
  have hα : (fun i : T => w.componentWeight i.1) ∈ stratumSimplex π η T := by
    refine ⟨h0, ?_⟩
    simp only [hm]
    exact hsum
  obtain ⟨u, hu⟩ := exists_isMonomialAt_of_isStratumPoint_of_hom f hπ hη hz' hα
  exact ⟨u, η, hη, h, hcomp, T, _, hz', hu⟩

omit [IsLocallyNoetherian X] in
/-- The coordinate `α_Z(w) = -log |I_Z|_w` is nonnegative, since `0 ≤ |I_Z|_w ≤ 1`. -/
theorem componentWeight_nonneg (w : LinkPoint X π) (Z : Set X) : 0 ≤ w.componentWeight Z := by
  rw [componentWeight, neg_nonneg]
  exact Real.log_nonpos (w.idealNorm_nonneg _) (w.idealNorm_le_one _)

/-- Theorem 7.5.3(2), the retraction keeps the coordinates along the components of the boundary: if `u = r(w)`, for an snc pair over a field `k`, then `α_Z(u) = α_Z(w)` for every component `Z`. For `Z` through the centre of `w`, `|I_Z|_u` is the value `e^{-α_Z(w)}` of the monomial seminorm on a local equation of `Z`. Otherwise neither centre lies on `Z`, and both coordinates are `0`. -/
theorem IsRetraction.componentWeight_eq {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    (hπ : IsSncPair π) {w u : LinkPoint X π} (hwu : w.IsRetraction u) {Z : Set X}
    (hZ : Z ∈ boundaryComponents π) : u.componentWeight Z = w.componentWeight Z := by
  obtain ⟨η, hη, hηx, hcomp, T, z, hz, hu⟩ := hwu
  have hZcl := isClosed_of_mem_boundaryComponents hZ
  by_cases hZx : w.centre ∈ Z
  · have hZT : Z ∈ T := by
      rw [← Finset.mem_coe, hz.1, hcomp]
      exact ⟨hZ, hZx⟩
    let : Algebra k (X.presheaf.stalk η) := RingHom.toAlgebra
      ((X.presheaf.germ ⊤ η trivial).hom.comp (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))
    obtain ⟨hzm, hd⟩ := hz.isRegularSystemOfParameters_of_isStratumPoint hπ hη
    have := hπ.isRegularScheme η
    have hexp := exists_hasPowerSeriesExpansion (k := k) hzm hd
    have hα0 : 0 ≤ fun i : T => w.componentWeight i.1 := fun i => w.componentWeight_nonneg i.1
    have hn : u.idealNorm (componentIdeal Z) = Real.exp (-w.componentWeight Z) := by
      rw [hu.idealNorm_eq,
        show stalkIdeal (componentIdeal Z) η = Ideal.span {z ⟨Z, hZT⟩} from hz.2 ⟨Z, hZT⟩]
      exact (seminormIdeal_span_singleton (v := monomialRingSeminorm z _ hα0 hexp)
        (monomialNorm_le_one _ _) _).trans (monomialNorm_apply_self hα0 hexp ⟨Z, hZT⟩)
    rw [componentWeight, hn, Real.log_exp, neg_neg]
  · obtain ⟨hcu, -⟩ := hu
    have hZu : u.centre ∉ Z := fun h => hZx (hηx.mem_closed hZcl (hcu.mem_closed hZcl h))
    rw [componentWeight, componentWeight, idealNorm_componentIdeal_of_notMem _ hZcl hZu,
      idealNorm_componentIdeal_of_notMem _ hZcl hZx]

end LinkPoint

end Singularity
