/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.SkeletonDisjoint
import Singularity.Link.SkeletonFace

/-!
# The open cells cover the skeleton

This file proves the existence half of the second claim of Theorem 7.5.3(1) of Volume 10: every point `u = Φ_S(α)` of the skeleton is `Φ_{S'}(α')` with all coordinates of `α'` positive, for the stratum `S'` whose generic point is the centre `c` of `u`. With the uniqueness half (`Singularity.LinkPoint.eq_of_isMonomialAt_of_isStratumPoint`), the open cells partition the skeleton.

The book reads `Φ_S(α)` as a point of the face of `Δ_S` where `α_i > 0`. The centre `c` of `u` corresponds to the prime `𝔭_α = (z_i : α_i > 0)` of `𝒪_{X,η}`, the components through `c` are the `D_i` with `α_i > 0`, and the images of these `z_i` are local equations at `c` that generate the maximal ideal of `𝒪_{X,c}` (`Singularity.BethPoint.IsMonomialAt.isMonomialAt_centre`). The point `c` is the generic point of a stratum by the criterion `Singularity.IsLocalEquations.isStratumPoint`: if local equations at `x` generate the maximal ideal of `𝒪_{X,x}`, then the closure of `x` is a connected component of `D_{T_x}`.

## Main results

* `Singularity.IsSncPair.exists_isLocalEquations`: local equations of the components of the boundary exist at every point of an snc pair.
* `Singularity.IsLocalEquations.specializes_of_mem_sInter`: if local equations at `x` generate the maximal ideal, then every generization in `D_{T_x}` of a specialization of `x` is a specialization of `x`.
* `Singularity.IsLocalEquations.isStratumPoint`: if local equations at `x` generate the maximal ideal, then `x` is the generic point of a stratum.
* `Singularity.LinkPoint.exists_isMonomialAt_centre`: a point `Φ_S(α)` of the skeleton is `Φ_{S'}(α')` with all `α'_i > 0`, for the stratum `S'` with generic point the centre.
* `Singularity.LinkPoint.existsUnique_of_mem_skeleton`: Theorem 7.5.3(1), the open cells partition the skeleton.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace

universe u

namespace Singularity

variable {X : Scheme.{u}} {π : X.IdealSheafData}

namespace IsLocalEquations

variable {x : X} {T : Finset (Set X)} {z : T → X.presheaf.stalk x}

/-- A generization of `x`, given by a prime `q` of `𝒪_{X,x}`, lies on the component `D_i` through `x` if and only if the local equation `z_i` lies in `q`. -/
theorem fromSpecStalk_mem_iff (hz : IsLocalEquations π x T z) (i : T)
    (q : Spec (X.presheaf.stalk x)) : X.fromSpecStalk x q ∈ i.1 ↔ z i ∈ q.asIdeal := by
  have hcl : IsClosed i.1 := isClosed_of_mem_boundaryComponents (hz.mem_componentsThrough i).1
  rw [← Ideal.span_singleton_le_iff_mem, ← hz.2 i, componentIdeal_eq_vanishingIdeal hcl,
    ← fromSpecStalk_mem_support_iff, ← SetLike.mem_coe,
    Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact Iff.rfl

end IsLocalEquations

/-- Local equations of the components of the boundary exist at every point `y` of an snc pair. The boundary is `(∏_{t} t)` at `y` for part `t` of a regular system of parameters, each component through `y` has a member of `t` as local equation, and distinct components have distinct equations, so there are finitely many components through `y`. -/
theorem IsSncPair.exists_isLocalEquations [IsLocallyNoetherian X] (hπ : IsSncPair π) (y : X) :
    ∃ (T : Finset (Set X)) (z : T → X.presheaf.stalk y), IsLocalEquations π y T z := by
  classical
  have hsupp : ((Scheme.IdealSheafData.vanishingIdeal π.support).support : Set X) = π.support :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal _
  obtain ⟨s, hs, t, hts, hDt⟩ := hπ.isSncDivisor y
  have hmax : ∀ Z : componentsThrough π y,
      Maximal (fun Z : Set X => IsIrreducible Z ∧ Z ⊆ π.support) Z.1 := fun Z => Z.2.1
  have hcl : ∀ Z : componentsThrough π y, IsClosed Z.1 := fun Z =>
    isClosed_of_mem_boundaryComponents Z.2.1
  have hσ : ∀ Z : componentsThrough π y, ∃ a ∈ t,
      stalkIdeal (Scheme.IdealSheafData.vanishingIdeal ⟨Z.1, hcl Z⟩) y = Ideal.span {a} := by
    intro Z
    have hmaxD : Maximal (fun Z : Set X => IsIrreducible Z ∧
        Z ⊆ (Scheme.IdealSheafData.vanishingIdeal π.support).support) Z.1 := by
      rw [hsupp]
      exact hmax Z
    exact exists_mem_stalkIdeal_vanishingIdeal_eq_span hs hts hDt ⟨Z.1, hcl Z⟩ hmaxD Z.2.2
  choose σ hσt hσ using hσ
  have hle : ∀ Z Z' : componentsThrough π y, σ Z = σ Z' → Z.1 ⊆ Z'.1 := fun Z Z' h =>
    subset_of_stalkIdeal_vanishingIdeal_le (Z := ⟨Z.1, hcl Z⟩) (Z' := ⟨Z'.1, hcl Z'⟩)
      (hmax Z).prop.1 Z.2.2 (le_of_eq (by rw [hσ, hσ, h]))
  have : Finite (componentsThrough π y) :=
    Finite.of_injective (fun Z => (⟨σ Z, hσt Z⟩ : t)) fun Z Z' h =>
      Subtype.ext ((hle Z Z' (congrArg Subtype.val h)).antisymm
        (hle Z' Z (congrArg Subtype.val h).symm))
  have hfin := Set.toFinite (componentsThrough π y)
  refine ⟨hfin.toFinset, fun i => σ ⟨i.1, hfin.mem_toFinset.mp i.2⟩, hfin.coe_toFinset,
    fun i => ?_⟩
  rw [componentIdeal_eq_vanishingIdeal (hcl ⟨i.1, hfin.mem_toFinset.mp i.2⟩)]
  exact hσ _

namespace IsLocalEquations

variable [IsLocallyNoetherian X] {x : X} {T : Finset (Set X)} {z : T → X.presheaf.stalk x}

/-- Let `z_i` be local equations at `x` that generate the maximal ideal of `𝒪_{X,x}`, let `y` be a specialization of `x`, and let `ξ` be a generization of `y` that lies on every component through `x`. Then `ξ` is a specialization of `x`.

At `y`, the local equations `z'_i` of the components through `x` are, up to units, part of a regular system of parameters, so they generate a prime `P` of `𝒪_{X,y}`. Its point `p` of `X` is a generization of `x` and of `ξ`, and it lies on every component through `x`. So `P` gives a prime of `𝒪_{X,x}` that contains every `z_i`, the maximal ideal, and `p = x`. -/
theorem specializes_of_mem_sInter (hπ : IsSncPair π) (hz : IsLocalEquations π x T z)
    (hzm : Ideal.span (Set.range z) = maximalIdeal (X.presheaf.stalk x)) {y ξ : X}
    (hxy : x ⤳ y) (hξy : ξ ⤳ y) (hξ : ξ ∈ ⋂₀ componentsThrough π x) : x ⤳ ξ := by
  classical
  obtain ⟨T', z', hz'⟩ := hπ.exists_isLocalEquations y
  obtain ⟨s, hs, σ, -, hσs, hassoc, -⟩ := hz'.exists_isRegularSystemOfParameters hπ
  have := isRegularLocalRing_of_isRegularSystemOfParameters hs
  have := Algebra.isDomain_of_isRegularLocalRing (X.presheaf.stalk y)
  set A : Set T' := {i | i.1 ∈ componentsThrough π x} with hA
  -- the ideal `P` of `𝒪_{X,y}` generated by the local equations of the components through `x`
  have hPσ : Ideal.span (z' '' A) = Ideal.span (σ '' A) := by
    have key : ∀ i, Ideal.span {z' i} = Ideal.span {σ i} := fun i =>
      Ideal.span_singleton_eq_span_singleton.mpr (hassoc i)
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨i, hi, rfl⟩
      have h : z' i ∈ Ideal.span {σ i} := key i ▸ Ideal.mem_span_singleton_self _
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (Ideal.subset_span (Set.mem_image_of_mem σ hi))) h
    · rintro _ ⟨i, hi, rfl⟩
      have h : σ i ∈ Ideal.span {z' i} := (key i).symm ▸ Ideal.mem_span_singleton_self _
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (Ideal.subset_span (Set.mem_image_of_mem z' hi))) h
  have hP : (Ideal.span (z' '' A)).IsPrime := by
    have himg : (fun a : s => (a : X.presheaf.stalk y)) ''
        {a : s | (a : X.presheaf.stalk y) ∈ σ '' A} = σ '' A := by
      ext b
      refine ⟨fun ⟨a, ha, hab⟩ => hab ▸ ha, fun hb => ⟨⟨b, ?_⟩, hb, rfl⟩⟩
      obtain ⟨i, -, rfl⟩ := hb
      exact hσs i
    have hrange : Ideal.span (Set.range fun a : s => (a : X.presheaf.stalk y)) =
        maximalIdeal (X.presheaf.stalk y) := by
      rw [← hs.1]
      congr 1
      ext b
      simp
    have hcard : ringKrullDim (X.presheaf.stalk y) = Fintype.card s := by
      rw [Fintype.card_coe]
      exact hs.2.symm
    rw [hPσ, ← himg]
    exact (Algebra.isPrime_and_height_span_image _ hrange hcard _).1
  set P := Ideal.span (z' '' A)
  set p := X.fromSpecStalk y ⟨P, hP⟩
  -- generizations of `y` are points of `Spec 𝒪_{X,y}`
  have hgen : ∀ {ζ : X}, ζ ⤳ y → ∃ q : Spec (X.presheaf.stalk y), X.fromSpecStalk y q = ζ :=
    fun {ζ} h => by
      have : ζ ∈ Set.range (X.fromSpecStalk y) := by
        rw [Scheme.range_fromSpecStalk]
        exact h
      exact this
  have hTT' : ∀ Z ∈ componentsThrough π x, Z ∈ T' := fun Z hZ => by
    rw [← Finset.mem_coe, hz'.1]
    exact ⟨hZ.1, hxy.mem_closed (isClosed_of_mem_boundaryComponents hZ.1) hZ.2⟩
  -- `P` lies in the prime of any generization of `y` on all the components through `x`
  have hPle : ∀ q : Spec (X.presheaf.stalk y),
      X.fromSpecStalk y q ∈ ⋂₀ componentsThrough π x → P ≤ q.asIdeal := fun q hq => by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    exact (hz'.fromSpecStalk_mem_iff i q).mp (hq i.1 hi)
  have hsp : ∀ q : Spec (X.presheaf.stalk y),
      X.fromSpecStalk y q ∈ ⋂₀ componentsThrough π x → p ⤳ X.fromSpecStalk y q := fun q hq =>
    (X.fromSpecStalk y).base.hom.map_specializes
      ((PrimeSpectrum.le_iff_specializes ⟨P, hP⟩ q).mp (hPle q hq))
  obtain ⟨qx, hqx⟩ := hgen hxy
  obtain ⟨qξ, hqξ⟩ := hgen hξy
  have hpx : p ⤳ x := hqx ▸ hsp qx (by rw [hqx]; exact fun Z hZ => hZ.2)
  have hpξ : p ⤳ ξ := hqξ ▸ hsp qξ (by rw [hqξ]; exact hξ)
  -- `p` is `x`
  obtain ⟨q', hq'⟩ : ∃ q' : Spec (X.presheaf.stalk x), X.fromSpecStalk x q' = p := by
    have : p ∈ Set.range (X.fromSpecStalk x) := by
      rw [Scheme.range_fromSpecStalk]
      exact hpx
    exact this
  have hpZ : ∀ i : T, p ∈ i.1 := fun i => by
    have hi : i.1 ∈ componentsThrough π x := hz.mem_componentsThrough i
    exact (hz'.fromSpecStalk_mem_iff ⟨i.1, hTT' i.1 hi⟩ ⟨P, hP⟩).mpr
      (Ideal.subset_span ⟨⟨i.1, hTT' i.1 hi⟩, hi, rfl⟩)
  have hmq : maximalIdeal (X.presheaf.stalk x) ≤ q'.asIdeal := by
    rw [← hzm, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact (hz.fromSpecStalk_mem_iff i q').mp (hq' ▸ hpZ i)
  have hq'c : q' = closedPoint (X.presheaf.stalk x) :=
    PrimeSpectrum.ext ((maximalIdeal.isMaximal _).eq_of_le q'.isPrime.ne_top hmq).symm
  rw [hq'c, Scheme.fromSpecStalk_closedPoint] at hq'
  exact hq' ▸ hpξ

/-- A criterion for the generic point of a stratum: if local equations `z_i` at `x`, for a nonempty set `T_x` of components through `x`, generate the maximal ideal of `𝒪_{X,x}`, then `x` is the generic point of a stratum, the closure of `x` is the connected component through `x` of `D_{T_x}`.

Write `D_{T_x}` as a finite union of closed irreducible sets `t`. If such a `t` meets the closure of `x` at a point `a`, then the generic point of `t` is a specialization of `x` (`specializes_of_mem_sInter`), so `t` lies in the closure of `x`. So the closure of `x` and the union of the other `t` are disjoint closed sets that cover `D_{T_x}`, and the connected component through `x` lies in the closure of `x`. -/
theorem isStratumPoint [NoetherianSpace X] (hπ : IsSncPair π) (hz : IsLocalEquations π x T z)
    (hT : T.Nonempty) (hzm : Ideal.span (Set.range z) = maximalIdeal (X.presheaf.stalk x)) :
    IsStratumPoint π x := by
  have hD : IsClosed (⋂₀ componentsThrough π x) :=
    isClosed_sInter fun Z hZ => isClosed_of_mem_boundaryComponents hZ.1
  have hxD : x ∈ ⋂₀ componentsThrough π x := fun Z hZ => hZ.2
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · obtain ⟨Z, hZ⟩ := hT
    refine ⟨Z, ?_⟩
    rw [← hz.1]
    exact hZ
  · exact IsPreconnected.subset_connectedComponentIn
      (IsConnected.isPreconnected
        (IsIrreducible.isConnected (IsIrreducible.closure (isIrreducible_singleton (x := x)))))
      (subset_closure (Set.mem_singleton x))
      (closure_minimal (Set.singleton_subset_iff.mpr hxD) hD)
  · obtain ⟨S, hSf, hScl, hSirr, hDS⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hD
    set U := ⋃₀ {t ∈ S | ¬ t ⊆ closure {x}} with hU
    have hUcl : IsClosed U :=
      (hSf.subset fun t ht => ht.1).isClosed_sUnion fun t ht => hScl t ht.1
    have hcov : ⋂₀ componentsThrough π x ⊆ closure {x} ∪ U := by
      intro a ha
      rw [hDS] at ha
      obtain ⟨t, ht, hat⟩ := ha
      by_cases htx : t ⊆ closure {x}
      · exact Or.inl (htx hat)
      · exact Or.inr ⟨t, ⟨ht, htx⟩, hat⟩
    have hdisj : closure {x} ∩ U = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun a ⟨hxa, t, ⟨ht, htx⟩, hat⟩ => htx ?_
      obtain ⟨ξ, hξ⟩ : ∃ ξ, closure {ξ} = t :=
        ⟨_, (hSirr t ht).closure_genericPoint (hScl t ht)⟩
      have hξt : ξ ∈ t := hξ ▸ subset_closure (Set.mem_singleton ξ)
      have hξD : ξ ∈ ⋂₀ componentsThrough π x := by
        rw [hDS]
        exact ⟨t, ht, hξt⟩
      have hξa : ξ ⤳ a := by
        rw [specializes_iff_mem_closure, hξ]
        exact hat
      have hxξ := hz.specializes_of_mem_sInter hπ hzm (specializes_iff_mem_closure.mpr hxa)
        hξa hξD
      rw [← hξ]
      exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hxξ))
        isClosed_closure
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_connectedComponentIn
        _ _ isClosed_closure hUcl ((connectedComponentIn_subset _ _).trans hcov)
        (by rw [hdisj, Set.inter_empty]) with h | h
    · exact h
    · have hx : x ∈ closure {x} ∩ U :=
        ⟨subset_closure (Set.mem_singleton x), h (mem_connectedComponentIn hxD)⟩
      rw [hdisj] at hx
      exact absurd hx (Set.notMem_empty x)

end IsLocalEquations

namespace LinkPoint

/-- Theorem 7.5.3(1), the open cells cover the skeleton: let `u = Φ_S(α)` be a point of the skeleton, the monomial point with weights `α ∈ Δ_S` in local equations `z_i` at the generic point `η` of a stratum `S`. Then the centre `c` of `u` is the generic point of a stratum `S'`, and `u = Φ_{S'}(α')` with all coordinates of `α' ∈ Δ_{S'}` positive.

The components through `c` are the `D_i` with `α_i > 0`, and the images `z'_i` of these `z_i` are local equations at `c` that generate the maximal ideal of `𝒪_{X,c}`, so `c` is the generic point of a stratum. The point `u` is the monomial point of `𝒪_{X,c}` with the weights `α'_i = α_i` in the `z'_i` (`BethPoint.IsMonomialAt.isMonomialAt_centre`), and `e^{-∑ m'_i α'_i} = |π|_u = e^{-1}`, with `m'_i` the multiplicities at `c`. -/
theorem exists_isMonomialAt_centre [IsLocallyNoetherian X] [NoetherianSpace X]
    (hπ : IsSncPair π) {u : LinkPoint X π} {η : X} (hη : IsStratumPoint π η)
    {T : Finset (Set X)} {z : T → X.presheaf.stalk η} (hz : IsLocalEquations π η T z)
    {α : T → ℝ} (hα : α ∈ stratumSimplex π η T) (hu : u.IsMonomialAt η z α) {k : Type*}
    [Field k] [Algebra k (X.presheaf.stalk u.centre)] [Algebra k (X.presheaf.stalk η)] :
    IsStratumPoint π u.centre ∧ ∃ (T' : Finset (Set X)) (z' : T' → X.presheaf.stalk u.centre),
      IsLocalEquations π u.centre T' z' ∧ ∃ α' ∈ stratumSimplex π u.centre T',
        (∀ i, 0 < α' i) ∧ u.IsMonomialAt u.centre z' α' := by
  classical
  obtain ⟨hzm, hd⟩ := hz.isRegularSystemOfParameters_of_isStratumPoint hπ hη
  have := hπ.isRegularScheme η
  have := hπ.isRegularScheme u.centre
  have hexp := exists_hasPowerSeriesExpansion (k := k) hzm hd
  have hα0 : 0 ≤ α := fun i => hα.1 i
  set T' := T.filter fun Z => ∃ h : Z ∈ T, 0 < α ⟨Z, h⟩ with hT'
  let j : T' → T := fun i => ⟨i.1, (Finset.mem_filter.mp i.2).1⟩
  have hj : ∀ i, 0 < α i ↔ i ∈ Set.range j := fun i => by
    refine ⟨fun hi => ⟨⟨i.1, Finset.mem_filter.mpr ⟨i.2, i.2, hi⟩⟩, rfl⟩, ?_⟩
    rintro ⟨i', rfl⟩
    obtain ⟨_, hpos⟩ := (Finset.mem_filter.mp i'.2).2
    exact hpos
  have hjinj : Function.Injective j := fun a b h =>
    Subtype.ext (congrArg (fun i : T => i.1) h)
  obtain ⟨h, hcomap, hspan, hexp', hmono⟩ :=
    BethPoint.IsMonomialAt.isMonomialAt_centre (k := k) hα0 hzm hd hexp hu hj hjinj
  set φ := (X.presheaf.stalkSpecializes h).hom with hφ
  set z' : T' → X.presheaf.stalk u.centre := fun i' => φ (z (j i')) with hz'
  have hα' : 0 ≤ α ∘ j := fun i' => hα.1 (j i')
  -- the components through the centre are the `D_i` with `α_i > 0`
  have hc : X.fromSpecStalk η (Spec.map (X.presheaf.stalkSpecializes h)
      (closedPoint (X.presheaf.stalk u.centre))) = u.centre :=
    (congrArg (fun g : Spec (X.presheaf.stalk u.centre) ⟶ X => g (closedPoint _))
      (Scheme.SpecMap_stalkSpecializes_fromSpecStalk h)).trans Scheme.fromSpecStalk_closedPoint
  have hmemc : ∀ i : T, u.centre ∈ i.1 ↔ 0 < α i := fun i => by
    rw [← hc, hz.fromSpecStalk_mem_iff]
    change z i ∈ (maximalIdeal (X.presheaf.stalk u.centre)).comap φ ↔ _
    rw [hcomap, ← monomialNorm_lt_one_iff_of_hasPowerSeriesExpansion hα0 hexp,
      monomialNorm_apply_self hα0 hexp, Real.exp_lt_one_iff, neg_lt_zero]
  have hz'loc : IsLocalEquations π u.centre T' z' := by
    refine ⟨?_, fun i' => ?_⟩
    · ext Z
      rw [hT', Finset.coe_filter, Set.mem_ofPred_eq]
      refine ⟨fun ⟨hZ, hZ', hpos⟩ => ⟨(hz.mem_componentsThrough ⟨Z, hZ⟩).1,
        (hmemc ⟨Z, hZ'⟩).mpr hpos⟩, fun hZ => ?_⟩
      have hZT : Z ∈ T := by
        rw [← Finset.mem_coe, hz.1]
        exact ⟨hZ.1, h.mem_closed (isClosed_of_mem_boundaryComponents hZ.1) hZ.2⟩
      exact ⟨hZT, hZT, (hmemc ⟨Z, hZT⟩).mp hZ.2⟩
    · rw [stalkIdeal_eq_map_stalkSpecializes _ h,
        show stalkIdeal (componentIdeal i'.1) η = Ideal.span {z (j i')} from hz.2 (j i'),
        Ideal.map_span, Set.image_singleton]
  -- the weights lie in the simplex of the stratum through the centre
  have hEW : exponentWeight (α ∘ j) (fun i' => boundaryMultiplicity π u.centre i'.1) = 1 := by
    have hn : Real.exp (-1) = Real.exp (-exponentWeight (α ∘ j)
        (fun i' => boundaryMultiplicity π u.centre i'.1)) := by
      rw [← u.idealNorm_boundary, hmono.idealNorm_eq, hz'loc.stalkIdeal_eq_span_prod_pow hπ,
        ← monomialNorm_prod_pow hα' hexp']
      exact seminormIdeal_span_singleton (v := monomialRingSeminorm z' (α ∘ j) hα' hexp')
        (monomialNorm_le_one _ _) _
    have := Real.exp_injective hn
    linarith
  have hT'ne : T'.Nonempty := by
    by_contra hne
    have h0 : ∀ i : T, α i = 0 := fun i =>
      le_antisymm (not_lt.mp fun hi => hne ⟨i.1, Finset.mem_filter.mpr ⟨i.2, i.2, hi⟩⟩) (hα.1 i)
    have hsum := hα.2
    simp only [h0, mul_zero, Finset.sum_const_zero] at hsum
    exact zero_ne_one hsum
  refine ⟨hz'loc.isStratumPoint hπ hT'ne hspan, T', z', hz'loc, α ∘ j,
    ⟨fun i' => hα.1 (j i'), ?_⟩, fun i' => (hj (j i')).mpr ⟨i', rfl⟩, hmono⟩
  rw [← hEW, exponentWeight]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Theorem 7.5.3(1), the open cells partition the skeleton, for an snc pair `(X, π)` over a field `k`: every point of the skeleton is `Φ_S(α)` with all coordinates of `α ∈ Δ_S` positive for exactly one stratum `S`. -/
theorem existsUnique_of_mem_skeleton [IsLocallyNoetherian X] [NoetherianSpace X] {k : Type u}
    [Field k] (f : X ⟶ Spec (.of k)) (hπ : IsSncPair π) {u : LinkPoint X π}
    (hu : u ∈ skeleton π) :
    ∃! η, IsStratumPoint π η ∧ ∃ (T : Finset (Set X)) (z : T → X.presheaf.stalk η),
      IsLocalEquations π η T z ∧ ∃ α ∈ stratumSimplex π η T, (∀ i, 0 < α i) ∧
        u.IsMonomialAt η z α := by
  obtain ⟨η, hη, T, z, hz, α, hα, hu⟩ := hu
  let : Algebra k (X.presheaf.stalk η) := RingHom.toAlgebra ((X.presheaf.germ ⊤ η trivial).hom.comp
    (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))
  let : Algebra k (X.presheaf.stalk u.centre) := RingHom.toAlgebra
    ((X.presheaf.germ ⊤ u.centre trivial).hom.comp
      (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))
  obtain ⟨hc, T', z', hz', α', hα', hpos, hu'⟩ :=
    exists_isMonomialAt_centre (k := k) hπ hη hz hα hu
  refine ⟨u.centre, ⟨hc, T', z', hz', α', hα', hpos, hu'⟩, ?_⟩
  rintro η' ⟨hη', T'', z'', hz'', α'', -, hpos', hu''⟩
  exact eq_of_isMonomialAt_of_isStratumPoint hπ hη' hc hz'' hz' hpos' hpos hu'' hu'

end LinkPoint

end Singularity
