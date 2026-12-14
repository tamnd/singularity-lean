/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.RetractionBound
import Singularity.Link.Tubes

/-!
# The retraction is continuous

This file proves the continuity of the retraction `r` of Theorem 7.5.3(2) of Volume 10, for an snc pair over a field with `X` a Noetherian space. The link carries the coarsest topology for which every norm `w ↦ |J|_w` is continuous, so it is enough to show that `w ↦ |J|_{r(w)}` is continuous for each ideal sheaf `J`.

Fix local equations `z^η` at the generic point `η` of each stratum. The coordinates `α_Z(w) = -log |I_Z|_w` are continuous, since `|I_Z|_w > 0`. If the image `r(w)` is the monomial point at `η` with the weights `α(w)`, then `|J|_{r(w)} = g_η(w) = sup_{f ∈ J_η} |f|_{α(w)}`, and `g_η` is continuous (Theorem 7.2.3(3)). Let `w_0` be a point and `η_0` the stratum point of its image. The points `w` centred on the closure of `η_0` form an open neighbourhood of `w_0`, and the stratum point `η` of the image of such a `w` is a specialization of `η_0`. There are finitely many strata, and every `g_η` with `η_0 ⤳ η` takes the value `|J|_{r(w_0)}` at `w_0`: the weights `α(w_0)` vanish on the components through `η` that miss `η_0`, so the monomial point at `η` with these weights is the monomial point at `η_0` (`Singularity.BethPoint.IsMonomialAt.isMonomialAt_of_specializes`). So `|J|_{r(w)}` is close to `|J|_{r(w_0)}` near `w_0`.

## Main results

* `Singularity.IsStratumPoint.specializes_of_specializes`: the generic point of a stratum through a point of the closure of a stratum point `η_0`, with at least the components of `η_0`, is a specialization of `η_0`.
* `Singularity.LinkPoint.idealNorm_componentIdeal_pos`: `|I_Z|_w > 0` for every component `Z`.
* `Singularity.LinkPoint.componentWeight_pos_iff`: `α_Z(w) > 0` if and only if the centre of `w` is on `Z`.
* `Singularity.LinkPoint.continuous_componentWeight`: the coordinate `α_Z` is continuous.
* `Singularity.LinkPoint.continuous_of_isRetraction`: Theorem 7.5.3(2), the retraction is continuous.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace Topology

universe u

namespace Singularity

variable {X : Scheme.{u}} {π : X.IdealSheafData}

/-- Let `η_0` and `η` be generic points of strata, both generizations of a point `x`, and suppose every component through `η_0` passes through `η`. Then `η` is a specialization of `η_0`: the closure of `η` is a connected subset of `D_{T_{η_0}}` through `x`, so it lies in the connected component of `x`, which is the closure of `η_0`. -/
theorem IsStratumPoint.specializes_of_specializes {η₀ η x : X} (hη₀ : IsStratumPoint π η₀)
    (hη : IsStratumPoint π η) (h₀ : η₀ ⤳ x) (h : η ⤳ x)
    (hc : componentsThrough π η₀ ⊆ componentsThrough π η) : η₀ ⤳ η := by
  have hsub : closure {η} ⊆ ⋂₀ componentsThrough π η₀ := by
    rw [hη.2]
    exact (connectedComponentIn_subset _ _).trans (Set.sInter_subset_sInter hc)
  have hx : x ∈ connectedComponentIn (⋂₀ componentsThrough π η₀) η₀ := by
    rw [← hη₀.2]
    exact specializes_iff_mem_closure.mp h₀
  have hcl := isPreconnected_singleton.closure.subset_connectedComponentIn
    (specializes_iff_mem_closure.mp h) hsub
  rw [← connectedComponentIn_eq hx, ← hη₀.2] at hcl
  exact specializes_iff_mem_closure.mpr (hcl (subset_closure (Set.mem_singleton η)))

namespace LinkPoint

variable [IsLocallyNoetherian X]

/-- The norm `|I_Z|_w` of the ideal of a component `Z` is positive at every point `w` of the link: it is the value of a local equation of `Z` if the centre of `w` is on `Z`, and `1` otherwise. -/
theorem idealNorm_componentIdeal_pos (hπ : IsSncPair π) (w : LinkPoint X π) {Z : Set X}
    (hZ : Z ∈ boundaryComponents π) : 0 < w.idealNorm (componentIdeal Z) := by
  by_cases hZx : w.centre ∈ Z
  · obtain ⟨T, z, hz⟩ := hπ.exists_isLocalEquations w.centre
    have hZT : Z ∈ T := by
      rw [← Finset.mem_coe, hz.1]
      exact ⟨hZ, hZx⟩
    exact (seminorm_pos hπ w hz ⟨Z, hZT⟩).trans_eq
      (idealNorm_componentIdeal w.toBethPoint hz ⟨Z, hZT⟩).symm
  · rw [idealNorm_componentIdeal_of_notMem _ (isClosed_of_mem_boundaryComponents hZ) hZx]
    exact one_pos

/-- The coordinate `α_Z(w)` along a component `Z` is positive if and only if the centre of `w` is on `Z`. -/
theorem componentWeight_pos_iff (hπ : IsSncPair π) (w : LinkPoint X π) {Z : Set X}
    (hZ : Z ∈ boundaryComponents π) : 0 < w.componentWeight Z ↔ w.centre ∈ Z := by
  refine ⟨fun h => by_contra fun hZx => ?_, fun hZx => ?_⟩
  · rw [componentWeight, idealNorm_componentIdeal_of_notMem _
      (isClosed_of_mem_boundaryComponents hZ) hZx, Real.log_one, neg_zero] at h
    exact lt_irrefl 0 h
  · obtain ⟨T, z, hz⟩ := hπ.exists_isLocalEquations w.centre
    have hZT : Z ∈ T := by
      rw [← Finset.mem_coe, hz.1]
      exact ⟨hZ, hZx⟩
    exact componentWeight_pos hπ w hz ⟨Z, hZT⟩

/-- The coordinate `w ↦ α_Z(w) = -log |I_Z|_w` along a component `Z` is continuous on the link, since `|I_Z|_w > 0`. -/
theorem continuous_componentWeight (hπ : IsSncPair π) {Z : Set X}
    (hZ : Z ∈ boundaryComponents π) : Continuous fun w : LinkPoint X π => w.componentWeight Z :=
  ((continuous_idealNorm (componentIdeal Z)).log fun w =>
    (idealNorm_componentIdeal_pos hπ w hZ).ne').neg

/-- Theorem 7.5.3(2), the retraction is continuous: for an snc pair `(X, π)` over a field `k`, with `X` a Noetherian space, a map `r` with `r(w)` the retraction of `w` for every `w` is continuous. -/
theorem continuous_of_isRetraction [NoetherianSpace X] {k : Type u} [Field k]
    (f : X ⟶ Spec (.of k)) (hπ : IsSncPair π) {r : LinkPoint X π → LinkPoint X π}
    (hr : ∀ w : LinkPoint X π, w.IsRetraction (r w)) : Continuous r := by
  classical
  choose Tc zc hzc using hπ.exists_isLocalEquations
  have hB : ∀ (η : X) (i : Tc η), i.1 ∈ componentsThrough π η := fun η i => by
    rw [← (hzc η).1]
    exact i.2
  let alg : ∀ x : X, Algebra k (X.presheaf.stalk x) := fun x => RingHom.toAlgebra
    ((X.presheaf.germ ⊤ x trivial).hom.comp (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))
  -- the norm `|J|_{r(w)}` if `r(w)` is a monomial point at `η`
  let g : X → X.IdealSheafData → LinkPoint X π → ℝ := fun η J w =>
    ⨆ a : stalkIdeal J η, monomialNorm (zc η) (fun i : Tc η => w.componentWeight i.1) a
  have hg : ∀ η, IsStratumPoint π η → ∀ J, Continuous (g η J) := fun η hη J => by
    obtain ⟨hzm, hd⟩ := (hzc η).isRegularSystemOfParameters_of_isStratumPoint hπ hη
    have := hπ.isRegularScheme η
    let := alg η
    have hexp := exists_hasPowerSeriesExpansion (k := k) hzm hd
    exact (continuousOn_iSup_monomialNorm hexp (stalkIdeal J η)).comp_continuous
      (continuous_pi fun i => continuous_componentWeight hπ (hB η i).1)
      fun w i => w.componentWeight_nonneg i.1
  have hval : ∀ w, ∃ η, IsStratumPoint π η ∧ η ⤳ w.centre ∧
      componentsThrough π η = componentsThrough π w.centre ∧
      ∀ J, (r w).idealNorm J = g η J w := fun w => by
    obtain ⟨η, hη, hηx, hcomp, T, z, hz, hu⟩ := hr w
    obtain rfl : T = Tc η := Finset.coe_injective (hz.1.trans (hzc η).1.symm)
    let := alg η
    have hu' := isMonomialAt_of_isLocalEquations hπ hη hz (hzc η) (k := k)
      (fun i => w.componentWeight_nonneg i.1) hu
    exact ⟨η, hη, hηx, hcomp, fun J => hu'.idealNorm_eq J⟩
  -- the faces: `g_η(w_0) = g_{η_0}(w_0)` if `η_0 ⤳ η` and `η_0` is the stratum point of `r(w_0)`
  have hface : ∀ w₀ η₀, IsStratumPoint π η₀ → η₀ ⤳ w₀.centre →
      componentsThrough π η₀ = componentsThrough π w₀.centre → ∀ η, IsStratumPoint π η →
        η₀ ⤳ η → ∀ J, g η J w₀ = g η₀ J w₀ := by
    intro w₀ η₀ hη₀ h₀ hcomp₀ η hη hη₀η J
    obtain ⟨hzm, hd⟩ := (hzc η).isRegularSystemOfParameters_of_isStratumPoint hπ hη
    have := hπ.isRegularScheme η
    let := alg η
    have hexp := exists_hasPowerSeriesExpansion (k := k) hzm hd
    let β : Tc η → ℝ := fun i => w₀.componentWeight i.1
    have hβ : 0 ≤ β := fun i => w₀.componentWeight_nonneg i.1
    have hsub : ∀ i : Tc η₀, i.1 ∈ Tc η := fun i => by
      rw [← Finset.mem_coe, (hzc η).1]
      exact ⟨(hB η₀ i).1, hη₀η.mem_closed (isClosed_of_mem_boundaryComponents (hB η₀ i).1)
        (hB η₀ i).2⟩
    let j : Tc η₀ → Tc η := fun i => ⟨i.1, hsub i⟩
    have hjinj : Function.Injective j := fun a b hab => by
      have hab' := congrArg Subtype.val hab
      exact Subtype.ext hab'
    have hj : ∀ b, 0 < β b ↔ b ∈ Set.range j := fun b => by
      show 0 < w₀.componentWeight b.1 ↔ b ∈ Set.range j
      rw [componentWeight_pos_iff hπ w₀ (hB η b).1]
      constructor
      · intro hb
        have hb' : b.1 ∈ Tc η₀ := by
          rw [← Finset.mem_coe, (hzc η₀).1, hcomp₀]
          exact ⟨(hB η b).1, hb⟩
        exact ⟨⟨b.1, hb'⟩, rfl⟩
      · rintro ⟨i, rfl⟩
        have hi := hB η₀ i
        rw [hcomp₀] at hi
        exact hi.2
    have := hπ.isRegularScheme η₀
    have := Algebra.isDomain_of_isRegularLocalRing (X.presheaf.stalk η₀)
    have hassoc : ∀ i, Associated (zc η₀ i) ((X.presheaf.stalkSpecializes hη₀η).hom (zc η (j i))) :=
      fun i => by
        rw [← Ideal.span_singleton_eq_span_singleton, ← (hzc η₀).2 i,
          stalkIdeal_eq_map_stalkSpecializes _ hη₀η, show i.1 = (j i).1 from rfl, (hzc η).2 (j i),
          Ideal.map_span, Set.image_singleton]
    have hu0 := BethPoint.isMonomialAt_monomialPoint η hβ hexp
    have hmon := hu0.isMonomialAt_of_specializes f hπ hzm hd hβ hexp hη₀ hη₀η (hzc η₀) hj hjinj
      hassoc
    exact (hu0.idealNorm_eq J).symm.trans (hmon.idealNorm_eq J)
  refine continuous_induced_rng.mpr (continuous_pi fun J => continuous_iff_continuousAt.mpr
    fun w₀ => ?_)
  show Filter.Tendsto (fun w => (r w).idealNorm J) (𝓝 w₀) (𝓝 ((r w₀).idealNorm J))
  obtain ⟨η₀, hη₀, h₀, hcomp₀, hv₀⟩ := hval w₀
  -- the points centred on the closure of `η_0` form a neighbourhood of `w_0`
  have hF : ∀ w : LinkPoint X π, w.centre ∈ (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure {η₀}, isClosed_closure⟩ : X.IdealSheafData).support ↔ η₀ ⤳ w.centre := fun w => by
    rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact specializes_iff_mem_closure.symm
  have hnhds : ∀ᶠ w in 𝓝 w₀, η₀ ⤳ w.centre :=
    Filter.mem_of_superset ((isOpen_setOf_centre_mem_support (π := π)
      (Scheme.IdealSheafData.vanishingIdeal ⟨closure {η₀}, isClosed_closure⟩)).mem_nhds
        ((hF w₀).mpr h₀)) fun w hw => (hF w).mp hw
  have hfin : {η | IsStratumPoint π η ∧ η₀ ⤳ η}.Finite :=
    (finite_setOf_isStratumPoint (π := π)).subset fun η hη => hη.1
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hev : ∀ᶠ w in 𝓝 w₀, ∀ η ∈ {η | IsStratumPoint π η ∧ η₀ ⤳ η},
      dist (g η J w) ((r w₀).idealNorm J) < ε := by
    refine (Filter.eventually_all_finite hfin).mpr fun η hη => ?_
    have ht := (hg η hη.1 J).continuousAt (x := w₀)
    rw [ContinuousAt, hface w₀ η₀ hη₀ h₀ hcomp₀ η hη.1 hη.2 J, ← hv₀ J] at ht
    exact Metric.tendsto_nhds.mp ht ε hε
  filter_upwards [hnhds, hev] with w hw hwε
  obtain ⟨η, hη, hηx, hcomp, hv⟩ := hval w
  have hc : componentsThrough π η₀ ⊆ componentsThrough π η := fun Z hZ => by
    rw [hcomp]
    exact ⟨hZ.1, hw.mem_closed (isClosed_of_mem_boundaryComponents hZ.1) hZ.2⟩
  show dist ((r w).idealNorm J) ((r w₀).idealNorm J) < ε
  rw [hv J]
  exact hwε η ⟨hη, hη₀.specializes_of_specializes hη hw hηx hc⟩

end LinkPoint

end Singularity
