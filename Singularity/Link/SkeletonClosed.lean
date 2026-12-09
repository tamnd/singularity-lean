/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.SkeletonCover

/-!
# The skeleton is closed

This file proves the third claim of Theorem 7.5.3(1) of Volume 10: the skeleton `Sk(X, π)` of an snc pair over a field, with `X` a Noetherian space, is closed in the link. It is the union over the strata `S` of the cells `Φ_S(Δ_S)`. There are finitely many strata, and each cell is closed, the image of a closed embedding (`Singularity.LinkPoint.exists_isClosedEmbedding_stratumSimplex`).

* The cell of a stratum does not depend on the choice of local equations: local equations `z_i` and `z'_i` at the generic point `η` differ by units, and the monomial seminorms `|·|_α` in the `z_i` and in the `z'_i` agree, since both are maximal with `|z_i| = |z'_i| = e^{-α_i}` (Proposition 7.2.5).
* There are finitely many strata: the closure of the generic point `η` of a stratum is a maximal irreducible subset of `D_{T_η}`, and a closed subset of a Noetherian space has finitely many maximal irreducible subsets. The scheme `X` is `T_0`, so `η` is determined by its closure.

## Main results

* `Singularity.monomialNorm_eq_of_associated`: the monomial seminorm does not change when the parameters are multiplied by units.
* `Singularity.finite_maximal_isIrreducible`: a closed subset of a Noetherian space has finitely many maximal irreducible subsets.
* `Singularity.setOf_maximal_isIrreducible_eq_image_closure`, `Singularity.boundaryComponents_eq_image_closure`: if a set, or the support of `π`, is the union of the closures of finitely many points, no one of which specializes to another, then its maximal irreducible subsets, or the components of the boundary, are these closures.
* `Singularity.finite_setOf_isStratumPoint`: an snc pair on a Noetherian space has finitely many strata.
* `Singularity.LinkPoint.isClosed_skeleton`: Theorem 7.5.3(1), the skeleton is closed.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace

universe u

namespace Singularity

/-- The value of a multiplicative seminorm bounded by `1` on a unit is `1`. -/
theorem MulRingSeminorm.apply_eq_one_of_isUnit {R : Type*} [CommRing R] (v : MulRingSeminorm R)
    (hb : ∀ f, v f ≤ 1) {g : R} (hg : IsUnit g) : v g = 1 := by
  obtain ⟨u, rfl⟩ := hg
  have h2 := map_mul v (u : R) ↑u⁻¹
  rw [Units.mul_inv, map_one] at h2
  have h3 := hb ↑u⁻¹
  have h4 := hb (u : R)
  have h0 := apply_nonneg v (u : R)
  nlinarith

section Ring

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {ι : Type*} [Fintype ι]
  {z z' : ι → R} {α : ι → ℝ}

/-- The monomial seminorm `|·|_α` does not change when the parameters `z_i` are multiplied by units: both `|·|_α` in the `z_i` and in the `z'_i` are maximal among the bounded ultrametric multiplicative seminorms with `|z_i| ≤ e^{-α_i}` (Proposition 7.2.5), and a unit has value `1`. -/
theorem monomialNorm_eq_of_associated (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z)
    (hexp' : HasPowerSeriesExpansion z') (h : ∀ i, Associated (z i) (z' i)) (f : R) :
    monomialNorm z α f = monomialNorm z' α f := by
  have key : ∀ {y y' : ι → R} (hexp : HasPowerSeriesExpansion y), (∀ i, Associated (y i) (y' i)) →
      ∀ f, monomialNorm y α f ≤ monomialNorm y' α f := fun {y y'} hexp h f => by
    refine apply_le_monomialNorm (monomialRingSeminorm y α hα hexp)
      (fun a b => monomialNorm_add_le_max_of_hasPowerSeriesExpansion hα hexp a b)
      (monomialNorm_le_one y α) (fun i => ?_) f
    obtain ⟨c, hc⟩ := h i
    rw [← hc, map_mul, MulRingSeminorm.apply_eq_one_of_isUnit _ (monomialNorm_le_one y α)
      c.isUnit, mul_one, monomialRingSeminorm_apply, monomialNorm_apply_self hα hexp]
  exact le_antisymm (key hexp h f) (key hexp' (fun i => (h i).symm) f)

end Ring

/-- A closed subset `s` of a Noetherian space has finitely many maximal irreducible subsets: each lies in one of the finitely many closed irreducible sets that cover `s`, and so is one of them. -/
theorem finite_maximal_isIrreducible {α : Type*} [TopologicalSpace α] [NoetherianSpace α]
    {s : Set α} (hs : IsClosed s) : {Z | Maximal (fun Z => IsIrreducible Z ∧ Z ⊆ s) Z}.Finite := by
  classical
  obtain ⟨S, hSf, hScl, hSirr, hsS⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  refine hSf.subset fun Z hZ => ?_
  have hZ : Maximal (fun Z => IsIrreducible Z ∧ Z ⊆ s) Z := hZ
  obtain ⟨t, ht, hZt⟩ := isIrreducible_iff_sUnion_isClosed.mp hZ.prop.1 hSf.toFinset
    (fun t ht => hScl t (hSf.mem_toFinset.mp ht)) (by rw [hSf.coe_toFinset, ← hsS]; exact hZ.prop.2)
  have ht : t ∈ S := hSf.mem_toFinset.mp ht
  have htZ : t ⊆ Z := hZ.2 ⟨hSirr t ht, hsS ▸ Set.subset_sUnion_of_mem ht⟩ hZt
  rw [htZ.antisymm hZt] at ht
  exact ht

/-- Let `s` be the union of the closures of the points of a finite set `T`, no point of which specializes to another. Then the maximal irreducible subsets of `s` are the closures of the points of `T`. An irreducible subset of `s` lies in one of these closures, and the closure of `x ∈ T` lies in the closure of `y ∈ T` only if `y` specializes to `x`, that is `y = x`. -/
theorem setOf_maximal_isIrreducible_eq_image_closure {α : Type*} [TopologicalSpace α]
    {s T : Set α} (hT : T.Finite) (hinc : ∀ x ∈ T, ∀ y ∈ T, x ⤳ y → x = y)
    (hs : s = ⋃ x ∈ T, closure {x}) :
    {Z | Maximal (fun Z => IsIrreducible Z ∧ Z ⊆ s) Z} = (fun x => closure {x}) '' T := by
  classical
  have hfin := hT.image fun x => closure ({x} : Set α)
  have hsub : ∀ Z, IsIrreducible Z → Z ⊆ s → ∃ x ∈ T, Z ⊆ closure {x} := by
    intro Z hZ hZs
    obtain ⟨t, ht, hZt⟩ := isIrreducible_iff_sUnion_isClosed.mp hZ hfin.toFinset
      (fun t ht => by
        obtain ⟨x, -, rfl⟩ := hfin.mem_toFinset.mp ht
        exact isClosed_closure)
      (by rwa [hfin.coe_toFinset, Set.sUnion_image, ← hs])
    obtain ⟨x, hx, rfl⟩ := hfin.mem_toFinset.mp ht
    exact ⟨x, hx, hZt⟩
  have hmax : ∀ x ∈ T, Maximal (fun Z => IsIrreducible Z ∧ Z ⊆ s) (closure {x}) := by
    intro x hx
    refine ⟨⟨isIrreducible_singleton.closure, ?_⟩, fun Z hZ hxZ => ?_⟩
    · rw [hs]
      exact Set.subset_biUnion_of_mem (u := fun x => closure {x}) hx
    · obtain ⟨y, hy, hZy⟩ := hsub Z hZ.1 hZ.2
      obtain rfl := hinc y hy x hx
        (specializes_iff_mem_closure.mpr (hZy (hxZ (subset_closure rfl))))
      exact hZy
  ext Z
  refine ⟨fun hZ => ?_, ?_⟩
  · obtain ⟨x, hx, hZx⟩ := hsub Z hZ.1.1 hZ.1.2
    exact ⟨x, hx, le_antisymm (hZ.2 (hmax x hx).1 hZx) hZx⟩
  · rintro ⟨x, hx, rfl⟩
    exact hmax x hx

variable {X : Scheme.{u}} {π : X.IdealSheafData}

/-- The boundary of a pair on a Noetherian space has finitely many components. -/
theorem finite_boundaryComponents [NoetherianSpace X] : (boundaryComponents π).Finite :=
  finite_maximal_isIrreducible π.support.isClosed

/-- Let the support of `π` be the union of the closures of the points of a finite set `T`, no point of which specializes to another. Then the components of the boundary are the closures of the points of `T`. -/
theorem boundaryComponents_eq_image_closure {T : Set X} (hT : T.Finite)
    (hinc : ∀ x ∈ T, ∀ y ∈ T, x ⤳ y → x = y)
    (hs : (π.support : Set X) = ⋃ x ∈ T, closure {x}) :
    boundaryComponents π = (fun x => closure {x}) '' T :=
  setOf_maximal_isIrreducible_eq_image_closure hT hinc hs

/-- The closure of the generic point `η` of a stratum is a maximal irreducible subset of `D_{T_η}`: an irreducible subset of `D_{T_η}` that contains it is connected and contains `η`, so it lies in the connected component through `η`. -/
theorem IsStratumPoint.maximal_closure {η : X} (hη : IsStratumPoint π η) :
    Maximal (fun Z => IsIrreducible Z ∧ Z ⊆ ⋂₀ componentsThrough π η) (closure {η}) := by
  refine ⟨⟨isIrreducible_singleton.closure, hη.2 ▸ connectedComponentIn_subset _ _⟩,
    fun Y hY hηY => ?_⟩
  rw [hη.2]
  exact IsPreconnected.subset_connectedComponentIn
    (IsConnected.isPreconnected (IsIrreducible.isConnected hY.1))
    (hηY (subset_closure (Set.mem_singleton η))) hY.2

/-- An snc pair on a Noetherian space has finitely many strata. The generic point `η` of a stratum is determined by its closure, since `X` is `T_0`, and its closure is a maximal irreducible subset of `D_T` for a set `T` of components of the boundary. -/
theorem finite_setOf_isStratumPoint [NoetherianSpace X] : {η | IsStratumPoint π η}.Finite := by
  have hfin : (⋃ T ∈ {T | T ⊆ boundaryComponents π},
      {Z | Maximal (fun Z => IsIrreducible Z ∧ Z ⊆ ⋂₀ T) Z}).Finite :=
    finite_boundaryComponents.finite_subsets.biUnion fun T hT =>
      finite_maximal_isIrreducible (isClosed_sInter fun Z hZ =>
        isClosed_of_mem_boundaryComponents (hT hZ))
  refine Set.Finite.of_finite_image (f := fun η : X => closure {η}) (hfin.subset ?_) ?_
  · rintro _ ⟨η, hη, rfl⟩
    exact Set.mem_biUnion (x := componentsThrough π η) (fun Z hZ => hZ.1) hη.maximal_closure
  · exact fun η _ η' _ h => (inseparable_iff_closure_eq.mpr h).eq

namespace LinkPoint

variable [IsLocallyNoetherian X]

/-- The cell of a stratum does not depend on the choice of local equations: if `u` is the monomial point with weights `α` in local equations `z_i` at the generic point `η` of a stratum, then it is the monomial point with the weights `α` in any other local equations `z'_i` at `η`. -/
theorem isMonomialAt_of_isLocalEquations (hπ : IsSncPair π) {η : X} (hη : IsStratumPoint π η)
    {T : Finset (Set X)} {z z' : T → X.presheaf.stalk η} (hz : IsLocalEquations π η T z)
    (hz' : IsLocalEquations π η T z') {k : Type*} [Field k] [Algebra k (X.presheaf.stalk η)]
    {α : T → ℝ} (hα : 0 ≤ α) {u : LinkPoint X π} (hu : u.IsMonomialAt η z α) :
    u.IsMonomialAt η z' α := by
  obtain ⟨hzm, hd⟩ := hz.isRegularSystemOfParameters_of_isStratumPoint hπ hη
  obtain ⟨hzm', hd'⟩ := hz'.isRegularSystemOfParameters_of_isStratumPoint hπ hη
  have := hπ.isRegularScheme η
  have := Algebra.isDomain_of_isRegularLocalRing (X.presheaf.stalk η)
  have hexp := exists_hasPowerSeriesExpansion (k := k) hzm hd
  have hexp' := exists_hasPowerSeriesExpansion (k := k) hzm' hd'
  have hassoc : ∀ i, Associated (z i) (z' i) := fun i =>
    Ideal.span_singleton_eq_span_singleton.mp ((hz.2 i).symm.trans (hz'.2 i))
  obtain ⟨h, hu⟩ := hu
  exact ⟨h, fun f => (hu f).trans (monomialNorm_eq_of_associated hα hexp hexp' hassoc f)⟩

/-- Theorem 7.5.3(1), the skeleton is closed: for an snc pair `(X, π)` over a field `k`, with `X` a Noetherian space, the skeleton is a finite union of closed cells. -/
theorem isClosed_skeleton [NoetherianSpace X] {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    (hπ : IsSncPair π) : IsClosed (skeleton π) := by
  have hsk : skeleton π = ⋃ η ∈ {η | IsStratumPoint π η}, {u : LinkPoint X π |
      ∃ (T : Finset (Set X)) (z : T → X.presheaf.stalk η), IsLocalEquations π η T z ∧
        ∃ α ∈ stratumSimplex π η T, u.IsMonomialAt η z α} := by
    ext u
    simp only [skeleton, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  rw [hsk]
  refine finite_setOf_isStratumPoint.isClosed_biUnion fun η hη => ?_
  obtain ⟨T, z, hz⟩ := hπ.exists_isLocalEquations η
  obtain ⟨Φ, hΦ, hemb⟩ := exists_isClosedEmbedding_stratumSimplex f hπ hη hz
  let : Algebra k (X.presheaf.stalk η) := RingHom.toAlgebra ((X.presheaf.germ ⊤ η trivial).hom.comp
    (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))
  convert hemb.isClosed_range using 1
  ext u
  refine ⟨fun ⟨T', z', hz', α, hα, hu⟩ => ?_, ?_⟩
  · obtain rfl : T' = T := Finset.coe_injective (hz'.1.trans hz.1.symm)
    exact ⟨⟨α, hα⟩, eq_of_isMonomialAt (hΦ _)
      (isMonomialAt_of_isLocalEquations hπ hη hz' hz (k := k) (fun i => hα.1 i) hu)⟩
  · rintro ⟨α, rfl⟩
    exact ⟨T, z, hz, α.1, α.2, hΦ α⟩

end LinkPoint

end Singularity
