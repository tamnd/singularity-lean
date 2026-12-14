/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.DualComplex
import Singularity.Link.RetractionContinuous
import Singularity.Link.RetractionSkeleton
import Singularity.Link.SkeletonCover

/-!
# The skeleton is homeomorphic to the dual complex

This file proves the last claim of Theorem 7.5.3(1) of Volume 10: for an snc pair `(X, π)` over a field, with `X` a Noetherian space, the skeleton `Sk(X, π)` is homeomorphic to the dual complex `Δ(D)` of the boundary, by the map that sends the point `α` of the simplex `Δ_S` to the monomial point `Φ_S(α)`.

The book derives this from the other claims of (1). The maps `Φ_S` are continuous, and they agree on the glued faces: the point `Φ_S(α)` has the coordinates `α_Z(Φ_S(α)) = α_Z` along the components of the boundary, its centre is the generic point of the stratum through `S` of the components with `α_Z > 0`, and a point of the skeleton is determined by its centre and its coordinates, since it is its own image under the retraction. So they give a continuous map from the dual complex onto the skeleton. It is injective: a point `α` of `Δ_S` is glued to the same function `α` in the simplex of the stratum of the centre of `Φ_S(α)`. There are finitely many strata, so the dual complex is compact, and the link is Hausdorff, so the map is a homeomorphism.

## Main results

* `Singularity.mem_dualCell_iff`, `Singularity.dualCell_eq_image`: a point of the simplex `dualCell` is a point of `stratumSimplex`, extended by zero.
* `Singularity.isCompact_dualCell`: the simplex of a stratum is compact.
* `Singularity.LinkPoint.eq_of_centre_eq_of_componentWeight_eq`: a point of the skeleton is determined by its centre and its coordinates along the components of the boundary.
* `Singularity.LinkPoint.exists_homeomorph_dualComplex`: Theorem 7.5.3(1), the skeleton is homeomorphic to the dual complex.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology

universe u

namespace Singularity

variable {X : Scheme.{u}} {π : X.IdealSheafData}

/-- A function `α` on the subsets of `X` is a point of the simplex `dualCell π η` if and only if it vanishes off `T = T_η` and its restriction to `T` is a point of `stratumSimplex π η T`. -/
theorem mem_dualCell_iff {η : X} {T : Finset (Set X)}
    (hT : (T : Set (Set X)) = componentsThrough π η) {α : Set X → ℝ} :
    α ∈ dualCell π η ↔ (∀ Z ∉ T, α Z = 0) ∧ (fun i : T => α i.1) ∈ stratumSimplex π η T := by
  have hmem : ∀ Z, Z ∈ componentsThrough π η ↔ Z ∈ T := fun Z => by rw [← hT, Finset.mem_coe]
  have hsum : (∀ Z ∉ T, α Z = 0) → ∑ᶠ Z, (boundaryMultiplicity π η Z : ℝ) * α Z =
      ∑ i : T, (boundaryMultiplicity π η i.1 : ℝ) * α i.1 := fun h0 => by
    rw [finsum_eq_sum_of_support_subset (s := T) _ fun Z hZ => by_contra fun hZT => hZ (by
      rw [h0 Z hZT, mul_zero])]
    exact (Finset.sum_coe_sort T fun Z => (boundaryMultiplicity π η Z : ℝ) * α Z).symm
  constructor
  · rintro ⟨hα, h0, h1⟩
    have h0' : ∀ Z ∉ T, α Z = 0 := fun Z hZ => h0 Z ((hmem Z).not.mpr hZ)
    exact ⟨h0', fun i => hα i.1, (hsum h0').symm.trans h1⟩
  · rintro ⟨h0, hα, h1⟩
    refine ⟨fun Z => ?_, fun Z hZ => h0 Z ((hmem Z).not.mp hZ), (hsum h0).trans h1⟩
    by_cases hZ : Z ∈ T
    · exact hα ⟨Z, hZ⟩
    · exact (h0 Z hZ).ge

/-- The simplex `dualCell π η` is the image of the simplex `stratumSimplex π η T`, `T = T_η`, under extension by zero. -/
theorem dualCell_eq_image {η : X} {T : Finset (Set X)}
    (hT : (T : Set (Set X)) = componentsThrough π η) :
    dualCell π η = (fun β : T → ℝ => Function.extend ((↑) : T → Set X) β (0 : Set X → ℝ)) ''
      stratumSimplex π η T := by
  have hext : ∀ (β : T → ℝ) Z, Z ∉ T → Function.extend ((↑) : T → Set X) β (0 : Set X → ℝ) Z = 0 :=
    fun β Z hZ => Function.extend_apply' β (0 : Set X → ℝ) Z fun ⟨i, hi⟩ => hZ (hi ▸ i.2)
  ext α
  rw [mem_dualCell_iff hT]
  constructor
  · rintro ⟨h0, hα⟩
    refine ⟨_, hα, funext fun Z => ?_⟩
    by_cases hZ : Z ∈ T
    · exact Subtype.val_injective.extend_apply _ (0 : Set X → ℝ) ⟨Z, hZ⟩
    · exact (hext _ Z hZ).trans (h0 Z hZ).symm
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨hext β, ?_⟩
    convert hβ using 1
    exact funext fun i => Subtype.val_injective.extend_apply β (0 : Set X → ℝ) i

/-- The simplex of a stratum of an snc pair is compact. -/
theorem isCompact_dualCell [IsLocallyNoetherian X] (hπ : IsSncPair π) {η : X}
    {T : Finset (Set X)} {z : T → X.presheaf.stalk η} (hz : IsLocalEquations π η T z) :
    IsCompact (dualCell π η) := by
  rw [dualCell_eq_image hz.1]
  refine (hz.isCompact_stratumSimplex hπ).image (continuous_pi fun Z => ?_)
  by_cases hZ : Z ∈ T
  · exact (continuous_apply (⟨Z, hZ⟩ : T)).congr fun β =>
      (Subtype.val_injective.extend_apply β (0 : Set X → ℝ) ⟨Z, hZ⟩).symm
  · exact continuous_const.congr fun β =>
      (Function.extend_apply' β (0 : Set X → ℝ) Z fun ⟨i, hi⟩ => hZ (hi ▸ i.2)).symm

namespace LinkPoint

variable [IsLocallyNoetherian X]

/-- A point of the skeleton of an snc pair over a field `k`, with `X` a Noetherian space, is determined by its centre and its coordinates along the components of the boundary: each point `u` of the skeleton is its own image under the retraction, which depends only on these data. -/
theorem eq_of_centre_eq_of_componentWeight_eq [NoetherianSpace X] {k : Type u} [Field k]
    (f : X ⟶ Spec (.of k)) (hπ : IsSncPair π) {u u' : LinkPoint X π} (hu : u ∈ skeleton π)
    (hu' : u' ∈ skeleton π) (hc : u.centre = u'.centre)
    (hw : ∀ Z ∈ boundaryComponents π, u.componentWeight Z = u'.componentWeight Z) : u = u' := by
  obtain ⟨v, hv⟩ := exists_isRetraction f hπ u
  obtain ⟨v', hv'⟩ := exists_isRetraction f hπ u'
  rw [hv.eq_of_mem_skeleton f hπ hu] at hv
  rw [hv'.eq_of_mem_skeleton f hπ hu'] at hv'
  obtain ⟨η, hη, hηx, hcomp, T, z, hz, hmon⟩ := hv'
  have hwT : (fun i : T => u.componentWeight i.1) = fun i => u'.componentWeight i.1 :=
    funext fun i => hw i.1 (hz.mem_componentsThrough i).1
  refine hv.unique f hπ ⟨η, hη, ?_, ?_, T, z, hz, ?_⟩
  · rw [hc]
    exact hηx
  · rw [hc]
    exact hcomp
  · rw [hwT]
    exact hmon

/-- Theorem 7.5.3(1), the skeleton is homeomorphic to the dual complex: for an snc pair `(X, π)` over a field `k`, with `X` a Noetherian space, there is a homeomorphism `Ψ` from the dual complex of the boundary onto the skeleton that sends the point `α` of the simplex `Δ_S` of a stratum with generic point `η` to the monomial point `Φ_S(α)` with weights `α` in any local equations at `η`. -/
theorem exists_homeomorph_dualComplex [NoetherianSpace X] {k : Type u} [Field k]
    (f : X ⟶ Spec (.of k)) (hπ : IsSncPair π) :
    ∃ Ψ : DualComplex π ≃ₜ skeleton π, ∀ (η : X) (hη : IsStratumPoint π η) (α : dualCell π η)
      (T : Finset (Set X)) (z : T → X.presheaf.stalk η), IsLocalEquations π η T z →
        (Ψ (DualComplex.mk π η hη α) : LinkPoint X π).IsMonomialAt η z
          fun i => (α : Set X → ℝ) i.1 := by
  have alg : ∀ x : X, Algebra k (X.presheaf.stalk x) := fun x => RingHom.toAlgebra
    ((X.presheaf.germ ⊤ x trivial).hom.comp (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))
  have : Finite {η : X // IsStratumPoint π η} := finite_setOf_isStratumPoint.to_subtype
  choose T z hz using fun η : {η : X // IsStratumPoint π η} => hπ.exists_isLocalEquations η.1
  choose Φ hΦ hΦe using fun η : {η : X // IsStratumPoint π η} =>
    exists_isClosedEmbedding_stratumSimplex f hπ η.2 (hz η)
  -- the cell maps, on the disjoint union of the simplices
  have hres : ∀ a : DualComplex.Cells π,
      (fun i : T a.1 => (a.2 : Set X → ℝ) i.1) ∈ stratumSimplex π a.1.1 (T a.1) :=
    fun a => ((mem_dualCell_iff (hz a.1).1).mp a.2.2).2
  let G : DualComplex.Cells π → LinkPoint X π := fun a => Φ a.1 ⟨_, hres a⟩
  have hG : ∀ a, (G a).IsMonomialAt a.1.1 (z a.1) fun i => (a.2 : Set X → ℝ) i.1 :=
    fun a => hΦ a.1 _
  have h0 : ∀ (a : DualComplex.Cells π) Z, 0 ≤ (a.2 : Set X → ℝ) Z := fun a => a.2.2.1
  have hsk : ∀ a, G a ∈ skeleton π := fun a => ⟨a.1.1, a.1.2, T a.1, z a.1, hz a.1, _, hres a, hG a⟩
  have hsp : ∀ a, (G a).centre ⤳ a.1.1 := fun a => by
    obtain ⟨h, -⟩ := hG a
    exact h
  have hmono : ∀ (a : DualComplex.Cells π) (T' : Finset (Set X)) (z' : T' → X.presheaf.stalk a.1.1),
      IsLocalEquations π a.1.1 T' z' → (G a).IsMonomialAt a.1.1 z' fun i => (a.2 : Set X → ℝ) i.1 :=
    fun a T' z' hz' => by
    obtain rfl : T' = T a.1 := Finset.coe_injective (hz'.1.trans (hz a.1).1.symm)
    exact isMonomialAt_of_isLocalEquations hπ a.1.2 (hz a.1) hz' (k := k) (fun i => h0 a i.1) (hG a)
  -- the coordinates of `Φ_S(α)` are the values of `α`
  have hw : ∀ a, ∀ Z ∈ boundaryComponents π, (G a).componentWeight Z = (a.2 : Set X → ℝ) Z := by
    intro a Z hZ
    by_cases hZT : Z ∈ T a.1
    · exact componentWeight_eq_of_isMonomialAt hπ a.1.2 (hz a.1) (k := k) (fun i => h0 a i.1)
        (hG a) ⟨Z, hZT⟩
    · have hZη : Z ∉ componentsThrough π a.1.1 := fun h => hZT (by
        rw [← Finset.mem_coe, (hz a.1).1]
        exact h)
      rw [a.2.2.2.1 Z hZη]
      refine le_antisymm (not_lt.mp fun hpos => hZη ⟨hZ, ?_⟩) (componentWeight_nonneg _ _)
      exact (hsp a).mem_closed (isClosed_of_mem_boundaryComponents hZ)
        ((componentWeight_pos_iff hπ _ hZ).mp hpos)
  have hcomp : ∀ a, componentsThrough π (G a).centre =
      {Z | Z ∈ boundaryComponents π ∧ 0 < (a.2 : Set X → ℝ) Z} := fun a => by
    ext Z
    refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, (componentWeight_pos_iff hπ _ h.1).mp ?_⟩⟩
    · rw [← hw a Z h.1]
      exact (componentWeight_pos_iff hπ _ h.1).mpr h.2
    · rw [hw a Z h.1]
      exact h.2
  -- the centre of `Φ_S(α)` is the generic point of a stratum, and `α` is in its simplex
  have hc : ∀ a, IsStratumPoint π (G a).centre ∧ (a.2 : Set X → ℝ) ∈ dualCell π (G a).centre := by
    intro a
    obtain ⟨hc, T', z', hz', α', hα', -, hu'⟩ :=
      exists_isMonomialAt_centre (k := k) hπ a.1.2 (hz a.1) (hres a) (hG a)
    refine ⟨hc, (mem_dualCell_iff hz'.1).mpr ⟨fun Z hZ => ?_, ?_⟩⟩
    · by_cases hZb : Z ∈ boundaryComponents π
      · have hZc : Z ∉ componentsThrough π (G a).centre := fun h => hZ (by
          rw [← Finset.mem_coe, hz'.1]
          exact h)
        rw [hcomp a] at hZc
        exact le_antisymm (not_lt.mp fun hpos => hZc ⟨hZb, hpos⟩) (h0 a Z)
      · exact a.2.2.2.1 Z fun h => hZb h.1
    · convert hα' using 1
      funext i
      rw [← hw a i.1 (hz'.mem_componentsThrough i).1]
      exact componentWeight_eq_of_isMonomialAt hπ hc hz' (k := k) (fun j => hα'.1 j) hu' i
  have hGeq : ∀ a b, (a.2 : Set X → ℝ) = b.2 → (G a).centre = (G b).centre → G a = G b :=
    fun a b hab hcen => eq_of_centre_eq_of_componentWeight_eq f hπ (hsk a) (hsk b) hcen
      fun Z hZ => by rw [hw a Z hZ, hw b Z hZ, hab]
  -- the cell maps agree on the glued faces
  have hrel : ∀ a b, DualComplex.Rel π a b → G a = G b := by
    rintro a b ⟨hba, hab⟩
    refine hGeq a b hab ((hc a).1.eq_of_specializes_of_specializes (hc b).1 (hsp a)
      ((hsp b).trans hba) ?_)
    rw [hcomp, hcomp, hab]
  let F : DualComplex π → skeleton π :=
    Quot.lift (fun a => ⟨G a, hsk a⟩) fun a b h => Subtype.ext (hrel a b h)
  have hF : Continuous F := by
    have hcell : ∀ η, Continuous fun a : dualCell π η.1 => G ⟨η, a⟩ := fun η => by
      let g : dualCell π η.1 → stratumSimplex π η.1 (T η) :=
        fun a => ⟨fun i => (a : Set X → ℝ) i.1, hres ⟨η, a⟩⟩
      have hg : Continuous g := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_pi fun i => (continuous_apply i.1).comp continuous_subtype_val
      exact (hΦe η).continuous.comp hg
    exact continuous_quot_lift _ ((continuous_sigma hcell).subtype_mk _)
  have hinj : Function.Injective F := by
    refine Quot.ind fun a => Quot.ind fun b hab => ?_
    have hab : G a = G b := congrArg Subtype.val hab
    have hα : (a.2 : Set X → ℝ) = b.2 := funext fun Z => by
      by_cases hZ : Z ∈ boundaryComponents π
      · rw [← hw a Z hZ, ← hw b Z hZ, hab]
      · rw [a.2.2.2.1 Z fun h => hZ h.1, b.2.2.2.1 Z fun h => hZ h.1]
    let c : DualComplex.Cells π := ⟨⟨(G a).centre, (hc a).1⟩, ⟨a.2, (hc a).2⟩⟩
    have hac : DualComplex.Rel π a c := ⟨hsp a, rfl⟩
    have hbc : DualComplex.Rel π b c :=
      ⟨show (G a).centre ⤳ b.1.1 by rw [hab]; exact hsp b, hα.symm⟩
    exact (Quot.sound (r := DualComplex.Rel π) hac).trans
      (Quot.sound (r := DualComplex.Rel π) hbc).symm
  have hsurj : Function.Surjective F := by
    rintro ⟨u, η, hη, T', z', hz', β, hβ, hu⟩
    have hmem : Function.extend ((↑) : T' → Set X) β (0 : Set X → ℝ) ∈ dualCell π η := by
      rw [dualCell_eq_image hz'.1]
      exact ⟨β, hβ, rfl⟩
    let a : DualComplex.Cells π := ⟨⟨η, hη⟩, ⟨_, hmem⟩⟩
    have h1 : (G a).IsMonomialAt η z' fun i : T' => (a.2 : Set X → ℝ) i.1 := hmono a T' z' hz'
    have hβ' : (fun i : T' => (a.2 : Set X → ℝ) i.1) = β :=
      funext fun i => Subtype.val_injective.extend_apply β (0 : Set X → ℝ) i
    rw [hβ'] at h1
    exact ⟨Quot.mk _ a, Subtype.ext (eq_of_isMonomialAt h1 hu)⟩
  have : ∀ η : {η : X // IsStratumPoint π η}, CompactSpace (dualCell π η.1) :=
    fun η => isCompact_iff_compactSpace.mp (isCompact_dualCell hπ (hz η))
  have : CompactSpace (DualComplex π) := Quot.compactSpace (r := DualComplex.Rel π)
  let e : DualComplex π ≃ skeleton π := Equiv.ofBijective F ⟨hinj, hsurj⟩
  have he : Continuous e := hF
  exact ⟨he.homeoOfEquivCompactToT2, fun η hη α T' z' hz' => hmono ⟨⟨η, hη⟩, α⟩ T' z' hz'⟩

end LinkPoint

end Singularity
