/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.Dimension.ConnectedSup
import Singularity.Charts.Letter.Additive.Defs

/-!
# The identity component

Statement C, issue #1435 (R1 block B3.3). The identity component
`Singularity.Charts.Letter.identityComponent Γ M S` of a subgroup `S` is the join of the connected
subgroups inside `S`. This file proves its basic properties, for a homogeneous action of `Γ` with
supports of bounded rank, and the behaviour of connected subgroups under equivariant maps.

* `identityComponent_le`, `le_identityComponent` and `identityComponent_mono`: the identity
  component lies in `S`, holds every connected subgroup of `S`, and is monotone in `S`.
* `isConnectedSubgroup_identityComponent`: the identity component is connected, so it is the
  largest connected subgroup of `S`.
* `exists_orbitSubgroup_eq_of_superset`: a connected subgroup is the orbit subgroup of one of its
  elements over a flat of finite rank that contains any given set of finite rank.
* `smul_mul_inv_mem_identityComponent` and `smul_mem_identityComponent`: two ways to produce
  elements of the identity component.
* `map_orbitSubgroup`, `isConnectedSubgroup_map`, `relRank_le_of_equivariant` and `dim_map_le`:
  an equivariant homomorphism maps connected subgroups to connected subgroups of no larger
  dimension.
* `le_of_finite_cosets_cover`: a connected subgroup covered by finitely many right cosets of a
  stable subgroup `K` lies in `K`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.Letter

open Set Pointwise Matroid Dimension

universe u v w w'

section

variable {κ : Type u} {Γ : Type v} [Group Γ] [MulAction Γ κ] {M : Matroid κ}
  {G : Type w} [Group G] [MulDistribMulAction Γ G] {H K : Subgroup G} {A B S : Set κ} {n : ℕ}

/-- The identity component of `S` lies in `S`. -/
theorem identityComponent_le (S : Subgroup G) : identityComponent Γ M S ≤ S :=
  sSup_le fun _ hH => hH.2

/-- A connected subgroup of `K` lies in the identity component of `K`. -/
theorem le_identityComponent (hH : IsConnectedSubgroup Γ M H) (hHK : H ≤ K) :
    H ≤ identityComponent Γ M K :=
  le_sSup ⟨hH, hHK⟩

theorem identityComponent_mono (hHK : H ≤ K) :
    identityComponent Γ M H ≤ identityComponent Γ M K :=
  sSup_le_sSup fun _ h => ⟨h.1, h.2.trans hHK⟩

/-- The identity component is connected. -/
theorem isConnectedSubgroup_identityComponent (hG : IsHomogeneousAction Γ M)
    (hF : HasBoundedSupport Γ M G n) (S : Subgroup G) :
    IsConnectedSubgroup Γ M (identityComponent Γ M S) :=
  (isConnectedSubgroup_sSup hG hF fun _ hH => hH.1).1

/-- A connected subgroup is the orbit subgroup of one of its elements over a flat of finite rank
that contains a given set `S` of finite rank. -/
theorem exists_orbitSubgroup_eq_of_superset (hG : IsHomogeneousAction Γ M)
    (hF : HasBoundedSupport Γ M G n) (hH : IsConnectedSubgroup Γ M H) (hS : M.IsRkFinite S) :
    ∃ B, IsFinFlat M B ∧ S ⊆ B ∧ ∃ x ∈ H, H = orbitSubgroup Γ B x := by
  obtain ⟨A, g, hA, rfl⟩ := hH
  have hB : IsFinFlat M (M.closure (A ∪ S)) := isFinFlat_closure (hA.2.union hS)
  have hsub : A ∪ S ⊆ M.closure (A ∪ S) := M.subset_closure _ (hG.subset_ground _)
  have hAB : A ⊆ M.closure (A ∪ S) := subset_union_left.trans hsub
  obtain ⟨x, hx⟩ := exists_isGenericOver_orbitSubgroup hG hF hA hB hAB g
  exact ⟨_, hB, subset_union_right.trans hsub, x, hx.1,
    (hx.orbitSubgroup_eq hG hF hA hB hAB).symm⟩

/-- The orbit subgroup over `B` of an element of a subgroup stable under the elements fixing `B`
lies in that subgroup. -/
theorem orbitSubgroup_le_of_smul_mem (hK : ∀ σ ∈ fixingSubgroup Γ B, ∀ x ∈ K, σ • x ∈ K)
    {g : G} (hg : g ∈ K) : orbitSubgroup Γ B g ≤ K := by
  refine orbitSubgroup_le fun x hx y hy => ?_
  obtain ⟨σ, hσ, rfl⟩ := mem_typeOrbit_iff.1 hx
  obtain ⟨τ, hτ, rfl⟩ := mem_typeOrbit_iff.1 hy
  exact mul_mem (hK σ hσ g hg) (inv_mem (hK τ hτ g hg))

/-- If `K` is stable under the elements fixing a flat `B` of finite rank, then `σ • g * g⁻¹` lies
in the identity component of `K` for `g ∈ K` and `σ` fixing `B`. -/
theorem smul_mul_inv_mem_identityComponent (hB : IsFinFlat M B)
    (hK : ∀ σ ∈ fixingSubgroup Γ B, ∀ x ∈ K, σ • x ∈ K) {g : G} (hg : g ∈ K) {σ : Γ}
    (hσ : σ ∈ fixingSubgroup Γ B) : σ • g * g⁻¹ ∈ identityComponent Γ M K :=
  le_identityComponent ⟨B, g, hB, rfl⟩ (orbitSubgroup_le_of_smul_mem hK hg)
    (mul_inv_mem_orbitSubgroup (mem_typeOrbit_iff.2 ⟨σ, hσ, rfl⟩) (mem_typeOrbit_self B g))

/-- Moving an element of the type orbit of `g` over `A` by `σ` gives an element of the type orbit
of `σ • g` over `σ • A`. -/
theorem smul_mem_typeOrbit_smul (σ : Γ) {g y : G} (hy : y ∈ typeOrbit Γ A g) :
    σ • y ∈ typeOrbit Γ (σ • A) (σ • g) := by
  obtain ⟨τ, hτ, rfl⟩ := mem_typeOrbit_iff.1 hy
  refine mem_typeOrbit_iff.2 ⟨σ * τ * σ⁻¹, (mem_fixingSubgroup_iff Γ).2 fun a ha => ?_, by
    rw [mul_smul, mul_smul, inv_smul_smul]⟩
  obtain ⟨b, hb, rfl⟩ := mem_smul_set.1 ha
  rw [mul_smul, mul_smul, inv_smul_smul, (mem_fixingSubgroup_iff Γ).1 hτ b hb]

theorem smul_mem_orbitSubgroup_smul (σ : Γ) {g x : G} (hx : x ∈ orbitSubgroup Γ A g) :
    σ • x ∈ orbitSubgroup Γ (σ • A) (σ • g) := by
  have hle : orbitSubgroup Γ A g ≤
      (orbitSubgroup Γ (σ • A) (σ • g)).comap (MulDistribMulAction.toMonoidHom G σ) := by
    refine orbitSubgroup_le fun a ha b hb => ?_
    change σ • (a * b⁻¹) ∈ orbitSubgroup Γ (σ • A) (σ • g)
    rw [smul_mul', smul_inv']
    exact mul_inv_mem_orbitSubgroup (smul_mem_typeOrbit_smul σ ha) (smul_mem_typeOrbit_smul σ hb)
  exact hle hx

/-- An element `σ` with `σ • K ⊆ K` maps the identity component of `K` into itself. -/
theorem smul_mem_identityComponent (hG : IsHomogeneousAction Γ M)
    (hF : HasBoundedSupport Γ M G n) {σ : Γ} (hK : ∀ x ∈ K, σ • x ∈ K) {x : G}
    (hx : x ∈ identityComponent Γ M K) : σ • x ∈ identityComponent Γ M K := by
  obtain ⟨A, g, hA, e⟩ := isConnectedSubgroup_identityComponent hG hF K
  rw [e] at hx
  refine le_identityComponent ⟨σ • A, σ • g, (hG.isFinFlat_smul σ A).2 hA, rfl⟩ (fun y hy => ?_)
    (smul_mem_orbitSubgroup_smul σ hx)
  have hy' := smul_mem_orbitSubgroup_smul σ⁻¹ hy
  rw [inv_smul_smul, inv_smul_smul, ← e] at hy'
  simpa using hK _ (identityComponent_le K hy')

/-- A connected subgroup `H` that is covered by finitely many right cosets `K t` of a subgroup `K`
stable under the elements fixing a set `S` of finite rank lies in `K`. -/
theorem le_of_finite_cosets_cover (hG : IsHomogeneousAction Γ M)
    (hF : HasBoundedSupport Γ M G n) (hH : IsConnectedSubgroup Γ M H) (hS : M.IsRkFinite S)
    (hK : ∀ σ ∈ fixingSubgroup Γ S, ∀ x ∈ K, σ • x ∈ K) {T : Set G} (hT : T.Finite)
    (h : ∀ x ∈ H, ∃ k ∈ K, ∃ t ∈ T, x = k * t) : H ≤ K := by
  have := hT.to_subtype
  have hU : M.IsRkFinite (S ∪ ⋃ t : T, leastSupport Γ M (t : G)) :=
    hS.union (IsRkFinite.iUnion fun t => (isFinFlat_leastSupport hG hF (t : G)).2)
  obtain ⟨B, hB, hUB, x, hxH, rfl⟩ := exists_orbitSubgroup_eq_of_superset hG hF hH hU
  obtain ⟨k, hk, t, ht, rfl⟩ := h x hxH
  have hSB : S ⊆ B := subset_union_left.trans hUB
  have htB : leastSupport Γ M t ⊆ B :=
    ((subset_iUnion (fun t : T => leastSupport Γ M (t : G)) ⟨t, ht⟩).trans
      subset_union_right).trans hUB
  refine orbitSubgroup_le fun a ha b hb => ?_
  obtain ⟨σ, hσ, rfl⟩ := mem_typeOrbit_iff.1 ha
  obtain ⟨τ, hτ, rfl⟩ := mem_typeOrbit_iff.1 hb
  rw [smul_mul', smul_mul', smul_eq_of_leastSupport_subset hG hF hσ htB,
    smul_eq_of_leastSupport_subset hG hF hτ htB, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  exact mul_mem (hK σ (mem_fixingSubgroup_of_subset hσ hSB) k hk)
    (inv_mem (hK τ (mem_fixingSubgroup_of_subset hτ hSB) k hk))

variable {G' : Type w'} [Group G'] [MulDistribMulAction Γ G']

/-- A homomorphism that commutes with the elements fixing `B` maps orbit subgroups over `B` to
orbit subgroups over `B`. -/
theorem map_orbitSubgroup (f : G →* G') (hf : ∀ σ ∈ fixingSubgroup Γ B, ∀ x, f (σ • x) = σ • f x)
    (g : G) : (orbitSubgroup Γ B g).map f = orbitSubgroup Γ B (f g) := by
  have key : ∀ a ∈ typeOrbit Γ B g, f a ∈ typeOrbit Γ B (f g) := fun a ha => by
    obtain ⟨σ, hσ, rfl⟩ := mem_typeOrbit_iff.1 ha
    exact mem_typeOrbit_iff.2 ⟨σ, hσ, (hf σ hσ g).symm⟩
  refine le_antisymm (Subgroup.map_le_iff_le_comap.2 (orbitSubgroup_le fun a ha b hb => ?_))
    (orbitSubgroup_le fun a ha b hb => ?_)
  · change f (a * b⁻¹) ∈ orbitSubgroup Γ B (f g)
    rw [map_mul, map_inv]
    exact mul_inv_mem_orbitSubgroup (key a ha) (key b hb)
  · obtain ⟨σ, hσ, rfl⟩ := mem_typeOrbit_iff.1 ha
    obtain ⟨τ, hτ, rfl⟩ := mem_typeOrbit_iff.1 hb
    refine Subgroup.mem_map.2 ⟨σ • g * (τ • g)⁻¹, mul_inv_mem_orbitSubgroup
      (mem_typeOrbit_iff.2 ⟨σ, hσ, rfl⟩) (mem_typeOrbit_iff.2 ⟨τ, hτ, rfl⟩), ?_⟩
    rw [map_mul, map_inv, hf σ hσ, hf τ hτ]

/-- The image of a connected subgroup under a homomorphism that commutes with the elements fixing
a set of finite rank is connected. -/
theorem isConnectedSubgroup_map (hG : IsHomogeneousAction Γ M) (hF : HasBoundedSupport Γ M G n)
    (hH : IsConnectedSubgroup Γ M H) (hS : M.IsRkFinite S) (f : G →* G')
    (hf : ∀ σ ∈ fixingSubgroup Γ S, ∀ x, f (σ • x) = σ • f x) :
    IsConnectedSubgroup Γ M (H.map f) := by
  obtain ⟨B, hB, hSB, x, -, rfl⟩ := exists_orbitSubgroup_eq_of_superset hG hF hH hS
  exact ⟨B, f x, hB,
    map_orbitSubgroup f (fun σ hσ => hf σ (mem_fixingSubgroup_of_subset hσ hSB)) x⟩

/-- A map that commutes with the elements fixing `B` does not raise the relative rank over `B`. -/
theorem relRank_le_of_equivariant (hG : IsHomogeneousAction Γ M) (hF : HasBoundedSupport Γ M G n)
    {n' : ℕ} (hF' : HasBoundedSupport Γ M G' n') (hB : M.IsRkFinite B) (f : G → G')
    (hf : ∀ σ ∈ fixingSubgroup Γ B, ∀ x, f (σ • x) = σ • f x) (x : G) :
    relRank Γ M B (f x) ≤ relRank Γ M B x := by
  have hX : M.IsRkFinite (leastSupport Γ M x ∪ B) := (isFinFlat_leastSupport hG hF x).2.union hB
  have hsup : MulAction.Supports Γ (leastSupport Γ M x ∪ B) (f x) := by
    refine supports_iff_fixingSubgroup.2 fun σ hσ => ?_
    rw [← hf σ (mem_fixingSubgroup_of_subset hσ subset_union_right),
      smul_eq_of_leastSupport_subset hG hF hσ subset_union_left]
  have hcl := leastSupport_subset_closure hG hF' hX hsup
  have hBcl : B ⊆ M.closure (leastSupport Γ M x ∪ B) :=
    subset_union_right.trans (M.subset_closure _ (hG.subset_ground _))
  rw [relRank, relRank]
  refine tsub_le_tsub_right ?_ _
  calc M.eRk (leastSupport Γ M (f x) ∪ B)
      ≤ M.eRk (M.closure (leastSupport Γ M x ∪ B)) := M.eRk_mono (union_subset hcl hBcl)
    _ = M.eRk (leastSupport Γ M x ∪ B) := M.eRk_closure_eq _

/-- The image of a connected subgroup under such a homomorphism has no larger dimension. -/
theorem dim_map_le (hG : IsHomogeneousAction Γ M) (hF : HasBoundedSupport Γ M G n) {n' : ℕ}
    (hF' : HasBoundedSupport Γ M G' n') (hH : IsConnectedSubgroup Γ M H) (hS : M.IsRkFinite S)
    (f : G →* G') (hf : ∀ σ ∈ fixingSubgroup Γ S, ∀ x, f (σ • x) = σ • f x) :
    dim Γ M (H.map f) ≤ dim Γ M H := by
  obtain ⟨B, hB, hSB, x, -, rfl⟩ := exists_orbitSubgroup_eq_of_superset hG hF hH hS
  have hf' : ∀ σ ∈ fixingSubgroup Γ B, ∀ y, f (σ • y) = σ • f y :=
    fun σ hσ => hf σ (mem_fixingSubgroup_of_subset hσ hSB)
  rw [map_orbitSubgroup f hf' x, dim_orbitSubgroup_eq hG hF' hB hB.2 subset_rfl (f x),
    dim_orbitSubgroup_eq hG hF hB hB.2 subset_rfl x, ← map_orbitSubgroup f hf' x]
  refine iSup₂_le fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.1 hy
  exact (relRank_le_of_equivariant hG hF hF' hB.2 f hf' z).trans (le_iSup₂_of_le z hz le_rfl)

end

end Singularity.Charts.Letter
