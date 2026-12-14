/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.Dimension.Generic

/-!
# Connected subgroups

This file continues the dimension theory of the folder (issue #1435, item Θ2c) after `Dimension/Generic.lean`. A connected subgroup is the orbit subgroup of an element over a flat of finite rank. The file proves the facts on generic elements and on the dimension of connected subgroups.

* `Singularity.Dimension.IsConnectedSubgroup`, with `IsConnectedSubgroup.exists_smul_mem` (an element fixing a defining flat keeps the subgroup).
* Generic elements over every flat `B ⊇ A` of finite rank: `exists_isGenericOver_orbitSubgroup`, `IsConnectedSubgroup.exists_isGenericOver`, `relRank_le_dim`, `IsGenericOver.mem_typeOrbit` (two generic elements have the same type over `B`), `IsGenericOver.orbitSubgroup_eq` (a generic element generates the subgroup over `B`), `exists_eq_mul_inv_isGenericOver` and `orbitSubgroup_eq_of_indepOver`.
* The dimension is monotone and strictly monotone on connected subgroups: `dim_mono`, `eq_of_le_of_dim_le` and `dim_lt_of_lt`; so a nonempty family of connected subgroups has minimal and maximal elements, `exists_minimal_isConnectedSubgroup` and `exists_maximal_isConnectedSubgroup`.
* `orbitSubgroup_eq_bot`, `isConnectedSubgroup_bot`, `IsConnectedSubgroup.eq_bot_of_dim_eq_zero` and `IsConnectedSubgroup.eq_bot_of_finite`: a finite connected subgroup is trivial.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Dimension

open Set Pointwise Matroid

variable {κ : Type*} {Γ : Type*} [Group Γ] [MulAction Γ κ] {M : Matroid κ} {n : ℕ}
  {G : Type*} [Group G] [MulDistribMulAction Γ G] {A B : Set κ} {g h x y : G}
  {H H' : Subgroup G}

variable (Γ M) in
/-- A connected subgroup: the orbit subgroup of some element over a flat of finite rank. -/
def IsConnectedSubgroup (H : Subgroup G) : Prop :=
  ∃ (A : Set κ) (g : G), IsFinFlat M A ∧ H = orbitSubgroup Γ A g

/-- A connected subgroup has a defining flat of finite rank whose fixing subgroup keeps it. -/
theorem IsConnectedSubgroup.exists_smul_mem (hH : IsConnectedSubgroup Γ M H) :
    ∃ A, IsFinFlat M A ∧ ∀ σ ∈ fixingSubgroup Γ A, ∀ h ∈ H, σ • h ∈ H := by
  obtain ⟨A, g, hA, rfl⟩ := hH
  exact ⟨A, hA, fun _ hσ _ hh => smul_mem_orbitSubgroup hσ hh⟩

private lemma IsConnectedSubgroup.exists_dim_eq (hF : HasBoundedSupport Γ M G n)
    (hH : IsConnectedSubgroup Γ M H) : ∃ k ≤ n, dim Γ M H = k := by
  obtain ⟨A, g, hA, rfl⟩ := hH
  have h := dim_orbitSubgroup_le hF hA g
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (h.trans_lt (ENat.natCast_lt_top n)).ne
  rw [← hk] at h
  exact ⟨k, by exact_mod_cast h, hk.symm⟩

private lemma exists_isFinFlat_superset (hG : IsHomogeneousAction Γ M) (hA : IsFinFlat M A)
    (hB : IsFinFlat M B) : ∃ C, IsFinFlat M C ∧ A ⊆ C ∧ B ⊆ C :=
  ⟨M.closure (A ∪ B), isFinFlat_closure (hA.2.union hB.2),
    M.subset_closure_of_subset' subset_union_left (hG.subset_ground _),
    M.subset_closure_of_subset' subset_union_right (hG.subset_ground _)⟩

private lemma IsGenericOver.of_mem_typeOrbit (hG : IsHomogeneousAction Γ M) (hAB : A ⊆ B)
    (hx : IsGenericOver Γ M B (orbitSubgroup Γ A g) x) (hy : y ∈ typeOrbit Γ B x) :
    IsGenericOver Γ M B (orbitSubgroup Γ A g) y :=
  ⟨typeOrbit_subset_orbitSubgroup hAB hx.1 hy,
    by rw [relRank_eq_of_mem_typeOrbit hG hy]; exact hx.2⟩

variable (hG : IsHomogeneousAction Γ M) (hF : HasBoundedSupport Γ M G n)
include hG hF

/-! ### Generic elements -/

/-- Over a flat `B ⊇ A` of finite rank, every element of the orbit subgroup over `A` has relative rank at most the dimension. -/
theorem relRank_le_dim (hA : IsFinFlat M A) (hB : IsFinFlat M B) (hAB : A ⊆ B)
    (hh : h ∈ orbitSubgroup Γ A g) : relRank Γ M B h ≤ dim Γ M (orbitSubgroup Γ A g) := by
  rw [dim_orbitSubgroup_eq hG hF hA hB.2 hAB g]
  exact le_iSup₂_of_le h hh le_rfl

private lemma isGenericOver_of_indepOver (hA : IsFinFlat M A) (hB : IsFinFlat M B) (hAB : A ⊆ B)
    (hx : x ∈ orbitSubgroup Γ A g) (r : relRank Γ M A x = dim Γ M (orbitSubgroup Γ A g))
    (i : IndepOver M (leastSupport Γ M x) A B) :
    IsGenericOver Γ M B (orbitSubgroup Γ A g) x := by
  refine ⟨hx, ?_⟩
  rw [← r, ← (indepOver_leastSupport_iff hG hF hA.2 hB.2 x).1 i,
    union_eq_self_of_subset_left hAB]

/-- The orbit subgroup over `A` has a generic element over every flat `B ⊇ A` of finite rank. -/
theorem exists_isGenericOver_orbitSubgroup (hA : IsFinFlat M A) (hB : IsFinFlat M B)
    (hAB : A ⊆ B) (g : G) : ∃ x, IsGenericOver Γ M B (orbitSubgroup Γ A g) x := by
  obtain ⟨x₀, h0, hmax⟩ := exists_relRank_max hF A (orbitSubgroup Γ A g)
  obtain ⟨x, hx, i⟩ := exists_mem_typeOrbit_indepOver hG hF hA.2 hB.2 x₀
  refine ⟨x, isGenericOver_of_indepOver hG hF hA hB hAB
    (typeOrbit_subset_orbitSubgroup subset_rfl h0 hx) ?_ i⟩
  rw [relRank_eq_of_mem_typeOrbit hG hx, dim_orbitSubgroup_eq_relRank hG hF hA h0 hmax]

/-- A connected subgroup has generic elements over every flat of finite rank containing some flat `A`. -/
theorem IsConnectedSubgroup.exists_isGenericOver (hH : IsConnectedSubgroup Γ M H) :
    ∃ A, IsFinFlat M A ∧
      ∀ B, IsFinFlat M B → A ⊆ B → ∃ x, IsGenericOver Γ M B H x := by
  obtain ⟨A, g, hA, rfl⟩ := hH
  exact ⟨A, hA, fun B hB hAB => exists_isGenericOver_orbitSubgroup hG hF hA hB hAB g⟩

private lemma IsGenericOver.exists_mul_mem_typeOrbit (hA : IsFinFlat M A) (hB : IsFinFlat M B)
    (hAB : A ⊆ B) (hx : IsGenericOver Γ M B (orbitSubgroup Γ A g) x)
    (hh : h ∈ orbitSubgroup Γ A g) : ∃ z ∈ typeOrbit Γ B x, h * z ∈ typeOrbit Γ B x := by
  obtain ⟨z, hz, i⟩ := exists_mem_typeOrbit_indepOver hG hF hB.2
    (isFinFlat_leastSupport hG hF h).2 x
  have hz' := IsGenericOver.of_mem_typeOrbit hG hAB hx hz
  exact ⟨z, hz, mem_typeOrbit_trans (mul_mem_typeOrbit_of_indepOver hG hF hA hB.2 hAB
    (fun _ hk => relRank_le_dim hG hF hA hA subset_rfl hk) hh hz'.1 hz'.2 i) hz⟩

/-- Two generic elements over `B` of the orbit subgroup over `A ⊆ B` have the same type over `B`. -/
theorem IsGenericOver.mem_typeOrbit (hA : IsFinFlat M A) (hB : IsFinFlat M B) (hAB : A ⊆ B)
    (hx : IsGenericOver Γ M B (orbitSubgroup Γ A g) x)
    (hy : IsGenericOver Γ M B (orbitSubgroup Γ A g) y) : y ∈ typeOrbit Γ B x := by
  have fs := fun w : G => (isFinFlat_leastSupport hG hF w).2
  obtain ⟨z, hz, i⟩ := exists_mem_typeOrbit_indepOver hG hF hB.2 (fs y) x
  have hz' := IsGenericOver.of_mem_typeOrbit hG hAB hx hz
  have hyz : y * z⁻¹ ∈ orbitSubgroup Γ A g := mul_mem hy.1 (inv_mem hz'.1)
  have j : IndepOver M (leastSupport Γ M (y * z⁻¹)) B (leastSupport Γ M z) := by
    rw [indepOver_leastSupport_iff_le hG hF hB.2 (fs z),
      relRank_mul_left hG hF (B := B ∪ leastSupport Γ M z) (y := z⁻¹) ?_ y,
      (indepOver_leastSupport_iff hG hF hB.2 (fs z) y).1 i.symm, hy.2]
    · exact relRank_le_dim hG hF hA hB hAB hyz
    · rw [leastSupport_inv]
      exact M.subset_closure_of_subset' subset_union_right (hG.subset_ground _)
  have := mul_mem_typeOrbit_of_indepOver hG hF hA hB.2 hAB
    (fun _ hk => relRank_le_dim hG hF hA hA subset_rfl hk) hyz hz'.1 hz'.2 j.symm
  rw [inv_mul_cancel_right] at this
  exact mem_typeOrbit_trans this hz

/-- A generic element over `B` of the orbit subgroup over `A ⊆ B` generates it over `B`. -/
theorem IsGenericOver.orbitSubgroup_eq (hA : IsFinFlat M A) (hB : IsFinFlat M B) (hAB : A ⊆ B)
    (hx : IsGenericOver Γ M B (orbitSubgroup Γ A g) x) :
    orbitSubgroup Γ B x = orbitSubgroup Γ A g := by
  refine le_antisymm (orbitSubgroup_le_orbitSubgroup hAB hx.1) fun k hk => ?_
  obtain ⟨z, hz, hz'⟩ := IsGenericOver.exists_mul_mem_typeOrbit hG hF hA hB hAB hx hk
  have := mul_inv_mem_orbitSubgroup hz' hz
  rwa [mul_inv_cancel_right] at this

/-- Every element of the orbit subgroup over `A` is a quotient of two generic elements over `B`. -/
theorem exists_eq_mul_inv_isGenericOver (hA : IsFinFlat M A) (hB : IsFinFlat M B) (hAB : A ⊆ B)
    (hh : h ∈ orbitSubgroup Γ A g) :
    ∃ y z, IsGenericOver Γ M B (orbitSubgroup Γ A g) y ∧
      IsGenericOver Γ M B (orbitSubgroup Γ A g) z ∧ h = y * z⁻¹ := by
  obtain ⟨x, hx⟩ := exists_isGenericOver_orbitSubgroup hG hF hA hB hAB g
  obtain ⟨z, hz, hz'⟩ := IsGenericOver.exists_mul_mem_typeOrbit hG hF hA hB hAB hx hh
  exact ⟨h * z, z, IsGenericOver.of_mem_typeOrbit hG hAB hx hz',
    IsGenericOver.of_mem_typeOrbit hG hAB hx hz, (mul_inv_cancel_right h z).symm⟩

/-- A copy `g'` of `g` over `A` whose least support is independent of `B ⊇ A` has the same orbit subgroup over `B` as `g` over `A`. -/
theorem orbitSubgroup_eq_of_indepOver (hA : IsFinFlat M A) (hB : IsFinFlat M B) (hAB : A ⊆ B)
    {g' : G} (hg' : g' ∈ typeOrbit Γ A g) (hi : IndepOver M (leastSupport Γ M g') A B) :
    orbitSubgroup Γ B g' = orbitSubgroup Γ A g := by
  have hsub : typeOrbit Γ B g' ⊆ typeOrbit Γ A g := fun _ hx =>
    mem_typeOrbit_trans (typeOrbit_anti hAB g' hx) hg'
  refine le_antisymm (orbitSubgroup_le fun _ hx _ hy =>
    mul_inv_mem_orbitSubgroup (hsub hx) (hsub hy)) ?_
  obtain ⟨x₀, h0, hmax⟩ := exists_relRank_max hF A (orbitSubgroup Γ A g)
  obtain ⟨D, hD, hD'⟩ := exists_smul_mem_orbitSubgroup_of_indepOver hG hF hA hB.2 hAB hg' hi h0
  have f0 := hD.union (isFinFlat_leastSupport hG hF x₀).2
  obtain ⟨σ, hσ, i⟩ := hG.exists_indepOver A B _ hA.2 hB.2 f0
  have fin := (((hG.isRkFinite_smul σ _).2 f0).union hA.2).union hB.2
  have hx := isGenericOver_of_indepOver hG hF hA hB hAB (smul_mem_orbitSubgroup hσ h0)
    (by rw [relRank_smul_of_mem hG hσ, dim_orbitSubgroup_eq_relRank hG hF hA h0 hmax])
    (by rw [leastSupport_smul hG]; exact i.mono_left (smul_set_mono subset_union_right) fin)
  rw [← hx.orbitSubgroup_eq hG hF hA hB hAB]
  exact orbitSubgroup_le_orbitSubgroup subset_rfl
    (hD' σ hσ (i.mono_left (smul_set_mono subset_union_left) fin))

/-! ### Dimension of connected subgroups -/

theorem dim_mono (hH : IsConnectedSubgroup Γ M H) (hH' : IsConnectedSubgroup Γ M H')
    (hle : H' ≤ H) : dim Γ M H' ≤ dim Γ M H := by
  obtain ⟨A, g, hA, rfl⟩ := hH
  obtain ⟨A', g', hA', rfl⟩ := hH'
  obtain ⟨B, hB, hAB, hA'B⟩ := exists_isFinFlat_superset hG hA hA'
  rw [dim_orbitSubgroup_eq hG hF hA' hB.2 hA'B g']
  exact iSup₂_le fun _ hk => relRank_le_dim hG hF hA hB hAB (hle hk)

/-- A connected subgroup of a connected subgroup `H` of at least the dimension of `H` is `H`. -/
theorem eq_of_le_of_dim_le (hH : IsConnectedSubgroup Γ M H) (hH' : IsConnectedSubgroup Γ M H')
    (hle : H' ≤ H) (hd : dim Γ M H ≤ dim Γ M H') : H' = H := by
  obtain ⟨A, g, hA, rfl⟩ := hH
  obtain ⟨A', g', hA', rfl⟩ := hH'
  obtain ⟨B, hB, hAB, hA'B⟩ := exists_isFinFlat_superset hG hA hA'
  obtain ⟨x, hx⟩ := exists_isGenericOver_orbitSubgroup hG hF hA' hB hA'B g'
  have hx' : IsGenericOver Γ M B (orbitSubgroup Γ A g) x :=
    ⟨hle hx.1, le_antisymm (relRank_le_dim hG hF hA hB hAB (hle hx.1)) (by rw [hx.2]; exact hd)⟩
  exact (hx.orbitSubgroup_eq hG hF hA' hB hA'B).symm.trans (hx'.orbitSubgroup_eq hG hF hA hB hAB)

theorem dim_lt_of_lt (hH : IsConnectedSubgroup Γ M H) (hH' : IsConnectedSubgroup Γ M H')
    (hlt : H' < H) : dim Γ M H' < dim Γ M H :=
  lt_of_le_of_ne (dim_mono hG hF hH hH' hlt.le)
    fun hd => hlt.ne (eq_of_le_of_dim_le hG hF hH hH' hlt.le hd.ge)

/-- A nonempty family of connected subgroups has a minimal element. -/
theorem exists_minimal_isConnectedSubgroup {S : Set (Subgroup G)}
    (hS : ∀ H ∈ S, IsConnectedSubgroup Γ M H) (hne : S.Nonempty) :
    ∃ H ∈ S, ∀ K ∈ S, K ≤ H → K = H := by
  obtain ⟨H, hH, hmin⟩ :=
    (InvImage.wf (fun K : Subgroup G => dim Γ M K) wellFounded_lt).has_min S hne
  refine ⟨H, hH, fun K hK hle => Classical.byContradiction fun hKH => hmin K hK ?_⟩
  exact dim_lt_of_lt hG hF (hS H hH) (hS K hK) (lt_of_le_of_ne hle hKH)

/-- A nonempty family of connected subgroups has a maximal element. -/
theorem exists_maximal_isConnectedSubgroup {S : Set (Subgroup G)}
    (hS : ∀ H ∈ S, IsConnectedSubgroup Γ M H) (hne : S.Nonempty) :
    ∃ H ∈ S, ∀ K ∈ S, H ≤ K → H = K := by
  obtain ⟨H, hH, hmin⟩ :=
    (InvImage.wf (fun K : Subgroup G => n - (dim Γ M K).toNat) wellFounded_lt).has_min S hne
  refine ⟨H, hH, fun K hK hle => Classical.byContradiction fun hHK => hmin K hK ?_⟩
  have hlt := dim_lt_of_lt hG hF (hS K hK) (hS H hH) (lt_of_le_of_ne hle hHK)
  obtain ⟨a, -, ea⟩ := (hS H hH).exists_dim_eq hF
  obtain ⟨b, hb, eb⟩ := (hS K hK).exists_dim_eq hF
  show n - (dim Γ M K).toNat < n - (dim Γ M H).toNat
  rw [ea, eb] at hlt
  rw [ea, eb, ENat.toNat_natCast, ENat.toNat_natCast]
  norm_cast at hlt
  omega

/-! ### Trivial connected subgroups -/

/-- The orbit subgroup of `x` over a set containing its least support is trivial. -/
theorem orbitSubgroup_eq_bot (hx : leastSupport Γ M x ⊆ A) : orbitSubgroup Γ A x = ⊥ := by
  have key : ∀ y ∈ typeOrbit Γ A x, y = x := fun y hy => by
    obtain ⟨σ, hσ, rfl⟩ := mem_typeOrbit_iff.1 hy
    exact smul_eq_of_leastSupport_subset hG hF hσ hx
  refine eq_bot_iff.2 (orbitSubgroup_le fun y hy z hz => ?_)
  rw [key y hy, key z hz, mul_inv_cancel]
  exact one_mem _

theorem isConnectedSubgroup_bot : IsConnectedSubgroup Γ M (⊥ : Subgroup G) :=
  ⟨leastSupport Γ M (1 : G), 1, isFinFlat_leastSupport hG hF 1,
    (orbitSubgroup_eq_bot hG hF subset_rfl).symm⟩

theorem IsConnectedSubgroup.eq_bot_of_dim_eq_zero (hH : IsConnectedSubgroup Γ M H)
    (h0 : dim Γ M H = 0) : H = ⊥ := by
  obtain ⟨A, g, hA, rfl⟩ := hH
  obtain ⟨x, hx⟩ := exists_isGenericOver_orbitSubgroup hG hF hA hA subset_rfl g
  rw [← hx.orbitSubgroup_eq hG hF hA hA subset_rfl]
  exact orbitSubgroup_eq_bot hG hF ((relRank_eq_zero_iff hG hF hA x).1 (hx.2.trans h0))

/-- A finite connected subgroup is trivial. -/
theorem IsConnectedSubgroup.eq_bot_of_finite (hH : IsConnectedSubgroup Γ M H)
    (hfin : (H : Set G).Finite) : H = ⊥ := by
  refine hH.eq_bot_of_dim_eq_zero hG hF ?_
  obtain ⟨A, g, hA, rfl⟩ := hH
  have := hfin.to_subtype
  have hC := IsRkFinite.iUnion (M := M) fun k : (orbitSubgroup Γ A g : Set G) =>
    (isFinFlat_leastSupport hG hF (k : G)).2
  rw [dim_orbitSubgroup_eq hG hF hA (hA.2.union hC) subset_union_left g]
  refine nonpos_iff_eq_zero.1 (iSup₂_le fun k hk => nonpos_iff_eq_zero.2 ?_)
  have hk' : leastSupport Γ M k ⊆
      A ∪ ⋃ k : (orbitSubgroup Γ A g : Set G), leastSupport Γ M (k : G) :=
    (subset_iUnion (fun k : (orbitSubgroup Γ A g : Set G) => leastSupport Γ M (k : G))
      ⟨k, hk⟩).trans subset_union_right
  rw [relRank, union_eq_self_of_subset_left hk', tsub_self]

end Singularity.Dimension
