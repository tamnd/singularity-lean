/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.CompositeValuation
import Singularity.Valuation.LocalUniformizationCells
import Singularity.Valuation.RankOneArchimedean

/-!
# The coarsening of a valuation of rank at least 2

This file is part of the Lean work on Target T6 (milestone S15, issue #687). It proves boxes B2 and B3 of the proof tree. These are the preparation of Proposition 3.43.8 of Volume 9 of the handbook (box B5): a valuation of rank at least 2 has local uniformization if local uniformization holds in each lower transcendence degree.

Let `K/k` be a function field of transcendence degree `n`, and let `V` be a valuation ring of `K` that contains `k`, with value group `Γ`. Box B2 is the part on the value group. The rank of `V` is finite and at most `n`. If the rank is at least 1, then `Γ` has a smallest convex subgroup `Δ ≠ 1`, and `Δ` is archimedean. If the rank is at least 2, then `Δ ≠ Γ`. Box B3 is the part on the coarsening. Let `V₁` be the coarsening of `V` along `Δ`, and let `κ₁` be its residue field. The image `Ō` of `V` in `κ₁` is a valuation ring with value group `Δ`. It contains the image of `k`, and it is not `κ₁`. So `κ₁` is not algebraic over `k`, and `trdeg_k κ₁ ≥ 1`. With Lemma 3.43.4 this gives local uniformization of `V₁`.

Mathlib writes valuations multiplicatively, so the value group is the group of units `V.ValueGroupˣ`, and the trivial subgroup `0` of the handbook is `⊥`. The rank of `V` is `ringKrullDim V` (`Singularity.ringKrullDim_eq_natCard_convexSubgroup_sub_one`).

## Main results

* `Singularity.T6Coarsening.IsSmallestNontrivialConvexSubgroup`: `Δ` is the smallest convex subgroup that is not `1`.
* `Singularity.T6Coarsening.IsSmallestNontrivialConvexSubgroup.mulArchimedean`: such a `Δ` is archimedean.
* `Singularity.T6Coarsening.exists_isSmallestNontrivialConvexSubgroup_of_two_le_ringKrullDim`: box B2. If `trdeg_k K` is finite and `V` has rank at least 2, then `Δ` exists, `Δ ≠ Γ`, and `Δ` is archimedean.
* `Singularity.T6Coarsening.exists_pow_mul_mem`: the `w^N` step of Proposition 3.43.8. Let `w` have value in `Δ` and below 1. For a finite set `s` of elements of `V₁`, there is `N` with `c w^N ∈ V` for each `c ∈ s`.
* `Singularity.T6Coarsening.reductionOfLE_coarsening_ne_top`: the valuation `ν̄` is not trivial.
* `Singularity.T6Coarsening.algebraMap_mem_reductionOfLE_coarsening`: the valuation `ν̄` is trivial on `k`.
* `Singularity.T6Coarsening.residueTrdeg_coarsening_ne_zero`: box B3. The residue field of `V₁` is not algebraic over `k`.
* `Singularity.T6Coarsening.hasLocalUniformization_coarsening`: the coarsening `V₁` has local uniformization if local uniformization holds in each transcendence degree `m < n`.

## The proof

Box B2. By Volume 3, Corollary 2.1.6 (`Singularity.rank_le_and_ringKrullDim_le_trdeg`), there are only finitely many convex subgroups. They form a chain (`Singularity.IsConvexSubgroup.le_or_le`), so the convex subgroups other than `1` have a smallest element `Δ`. If the rank is at least 2, there are at least three convex subgroups, so one of them is neither `1` nor `Γ`, and `Δ` lies in it. A convex subgroup `H` of `Δ` is convex in `Γ`, because `Δ` is convex. So `H = 1` or `Δ ⊆ H`. Thus `Δ` has rank 1, and it is archimedean by Volume 3, Lemma 1.2.6 (`Singularity.forall_isConvexSubgroup_iff_mulArchimedean`).

Box B3. The valuation ring `Ō` is `Singularity.ValuationSubring.reductionOfLE` for `V ⊆ V₁`. Its value group is `Δ` (`Singularity.nonempty_mulEquiv_valueGroup_reductionOfLE_coarsening`). We prove directly that `Ō ≠ κ₁`. Take `x` with `v(x) ∈ Δ` and `v(x) < 1`. Then `x` is a unit of `V₁`, and the residue of `x⁻¹` is not in `Ō`, because `x⁻¹ ∉ V`. The image of `k` lies in `V ⊆ V₁`, so its residues lie in `Ō`. A valuation ring that contains `k` contains each element that is algebraic over `k`, because it is integrally closed. So if `κ₁` were algebraic over `k`, then `Ō = κ₁`. This is false, so `trdeg_k κ₁ ≠ 0`. Lemma 3.43.4 of Volume 9 (`Singularity.hasLocalUniformization_of_residueTrdeg_ne_zero`) then gives local uniformization of `V₁`.

The `w^N` step. Let `c ∈ V₁`. Then `v(c) ≤ δ` for some `δ ∈ Δ`. Since `Δ` is archimedean and `v(w)⁻¹ > 1` lies in `Δ`, there is `n` with `δ ≤ v(w)^{-n}`. Then `v(c w^N) ≤ 1` for each `N ≥ n`. For a finite set, take the largest `n`.

## References

* The handbook, Volume 9, Section 3.43: the first paragraph of the proof of Proposition 3.43.8, and Step (i) of that proof.
* The handbook, Volume 3: Corollary 2.1.6, Lemma 1.2.6, Lemma 2.3.2.
-/

open IsLocalRing

universe u

namespace Singularity

namespace T6Coarsening

section Group

variable {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]

/-- The subgroup `Δ` is the smallest convex subgroup of `G` that is not `1`: it is convex, it is not `1`, and it lies in each convex subgroup that is not `1` (Volume 9, proof of Proposition 3.43.8 of the handbook). -/
def IsSmallestNontrivialConvexSubgroup (Δ : Subgroup G) : Prop :=
  IsConvexSubgroup Δ ∧ Δ ≠ ⊥ ∧ ∀ H : Subgroup G, IsConvexSubgroup H → H ≠ ⊥ → Δ ≤ H

/-- **The smallest convex subgroup that is not `1`.** Let `G` have only finitely many convex subgroups, and let `H ≠ 1` be a convex subgroup. Then `G` has a smallest convex subgroup `Δ ≠ 1`, and `Δ ⊆ H`. The convex subgroups form a finite chain, so the ones that are not `1` have a least element. -/
theorem exists_isSmallestNontrivialConvexSubgroup_le
    [Finite {H : Subgroup G // IsConvexSubgroup H}] {H : Subgroup G} (hH : IsConvexSubgroup H)
    (hH0 : H ≠ ⊥) : ∃ Δ : Subgroup G, IsSmallestNontrivialConvexSubgroup Δ ∧ Δ ≤ H := by
  classical
  let : LinearOrder {H : Subgroup G // IsConvexSubgroup H} :=
    { (inferInstance : PartialOrder {H : Subgroup G // IsConvexSubgroup H}) with
      le_total := fun a b => a.2.le_or_le b.2
      toDecidableLE := Classical.decRel _ }
  have := Fintype.ofFinite {H : Subgroup G // IsConvexSubgroup H}
  let s : Finset {H : Subgroup G // IsConvexSubgroup H} := Finset.univ.filter fun c => c.1 ≠ ⊥
  have hHs : (⟨H, hH⟩ : {H : Subgroup G // IsConvexSubgroup H}) ∈ s := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hH0
  obtain ⟨m, hm, hmin⟩ := s.exists_min_image id ⟨_, hHs⟩
  have hm0 : m.1 ≠ ⊥ := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact hm
  refine ⟨m.1, ⟨m.2, hm0, fun H' hH' hH'0 => ?_⟩, hmin _ hHs⟩
  have hs' : (⟨H', hH'⟩ : {H : Subgroup G // IsConvexSubgroup H}) ∈ s := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hH'0
  exact hmin _ hs'

omit [IsOrderedMonoid G] in
/-- If `G` has at least two convex subgroups, then it has a convex subgroup that is not `1`. -/
theorem exists_isConvexSubgroup_ne_bot [Finite {H : Subgroup G // IsConvexSubgroup H}]
    (h : 2 ≤ Nat.card {H : Subgroup G // IsConvexSubgroup H}) :
    ∃ H : Subgroup G, IsConvexSubgroup H ∧ H ≠ ⊥ := by
  by_contra hn
  push Not at hn
  have : Subsingleton {H : Subgroup G // IsConvexSubgroup H} :=
    ⟨fun a b => Subtype.ext ((hn a.1 a.2).trans (hn b.1 b.2).symm)⟩
  have := Finite.card_le_one_iff_subsingleton.mpr this
  omega

omit [IsOrderedMonoid G] in
/-- If `G` has at least three convex subgroups, then it has a convex subgroup that is neither `1` nor `G`. -/
theorem exists_isConvexSubgroup_ne_bot_ne_top [Finite {H : Subgroup G // IsConvexSubgroup H}]
    (h : 3 ≤ Nat.card {H : Subgroup G // IsConvexSubgroup H}) :
    ∃ H : Subgroup G, IsConvexSubgroup H ∧ H ≠ ⊥ ∧ H ≠ ⊤ := by
  classical
  by_contra hn
  push Not at hn
  have hinj : Function.Injective
      (fun c : {H : Subgroup G // IsConvexSubgroup H} => decide (c.1 = ⊥)) := by
    intro a b hab
    by_cases ha : a.1 = ⊥
    · have hb : b.1 = ⊥ := by simpa [ha] using hab.symm
      exact Subtype.ext (ha.trans hb.symm)
    · have hb : b.1 ≠ ⊥ := by simpa [ha] using hab.symm
      exact Subtype.ext ((hn a.1 a.2 ha).trans (hn b.1 b.2 hb).symm)
  have hc := Nat.card_le_card_of_injective _ hinj
  have hb : Nat.card Bool = 2 := by simp
  omega

/-- **The smallest convex subgroup `Δ ≠ 1` is archimedean** (Volume 9, proof of Proposition 3.43.8, with Volume 3, Lemma 1.2.6 of the handbook). A convex subgroup `H` of `Δ` is convex in `G`, because `Δ` is convex. So `H = 1` or `Δ ⊆ H`. Thus `Δ` has only the convex subgroups `1` and `Δ`, and it is archimedean. -/
theorem IsSmallestNontrivialConvexSubgroup.mulArchimedean {Δ : Subgroup G}
    (hΔ : IsSmallestNontrivialConvexSubgroup Δ) : MulArchimedean Δ := by
  refine forall_isConvexSubgroup_iff_mulArchimedean.mp fun H hH => ?_
  have hconv : IsConvexSubgroup (H.map Δ.subtype) := by
    intro a b ha hab hb
    obtain ⟨b', hb', rfl⟩ := Subgroup.mem_map.mp hb
    have haΔ : a ∈ Δ := hΔ.1 ha hab b'.2
    refine Subgroup.mem_map.mpr ⟨⟨a, haΔ⟩, hH (a := ⟨a, haΔ⟩) ?_ ?_ hb', rfl⟩
    · exact ha
    · exact hab
  by_cases h0 : H.map Δ.subtype = ⊥
  · left
    exact (Subgroup.map_eq_bot_iff_of_injective H Δ.subtype_injective).mp h0
  · right
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp (hΔ.2.2 _ hconv h0 x.2)
    have hyx' : y = x := Subtype.ext hyx
    rw [← hyx']
    exact hy

end Group

section ValueGroup

variable {K : Type*} [Field K] (V : ValuationSubring K)

/-- **Box B2 for a finite set of convex subgroups** (Volume 9, proof of Proposition 3.43.8 of the handbook). Let the value group `Γ` of `V` have only finitely many convex subgroups, and let `V` have rank at least 2. Then `Γ` has a smallest convex subgroup `Δ ≠ 1`, `Δ ≠ Γ`, and `Δ` is archimedean. -/
theorem exists_isSmallestNontrivialConvexSubgroup_of_finite
    [Finite {H : Subgroup V.ValueGroupˣ // IsConvexSubgroup H}] (h2 : 2 ≤ ringKrullDim V) :
    ∃ Δ : Subgroup V.ValueGroupˣ,
      IsSmallestNontrivialConvexSubgroup Δ ∧ Δ ≠ ⊤ ∧ MulArchimedean Δ := by
  rw [ringKrullDim_eq_natCard_convexSubgroup_sub_one V] at h2
  have h3 : 3 ≤ Nat.card {H : Subgroup V.ValueGroupˣ // IsConvexSubgroup H} := by
    have : 2 ≤ Nat.card {H : Subgroup V.ValueGroupˣ // IsConvexSubgroup H} - 1 := by
      exact_mod_cast h2
    omega
  obtain ⟨H, hH, hH0, hHt⟩ := exists_isConvexSubgroup_ne_bot_ne_top h3
  obtain ⟨Δ, hΔ, hΔH⟩ := exists_isSmallestNontrivialConvexSubgroup_le hH hH0
  refine ⟨Δ, hΔ, fun ht => hHt (eq_top_iff.mpr ?_), hΔ.mulArchimedean⟩
  rw [← ht]
  exact hΔH

/-- **Box B2 for a valuation of rank at least 1.** Let the value group `Γ` of `V` have only finitely many convex subgroups, and let `V` have rank at least 1. Then `Γ` has a smallest convex subgroup `Δ ≠ 1`, and `Δ` is archimedean. -/
theorem exists_isSmallestNontrivialConvexSubgroup_of_one_le
    [Finite {H : Subgroup V.ValueGroupˣ // IsConvexSubgroup H}] (h1 : 1 ≤ ringKrullDim V) :
    ∃ Δ : Subgroup V.ValueGroupˣ, IsSmallestNontrivialConvexSubgroup Δ ∧ MulArchimedean Δ := by
  rw [ringKrullDim_eq_natCard_convexSubgroup_sub_one V] at h1
  have h2 : 2 ≤ Nat.card {H : Subgroup V.ValueGroupˣ // IsConvexSubgroup H} := by
    have : 1 ≤ Nat.card {H : Subgroup V.ValueGroupˣ // IsConvexSubgroup H} - 1 := by
      exact_mod_cast h1
    omega
  obtain ⟨H, hH, hH0⟩ := exists_isConvexSubgroup_ne_bot h2
  obtain ⟨Δ, hΔ, -⟩ := exists_isSmallestNontrivialConvexSubgroup_le hH hH0
  exact ⟨Δ, hΔ, hΔ.mulArchimedean⟩

variable {k : Type*} [Field k] [Algebra k K] [Algebra k V] [IsScalarTower k V K]

/-- **Box B2** (Volume 9, first paragraph of the proof of Proposition 3.43.8, with Volume 3, Corollary 2.1.6 and Lemma 1.2.6 of the handbook). Let `K/k` have finite transcendence degree `d`, let `V` contain `k`, and let `V` have rank at least 2. Then the rank of `V` is at most `d`, the value group `Γ` has a smallest convex subgroup `Δ ≠ 1`, `Δ ≠ Γ`, and `Δ` is archimedean. -/
theorem exists_isSmallestNontrivialConvexSubgroup_of_two_le_ringKrullDim {d : ℕ}
    (hd : Algebra.trdeg k K = d) (h2 : 2 ≤ ringKrullDim V) :
    ringKrullDim V ≤ d ∧ ∃ Δ : Subgroup V.ValueGroupˣ,
      IsSmallestNontrivialConvexSubgroup Δ ∧ Δ ≠ ⊤ ∧ MulArchimedean Δ := by
  obtain ⟨-, -, hfin, -, hdim⟩ := rank_le_and_ringKrullDim_le_trdeg V (k := k) hd
  have := hfin
  exact ⟨hdim, exists_isSmallestNontrivialConvexSubgroup_of_finite V h2⟩

end ValueGroup

section Coarsening

variable {K : Type*} [Field K] (V : ValuationSubring K)

/-- Let `H ≠ 1` be a subgroup of the value group. Then there is `w ∈ K` with `v(w) ∈ H` and `v(w) < 1`. So `w` lies in the maximal ideal of `V`, and for a convex `H` it is a unit of the coarsening along `H`. -/
theorem exists_valuation_eq_lt_one {H : Subgroup V.ValueGroupˣ} (hH0 : H ≠ ⊥) :
    ∃ (w : K) (γ : V.ValueGroupˣ), γ ∈ H ∧ γ < 1 ∧ V.valuation w = γ := by
  obtain ⟨b, hb, hb1⟩ := H.bot_or_exists_ne_one.resolve_left hH0
  have hγ : min b b⁻¹ < 1 := by
    rcases lt_or_gt_of_ne hb1 with h | h
    · exact (min_le_left _ _).trans_lt h
    · exact (min_le_right _ _).trans_lt (inv_lt_one'.mpr h)
  have hγH : min b b⁻¹ ∈ H := by
    rcases min_choice b b⁻¹ with h | h <;> rw [h]
    · exact hb
    · exact H.inv_mem hb
  obtain ⟨w, hw⟩ := V.valuation_surjective ((min b b⁻¹ : V.ValueGroupˣ) : V.ValueGroup)
  exact ⟨w, _, hγH, hγ, hw⟩

/-- Let `γ < 1` lie in an archimedean subgroup `H`, and let `δ ∈ H`. Then there is `n` with `δ γ^N ≤ 1` for each `N ≥ n`. -/
theorem exists_mul_pow_le_one {H : Subgroup V.ValueGroupˣ} [MulArchimedean H]
    {γ δ : V.ValueGroupˣ} (hγH : γ ∈ H) (hγ : γ < 1) (hδH : δ ∈ H) :
    ∃ n : ℕ, ∀ N, n ≤ N → δ * γ ^ N ≤ 1 := by
  have hy : (1 : H) < ⟨γ⁻¹, H.inv_mem hγH⟩ :=
    show (1 : V.ValueGroupˣ) < γ⁻¹ from one_lt_inv'.mpr hγ
  obtain ⟨n, hn⟩ := MulArchimedean.arch (⟨δ, hδH⟩ : H) hy
  have hn' : δ ≤ γ⁻¹ ^ n := (Subtype.coe_le_coe.mpr hn).trans_eq (SubmonoidClass.coe_pow _ n)
  refine ⟨n, fun N hN => ?_⟩
  have hγN : γ ^ N ≤ γ ^ n := pow_le_pow_right_of_le_one' hγ.le hN
  calc δ * γ ^ N ≤ γ⁻¹ ^ n * γ ^ n := mul_le_mul' hn' hγN
    _ = 1 := by rw [inv_pow, inv_mul_cancel]

/-- **The `w^N` step** (Volume 9, Step (i) of the proof of Proposition 3.43.8 of the handbook). Let `H` be an archimedean subgroup of the value group of `V`, and let `w` have value `γ ∈ H` with `γ < 1`. Let `s` be a finite set of elements of the coarsening `V₁` of `V` along `H`. Then there is `N` with `c w^N ∈ V` for each `c ∈ s`. -/
theorem exists_pow_mul_mem {H : Subgroup V.ValueGroupˣ} [MulArchimedean H] {w : K}
    {γ : V.ValueGroupˣ} (hγH : γ ∈ H) (hγ : γ < 1) (hw : V.valuation w = γ) (s : Finset K)
    (hs : ∀ c ∈ s, c ∈ coarsening V H) : ∃ N : ℕ, ∀ c ∈ s, c * w ^ N ∈ V := by
  have hone : ∀ c ∈ s, ∃ n : ℕ, ∀ N, n ≤ N → c * w ^ N ∈ V := by
    intro c hc
    obtain ⟨δ, hδH, hcδ⟩ := (mem_coarsening V).mp (hs c hc)
    obtain ⟨n, hn⟩ := exists_mul_pow_le_one V hγH hγ hδH
    refine ⟨n, fun N hN => ?_⟩
    rw [← V.valuation_le_one_iff, Valuation.map_mul, Valuation.map_pow, hw]
    calc V.valuation c * (γ : V.ValueGroup) ^ N ≤ (δ : V.ValueGroup) * (γ : V.ValueGroup) ^ N :=
          mul_le_mul_left hcδ _
      _ = ((δ * γ ^ N : V.ValueGroupˣ) : V.ValueGroup) := by
          rw [Units.val_mul, Units.val_pow_eq_pow_val]
      _ ≤ ((1 : V.ValueGroupˣ) : V.ValueGroup) := Units.val_le_val.mpr (hn N hN)
      _ = 1 := Units.val_one
  choose! f hf using hone
  exact ⟨s.sup f, fun c hc => hf c hc _ (Finset.le_sup hc)⟩

/-- **The valuation `ν̄` is not trivial** (Volume 9, proof of Proposition 3.43.8 of the handbook). Let `H ≠ 1` be a convex subgroup of the value group of `V`, and let `V₁` be the coarsening of `V` along `H`. Then the image `Ō` of `V` in the residue field `κ₁` of `V₁` is not `κ₁`. Take `x` with `v(x) ∈ H` and `v(x) < 1`. Then `x` is a unit of `V₁`, and the residue of `x⁻¹` is not in `Ō`, because `x⁻¹ ∉ V`. -/
theorem reductionOfLE_coarsening_ne_top {H : Subgroup V.ValueGroupˣ} (hH : IsConvexSubgroup H)
    (hH0 : H ≠ ⊥) : ValuationSubring.reductionOfLE (le_coarsening V H) ≠ ⊤ := by
  obtain ⟨x, γ, hγH, hγ, hx⟩ := exists_valuation_eq_lt_one V hH0
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact γ.ne_zero hx.symm
  obtain ⟨-, hxi⟩ := (mem_coarsening_and_inv_mem_iff V hH hx0).mpr ⟨γ, hγH, hx⟩
  have hxiV : x⁻¹ ∉ V := by
    rw [← V.valuation_le_one_iff, map_inv₀, hx, ← Units.val_inv_eq_inv_val, ← Units.val_one,
      Units.val_le_val, not_le]
    exact one_lt_inv'.mpr hγ
  intro htop
  have hmem : residue (coarsening V H) ⟨x⁻¹, hxi⟩ ∈
      ValuationSubring.reductionOfLE (le_coarsening V H) := by
    rw [htop]
    exact ValuationSubring.mem_top _
  exact hxiV ((ValuationSubring.residue_mem_reductionOfLE_iff _ _).mp hmem)

/-- A valuation ring `O` of a field `F` that contains the image of `k` contains each element of `F` that is algebraic over `k`. The element is integral over `k`, so it is integral over `O`, and `O` is integrally closed. -/
theorem mem_of_isAlgebraic {k F : Type*} [Field k] [Field F] [Algebra k F]
    (O : ValuationSubring F) (hk : ∀ c : k, algebraMap k F c ∈ O) {x : F}
    (hx : IsAlgebraic k x) : x ∈ O := by
  let : Algebra k O := ((algebraMap k F).codRestrict O hk).toAlgebra
  have : IsScalarTower k O F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨y, hy⟩ := (ValuationRing.mem_integer_iff O F x).mp
    ((ValuationRing.integers O F).mem_of_integral (hx.isIntegral.tower_top (A := O)))
  rw [← hy]
  exact y.2

/-- A valuation ring of a field `F` that is algebraic over `k`, and that contains the image of `k`, is all of `F`. -/
theorem eq_top_of_isAlgebraic {k F : Type*} [Field k] [Field F] [Algebra k F]
    [Algebra.IsAlgebraic k F] (O : ValuationSubring F) (hk : ∀ c : k, algebraMap k F c ∈ O) :
    O = ⊤ :=
  eq_top_iff.mpr fun x _ => mem_of_isAlgebraic O hk (Algebra.IsAlgebraic.isAlgebraic x)

variable {k : Type*} [Field k] [Algebra k V]

/-- The coarsening `V₁` of `V` contains `k`, because it contains `V`. -/
noncomputable instance algebraCoarsening (H : Subgroup V.ValueGroupˣ) :
    Algebra k (coarsening V H) :=
  ((ValuationSubring.inclusion V (coarsening V H) (le_coarsening V H)).comp
    (algebraMap k V)).toAlgebra

theorem coe_algebraMap_coarsening (H : Subgroup V.ValueGroupˣ) (c : k) :
    ((algebraMap k (coarsening V H) c : coarsening V H) : K) = ((algebraMap k V c : V) : K) :=
  rfl

instance isScalarTower_coarsening [Algebra k K] [IsScalarTower k V K]
    (H : Subgroup V.ValueGroupˣ) : IsScalarTower k (coarsening V H) K :=
  IsScalarTower.of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply k V K c

/-- **The valuation `ν̄` is trivial on `k`** (Volume 9, proof of Proposition 3.43.8 of the handbook). Let `V₁` be the coarsening of `V` along `H`. The image of `k` in the residue field `κ₁` of `V₁` lies in the image `Ō` of `V`. -/
theorem algebraMap_mem_reductionOfLE_coarsening (H : Subgroup V.ValueGroupˣ) (c : k) :
    algebraMap k (ResidueField (coarsening V H)) c ∈
      ValuationSubring.reductionOfLE (le_coarsening V H) :=
  (ValuationSubring.residue_mem_reductionOfLE_iff _ (algebraMap k (coarsening V H) c)).mpr
    (algebraMap k V c).2

/-- **The valuation `ν̄` has value `1` on `k^×`** (Volume 9, proof of Proposition 3.43.8 of the handbook). Let `V₁` be the coarsening of `V` along `H`, and let `c ≠ 0` in `k`. Then the image of `c` in the residue field of `V₁` has value `1` for the valuation `ν̄` of `Ō`. -/
theorem valuation_algebraMap_reductionOfLE_coarsening (H : Subgroup V.ValueGroupˣ) {c : k}
    (hc : c ≠ 0) :
    (ValuationSubring.reductionOfLE (le_coarsening V H)).valuation
      (algebraMap k (ResidueField (coarsening V H)) c) = 1 := by
  rw [ValuationSubring.valuation_eq_one_iff_mem_and_inv_mem _
    ((map_ne_zero (algebraMap k (ResidueField (coarsening V H)))).mpr hc),
    ← map_inv₀ (algebraMap k (ResidueField (coarsening V H)))]
  exact ⟨algebraMap_mem_reductionOfLE_coarsening V H c,
    algebraMap_mem_reductionOfLE_coarsening V H c⁻¹⟩

/-- **The residue field of the coarsening is not algebraic over `k`** (box B3; Volume 9, first paragraph of the proof of Proposition 3.43.8 of the handbook). Let `H ≠ 1` be a convex subgroup of the value group of `V`, and let `V₁` be the coarsening of `V` along `H`. Then the residue field `κ₁` of `V₁` is not algebraic over `k`, so `trdeg_k κ₁ ≥ 1`. The valuation ring `Ō` of `κ₁` contains `k` and is not `κ₁`. -/
theorem residueTrdeg_coarsening_ne_zero {H : Subgroup V.ValueGroupˣ} (hH : IsConvexSubgroup H)
    (hH0 : H ≠ ⊥) : residueTrdeg k (coarsening V H) ≠ 0 := by
  rw [Ne, residueTrdeg, trdeg_eq_zero_iff]
  intro halg
  exact reductionOfLE_coarsening_ne_top V hH hH0
    (eq_top_of_isAlgebraic _ (algebraMap_mem_reductionOfLE_coarsening (k := k) V H))

end Coarsening

/-- **The coarsening has local uniformization** (Volume 9, first paragraph of the proof of Proposition 3.43.8, with Lemma 3.43.4 of the handbook). Assume local uniformization in each transcendence degree `m < n` over fields of characteristic `p`. Let `K/k` be a function field with `trdeg_k K = n`, let `V` be a valuation of `K/k`, and let `H ≠ 1` be a convex subgroup of its value group. Then the coarsening `V₁` of `V` along `H` has local uniformization over `k`. -/
theorem hasLocalUniformization_coarsening {p n : ℕ}
    (hlow : ∀ m < n, LocalUniformizationInDim.{u} p m) {k K : Type u} [Field k] [CharP k p]
    [Field K] [Algebra k K] (hK : IsFunctionField k K) (htr : Algebra.trdeg k K = n)
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] {H : Subgroup V.ValueGroupˣ}
    (hH : IsConvexSubgroup H) (hH0 : H ≠ ⊥) : HasLocalUniformization k (coarsening V H) :=
  hasLocalUniformization_of_residueTrdeg_ne_zero hlow hK htr _
    (residueTrdeg_coarsening_ne_zero V hH hH0)

end T6Coarsening

end Singularity
