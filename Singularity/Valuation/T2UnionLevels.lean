/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Relrank
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Singularity.Valuation.KaplanskyAlgebraic
import Singularity.Valuation.T2CoherentMonomials

/-!
# The levels of the union base of Target T2 and the passage to the union

This file is part of the work on Target T2 of the milestone HR2 (the tame part of the transcendence defect 1, issue #580, milestone HR2.1). It formalizes the structural part of kernel K1 of issue #580: the levels of a union base pair (Lemma 5.2.2, part 6, of Volume 9 of the handbook), the level fields and the union field (Lemma 5.2.4), and the passage of defectlessness (Theorem 5.2.6, part 1, from Lemma 5.2.5) and of algebraic maximality (Theorem 5.11.3, part 1, from Lemma 5.11.1, part 3) from the levels to the union. The defectlessness of a level (Lemma 5.2.5, or Theorem 5.11.8) and the algebraic maximality of a level (Lemma 5.11.1) are hypotheses here. Target T2 is open, and this file does not prove it.

## The setting

Let `Ω` be a field with a valuation subring `V`. All fields are subfields of `Ω`, and each subfield has the restriction of the valuation of `V`. In the handbook, `Ω` is the algebraic closure `\bar L` of Section 5.11, the levels `B_i = h_L(K_{G_i})` are the henselizations of the level fields, and `B = ⋃ B_i`. The value group of a subfield `S` is `Singularity.UnionLevels.valueGroup V S`, a subgroup of the units of the value group of `V`, written additively. Its residue field is `Singularity.UnionLevels.residueSubfield V S`. The degree of `E` over `B` is `Subfield.relfinrank B E`. It is `0` exactly when `E` is not finite over `B`.

## Main definitions

* `Singularity.UnionLevels.IsDefectlessIn V B`: each finite extension `E` of `B` in `Ω` has `[E : B] = (Γ_E : Γ_B) [κ_E : κ_B]`. This is the per-level hypothesis of Lemma 5.2.5 of the handbook ([Kuh10, Theorem 1.1]). Theorem 5.11.8 of the handbook proves it at each level without [Kuh10]. For a henselian level `h_L(K_A)`, Corollary 5.12.4 of the handbook also gives it, because a henselian field has only one extension of its valuation to each algebraic extension.
* `Singularity.UnionLevels.ResidueOver V K L`: the residue field does not grow from `K` to `L`.
* `Singularity.UnionLevels.HasPrimeToPRoots V p L`: the roots of order prime to `p` of Lemma 3.55.10, part 3.
* `Singularity.UnionLevels.monomialField k f H`: the level field `K_H = k(x^H)` of Lemma 5.2.4.
* `Singularity.UnionLevels.IsLevel γ G H`: `H` is finitely generated with `Λ ⊆ H ⊆ G` (Lemma 5.2.2, part 6).

## Main results

* `Singularity.UnionLevels.relIndex_le_relfinrank`: the bound `e ≤ n` for subfields of `Ω` (Volume 3, Corollary 2.1.3, with one residue), with the finiteness of `e`.
* `Singularity.UnionLevels.relfinrank_sup_le`: `[L' ⊔ B : B] ≤ [L' : L' ⊓ B]`.
* `Singularity.UnionLevels.relfinrank_sup_eq_relIndex`: the degree chain of the proof of Theorem 5.2.6.
* `Singularity.UnionLevels.exists_isIntegral_of_directed`: the descent of finitely many algebraic elements to one level.
* `Singularity.UnionLevels.isDefectlessIn_of_directed` (Theorem 5.2.6, part 1, from Lemma 5.2.5): if each level is defectless, the residue field does not grow, and the step "the monomials" holds, then the union is defectless.
* `Singularity.UnionLevels.isAlgebraicallyMaximalIn_of_directed` (Theorem 5.11.3, part 1): the same passage for algebraic maximality. If the family is the family of all levels, the hypothesis is the form of Lemma 5.11.1, part 3.
* `Singularity.UnionLevels.valueGroup_inf_le_of_monomials` (the step "the monomials", Lemma 5.11.2, part 2) and `Singularity.UnionLevels.hasPrimeToPRoots_of_henselian` (Lemma 3.55.10, part 3): the hypothesis `hmon` of the two passages for a union base.
* `Singularity.UnionLevels.valueGroup_monomialField` (Lemma 5.2.4, part 2): the value group of `K_H` is `H` when the valuation is trivial on `k`.
* `Singularity.UnionLevels.directed_monomialField` and `Singularity.UnionLevels.exists_isLevel_mem_monomialField` (Lemma 5.2.4, part 3): `K_G` is the directed union of the level fields `K_H`.
* `Singularity.UnionLevels.IsLevel.isUnionBasePair`, `Singularity.UnionLevels.IsLevel.inf_pow_eq`, `Singularity.UnionLevels.IsLevel.sup` and `Singularity.UnionLevels.exists_isLevel_mem` (Lemma 5.2.2, part 6): the levels are union base pairs, they are saturated, and they form a directed family whose union is `G`.

## The proof

The degree chain is the one of the proof of Theorem 5.2.6. Let `L'` be finite over a level `B_i` with `L' ⊔ B = E`, and put `D = L' ⊓ B`. Then `[E : B] ≤ [L' : D]` (the degree of a compositum). The level is defectless with residue degree `1`, so `[L' : B_i] = (Γ_{L'} : Γ_{B_i})`. With the bound `e ≤ n` for `D | B_i` and `L' | D` and the tower laws, this gives `[L' : D] = (Γ_{L'} : Γ_D)`. The step "the monomials" gives `Γ_D = Γ_B ∩ Γ_{L'}`, so `(Γ_{L'} : Γ_D) = (Γ_{L'} + Γ_B : Γ_B) ≤ (Γ_E : Γ_B) ≤ [E : B]`. The passage of algebraic maximality takes an element `α` of an immediate algebraic extension of `B` and a level `B_j` for which `[B_j(α) : B_j]` is least. The step "the monomials" puts monomials for the finitely many classes of `Γ_{B_j(α)} / Γ_{B_j}` into a larger level `B_{j'}`, and the least degree forces `B_j(α) ∩ B_{j'} = B_j`. So `B_j(α)` is immediate over `B_j`, and `α ∈ B_j`. This proof uses neither [Kuh10] nor the minimality of the henselization.

## What is not proved

* The defectlessness of a level (Lemma 5.2.5 of the handbook, or Theorem 5.11.8 through Proposition 5.11.6 and Lemma 5.11.7) and the algebraic maximality of a level (Lemma 5.11.1) are hypotheses. The henselizations `B_i = h_L(K_{G_i})` are not built here.
* The passage needs the step "the monomials" (`hmon`). It fails without the hypothesis on the orders in `G / Λ`: in Example 5.2.7 of the handbook (levels `p^{-i} ℤ`), Lemma 5.11.2, part 2, fails.
* The bound `|G / nG| ≤ n^m` of Lemma 5.2.2, part 7, is not formalized.
* Kernel K1 of issue #580 and Target T2 are open, and this file does not prove them.

## References

* Volume 9, Lemma 3.55.10, Definition 5.2.1, Lemmas 5.2.2 to 5.2.5, Theorem 5.2.6, Example 5.2.7 and Section 5.11 (Lemmas 5.11.1 and 5.11.2, Theorems 5.11.3 and 5.11.8) and Section 5.12 (Theorem 5.12.3 and Corollary 5.12.4) of the singularity handbook.
* Volume 3, Lemma 2.1.2 and Corollary 2.1.3 of the singularity handbook.
* [Kuh10] F.-V. Kuhlmann, Elimination of ramification I: the generalized stability theorem, Trans. Amer. Math. Soc. 362 (2010).
-/

open IsLocalRing Module Polynomial

namespace Singularity

namespace UnionLevels

section ValueGroup

variable {Ω : Type*} [Field Ω] (V : ValuationSubring Ω)

/-- **The value group of a subfield.** For a subfield `S` of `Ω`, the set of the values `V.valuation x` of the nonzero `x ∈ S`, as a subgroup of the units of the value group of `V`, written additively. -/
def valueGroup (S : Subfield Ω) : AddSubgroup (Additive V.ValueGroupˣ) where
  carrier := {a | ∃ x ∈ S, V.valuation x = ((Additive.toMul a : V.ValueGroupˣ) : V.ValueGroup)}
  zero_mem' := ⟨1, S.one_mem, by simp⟩
  add_mem' := by
    rintro a b ⟨x, hx, hxa⟩ ⟨y, hy, hyb⟩
    exact ⟨x * y, S.mul_mem hx hy, by rw [map_mul, hxa, hyb, toMul_add, Units.val_mul]⟩
  neg_mem' := by
    rintro a ⟨x, hx, hxa⟩
    exact ⟨x⁻¹, S.inv_mem hx, by rw [map_inv₀, hxa, toMul_neg, Units.val_inv_eq_inv_val]⟩

variable {V}

theorem mem_valueGroup {S : Subfield Ω} {a : Additive V.ValueGroupˣ} :
    a ∈ valueGroup V S ↔
      ∃ x ∈ S, V.valuation x = ((Additive.toMul a : V.ValueGroupˣ) : V.ValueGroup) :=
  Iff.rfl

theorem valueGroup_mono {S T : Subfield Ω} (h : S ≤ T) : valueGroup V S ≤ valueGroup V T := by
  rintro a ⟨x, hx, hxa⟩
  exact ⟨x, h hx, hxa⟩

theorem ofMul_mem_valueGroup {S : Subfield Ω} {x : Ω} (hx : x ∈ S) (hx0 : V.valuation x ≠ 0) :
    Additive.ofMul (Units.mk0 _ hx0) ∈ valueGroup V S :=
  ⟨x, hx, by simp⟩

variable (V)

/-- **The residue field of a subfield.** For a subfield `S` of `Ω`, the subfield of the residue field of `V` generated by the residues of the elements of `S ∩ V`. -/
noncomputable def residueSubfield (S : Subfield Ω) : Subfield (ResidueField V) :=
  Subfield.closure (residue V '' {x : V | (x : Ω) ∈ S})

/-- **The residue field does not grow.** Each `y ∈ L` of value `1` has `c ∈ K` with `v (y - c) < 1`. This is the second half of `Singularity.IsImmediateIn`. -/
def ResidueOver (K L : Subfield Ω) : Prop :=
  ∀ y ∈ L, V.valuation y = 1 → ∃ c ∈ K, V.valuation (y - c) < 1

variable {V}

theorem residueSubfield_le_of_residueOver {K L : Subfield Ω} (h : ResidueOver V K L) :
    residueSubfield V L ≤ residueSubfield V K := by
  refine Subfield.closure_le.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx1 : V.valuation (x : Ω) ≤ 1 := (V.valuation_le_one_iff _).mpr x.2
  rcases hx1.lt_or_eq with hlt | heq
  · have h0 : residue V x = 0 := (residue_eq_zero_iff x).mpr ((V.valuation_lt_one_iff x).mpr hlt)
    rw [h0]
    exact Subfield.zero_mem _
  · obtain ⟨c, hc, hlt⟩ := h x hx heq
    have hcV : V.valuation c ≤ 1 := by
      have : c = (x : Ω) - ((x : Ω) - c) := by ring
      rw [this]
      exact (Valuation.map_sub _ _ _).trans (max_le hx1 hlt.le)
    let c' : V := ⟨c, (V.valuation_le_one_iff _).mp hcV⟩
    have hres : residue V x = residue V c' := by
      rw [← sub_eq_zero, ← map_sub]
      exact (residue_eq_zero_iff _).mpr ((V.valuation_lt_one_iff _).mpr hlt)
    rw [hres]
    exact Subfield.subset_closure ⟨c', hc, rfl⟩

variable (V)

/-- **A defectless subfield** (the property of Lemma 5.2.5 of the handbook at a level, and of Theorem 5.2.6, part 1, for the union base). For each subfield `E` of `Ω` that is a finite extension of `B`, the degree `[E : B]` is the product of the ramification index `(Γ_E : Γ_B)` and the residue degree `[κ_E : κ_B]`. A finite degree is never `0`, so `relfinrank B E ≠ 0` says that `E` is finite over `B`. When `B` is henselian, the valuation of `B` has only one extension to `E`, and this is the usual defectlessness. Lemma 5.2.5 of the handbook proves it at each level with [Kuh10, Theorem 1.1], and Section 5.11 of the handbook (Theorem 5.11.8) proves it without [Kuh10]. For a henselian level `B_A = h_L(K_A)`, Corollary 5.12.4 of the handbook (each henselization of a field `k(w_1, ..., w_m)` with values independent over `ℚ` is defectless) also gives it. For a field `B` that is not henselian, this form uses only the restriction of the valuation of `V`, and it is a different statement from the defectlessness of Theorem 5.12.3. -/
def IsDefectlessIn (B : Subfield Ω) : Prop :=
  ∀ E : Subfield Ω, B ≤ E → B.relfinrank E ≠ 0 →
    B.relfinrank E = (valueGroup V B).relIndex (valueGroup V E) *
      (residueSubfield V B).relfinrank (residueSubfield V E)

variable {V}

theorem relfinrank_ne_zero_iff {B E : Subfield Ω} (h : B ≤ E) :
    B.relfinrank E ≠ 0 ↔ FiniteDimensional B (Subfield.extendScalars h) := by
  rw [Subfield.relfinrank_eq_finrank_of_le h]
  exact ⟨fun h0 => Module.finite_of_finrank_pos (Nat.pos_of_ne_zero h0),
    fun _ => Module.finrank_pos.ne'⟩

end ValueGroup

section Fundamental

variable {Ω : Type*} [Field Ω] {V : ValuationSubring Ω}

/-- Values of `B`-multiples of elements with values in distinct cosets of `Γ_B` are distinct. -/
theorem valuation_mul_ne {B : Subfield Ω} {a a' : Additive V.ValueGroupˣ} {x x' : Ω}
    (hx : V.valuation x = ((Additive.toMul a : V.ValueGroupˣ) : V.ValueGroup))
    (hx' : V.valuation x' = ((Additive.toMul a' : V.ValueGroupˣ) : V.ValueGroup))
    (haa' : -a + a' ∉ valueGroup V B) {c c' : Ω} (hc : c ∈ B) (hc' : c' ∈ B) (hc0 : c ≠ 0)
    (hc0' : c' ≠ 0) : V.valuation (c * x) ≠ V.valuation (c' * x') := by
  intro heq
  have hv0 : V.valuation c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  have hv0' : V.valuation c' ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0'
  have hb := ofMul_mem_valueGroup hc hv0
  have hb' := ofMul_mem_valueGroup hc' hv0'
  apply haa'
  have hu : Units.mk0 _ hv0 * Additive.toMul a = Units.mk0 _ hv0' * Additive.toMul a' := by
    ext
    simp only [Units.val_mul, Units.val_mk0, ← hx, ← hx', ← map_mul]
    exact heq
  have hu' : Additive.ofMul (Units.mk0 _ hv0) + a = Additive.ofMul (Units.mk0 _ hv0') + a' := hu
  have : -a + a' = Additive.ofMul (Units.mk0 _ hv0) - Additive.ofMul (Units.mk0 _ hv0') := by
    rw [eq_sub_iff_add_eq]
    calc -a + a' + Additive.ofMul (Units.mk0 _ hv0') =
        -a + (Additive.ofMul (Units.mk0 _ hv0') + a') := by abel
      _ = -a + (Additive.ofMul (Units.mk0 _ hv0) + a) := by rw [hu']
      _ = Additive.ofMul (Units.mk0 _ hv0) := by abel
  rw [this]
  exact sub_mem hb hb'

/-- **Representatives of distinct cosets are independent** (Volume 3, Lemma 2.1.2 of the handbook, in the case of one residue). Let `B ≤ E` be subfields of `Ω` with `E` finite over `B`. Then each finite set of classes in `Γ_E / Γ_B` has at most `[E : B]` elements. -/
theorem card_le_relfinrank {B E : Subfield Ω} (hBE : B ≤ E) (hfin : B.relfinrank E ≠ 0)
    (s : Finset (valueGroup V E ⧸ (valueGroup V B).addSubgroupOf (valueGroup V E))) :
    s.card ≤ B.relfinrank E := by
  classical
  have := (relfinrank_ne_zero_iff hBE).mp hfin
  have hrep : ∀ q : s, ∃ x ∈ E, V.valuation x =
      ((Additive.toMul ((q : valueGroup V E ⧸ (valueGroup V B).addSubgroupOf (valueGroup V E)).out : Additive V.ValueGroupˣ) : V.ValueGroupˣ) :
        V.ValueGroup) := fun q => (q : valueGroup V E ⧸ (valueGroup V B).addSubgroupOf (valueGroup V E)).out.2
  choose x hxE hxv using hrep
  let y : s → Subfield.extendScalars hBE := fun q => ⟨x q, hxE q⟩
  have hli : LinearIndependent B y := by
    rw [Fintype.linearIndependent_iff]
    intro g hg q
    by_contra hq
    have hg' : ∑ i, (g i : Ω) * x i = 0 := by
      have := congrArg (fun z : Subfield.extendScalars hBE => (z : Ω)) hg
      have h2 : ∑ i, algebraMap B Ω (g i) * x i = 0 := by
        simpa [y, Algebra.smul_def] using this
      exact h2
    let T := Finset.univ.filter fun i => g i ≠ 0
    have hqT : q ∈ T := by simp [T, hq]
    obtain ⟨q0, hq0T, hq0max⟩ := T.exists_max_image (fun i => V.valuation ((g i : Ω) * x i))
      ⟨q, hqT⟩
    have hsum : ∑ i ∈ T, (g i : Ω) * x i = 0 := by
      rw [← hg']
      refine (Finset.sum_subset (Finset.subset_univ T) fun i _ hi => ?_)
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      simp [hi]
    have hne : ∀ i ∈ T, i ≠ q0 →
        V.valuation ((g i : Ω) * x i) ≠ V.valuation ((g q0 : Ω) * x q0) := by
      intro i hi hiq
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi hq0T
      refine valuation_mul_ne (hxv i) (hxv q0) ?_ (g i).2 (g q0).2
        (by exact_mod_cast hi) (by exact_mod_cast hq0T)
      intro hmem
      apply hiq
      apply Subtype.ext
      have h1 : ((i : valueGroup V E ⧸ (valueGroup V B).addSubgroupOf (valueGroup V E)).out : valueGroup V E ⧸ (valueGroup V B).addSubgroupOf (valueGroup V E)) =
          ((q0 : valueGroup V E ⧸ (valueGroup V B).addSubgroupOf (valueGroup V E)).out : valueGroup V E ⧸ (valueGroup V B).addSubgroupOf (valueGroup V E)) :=
        QuotientAddGroup.eq.mpr (AddSubgroup.mem_addSubgroupOf.mpr hmem)
      rwa [QuotientAddGroup.out_eq', QuotientAddGroup.out_eq'] at h1
    have hval := V.valuation.map_sum_eq_of_lt hq0T fun i hi => by
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
      exact lt_of_le_of_ne (hq0max i hi.1) (hne i hi.1 hi.2)
    rw [hsum, map_zero, map_mul, hxv q0] at hval
    have hg0 : (g q0 : Ω) ≠ 0 := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hq0T
      exact_mod_cast hq0T
    exact (mul_ne_zero ((Valuation.ne_zero_iff _).mpr hg0) (Units.ne_zero _)) hval.symm
  have h := hli.fintype_card_le_finrank
  rw [Fintype.card_coe] at h
  rwa [Subfield.relfinrank_eq_finrank_of_le hBE]

/-- **The ramification index is at most the degree** (Volume 3, Corollary 2.1.3 of the handbook, the bound `e ≤ n`). Let `B ≤ E` be subfields of `Ω` with `E` finite over `B`. Then `(Γ_E : Γ_B)` is finite, so not `0`, and it is at most `[E : B]`. -/
theorem relIndex_le_relfinrank {B E : Subfield Ω} (hBE : B ≤ E) (hfin : B.relfinrank E ≠ 0) :
    (valueGroup V B).relIndex (valueGroup V E) ≤ B.relfinrank E ∧
      (valueGroup V B).relIndex (valueGroup V E) ≠ 0 := by
  classical
  set Q := valueGroup V E ⧸ (valueGroup V B).addSubgroupOf (valueGroup V E)
  have hQ : Finite Q := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq Q (B.relfinrank E + 1)
    have := card_le_relfinrank hBE hfin s
    omega
  have := Fintype.ofFinite Q
  have hcard : (valueGroup V B).relIndex (valueGroup V E) = Fintype.card Q := by
    rw [AddSubgroup.relIndex, AddSubgroup.index, Nat.card_eq_fintype_card]
  refine ⟨?_, ?_⟩
  · rw [hcard, ← Finset.card_univ]
    exact card_le_relfinrank hBE hfin _
  · rw [hcard]
    exact Fintype.card_ne_zero

/-- **The degree of a compositum** (the inequality `[L'B : B] ≤ [L' : L' ∩ B]`). If `L'` is finite over `L' ⊓ B`, then `L' ⊔ B` is finite over `B` of degree at most `[L' : L' ⊓ B]`. -/
theorem relfinrank_sup_le {B L' : Subfield Ω} (hfin : (L' ⊓ B).relfinrank L' ≠ 0) :
    B.relfinrank (L' ⊔ B) ≤ (L' ⊓ B).relfinrank L' ∧ B.relfinrank (L' ⊔ B) ≠ 0 := by
  set D := L' ⊓ B
  have hDL : D ≤ L' := inf_le_left
  have := (relfinrank_ne_zero_iff hDL).mp hfin
  let : Algebra D B := (Subfield.inclusion (inf_le_right : D ≤ B)).toAlgebra
  have : IsScalarTower D B Ω := IsScalarTower.of_algebraMap_eq' rfl
  let L := Subfield.extendScalars hDL
  have halg : Algebra.IsAlgebraic D L := Algebra.IsAlgebraic.of_finite D L
  have h := IntermediateField.adjoin_rank_le_of_isAlgebraic (F := D) (E := B) (K := Ω) L
    (Or.inr halg)
  have hsub : (IntermediateField.adjoin B (L : Set Ω)).toSubfield = L' ⊔ B := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union]
    have h1 : Set.range (algebraMap B Ω) = (B : Set Ω) := by
      rw [Subfield.algebraMap_ofSubfield]
      exact Subtype.range_coe
    rw [h1, Subfield.closure_eq, Subfield.coe_extendScalars, Subfield.closure_eq, sup_comm]
  have hBle : B ≤ (IntermediateField.adjoin B (L : Set Ω)).toSubfield := by
    rw [hsub]
    exact le_sup_right
  have heq : Subfield.extendScalars hBle = IntermediateField.adjoin B (L : Set Ω) :=
    IntermediateField.toSubfield_injective (Subfield.extendScalars_toSubfield hBle)
  have hlt : Module.rank D L < Cardinal.aleph0 := Module.rank_lt_aleph0 D L
  rw [← hsub, Subfield.relfinrank_eq_finrank_of_le hBle,
    Subfield.relfinrank_eq_finrank_of_le hDL, heq]
  have hlt' : Module.rank B (IntermediateField.adjoin B (L : Set Ω)) < Cardinal.aleph0 :=
    h.trans_lt hlt
  have : FiniteDimensional B (IntermediateField.adjoin B (L : Set Ω)) :=
    Module.rank_lt_aleph0_iff.mp hlt'
  exact ⟨Cardinal.toNat_le_toNat h hlt, Module.finrank_pos.ne'⟩

/-- **The degree chain of Theorem 5.2.6** (the proof of Theorem 5.2.6 of the handbook, the paragraph "The degree chain", without the residue degree). Let `B_i ≤ B` and `B_i ≤ L'` be subfields of `Ω`, let `L'` be finite over `B_i` with `[L' : B_i] = (Γ_{L'} : Γ_{B_i})`, and assume `Γ_{L'} ∩ Γ_B ⊆ Γ_{L' ∩ B}` (the step "the monomials"). Then `L' ⊔ B` is finite over `B` and `[L' ⊔ B : B] = (Γ_{L' ⊔ B} : Γ_B)`. -/
theorem relfinrank_sup_eq_relIndex {Bi B L' : Subfield Ω} (hiB : Bi ≤ B) (hiL : Bi ≤ L')
    (hfin : Bi.relfinrank L' ≠ 0)
    (hlev : Bi.relfinrank L' = (valueGroup V Bi).relIndex (valueGroup V L'))
    (hmon : valueGroup V L' ⊓ valueGroup V B ≤ valueGroup V (L' ⊓ B)) :
    B.relfinrank (L' ⊔ B) = (valueGroup V B).relIndex (valueGroup V (L' ⊔ B)) ∧
      B.relfinrank (L' ⊔ B) ≠ 0 := by
  set D := L' ⊓ B
  have hiD : Bi ≤ D := le_inf hiL hiB
  have hDL : D ≤ L' := inf_le_left
  have htow := Subfield.relfinrank_mul_relfinrank hiD hDL
  have hn1 : Bi.relfinrank D ≠ 0 := fun h0 => hfin (by rw [← htow, h0, zero_mul])
  have hn2 : D.relfinrank L' ≠ 0 := fun h0 => hfin (by rw [← htow, h0, mul_zero])
  obtain ⟨he1, -⟩ := relIndex_le_relfinrank (V := V) hiD hn1
  obtain ⟨he2, -⟩ := relIndex_le_relfinrank (V := V) hDL hn2
  have hetow := AddSubgroup.relIndex_mul_relIndex _ _ _ (valueGroup_mono (V := V) hiD)
    (valueGroup_mono (V := V) hDL)
  have hpos1 : 0 < Bi.relfinrank D := Nat.pos_of_ne_zero hn1
  have hkey : Bi.relfinrank D * (valueGroup V D).relIndex (valueGroup V L') =
      Bi.relfinrank D * D.relfinrank L' := by
    refine le_antisymm (Nat.mul_le_mul_left _ he2) ?_
    calc Bi.relfinrank D * D.relfinrank L' = Bi.relfinrank L' := htow
      _ = (valueGroup V Bi).relIndex (valueGroup V D) *
          (valueGroup V D).relIndex (valueGroup V L') := by rw [hlev, hetow]
      _ ≤ Bi.relfinrank D * (valueGroup V D).relIndex (valueGroup V L') :=
          Nat.mul_le_mul_right _ he1
  have he2eq := Nat.eq_of_mul_eq_mul_left hpos1 hkey
  have hΓD : valueGroup V D = valueGroup V B ⊓ valueGroup V L' :=
    le_antisymm (le_inf (valueGroup_mono inf_le_right) (valueGroup_mono inf_le_left))
      (by rw [inf_comm]; exact hmon)
  rw [hΓD, AddSubgroup.inf_relIndex_right] at he2eq
  obtain ⟨hsup, hsup0⟩ := relfinrank_sup_le (B := B) (L' := L') hn2
  obtain ⟨heE, heE0⟩ := relIndex_le_relfinrank (V := V) (le_sup_right : B ≤ L' ⊔ B) hsup0
  have hmono := AddSubgroup.relIndex_le_of_le_right
    (valueGroup_mono (V := V) (le_sup_left : L' ≤ L' ⊔ B)) heE0 (H := valueGroup V B)
  refine ⟨le_antisymm ?_ heE, hsup0⟩
  calc B.relfinrank (L' ⊔ B) ≤ D.relfinrank L' := hsup
    _ = (valueGroup V B).relIndex (valueGroup V L') := he2eq.symm
    _ ≤ _ := hmono

end Fundamental

section Descent

variable {Ω : Type*} [Field Ω] {ι : Type*} [Nonempty ι] {Bs : ι → Subfield Ω}

/-- A finite set of elements of a directed union of subfields lies in one of them. -/
theorem exists_forall_mem_of_directed (hdir : Directed (· ≤ ·) Bs) (T : Finset Ω)
    (hT : ∀ t ∈ T, ∃ i, t ∈ Bs i) : ∃ i, ∀ t ∈ T, t ∈ Bs i := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary ι, by simp⟩
  | insert a T ha ih =>
    obtain ⟨i, hi⟩ := ih fun t ht => hT t (Finset.mem_insert_of_mem ht)
    obtain ⟨j, hj⟩ := hT a (Finset.mem_insert_self a T)
    obtain ⟨l, hil, hjl⟩ := hdir i j
    refine ⟨l, fun t ht => ?_⟩
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hjl hj
    · exact hil (hi t ht)

/-- A finite family of members of a directed family has an upper bound above a given member. -/
theorem exists_le_of_directed (hdir : Directed (· ≤ ·) Bs) {κ : Type*} [Finite κ]
    (g : κ → ι) (i : ι) : ∃ j, Bs i ≤ Bs j ∧ ∀ k, Bs (g k) ≤ Bs j := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨z, hz⟩ := hdir.finset_le (insert i (Finset.univ.image g))
  exact ⟨z, hz i (Finset.mem_insert_self _ _),
    fun k => hz (g k) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g (Finset.mem_univ k)))⟩

/-- **The descent to a level** (the proof of Theorem 5.2.6 of the handbook, the paragraph "The descent"). Let `B` be the directed union of the subfields `B_i`, and let finitely many elements `b_k` of `Ω` be integral over `B`. Then they are integral over one `B_i`: the finitely many coefficients of their monic equations lie in one `B_i`. -/
theorem exists_isIntegral_of_directed (hdir : Directed (· ≤ ·) Bs) {B : Subfield Ω}
    (hcov : ∀ x ∈ B, ∃ i, x ∈ Bs i) {κ : Type*} [Fintype κ] {b : κ → Ω}
    (hb : ∀ k, IsIntegral B (b k)) : ∃ i, ∀ k, IsIntegral (Bs i) (b k) := by
  classical
  choose p hpm hpe using hb
  let q : κ → Polynomial Ω := fun k => (p k).map (algebraMap B Ω)
  let T : Finset Ω := Finset.univ.biUnion fun k => (q k).coeffs
  have hTB : ∀ t ∈ T, ∃ i, t ∈ Bs i := by
    intro t ht
    simp only [T, Finset.mem_biUnion, Finset.mem_univ, true_and] at ht
    obtain ⟨k, hk⟩ := ht
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hk
    apply hcov
    rw [Polynomial.coeff_map, Subfield.algebraMap_ofSubfield]
    exact ((p k).coeff n).2
  obtain ⟨i, hi⟩ := exists_forall_mem_of_directed hdir T hTB
  refine ⟨i, fun k => ?_⟩
  have hlift : q k ∈ Polynomial.lifts (algebraMap (Bs i) Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    by_cases hn : (q k).coeff n = 0
    · exact ⟨0, by rw [hn, map_zero]⟩
    · have hmem : (q k).coeff n ∈ T :=
        Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Polynomial.coeff_mem_coeffs hn⟩
      exact ⟨⟨_, hi _ hmem⟩, rfl⟩
  obtain ⟨r, hr, -, hrm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift ((hpm k).map _)
  refine ⟨r, hrm, ?_⟩
  rw [← Polynomial.eval_map, hr, Polynomial.eval_map]
  exact hpe k

/-- An element of a finite extension `E` of `B` is integral over `B` as an element of `Ω`. -/
theorem isIntegral_of_relfinrank_ne_zero {B E : Subfield Ω} (hBE : B ≤ E)
    (hfin : B.relfinrank E ≠ 0) {x : Ω} (hx : x ∈ E) : IsIntegral B x := by
  have := (relfinrank_ne_zero_iff hBE).mp hfin
  have h : IsIntegral B (⟨x, hx⟩ : Subfield.extendScalars hBE) := Algebra.IsIntegral.isIntegral _
  exact h.map (Subfield.extendScalars hBE).val

/-- The field `B_i(S)` for a finite set `S` of elements integral over `B_i` is finite over `B_i`. -/
theorem relfinrank_adjoin_ne_zero {K : Subfield Ω} {S : Set Ω} [Finite S]
    (hS : ∀ x ∈ S, IsIntegral K x) :
    K.relfinrank (IntermediateField.adjoin K S).toSubfield ≠ 0 ∧
      K ≤ (IntermediateField.adjoin K S).toSubfield := by
  have hle : K ≤ (IntermediateField.adjoin K S).toSubfield := fun x hx =>
    (IntermediateField.adjoin K S).algebraMap_mem ⟨x, hx⟩
  refine ⟨?_, hle⟩
  have := IntermediateField.finiteDimensional_adjoin hS
  have heq : Subfield.extendScalars hle = IntermediateField.adjoin K S :=
    IntermediateField.toSubfield_injective (Subfield.extendScalars_toSubfield hle)
  rw [Subfield.relfinrank_eq_finrank_of_le hle, heq]
  exact Module.finrank_pos.ne'

end Descent

section Union

variable {Ω : Type*} [Field Ω] {V : ValuationSubring Ω} {ι : Type*} [Nonempty ι]
  {Bs : ι → Subfield Ω}

/-- The residue field of a directed union does not grow in a finite extension if it does not grow at each level. -/
theorem residueOver_of_directed (hdir : Directed (· ≤ ·) Bs) {B : Subfield Ω}
    (hle : ∀ i, Bs i ≤ B) (hcov : ∀ x ∈ B, ∃ i, x ∈ Bs i)
    (hres : ∀ i (L' : Subfield Ω), Bs i ≤ L' → (Bs i).relfinrank L' ≠ 0 →
      ResidueOver V (Bs i) L')
    {E : Subfield Ω} (hBE : B ≤ E) (hfin : B.relfinrank E ≠ 0) : ResidueOver V B E := by
  intro y hy hy1
  obtain ⟨i, hi⟩ := exists_isIntegral_of_directed (κ := Unit) hdir hcov (b := fun _ => y)
    fun _ => isIntegral_of_relfinrank_ne_zero hBE hfin hy
  have hS : ∀ x ∈ ({y} : Set Ω), IsIntegral (Bs i) x := by
    rintro x rfl
    exact hi ()
  obtain ⟨hfinL, hiL⟩ := relfinrank_adjoin_ne_zero hS
  obtain ⟨c, hc, hlt⟩ := hres i _ hiL hfinL y
    (IntermediateField.subset_adjoin (Bs i) {y} rfl) hy1
  exact ⟨c, hle i hc, hlt⟩

/-- **The passage of defectlessness to the union** (Theorem 5.2.6, part 1, of the handbook, from Lemma 5.2.5). Let `B` be the directed union of subfields `B_i` of `Ω`. Assume for each level `B_i` and each finite extension `L'` of `B_i` in `Ω`:

* `hres`: the residue field does not grow from `B_i` to `L'`;
* `hmon`: `Γ_{L'} ∩ Γ_B ⊆ Γ_{L' ∩ B}` (the step "the monomials"; `Singularity.UnionLevels.valueGroup_inf_le_of_monomials` gives it for a union base);
* `hlev`: `B_i` is defectless (Lemma 5.2.5, or Theorem 5.11.8 of the handbook).

Then `B` is defectless: `[E : B] = e f` for each finite extension `E` of `B` in `Ω`, with `f = 1`. -/
theorem isDefectlessIn_of_directed (hdir : Directed (· ≤ ·) Bs) {B : Subfield Ω}
    (hle : ∀ i, Bs i ≤ B) (hcov : ∀ x ∈ B, ∃ i, x ∈ Bs i)
    (hres : ∀ i (L' : Subfield Ω), Bs i ≤ L' → (Bs i).relfinrank L' ≠ 0 →
      ResidueOver V (Bs i) L')
    (hmon : ∀ i (L' : Subfield Ω), Bs i ≤ L' → (Bs i).relfinrank L' ≠ 0 →
      valueGroup V L' ⊓ valueGroup V B ≤ valueGroup V (L' ⊓ B))
    (hlev : ∀ i, IsDefectlessIn V (Bs i)) : IsDefectlessIn V B := by
  classical
  intro E hBE hfin
  rw [Subfield.relfinrank_eq_one_of_le (residueSubfield_le_of_residueOver
    (residueOver_of_directed hdir hle hcov hres hBE hfin)), mul_one]
  have := (relfinrank_ne_zero_iff hBE).mp hfin
  let b := Module.finBasis B (Subfield.extendScalars hBE)
  obtain ⟨i, hi⟩ := exists_isIntegral_of_directed hdir hcov (b := fun k => (b k : Ω))
    fun k => isIntegral_of_relfinrank_ne_zero hBE hfin (b k).2
  have hS : ∀ x ∈ Set.range (fun k => (b k : Ω)), IsIntegral (Bs i) x := by
    rintro x ⟨k, rfl⟩
    exact hi k
  obtain ⟨hfinL, hiL⟩ := relfinrank_adjoin_ne_zero hS
  set L' := (IntermediateField.adjoin (Bs i) (Set.range fun k => (b k : Ω))).toSubfield
  have hLE : L' ≤ E := by
    refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨c, rfl⟩
      exact hBE (hle i c.2)
    · rintro _ ⟨k, rfl⟩
      exact (b k).2
  have hsup : L' ⊔ B = E := by
    refine le_antisymm (sup_le hLE hBE) fun x hx => ?_
    have hmem : (⟨x, hx⟩ : Subfield.extendScalars hBE) ∈ Submodule.span B (Set.range b) :=
      b.mem_span _
    have key : ∀ z ∈ Submodule.span B (Set.range b), (z : Ω) ∈ L' ⊔ B := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨k, rfl⟩ := hz
        exact (le_sup_left : L' ≤ L' ⊔ B) (IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩)
      | zero => exact Subfield.zero_mem _
      | add z z' _ _ h h' => exact Subfield.add_mem _ h h'
      | smul c z _ h => exact Subfield.mul_mem _ ((le_sup_right : B ≤ L' ⊔ B) c.2) h
    exact key _ hmem
  have hlevL := hlev i L' hiL hfinL
  rw [Subfield.relfinrank_eq_one_of_le (residueSubfield_le_of_residueOver
    (hres i L' hiL hfinL)), mul_one] at hlevL
  obtain ⟨h1, -⟩ := relfinrank_sup_eq_relIndex (hle i) hiL hfinL hlevL (hmon i L' hiL hfinL)
  rwa [hsup] at h1

/-- **The passage of algebraic maximality to the union** (Theorem 5.11.3, part 1, of the handbook, in the form of a directed family). Let `B` be the directed union of subfields `B_i` of `Ω`. Assume for each level `B_i` and each finite extension `L'` of `B_i` in `Ω` that the residue field does not grow (`hres`) and that `Γ_{L'} ∩ Γ_B ⊆ Γ_{L' ∩ B}` (`hmon`). If each `B_i` is algebraically maximal in `Ω` (`hlev`, Lemma 5.11.1, part 3, of the handbook when the family is the family of all levels), then `B` is algebraically maximal in `Ω`. The proof does not use [Kuh10]. It takes `B_j(α)` of least degree over `B_j` and shows with `hmon` and the bound `e ≤ n` that it is immediate over `B_j`. -/
theorem isAlgebraicallyMaximalIn_of_directed (hdir : Directed (· ≤ ·) Bs) {B : Subfield Ω}
    (hle : ∀ i, Bs i ≤ B) (hcov : ∀ x ∈ B, ∃ i, x ∈ Bs i)
    (hres : ∀ i (L' : Subfield Ω), Bs i ≤ L' → (Bs i).relfinrank L' ≠ 0 →
      ResidueOver V (Bs i) L')
    (hmon : ∀ i (L' : Subfield Ω), Bs i ≤ L' → (Bs i).relfinrank L' ≠ 0 →
      valueGroup V L' ⊓ valueGroup V B ≤ valueGroup V (L' ⊓ B))
    (hlev : ∀ i, IsAlgebraicallyMaximalIn (Bs i) V.valuation) :
    IsAlgebraicallyMaximalIn B V.valuation := by
  classical
  intro E halg himm
  rw [eq_bot_iff]
  intro α hα
  rw [IntermediateField.mem_bot]
  suffices hαB : α ∈ B from ⟨⟨α, hαB⟩, rfl⟩
  have hαint : IsIntegral B α :=
    ((halg.isAlgebraic (⟨α, hα⟩ : E)).isIntegral).map E.val
  let M : ι → Subfield Ω := fun j => (IntermediateField.adjoin (Bs j) {α}).toSubfield
  have hM : ∀ j, IsIntegral (Bs j) α → (Bs j).relfinrank (M j) ≠ 0 ∧ Bs j ≤ M j := by
    intro j hj
    refine relfinrank_adjoin_ne_zero ?_
    rintro x rfl
    exact hj
  have hαM : ∀ j, α ∈ M j := fun j => IntermediateField.subset_adjoin (Bs j) {α} rfl
  have hup : ∀ j j', Bs j ≤ Bs j' → IsIntegral (Bs j) α → IsIntegral (Bs j') α := by
    intro j j' hjj' hj
    let : Algebra (Bs j) (Bs j') := (Subfield.inclusion hjj').toAlgebra
    have : IsScalarTower (Bs j) (Bs j') Ω := IsScalarTower.of_algebraMap_eq' rfl
    exact hj.tower_top
  have hex : ∃ n, ∃ j, IsIntegral (Bs j) α ∧ (Bs j).relfinrank (M j) = n := by
    obtain ⟨i0, hi0⟩ := exists_isIntegral_of_directed (κ := Unit) hdir hcov (b := fun _ => α)
      fun _ => hαint
    exact ⟨_, i0, hi0 (), rfl⟩
  obtain ⟨j, hjint, hjn⟩ := Nat.find_spec hex
  have hmin : ∀ j', IsIntegral (Bs j') α → Nat.find hex ≤ (Bs j').relfinrank (M j') :=
    fun j' hj' => Nat.find_min' hex ⟨j', hj', rfl⟩
  obtain ⟨hfin, hjM⟩ := hM j hjint
  -- `M j` lies in `E`, so its values are values of `B`.
  have hME : ∀ y ∈ M j, y ∈ E := by
    intro y hy
    have : M j ≤ E.toSubfield := by
      refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
      · rintro _ ⟨c, rfl⟩
        exact E.algebraMap_mem ⟨c, hle j c.2⟩
      · rintro _ rfl
        exact hα
    exact this hy
  have hΓB : valueGroup V (M j) ≤ valueGroup V B := by
    rintro a ⟨y, hy, hya⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [map_zero] at hya
      exact Units.ne_zero _ hya.symm
    obtain ⟨c, hc⟩ := himm.1 y (hME y hy) hy0
    exact ⟨c, c.2, hc.symm.trans hya⟩
  have hΓMB : valueGroup V (M j) ≤ valueGroup V (M j ⊓ B) := fun a ha =>
    hmon j (M j) hjM hfin ⟨ha, hΓB ha⟩
  -- Representatives of `Γ_{M j} / Γ_{B j}` and the levels that contain their monomials.
  obtain ⟨-, he0⟩ := relIndex_le_relfinrank (V := V) hjM hfin
  set Q := valueGroup V (M j) ⧸ (valueGroup V (Bs j)).addSubgroupOf (valueGroup V (M j))
  have hQc : Nat.card Q ≠ 0 := he0
  have hQ : Finite Q := Nat.finite_of_card_ne_zero hQc
  have hrep : ∀ q : Q, ∃ y ∈ M j ⊓ B, V.valuation y =
      ((Additive.toMul (q.out : Additive V.ValueGroupˣ) : V.ValueGroupˣ) : V.ValueGroup) :=
    fun q => hΓMB q.out.2
  choose y hyMB hyv using hrep
  have hyi : ∀ q, ∃ i, y q ∈ Bs i := fun q => hcov _ (hyMB q).2
  choose iq hiq using hyi
  obtain ⟨j', hjj', hj'⟩ := exists_le_of_directed hdir iq j
  have hj'int := hup j j' hjj' hjint
  obtain ⟨hfin', hj'M⟩ := hM j' hj'int
  -- `M j' = M j ⊔ B j'`, and the least degree gives `M j ⊓ B j' = B j`.
  have hMsup : M j ⊔ Bs j' = M j' := by
    refine le_antisymm (sup_le ?_ hj'M) ?_
    · refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
      · rintro _ ⟨c, rfl⟩
        exact hj'M (hjj' c.2)
      · rintro _ rfl
        exact hαM j'
    · refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
      · rintro _ ⟨c, rfl⟩
        exact (le_sup_right : Bs j' ≤ M j ⊔ Bs j') c.2
      · rintro _ rfl
        exact (le_sup_left : M j ≤ M j ⊔ Bs j') (hαM j)
  have hjD : Bs j ≤ M j ⊓ Bs j' := le_inf hjM hjj'
  have htow := Subfield.relfinrank_mul_relfinrank hjD (inf_le_left : M j ⊓ Bs j' ≤ M j)
  have hm2 : (M j ⊓ Bs j').relfinrank (M j) ≠ 0 := fun h0 => hfin (by
    rw [← htow, h0, mul_zero])
  obtain ⟨hsup, -⟩ := relfinrank_sup_le (B := Bs j') (L' := M j) hm2
  rw [hMsup] at hsup
  have hge := (hmin j' hj'int).trans hsup
  rw [← hjn] at hge
  have hone : (Bs j).relfinrank (M j ⊓ Bs j') = 1 := by
    have hpos : 0 < (Bs j).relfinrank (M j) := Nat.pos_of_ne_zero hfin
    have ha0 : (Bs j).relfinrank (M j ⊓ Bs j') ≠ 0 := fun h0 => hfin (by
      rw [← htow, h0, zero_mul])
    by_contra hne
    have h2 : 2 ≤ (Bs j).relfinrank (M j ⊓ Bs j') := by omega
    have := Nat.mul_le_mul_right ((M j ⊓ Bs j').relfinrank (M j)) h2
    rw [htow] at this
    omega
  have hDj : M j ⊓ Bs j' ≤ Bs j := Subfield.relfinrank_eq_one_iff.mp hone
  -- So `Γ_{M j} = Γ_{B j}`, and `B j (α)` is immediate over `B j`.
  have hΓj : valueGroup V (M j) ≤ valueGroup V (Bs j) := by
    intro a ha
    have hq : ((Quotient.out (QuotientAddGroup.mk ⟨a, ha⟩ : Q) : valueGroup V (M j)) : Q) =
        QuotientAddGroup.mk ⟨a, ha⟩ := QuotientAddGroup.out_eq' _
    have hmem := AddSubgroup.mem_addSubgroupOf.mp (QuotientAddGroup.eq.mp hq)
    have hrepj : ((QuotientAddGroup.mk ⟨a, ha⟩ : Q).out : Additive V.ValueGroupˣ) ∈
        valueGroup V (Bs j) := by
      refine ⟨y _, hDj ⟨(hyMB _).1, hj' _ (hiq _)⟩, hyv _⟩
    have : a = ((QuotientAddGroup.mk ⟨a, ha⟩ : Q).out : Additive V.ValueGroupˣ) +
        ((-(QuotientAddGroup.mk ⟨a, ha⟩ : Q).out + ⟨a, ha⟩ : valueGroup V (M j)) :
          Additive V.ValueGroupˣ) := by
      simp
    rw [this]
    exact add_mem hrepj hmem
  let F := IntermediateField.adjoin (Bs j) ({α} : Set Ω)
  have hFfin : FiniteDimensional (Bs j) F := IntermediateField.adjoin.finiteDimensional hjint
  have himmF : IsImmediateIn V.valuation F := by
    refine ⟨fun z hz hz0 => ?_, fun z hz hz1 => ?_⟩
    · have hv0 : V.valuation z ≠ 0 := (Valuation.ne_zero_iff _).mpr hz0
      obtain ⟨c, hc, hcv⟩ := hΓj (ofMul_mem_valueGroup (S := M j) hz hv0)
      exact ⟨⟨c, hc⟩, by rw [Subfield.algebraMap_ofSubfield]; simp [hcv]⟩
    · obtain ⟨c, hc, hlt⟩ := hres j (M j) hjM hfin z hz hz1
      exact ⟨⟨c, hc⟩, hlt⟩
  have hbot := hlev j F (Algebra.IsAlgebraic.of_finite (Bs j) F) himmF
  have hαF : α ∈ F := IntermediateField.subset_adjoin (Bs j) {α} rfl
  rw [hbot, IntermediateField.mem_bot] at hαF
  obtain ⟨c, hc⟩ := hαF
  rw [← hc, Subfield.algebraMap_ofSubfield]
  exact hle j c.2

end Union

section Monomials

variable {Ω : Type*} [Field Ω] (V : ValuationSubring Ω)

/-- **Roots of order prime to `p` in a subfield** (Lemma 3.55.10, part 3, of the handbook, as a property of a subfield `L` of `Ω`). Let `d` be prime to `p`, let `y ∈ Ω` with `y ^ d ∈ L`, and let `y` have the value of an element of `L`. Then `y ∈ L`. -/
def HasPrimeToPRoots (p : ℕ) (L : Subfield Ω) : Prop :=
  ∀ d : ℕ, d.Coprime p → ∀ y : Ω, y ^ d ∈ L → (∃ z ∈ L, V.valuation y = V.valuation z) → y ∈ L

variable {V}

/-- **A henselian subfield has the roots** (Lemma 3.55.10, part 3, of the handbook). Let the restriction of `V` to `L` be henselian with a separably closed residue field of characteristic `p ≠ 1`. Then `L` has the roots of order prime to `p` of `Singularity.UnionLevels.HasPrimeToPRoots`. -/
theorem hasPrimeToPRoots_of_henselian {p : ℕ} (hp : p ≠ 1) (L : Subfield Ω)
    [HenselianLocalRing (V.comap L.subtype)] [IsSepClosed (ResidueField (V.comap L.subtype))]
    [CharP (ResidueField (V.comap L.subtype)) p] : HasPrimeToPRoots V p L := by
  intro d hd y hy ⟨z, hz, hvz⟩
  set A := V.comap L.subtype
  by_cases hz0 : z = 0
  · rw [hz0, map_zero, Valuation.zero_iff] at hvz
    rw [hvz]
    exact L.zero_mem
  have hzL0 : (⟨z, hz⟩ : L) ≠ 0 := fun h => hz0 (congrArg Subtype.val h)
  have hd0 : IsUnit (d : A) := CoherentMonomials.isUnit_natCast_of_coprime A hd hp
  obtain ⟨w, hwdef⟩ : ∃ w : L, w = ⟨y ^ d, hy⟩ / (⟨z, hz⟩ : L) ^ d := ⟨_, rfl⟩
  have hzd : V.valuation z ^ d ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).mpr hz0)
  have hw : V.valuation (w : Ω) = 1 := by
    rw [hwdef]
    push_cast
    rw [map_div₀, map_pow, map_pow, hvz]
    exact div_self hzd
  have hwA : w ∈ A := by
    rw [ValuationSubring.mem_comap, ← V.valuation_le_one_iff]
    exact hw.le
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hw
    simp at hw
  have hwA' : w⁻¹ ∈ A := by
    rw [ValuationSubring.mem_comap, ← V.valuation_le_one_iff]
    have h1 : V.valuation (L.subtype w⁻¹) = 1 := by
      rw [map_inv₀, map_inv₀]
      exact inv_eq_one.mpr hw
    exact h1.le
  have hunit : IsUnit (⟨w, hwA⟩ : A) :=
    IsUnit.of_mul_eq_one ⟨w⁻¹, hwA'⟩ (Subtype.ext (mul_inv_cancel₀ hw0))
  have hwv : A.valuation w = 1 := (A.valuation_eq_one_iff _).mp hunit
  have hv : A.valuation (⟨y ^ d, hy⟩ : L) = A.valuation (⟨z, hz⟩ : L) ^ d := by
    have : (⟨y ^ d, hy⟩ : L) = w * (⟨z, hz⟩ : L) ^ d := by
      rw [hwdef, div_mul_cancel₀ _ (pow_ne_zero _ hzL0)]
    rw [this, map_mul, hwv, one_mul, map_pow]
  obtain ⟨c, hc⟩ := CoherentMonomials.mem_range_of_pow_eq_of_valuation_eq A hd0 hzL0
    (y := y) (a := ⟨y ^ d, hy⟩) rfl hv
  rw [← hc, Subfield.algebraMap_ofSubfield]
  exact c.2

/-- **The step "the monomials"** (the proof of Theorem 5.2.6 of the handbook, and Lemma 5.11.2, part 2). Let `f` be a coherent system of monomials on `G`, let each element of `G / Λ` have an order prime to `p`, let `B_i` contain the monomials of `Λ`, let `B` contain the monomials of `G` and have its values in `G`, and let `L' ⊇ B_i` have the roots of order prime to `p`. Then `Γ_{L'} ∩ Γ_B ⊆ Γ_{L' ∩ B}`. -/
theorem valueGroup_inf_le_of_monomials {p : ℕ} {Λ G : AddSubgroup (Additive V.ValueGroupˣ)}
    {f : Additive V.ValueGroupˣ → Ω} (hf : CoherentMonomials.IsMonomialSection V.valuation G f)
    (hΛG : PrimeToPDenominators p Λ G) {Bi B L' : Subfield Ω} (hfΛ : ∀ a ∈ Λ, f a ∈ Bi)
    (hfG : ∀ a ∈ G, f a ∈ B) (hBG : valueGroup V B ≤ G) (hiL : Bi ≤ L')
    (hroot : HasPrimeToPRoots V p L') :
    valueGroup V L' ⊓ valueGroup V B ≤ valueGroup V (L' ⊓ B) := by
  rintro a ⟨⟨z, hz, hza⟩, hb⟩
  have haG := hBG hb
  obtain ⟨N, hN, hNa⟩ := hΛG a haG
  have hpow : f a ^ N ∈ L' := by
    rw [← hf.map_nsmul haG N]
    exact hiL (hfΛ _ hNa)
  have hfa : f a ∈ L' := hroot N hN (f a) hpow ⟨z, hz, by rw [hf.valuation_eq a haG, hza]⟩
  exact ⟨f a, ⟨hfa, hfG a haG⟩, hf.valuation_eq a haG⟩

end Monomials

section LevelFields

variable {Ω : Type*} [Field Ω] (k : Type*) [Field k] [Algebra k Ω]

/-- **The level field** `K_H = k(x^H)` (Lemma 5.2.4 of the handbook): the subfield of `Ω` generated over `k` by the monomials `f a`, `a ∈ H`. -/
def monomialField {M : Type*} [AddGroup M] (f : M → Ω) (H : AddSubgroup M) : IntermediateField k Ω :=
  IntermediateField.adjoin k (f '' H)

variable {k}

theorem monomialField_mono {M : Type*} [AddGroup M] (f : M → Ω) {H H' : AddSubgroup M} (h : H ≤ H') :
    monomialField k f H ≤ monomialField k f H' :=
  IntermediateField.adjoin.mono _ _ _ (Set.image_mono h)

theorem monomial_mem_monomialField {M : Type*} [AddGroup M] (f : M → Ω) {H : AddSubgroup M} {a : M}
    (ha : a ∈ H) : f a ∈ monomialField k f H :=
  IntermediateField.subset_adjoin _ _ ⟨a, ha, rfl⟩

variable {V : ValuationSubring Ω}

/-- A nonzero `k`-linear combination of monomials has the value of one of them. -/
theorem exists_valuation_eq_of_mem_algebraAdjoin (hk : ∀ c : k, c ≠ 0 →
      V.valuation (algebraMap k Ω c) = 1)
    {H : AddSubgroup (Additive V.ValueGroupˣ)} {f : Additive V.ValueGroupˣ → Ω}
    (hf : CoherentMonomials.IsMonomialSection V.valuation H f) {r : Ω}
    (hr : r ∈ Algebra.adjoin k (f '' H)) (hr0 : r ≠ 0) :
    ∃ b ∈ H, V.valuation r = ((Additive.toMul b : V.ValueGroupˣ) : V.ValueGroup) := by
  classical
  have hcl : ∀ m ∈ Submonoid.closure (f '' H), ∃ a ∈ H, f a = m := by
    intro m hm
    induction hm using Submonoid.closure_induction with
    | mem m hm => exact hm
    | one => exact ⟨0, H.zero_mem, hf.map_zero⟩
    | mul m m' _ _ ih ih' =>
      obtain ⟨a, ha, rfl⟩ := ih
      obtain ⟨a', ha', rfl⟩ := ih'
      exact ⟨a + a', H.add_mem ha ha', hf.map_add a ha a' ha'⟩
  have hspan : r ∈ Submodule.span k (Submonoid.closure (f '' H) : Set Ω) := by
    rw [← Algebra.adjoin_eq_span]
    exact hr
  obtain ⟨c, hcs, hcr⟩ := Submodule.mem_span_set.mp hspan
  choose! a ha hfa using fun m (hm : m ∈ (c.support : Set Ω)) => hcl m (hcs hm)
  have hterm : ∀ m ∈ c.support, V.valuation (c m • m) =
      ((Additive.toMul (a m) : V.ValueGroupˣ) : V.ValueGroup) := by
    intro m hm
    rw [Algebra.smul_def, map_mul, hk _ (Finsupp.mem_support_iff.mp hm), one_mul]
    conv_lhs => rw [← hfa m hm]
    exact hf.valuation_eq _ (ha m hm)
  have hne : c.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [← hcr] at hr0
    simp [Finsupp.sum, h] at hr0
  obtain ⟨m0, hm0, hmax⟩ := c.support.exists_max_image (fun m => V.valuation (c m • m)) hne
  refine ⟨a m0, ha m0 hm0, ?_⟩
  have hsum : V.valuation r = V.valuation (c m0 • m0) := by
    rw [← hcr]
    simp only [Finsupp.sum]
    refine V.valuation.map_sum_eq_of_lt hm0 fun m hm => ?_
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hm
    have h1 : V.valuation (c m • m) ≤ V.valuation (c m0 • m0) := hmax m hm.1
    refine lt_of_le_of_ne h1 fun heq => hm.2 ?_
    rw [hterm m hm.1, hterm m0 hm0] at heq
    have : a m = a m0 := Additive.toMul.injective (Units.ext heq)
    calc m = f (a m) := (hfa m hm.1).symm
      _ = f (a m0) := by rw [this]
      _ = m0 := hfa m0 hm0
  rw [hsum, hterm m0 hm0]

/-- **The value group of a level field** (Lemma 5.2.4, part 2, of the handbook). Let the valuation be trivial on `k` and let `f` be a coherent system of monomials on `H`. Then the value group of `K_H = k(x^H)` is `H`. -/
theorem valueGroup_monomialField (hk : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k Ω c) = 1)
    {H : AddSubgroup (Additive V.ValueGroupˣ)} {f : Additive V.ValueGroupˣ → Ω}
    (hf : CoherentMonomials.IsMonomialSection V.valuation H f) :
    valueGroup V (monomialField k f H).toSubfield = H := by
  refine le_antisymm ?_ fun a ha => ⟨f a, monomial_mem_monomialField f ha, hf.valuation_eq a ha⟩
  rintro a ⟨x, hx, hxa⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hxa
    exact Units.ne_zero _ hxa.symm
  have hx' : x ∈ IntermediateField.adjoin k (f '' H) := hx
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx'
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hx0 (zero_div s)
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hx0 (div_zero r)
  obtain ⟨b, hb, hbr⟩ := exists_valuation_eq_of_mem_algebraAdjoin hk hf hr hr0
  obtain ⟨b', hb', hbs⟩ := exists_valuation_eq_of_mem_algebraAdjoin hk hf hs hs0
  have : a = b - b' := by
    apply Additive.toMul.injective
    apply Units.ext
    rw [← hxa, map_div₀, hbr, hbs, toMul_sub, Units.val_div_eq_div_val]
  rw [this]
  exact sub_mem hb hb'

end LevelFields

section Levels

variable {M : Type*} [AddCommGroup M] {ι : Type*} [Fintype ι]

/-- **A level** of a union base pair `(γ, G)` (Lemma 5.2.2, part 6, of the handbook): a finitely generated subgroup `H` with `Λ ⊆ H ⊆ G`, where `Λ` is the lattice of `γ`. -/
def IsLevel (γ : ι → M) (G H : AddSubgroup M) : Prop :=
  UnionBase.lattice γ ≤ H ∧ H ≤ G ∧ H.FG

/-- **Each level is a union base pair** (Lemma 5.2.3, part 1, of the handbook). -/
theorem IsLevel.isUnionBasePair {p : ℕ} {γ : ι → M} {G H : AddSubgroup M}
    (h : IsUnionBasePair p γ G) (hH : IsLevel γ G H) : IsUnionBasePair p γ H :=
  h.of_le hH.1 hH.2.1

/-- **Each level is saturated in `G`** (Lemma 5.2.2, part 6, of the handbook): `H ∩ p^E G = p^E H`. -/
theorem IsLevel.inf_pow_eq {p : ℕ} {γ : ι → M} {G H : AddSubgroup M}
    (h : IsUnionBasePair p γ G) (hH : IsLevel γ G H) (E : ℕ) :
    H ⊓ G.map (nsmulAddMonoidHom (p ^ E)) = H.map (nsmulAddMonoidHom (p ^ E)) :=
  h.inf_pow_eq_of_le hH.1 hH.2.1 E

omit [Fintype ι] in
theorem lattice_eq_closure (γ : ι → M) : UnionBase.lattice γ = AddSubgroup.closure (Set.range γ) :=
  Submodule.span_int_eq_addSubgroupClosure _

/-- **The level generated by finitely many elements** (Lemma 5.2.2, part 6, of the handbook): for a finite set `T ⊆ G` with `Λ ⊆ G`, the group generated by the `γ_i` and `T` is a level. -/
theorem isLevel_closure {γ : ι → M} {G : AddSubgroup M} (hΛ : UnionBase.lattice γ ≤ G)
    (T : Finset M) (hT : (T : Set M) ⊆ G) :
    IsLevel γ G (AddSubgroup.closure (Set.range γ ∪ T)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rw [lattice_eq_closure]
    exact AddSubgroup.closure_mono Set.subset_union_left
  · refine (AddSubgroup.closure_le G).mpr (Set.union_subset ?_ hT)
    rintro _ ⟨i, rfl⟩
    exact hΛ (UnionBase.mem_lattice γ i)
  · exact (AddSubgroup.fg_iff _).mpr ⟨_, rfl, (Set.finite_range γ).union T.finite_toSet⟩

omit [Fintype ι] in
/-- **The levels form a directed family** (Lemma 5.2.2, part 6, of the handbook): the sum of two levels is a level. -/
theorem IsLevel.sup {γ : ι → M} {G H H' : AddSubgroup M} (hH : IsLevel γ G H)
    (hH' : IsLevel γ G H') : IsLevel γ G (H ⊔ H') := by
  classical
  exact ⟨hH.1.trans le_sup_left, sup_le hH.2.1 hH'.2.1, hH.2.2.sup hH'.2.2⟩

/-- **Each element of `G` lies in a level** (Lemma 5.2.2, part 6, of the handbook). So `G` is the directed union of its levels. -/
theorem exists_isLevel_mem {γ : ι → M} {G : AddSubgroup M} (hΛ : UnionBase.lattice γ ≤ G)
    {a : M} (ha : a ∈ G) : ∃ H, IsLevel γ G H ∧ a ∈ H := by
  classical
  refine ⟨_, isLevel_closure hΛ {a} (by simpa using ha), AddSubgroup.subset_closure ?_⟩
  simp

theorem isLevel_lattice {γ : ι → M} {G : AddSubgroup M} (hΛ : UnionBase.lattice γ ≤ G) :
    IsLevel γ G (UnionBase.lattice γ) := by
  classical
  have h := isLevel_closure hΛ ∅ (by simp)
  simpa [← lattice_eq_closure] using h

/-- **The level fields form a directed family** (Lemma 5.2.4, part 3, of the handbook). -/
theorem directed_monomialField {Ω : Type*} [Field Ω] (k : Type*) [Field k] [Algebra k Ω]
    {γ : ι → M} {G : AddSubgroup M} (f : M → Ω) :
    Directed (· ≤ ·) fun H : {H // IsLevel γ G H} => (monomialField k f H.1).toSubfield :=
  fun H H' => ⟨⟨_, H.2.sup H'.2⟩, fun _ hx => monomialField_mono f le_sup_left hx,
    fun _ hx => monomialField_mono f le_sup_right hx⟩

/-- **The union field is the union of the level fields** (Lemma 5.2.4, part 3, of the handbook): each element of `K_G = k(x^G)` lies in `K_H = k(x^H)` for a level `H`. -/
theorem exists_isLevel_mem_monomialField {Ω : Type*} [Field Ω] {k : Type*} [Field k]
    [Algebra k Ω] {γ : ι → M} {G : AddSubgroup M} (hΛ : UnionBase.lattice γ ≤ G) (f : M → Ω)
    {x : Ω} (hx : x ∈ monomialField k f G) : ∃ H, IsLevel γ G H ∧ x ∈ monomialField k f H := by
  classical
  obtain ⟨T, hTS, hxT⟩ := IntermediateField.exists_finset_of_mem_adjoin hx
  have hpre : ∀ t ∈ T, ∃ a ∈ G, f a = t := fun t ht => hTS ht
  choose! a ha hfa using hpre
  refine ⟨_, isLevel_closure hΛ (T.image a) ?_, ?_⟩
  · intro b hb
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hb
    obtain ⟨t, ht, rfl⟩ := hb
    exact ha t ht
  · refine IntermediateField.adjoin.mono _ _ _ ?_ hxT
    intro t ht
    have hat : a t ∈ Set.range γ ∪ ((T.image a : Finset M) : Set M) := by
      refine Set.mem_union_right _ ?_
      rw [Finset.coe_image]
      exact Set.mem_image_of_mem a (Finset.mem_coe.mpr ht)
    exact ⟨a t, AddSubgroup.subset_closure hat, hfa t ht⟩

omit [Fintype ι] in
/-- Each level field lies in the union field. -/
theorem monomialField_le_of_isLevel {Ω : Type*} [Field Ω] {k : Type*} [Field k] [Algebra k Ω]
    {γ : ι → M} {G H : AddSubgroup M} (f : M → Ω) (hH : IsLevel γ G H) :
    monomialField k f H ≤ monomialField k f G :=
  monomialField_mono f hH.2.1

end Levels

end UnionLevels

end Singularity
