/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.Abhyankar.ValueGroup
import Singularity.Valuation.CompositeValuation
import Singularity.Valuation.DefectOneFinitelyGenerated
import Singularity.Valuation.DenseSubfield
import Singularity.Valuation.FundamentalInequalityOverring
import Singularity.Valuation.GroundFieldTrdeg
import Singularity.Valuation.RegularCenterTowers
import Singularity.Valuation.T6Statements

/-!
# The complete case of Knaf and Kuhlmann

This file is part of the Lean work on Target T6 (milestone S15, issue #687). It proves box B8 of the proof tree, Proposition 2.7.9 of Volume 9 of the handbook, parts 1 and 3. It also gives box A5, the complete parts of the cells `(2, 2)` and `(1, 3)`, from the theorem of Knaf and Kuhlmann [KK09, Theorem 1.5], which is a cited statement and a hypothesis here.

Let `K/k` be a function field and let `V` be a valuation ring of `K` that contains `k`, with value group `Γ`. The valuation `V` is in the complete case (`Singularity.IsCompleteCase`, from `Singularity/Valuation/T6Statements.lean`) if there is a subfield `F₀` of `K` that contains `k`, such that `F₀` is dense in `K` for `V` and the rational rank plus the residue transcendence degree of `V` is `trdeg_k F₀`. Knaf and Kuhlmann prove local uniformization in the complete case [KK09, Theorem 1.5]. The Lean statement of their theorem is `Singularity.LocalUniformizationCompleteCase`. It is a definition of a proposition, not an axiom, and this file does not prove it.

For a dense `F₀`, the restriction of `V` to `F₀` has the same value group and the same residue field as `V` (`Singularity.T6CompleteCase.valueGroupComap_surjective_of_dense`, `Singularity.T6CompleteCase.residueTrdeg_le_comap`). So the equation in the definition says that the restriction is an Abhyankar valuation of `F₀/k`. This file proves the half of this claim that part 1 uses.

Mathlib writes valuations multiplicatively, so the value group is the group of units `V.ValueGroupˣ`, and `ℤ ^ r` is `Fin r → ℤ`.

## Main results

* `Singularity.T6CompleteCase.fg_of_isFunctionField`: a subfield of a function field `K/k` that contains `k` is finitely generated over `k`.
* `Singularity.IsCompleteCase.finite_free`: box B8, Proposition 2.7.9, part 1. In the complete case, `Γ` is finitely generated and free.
* `Singularity.IsCompleteCase.exists_valueGroup_linearEquiv`: box B8, Proposition 2.7.9, part 1. In the complete case, `Γ ≅ ℤ ^ r` with `r` the rational rank.
* `Singularity.T6CompleteCase.exists_denseSubfield_adjoin`: box B8, Proposition 2.7.9, part 3. Let `k` be algebraically closed, let the residue field of `V` be algebraic over `k`, and let `Γ ≅ ℤ`. If `v(t)` generates `Γ`, then `k(t)` is dense in `K`.
* `Singularity.T6CompleteCase.isCompleteCase_of_rationalRank_eq_one_of_finite`: box B8, Proposition 2.7.9, part 3. Such a valuation is in the complete case.
* `Singularity.T6CompleteCase.isCompleteCase_iff_finite_of_rationalRank_eq_one`: for rational rank 1 and an algebraic residue field, the complete case holds if and only if `Γ ≅ ℤ`.
* `Singularity.T6CompleteCase.LocalUniformizationCompleteCell`: the complete part of the cell `(r, s)`, the complement of the kernel K3 (`Singularity.LocalUniformizationNotCompleteCell`).
* `Singularity.T6CompleteCase.localUniformizationCompleteCell_two_two` and `Singularity.T6CompleteCase.localUniformizationCompleteCell_one_three`: box A5. The cited theorem gives the complete parts of the cells `(2, 2)` and `(1, 3)`.
* `Singularity.T6CompleteCase.hasLocalUniformization_of_rationalRank_eq_one_of_finite`: box A5. The cited theorem gives local uniformization for rational rank 1 with `Γ ≅ ℤ` and an algebraic residue field.

## The proof

Part 1. Let `F₀` be the dense subfield. First, `F₀/k` is a function field (`Singularity.T6CompleteCase.fg_of_isFunctionField`). Let `x` be a transcendence basis of `F₀/k` and let `z` be a transcendence basis of `K/F₀`. Then `x, z` is a transcendence basis of `K/k`, so `K` is finite over `N = k(x, z)`. Elements of `F₀` that are linearly independent over `k(x)` stay linearly independent over `N`, because the `z_j` are algebraically independent over `F₀` (`Singularity.T6CompleteCase.linearIndependent_of_algebraicIndependent`). So `[F₀ : k(x)] ≤ [K : N]` is finite. Next, let `V₀` be the restriction of `V` to `F₀`. Each value of `V` is the value of an element of `F₀` (`Singularity.DenseSubfield.image_eq_range`), so the map `Γ₀ → Γ` is surjective. For each `a ∈ V` with `v(a) = 1` there is `c ∈ F₀` with `v(a - c) < 1` (`Singularity.DenseSubfield.exists_valuation_sub_lt_one`), so the map of residue fields is surjective. Thus the invariants of `V` are at most the invariants of `V₀`, and the Abhyankar inequality for `V₀` gives equality. So `V₀` is an Abhyankar valuation of `F₀/k`, and `Γ₀` is finitely generated and free (`Singularity.IsAbhyankarValuation.free_valueGroup`). Then `Γ` is finitely generated, as an image of `Γ₀`. It is torsion free, so it is free, and `Γ ≅ ℤ ^ r` (`Singularity.nonempty_valueGroup_linearEquiv_fin`).

Part 3. Let `g = v(t) < 1` generate `Γ`. Then `t` is transcendental over `k`, because an element that is algebraic over `k` lies in `V` with its inverse, so its value is 1. So `trdeg_k k(t) = 1 = r + 0`. For density, let `z ∈ K` and `a ∈ k(t)` with `z ≠ a`. Write `v(z - a) = g^n`. Then `(z - a) / t^n` has value 1. Its residue is the residue of some `c ∈ k`, because `k` is algebraically closed and the residue field is algebraic over `k` (`Singularity.surjective_algebraMap_residueField_iff`). So `a' = a + c t^n ∈ k(t)` gives `v(z - a') < v(z - a)`, and then `v(z - a') ≤ v(z - a) g`. After `m` steps, `v(z - a) ≤ v(z) g^m`, and this is below each given value.

Box A5. A valuation of a cell `(r, s)` that is in the complete case has local uniformization by the cited theorem. A valuation of the cell `(1, s)` with `Γ ≅ ℤ` is in the complete case by part 3.

## References

* The handbook, Volume 9, Section 2.7: Proposition 2.7.9, Theorem 2.7.7 and the table of cells for `n = 4`.
* The handbook, Volume 9, Section 3.45: Definition 3.45.4 and Lemma 3.45.5 (dense subfields).
* The handbook, Volume 3, Corollary 2.2.4: the Abhyankar inequality and the value group of an Abhyankar valuation.
* [KK09] H. Knaf and F.-V. Kuhlmann, *Every place admits local uniformization in a finite extension of the function field*, Adv. Math. 221 (2009), Theorem 1.5.
-/

open IsLocalRing Cardinal

universe u

namespace Singularity

namespace T6CompleteCase

section Finiteness

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **Linear disjointness from a purely transcendental extension.** Let `L ≤ F` be subfields of `K` that contain `k`, and let the `z_j` be algebraically independent over `F`. Let `N` be a subfield of `L(z)`. Then elements of `F` that are linearly independent over `L` stay linearly independent over `N`. Clear the denominators of a relation over `L(z)`. The result is a polynomial in the `z_j` with coefficients in `F`, so each coefficient is 0. These coefficients are relations over `L`. -/
theorem linearIndependent_of_algebraicIndependent {L F N : IntermediateField k K} (hLF : L ≤ F)
    {ι : Type*} {z : ι → K} (hz : AlgebraicIndependent F z)
    (hN : ∀ n ∈ N, n ∈ IntermediateField.adjoin L (Set.range z)) {s : Type*} [Fintype s]
    {e : s → K} (heF : ∀ i, e i ∈ F) (he : LinearIndependent L e) : LinearIndependent N e := by
  classical
  set A := Algebra.adjoin L (Set.range z)
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : ∑ i, (g i : K) * e i = 0 := by
    rw [← hg]
    rfl
  have hfrac : ∀ i, ∃ p ∈ A, ∃ q ∈ A, q ≠ 0 ∧ (g i : K) = p / q := by
    intro i
    obtain ⟨p, hp, q, hq, h⟩ := IntermediateField.mem_adjoin_iff_div.mp (hN _ (g i).2)
    by_cases hq0 : q = 0
    · exact ⟨0, A.zero_mem, 1, A.one_mem, one_ne_zero, by rw [h, hq0, div_zero, zero_div]⟩
    · exact ⟨p, hp, q, hq, hq0, h⟩
  choose p hp q hq hq0 hpq using hfrac
  set Q := ∏ j, q j
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hq0 j
  have hQA : ∀ i, Q * (g i : K) ∈ A := by
    intro i
    have h : Q * (g i : K) = p i * ∏ j ∈ Finset.univ.erase i, q j := by
      have hQ : Q = q i * ∏ j ∈ Finset.univ.erase i, q j :=
        (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)).symm
      rw [hpq i, hQ]
      field_simp [hq0 i]
    rw [h]
    exact A.mul_mem (hp i) (Subalgebra.prod_mem _ fun j _ => hq j)
  have hpoly : ∀ i, ∃ r : MvPolynomial ι L, MvPolynomial.aeval z r = Q * (g i : K) := by
    intro i
    have h : Q * (g i : K) ∈ Algebra.adjoin L (Set.range z) := hQA i
    rw [Algebra.adjoin_range_eq_range_aeval] at h
    obtain ⟨r, hr⟩ := h
    exact ⟨r, hr⟩
  choose r hr using hpoly
  let φ : L →+* F := (IntermediateField.inclusion hLF).toRingHom
  let P : MvPolynomial ι F := ∑ i, MvPolynomial.C (⟨e i, heF i⟩ : F) * MvPolynomial.map φ (r i)
  have hmap : ∀ i, MvPolynomial.aeval z (MvPolynomial.map φ (r i)) = MvPolynomial.aeval z (r i) := by
    intro i
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
    rfl
  have hP : MvPolynomial.aeval z P = MvPolynomial.aeval z (0 : MvPolynomial ι F) := by
    simp only [P, map_sum, map_mul, MvPolynomial.aeval_C, hmap, hr, map_zero]
    calc ∑ i, algebraMap F K ⟨e i, heF i⟩ * (Q * (g i : K)) = Q * ∑ i, (g i : K) * e i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          change e i * (Q * (g i : K)) = Q * ((g i : K) * e i)
          ring
      _ = 0 := by rw [hg', mul_zero]
  have hP0 : P = 0 := hz hP
  have hcoeff : ∀ m i, (r i).coeff m = 0 := by
    intro m
    refine Fintype.linearIndependent_iff.mp he _ ?_
    have h1 : ((P.coeff m : F) : K) = ∑ i, (((r i).coeff m : L) : K) * e i := by
      simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      change e i * (((r i).coeff m : L) : K) = (((r i).coeff m : L) : K) * e i
      ring
    have h2 : P.coeff m = 0 := by
      rw [hP0]
      rfl
    rw [h2, ZeroMemClass.coe_zero] at h1
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h1.symm
    rw [Algebra.smul_def]
    rfl
  intro i
  have hri : r i = 0 := MvPolynomial.ext _ _ fun m => by
    rw [hcoeff m i]
    rfl
  have h : Q * (g i : K) = 0 := by rw [← hr i, hri, map_zero]
  exact Subtype.ext ((mul_eq_zero.mp h).resolve_left hQ0)

/-- **A subfield of a function field is finitely generated.** Let `K/k` be a function field and let `F` be a subfield of `K` that contains `k`. Then `F/k` is finitely generated. Let `x` be a transcendence basis of `F/k` and let `z` be a transcendence basis of `K/F`. Then `x, z` is a transcendence basis of `K/k`, so `K` is finite over `k(x, z)`. By `Singularity.T6CompleteCase.linearIndependent_of_algebraicIndependent`, the degree `[F : k(x)]` is at most `[K : k(x, z)]`. -/
theorem fg_of_isFunctionField (hK : IsFunctionField k K) (F : IntermediateField k K) : F.FG := by
  classical
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hK
  have hfin : Algebra.trdeg k K < ℵ₀ := trdeg_lt_aleph0 k K
  have : FaithfulSMul k F :=
    (faithfulSMul_iff_algebraMap_injective k F).mpr (algebraMap k F).injective
  have : FaithfulSMul F K :=
    (faithfulSMul_iff_algebraMap_injective F K).mpr (algebraMap F K).injective
  have htr : Algebra.trdeg k F + Algebra.trdeg F K = Algebra.trdeg k K := trdeg_add_eq k F
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k F
  obtain ⟨s', hs'⟩ := exists_isTranscendenceBasis F K
  have hsc : #s = Algebra.trdeg k F := hs.cardinalMk_eq_trdeg
  have hsc' : #s' = Algebra.trdeg F K := hs'.cardinalMk_eq_trdeg
  have : Finite s := Cardinal.lt_aleph0_iff_finite.mp
    (hsc ▸ (le_self_add.trans htr.le).trans_lt hfin)
  have : Finite s' := Cardinal.lt_aleph0_iff_finite.mp
    (hsc' ▸ (le_add_self.trans htr.le).trans_lt hfin)
  let x : s → K := fun i => ((i : F) : K)
  let z : s' → K := fun j => (j : K)
  let L : IntermediateField k K := IntermediateField.adjoin k (Set.range x)
  have hLF : L ≤ F := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i, rfl⟩
    exact (i : F).2)
  have hx : AlgebraicIndependent k x := hs.1.map' (f := F.val) Subtype.val_injective
  have hz : AlgebraicIndependent F z := hs'.1
  have hw : AlgebraicIndependent k (Sum.elim z x) :=
    hx.sumElim_of_tower (S := F) (by
      rintro _ ⟨i, rfl⟩
      exact ⟨i, rfl⟩) hz
  have hwb : IsTranscendenceBasis k (Sum.elim z x) := by
    refine hw.isTranscendenceBasis_of_trdeg_le_of_finite ?_
    rw [Cardinal.mk_sum, lift_id, lift_id, hsc', hsc, add_comm, htr]
  let N : IntermediateField k K := IntermediateField.adjoin k (Set.range (Sum.elim z x))
  have : Algebra.IsAlgebraic N K := hwb.isAlgebraic_field
  have : FiniteDimensional N K := finiteDimensional_of_isFunctionField hK N
  have hNeq : N = (IntermediateField.adjoin L (Set.range z)).restrictScalars k := by
    change IntermediateField.adjoin k (Set.range (Sum.elim z x)) =
      (IntermediateField.adjoin (IntermediateField.adjoin k (Set.range x)) (Set.range z)).restrictScalars k
    rw [IntermediateField.adjoin_adjoin_left, Set.Sum.elim_range, Set.union_comm]
  have hNmem : ∀ n ∈ N, n ∈ IntermediateField.adjoin L (Set.range z) := by
    intro n hn
    rw [hNeq] at hn
    exact hn
  let F' : IntermediateField L K := IntermediateField.extendScalars hLF
  have hcard : ∀ t : Finset F', LinearIndependent L (fun i : t => (i : F')) →
      t.card ≤ Module.finrank N K := by
    intro t ht
    have h1 : LinearIndependent L (fun i : t => ((i : F') : K)) :=
      ht.map' F'.val.toLinearMap (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have h2 : LinearIndependent N (fun i : t => ((i : F') : K)) :=
      linearIndependent_of_algebraicIndependent hLF hz hNmem (fun i => (i : F').2) h1
    simpa using h2.fintype_card_le_finrank
  have hrank : Module.rank L F' ≤ Module.finrank N K := rank_le hcard
  have : FiniteDimensional L F' :=
    Module.rank_lt_aleph0_iff.mp (hrank.trans_lt (Cardinal.natCast_lt_aleph0))
  have hF'fg : F'.FG := IntermediateField.essFiniteType_iff.mp inferInstance
  obtain ⟨t, htfin, ht⟩ := IntermediateField.fg_def.mp hF'fg
  refine IntermediateField.fg_def.mpr ⟨Set.range x ∪ t, (Set.finite_range x).union htfin, ?_⟩
  rw [← IntermediateField.adjoin_adjoin_left, ht]
  rfl

/-- A subfield of a function field `K/k` that contains `k` is a function field over `k`. -/
theorem isFunctionField_of_isFunctionField (hK : IsFunctionField k K) (F : IntermediateField k K) :
    IsFunctionField k F :=
  IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr
    (fg_of_isFunctionField hK F))

end Finiteness

section Step

variable {K : Type*} [Field K]

/-- **One step of the approximation** (Volume 9, Proposition 2.7.9 of the handbook, a step of part 3). Let `E` be a subfield of `K` with these properties: each value of `V` is the value of an element of `E`, and each element of value 1 has the residue of an element of `E`. Let `a ∈ E` with `z ≠ a`. Then there is `a' ∈ E` with `v (z - a') < v (z - a)`. Take `b ∈ E` with `v b = v (z - a)` and `c ∈ E` with `v ((z - a) / b - c) < 1`, and put `a' = a + c b`. -/
theorem exists_valuation_sub_lt (V : ValuationSubring K) {E : Subfield K}
    (hval : ∀ y : K, y ≠ 0 → ∃ b ∈ E, V.valuation b = V.valuation y)
    (hres : ∀ u : K, V.valuation u = 1 → ∃ c ∈ E, V.valuation (u - c) < 1)
    {z a : K} (ha : a ∈ E) (hza : z - a ≠ 0) :
    ∃ a' ∈ E, V.valuation (z - a') < V.valuation (z - a) := by
  obtain ⟨b, hb, hvb⟩ := hval (z - a) hza
  have hvb0 : V.valuation b ≠ 0 := by
    rw [hvb]
    exact (Valuation.ne_zero_iff _).mpr hza
  have hb0 : b ≠ 0 := (Valuation.ne_zero_iff _).mp hvb0
  obtain ⟨c, hc, hvc⟩ := hres ((z - a) / b) (by rw [map_div₀, hvb, div_self (hvb ▸ hvb0)])
  refine ⟨a + c * b, E.add_mem ha (E.mul_mem hc hb), ?_⟩
  have heq : z - (a + c * b) = ((z - a) / b - c) * b := by
    rw [sub_mul, div_mul_cancel₀ _ hb0]
    ring
  rw [heq, map_mul, ← hvb]
  calc V.valuation ((z - a) / b - c) * V.valuation b < 1 * V.valuation b :=
        mul_lt_mul_of_pos_right hvc (zero_lt_iff.mpr hvb0)
    _ = V.valuation b := one_mul _

/-- In a group with a generator `g < 1`, each element `x < 1` satisfies `x ≤ g`. -/
theorem le_of_lt_one_of_generator {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
    {g : G} (hg : g < 1) (hgen : ∀ x : G, ∃ n : ℤ, x = g ^ n) {x : G} (hx : x < 1) : x ≤ g := by
  obtain ⟨n, rfl⟩ := hgen x
  have hn : 1 ≤ n := by
    by_contra h
    have h1 : g ^ (0 : ℤ) ≤ g ^ n := (zpow_right_strictAnti hg).antitone (by omega)
    rw [zpow_zero] at h1
    exact absurd hx (not_lt.mpr h1)
  calc g ^ n ≤ g ^ (1 : ℤ) := (zpow_right_strictAnti hg).antitone hn
    _ = g := zpow_one g

/-- In a group with a generator `g < 1`, for each `x` and `y` there is `n` with `x g ^ n < y`. -/
theorem exists_mul_pow_lt_of_generator {G : Type*} [CommGroup G] [LinearOrder G]
    [IsOrderedMonoid G] {g : G} (hg : g < 1) (hgen : ∀ x : G, ∃ n : ℤ, x = g ^ n) (x y : G) :
    ∃ n : ℕ, x * g ^ n < y := by
  obtain ⟨a, rfl⟩ := hgen x
  obtain ⟨b, rfl⟩ := hgen y
  refine ⟨(b - a + 1).toNat, ?_⟩
  rw [← zpow_natCast, ← zpow_add]
  exact zpow_right_strictAnti hg (by omega)

/-- **Density from a generator of the value group** (Volume 9, Proposition 2.7.9 of the handbook, part 3). Let the value group of `V` be generated by `g < 1`. Let `E` be a subfield of `K` that takes all values of `V` and all residues of the elements of value 1. Then `E` is dense in `K`. Each step of `Singularity.T6CompleteCase.exists_valuation_sub_lt` lowers the value at least by the factor `g`, and the powers of `g` go below each value. -/
theorem denseSubfield_of_generator (V : ValuationSubring K) {E : Subfield K}
    {g : V.ValueGroupˣ} (hg : g < 1) (hgen : ∀ x : V.ValueGroupˣ, ∃ n : ℤ, x = g ^ n)
    (hval : ∀ y : K, y ≠ 0 → ∃ b ∈ E, V.valuation b = V.valuation y)
    (hres : ∀ u : K, V.valuation u = 1 → ∃ c ∈ E, V.valuation (u - c) < 1) :
    DenseSubfield V.valuation E := by
  have hstep : ∀ z a : K, a ∈ E →
      ∃ a' ∈ E, V.valuation (z - a') ≤ V.valuation (z - a) * (g : V.ValueGroup) := by
    intro z a ha
    by_cases hza : z - a = 0
    · exact ⟨a, ha, by rw [hza, map_zero, zero_mul]⟩
    obtain ⟨a', ha', hlt⟩ := exists_valuation_sub_lt V hval hres ha hza
    refine ⟨a', ha', ?_⟩
    by_cases hza' : z - a' = 0
    · rw [hza', map_zero]
      exact zero_le
    have h0 : V.valuation (z - a) ≠ 0 := (Valuation.ne_zero_iff _).mpr hza
    have h0' : V.valuation (z - a') ≠ 0 := (Valuation.ne_zero_iff _).mpr hza'
    have hq : Units.mk0 _ h0' / Units.mk0 _ h0 < 1 := by
      rw [div_lt_one']
      exact Units.val_lt_val.mp hlt
    have hle := le_of_lt_one_of_generator hg hgen hq
    have h2 : Units.mk0 _ h0' ≤ Units.mk0 _ h0 * g := by
      calc Units.mk0 _ h0' = Units.mk0 _ h0' / Units.mk0 _ h0 * Units.mk0 _ h0 :=
            (div_mul_cancel _ _).symm
        _ ≤ g * Units.mk0 _ h0 := mul_le_mul_left hle _
        _ = Units.mk0 _ h0 * g := mul_comm _ _
    exact Units.val_le_val.mpr h2
  intro z y hy
  have hy0 : V.valuation y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  by_cases hz : z = 0
  · exact ⟨0, E.zero_mem, by rw [hz, sub_zero, map_zero]; exact zero_lt_iff.mpr hy0⟩
  have hz0 : V.valuation z ≠ 0 := (Valuation.ne_zero_iff _).mpr hz
  have hiter : ∀ n : ℕ, ∃ a ∈ E, V.valuation (z - a) ≤ V.valuation z * (g : V.ValueGroup) ^ n := by
    intro n
    induction n with
    | zero => exact ⟨0, E.zero_mem, by rw [sub_zero, pow_zero, mul_one]⟩
    | succ n ih =>
      obtain ⟨a, ha, hle⟩ := ih
      obtain ⟨a', ha', hle'⟩ := hstep z a ha
      refine ⟨a', ha', hle'.trans ?_⟩
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul_left hle _
  obtain ⟨n, hn⟩ := exists_mul_pow_lt_of_generator hg hgen (Units.mk0 _ hz0) (Units.mk0 _ hy0)
  obtain ⟨a, ha, hle⟩ := hiter n
  refine ⟨a, ha, hle.trans_lt ?_⟩
  have h := Units.val_lt_val.mpr hn
  simpa using h

end Step

section RankOne

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **The residue field is `k`.** If the map from `k` to the residue field of `V` is surjective, then each `u` of value 1 has the residue of some `c ∈ k`, that is `v (u - c) < 1`. -/
theorem exists_valuation_sub_algebraMap_lt_one (V : ValuationSubring K) [Algebra k V]
    [IsScalarTower k V K] (hsurj : Function.Surjective (algebraMap k (ResidueField V))) {u : K}
    (hu : V.valuation u = 1) : ∃ c : k, V.valuation (u - algebraMap k K c) < 1 := by
  have huV : u ∈ V := V.mem_of_valuation_le_one u hu.le
  obtain ⟨c, hc⟩ := hsurj (residue V ⟨u, huV⟩)
  refine ⟨c, ?_⟩
  have hmem : (⟨u, huV⟩ - algebraMap k V c : V) ∈ maximalIdeal V := by
    rw [← residue_eq_zero_iff, map_sub, ← hc, IsScalarTower.algebraMap_apply k V (ResidueField V),
      ResidueField.algebraMap_eq, sub_self]
  have h := (V.valuation_lt_one_iff _).mp hmem
  rwa [IsScalarTower.algebraMap_apply k V K]

/-- **An element of value different from 1 is transcendental.** An element of `K` that is algebraic over `k` is integral over `V`, so it lies in `V`. If `t ≠ 0` and `t` is algebraic, then `t` and `t⁻¹` lie in `V`, so `v t = 1`. -/
theorem transcendental_of_valuation_ne_one (V : ValuationSubring K) [Algebra k V]
    [IsScalarTower k V K] {t : K} (ht0 : t ≠ 0) (ht : V.valuation t ≠ 1) : Transcendental k t := by
  intro halg
  have hmem : ∀ x : K, IsAlgebraic k x → x ∈ V := by
    intro x hx
    have hint : IsIntegral V x := hx.isIntegral.tower_top
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [← hy]
    exact y.2
  exact ht ((ValuationSubring.valuation_eq_one_iff_mem_and_inv_mem V ht0).mpr ⟨hmem t halg, hmem t⁻¹ halg.inv⟩)

/-- A transcendental element `t` gives a field `k(t)` of transcendence degree 1 over `k`. -/
theorem trdeg_adjoin_simple_eq_one {t : K} (ht : Transcendental k t) :
    Algebra.trdeg k (IntermediateField.adjoin k ({t} : Set K)) = 1 := by
  have hy : AlgebraicIndependent k (fun _ : Unit => t) := algebraicIndependent_unique_type_iff.mpr ht
  have h := (isTranscendenceBasis_adjoinRangeElem hy).lift_cardinalMk_eq_trdeg
  rw [Set.range_const] at h
  simpa using h.symm

/-- **The value group is generated by one element `g < 1`.** If the value group of `V` is finitely generated and the rational rank is 1, then the value group is `ℤ`. A generator or its inverse is less than 1. -/
theorem exists_generator_lt_one (V : ValuationSubring K) [Module.Finite ℤ (Additive V.ValueGroupˣ)]
    (hr : rationalRank V = 1) : ∃ g : V.ValueGroupˣ, g < 1 ∧ ∀ x : V.ValueGroupˣ, ∃ n : ℤ, x = g ^ n := by
  obtain ⟨e⟩ := nonempty_valueGroup_linearEquiv_fin V (r := 1) (by rw [hr, Nat.cast_one])
  let g₀ : V.ValueGroupˣ := Additive.toMul (e.symm fun _ => 1)
  have hgen : ∀ x : V.ValueGroupˣ, ∃ n : ℤ, x = g₀ ^ n := by
    intro x
    refine ⟨e (Additive.ofMul x) 0, ?_⟩
    have h1 : e (Additive.ofMul x) = e (Additive.ofMul x) 0 • fun _ : Fin 1 => (1 : ℤ) := by
      funext i
      rw [Subsingleton.elim i 0]
      simp
    have h2 : Additive.ofMul x = e (Additive.ofMul x) 0 • e.symm (fun _ => 1) := by
      rw [← e.symm.map_smul, ← h1, e.symm_apply_apply]
    have h3 := congrArg Additive.toMul h2
    simpa [g₀] using h3
  have hg₀ : g₀ ≠ 1 := by
    intro h1
    have hsub : Subsingleton V.ValueGroupˣ := ⟨fun a b => by
      obtain ⟨m, rfl⟩ := hgen a
      obtain ⟨n, rfl⟩ := hgen b
      rw [h1, one_zpow, one_zpow]⟩
    have h0 : rationalRank V = 0 := by
      rw [rationalRank_eq_rank_int]
      exact rank_zero_iff.mpr hsub
    rw [hr] at h0
    exact one_ne_zero h0
  rcases lt_or_gt_of_ne hg₀ with h | h
  · exact ⟨g₀, h, hgen⟩
  · refine ⟨g₀⁻¹, inv_lt_one'.mpr h, fun x => ?_⟩
    obtain ⟨n, rfl⟩ := hgen x
    exact ⟨-n, by rw [inv_zpow', neg_neg]⟩

/-- **The field `k(t)` is dense** (Volume 9, Proposition 2.7.9 of the handbook, part 3). Let `k` be algebraically closed, and let `V` be a valuation of `K/k` with residue field algebraic over `k`, rational rank 1 and a finitely generated value group. Then there is `t ∈ K` whose value generates the value group, and `k(t)` is dense in `K` for `V`. -/
theorem exists_denseSubfield_adjoin [IsAlgClosed k] (V : ValuationSubring K) [Algebra k V]
    [IsScalarTower k V K] [Module.Finite ℤ (Additive V.ValueGroupˣ)] (hr : rationalRank V = 1)
    (h0 : residueTrdeg k V = 0) :
    ∃ t : K, t ≠ 0 ∧ V.valuation t < 1 ∧
      (∀ y : K, y ≠ 0 → ∃ n : ℤ, V.valuation y = V.valuation t ^ n) ∧
        DenseSubfield V.valuation (IntermediateField.adjoin k ({t} : Set K)).toSubfield := by
  obtain ⟨g, hg, hgen⟩ := exists_generator_lt_one V hr
  obtain ⟨t, ht⟩ := V.valuation_surjective (g : V.ValueGroup)
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [map_zero] at ht
    exact g.ne_zero ht.symm
  have hsurj := (surjective_algebraMap_residueField_iff V).mpr h0
  have htE : t ∈ (IntermediateField.adjoin k ({t} : Set K)).toSubfield :=
    IntermediateField.subset_adjoin k _ rfl
  have hvy : ∀ y : K, y ≠ 0 → ∃ n : ℤ, V.valuation y = V.valuation t ^ n := by
    intro y hy
    obtain ⟨n, hn⟩ := hgen (Units.mk0 _ ((Valuation.ne_zero_iff _).mpr hy))
    refine ⟨n, ?_⟩
    rw [ht]
    simpa using congrArg Units.val hn
  refine ⟨t, ht0, ?_, hvy, ?_⟩
  · rw [ht]
    simpa using Units.val_lt_val.mpr hg
  refine denseSubfield_of_generator V hg hgen (fun y hy => ?_) (fun u hu => ?_)
  · obtain ⟨n, hn⟩ := hvy y hy
    exact ⟨t ^ n, zpow_mem htE n, by rw [map_zpow₀, hn]⟩
  · obtain ⟨c, hc⟩ := exists_valuation_sub_algebraMap_lt_one V hsurj hu
    exact ⟨algebraMap k K c, (IntermediateField.adjoin k ({t} : Set K)).algebraMap_mem c, hc⟩

/-- **A valuation of rational rank 1 with value group `ℤ` is in the complete case** (Volume 9, Proposition 2.7.9 of the handbook, part 3). Let `k` be algebraically closed, and let `V` be a valuation of `K/k` with residue field algebraic over `k`, rational rank 1 and a finitely generated value group. Then `V` is in the complete case, with the dense subfield `k(t)`. -/
theorem isCompleteCase_of_rationalRank_eq_one_of_finite [IsAlgClosed k] (V : ValuationSubring K)
    [Algebra k V] [IsScalarTower k V K] [Module.Finite ℤ (Additive V.ValueGroupˣ)]
    (hr : rationalRank V = 1) (h0 : residueTrdeg k V = 0) : IsCompleteCase k V := by
  obtain ⟨t, ht0, ht1, -, hdense⟩ := exists_denseSubfield_adjoin V hr h0
  refine ⟨IntermediateField.adjoin k ({t} : Set K), hdense, ?_⟩
  rw [hr, h0, add_zero, trdeg_adjoin_simple_eq_one (transcendental_of_valuation_ne_one V ht0 ht1.ne)]

end RankOne

section Restriction

variable {E E' : Type*} [Field E] [Field E']

/-- The map from the units of `E` to the value group of a valuation subring `A` of `E`. -/
noncomputable def unitsValuation (A : ValuationSubring E) : Eˣ →* A.ValueGroupˣ :=
  Units.map A.valuation.toMonoidWithZeroHom.toMonoidHom

theorem coe_unitsValuation (A : ValuationSubring E) (x : Eˣ) :
    (unitsValuation A x : A.ValueGroup) = A.valuation (x : E) :=
  rfl

theorem unitsValuation_surjective (A : ValuationSubring E) :
    Function.Surjective (unitsValuation A) := by
  intro γ
  obtain ⟨x, hx⟩ := A.valuation_surjective γ
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact γ.ne_zero (by rw [← hx, map_zero])
  exact ⟨Units.mk0 x hx0, Units.ext hx⟩

variable (f : E →+* E') (W : ValuationSubring E')

/-- The kernel of the map to the value group of `W ∩ E` is the kernel of `x ↦ v_W (f x)`. -/
theorem ker_unitsValuation_comap :
    (unitsValuation (W.comap f)).ker =
      ((unitsValuation W).comp (Units.map f.toMonoidHom)).ker := by
  ext x
  have hfx : f x ≠ 0 := (map_ne_zero f).2 x.ne_zero
  have e1 : unitsValuation (W.comap f) x = 1 ↔ (W.comap f).valuation (x : E) = 1 :=
    Units.ext_iff
  have e2 : (unitsValuation W).comp (Units.map f.toMonoidHom) x = 1 ↔
      W.valuation (f x) = 1 :=
    Units.ext_iff
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, e1, e2,
    ValuationSubring.valuation_eq_one_iff_mem_and_inv_mem _ x.ne_zero,
    ValuationSubring.valuation_eq_one_iff_mem_and_inv_mem _ hfx, ValuationSubring.mem_comap,
    ValuationSubring.mem_comap, map_inv₀]

/-- **The map of value groups of a restriction**, `Γ_{W ∩ E} → Γ_W`. It sends the value of `x` for `W ∩ E` to the value of `f x` for `W`. -/
noncomputable def valueGroupComap : (W.comap f).ValueGroupˣ →* W.ValueGroupˣ :=
  (QuotientGroup.kerLift ((unitsValuation W).comp (Units.map f.toMonoidHom))).comp
    ((QuotientGroup.quotientMulEquivOfEq (ker_unitsValuation_comap f W)).toMonoidHom.comp
      (QuotientGroup.quotientKerEquivOfSurjective _
        (unitsValuation_surjective (W.comap f))).symm.toMonoidHom)

theorem coe_valueGroupComap_unitsValuation (x : Eˣ) :
    (valueGroupComap f W (unitsValuation (W.comap f) x) : W.ValueGroup) = W.valuation (f x) := by
  have h : (QuotientGroup.quotientKerEquivOfSurjective _
      (unitsValuation_surjective (W.comap f))).symm (unitsValuation (W.comap f) x) =
        (x : Eˣ ⧸ (unitsValuation (W.comap f)).ker) := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  simp only [valueGroupComap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h]
  rfl

/-- If each value of `W` is the value of an element of `f(E)`, then the map of value groups is surjective. -/
theorem valueGroupComap_surjective (h : ∀ y : E', ∃ x : E, W.valuation (f x) = W.valuation y) :
    Function.Surjective (valueGroupComap f W) := by
  intro γ
  obtain ⟨y, hy⟩ := W.valuation_surjective γ
  obtain ⟨x, hx⟩ := h y
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, hy] at hx
    exact γ.ne_zero hx.symm
  refine ⟨unitsValuation (W.comap f) (Units.mk0 x hx0), Units.ext ?_⟩
  rw [coe_valueGroupComap_unitsValuation, Units.val_mk0, hx, hy]

end Restriction

section ValueGroup

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (V : ValuationSubring K) [Algebra k V]
  [IsScalarTower k V K]

/-- The structure of a `k`-algebra on `V ∩ F₀`, for a subfield `F₀` of `K` that contains `k`. -/
@[instance_reducible]
noncomputable def comapAlgebra (F₀ : IntermediateField k K) :
    Algebra k (V.comap (algebraMap F₀ K)) :=
  ((algebraMap k F₀).codRestrict (V.comap (algebraMap F₀ K)) fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply k F₀ K,
      IsScalarTower.algebraMap_apply k V K]
    exact (algebraMap k V c).2).toAlgebra

theorem isScalarTower_comapAlgebra (F₀ : IntermediateField k K) :
    letI := comapAlgebra V F₀
    IsScalarTower k (V.comap (algebraMap F₀ K)) F₀ :=
  letI := comapAlgebra V F₀
 IsScalarTower.of_algebraMap_eq fun _ => rfl

variable {V}

omit [Algebra k V] [IsScalarTower k V K] in
/-- **A dense subfield takes all values.** If `F₀` is dense in `K` for `V`, then the map of value groups `Γ_{V ∩ F₀} → Γ_V` is surjective. -/
theorem valueGroupComap_surjective_of_dense {F₀ : IntermediateField k K}
    (hF₀ : DenseSubfield V.valuation F₀.toSubfield) :
    Function.Surjective (valueGroupComap (algebraMap F₀ K) V) := by
  refine valueGroupComap_surjective _ V fun y => ?_
  have hy : V.valuation y ∈ V.valuation '' (F₀.toSubfield : Set K) := by
    rw [hF₀.image_eq_range]
    exact ⟨y, rfl⟩
  obtain ⟨c, hc, hcy⟩ := hy
  exact ⟨⟨c, hc⟩, hcy⟩

omit [Algebra k V] [IsScalarTower k V K] in
/-- **A dense subfield and the rational rank.** If `F₀` is dense in `K` for `V`, then the rational rank of `V` is at most the rational rank of `V ∩ F₀`. -/
theorem rationalRank_le_comap {F₀ : IntermediateField k K}
    (hF₀ : DenseSubfield V.valuation F₀.toSubfield) :
    rationalRank V ≤ rationalRank (V.comap (algebraMap F₀ K)) := by
  rw [rationalRank_eq_rank_int, rationalRank_eq_rank_int]
  exact LinearMap.rank_le_of_surjective
    (MonoidHom.toAdditive (valueGroupComap (algebraMap F₀ K) V)).toIntLinearMap
    (valueGroupComap_surjective_of_dense hF₀)

/-- **A dense subfield and the residue field.** If `F₀` is dense in `K` for `V`, then the map of residue fields `κ_{V ∩ F₀} → κ_V` is surjective. So the residue transcendence degree of `V` is at most the residue transcendence degree of `V ∩ F₀`. -/
theorem residueTrdeg_le_comap {F₀ : IntermediateField k K}
    [Algebra k (V.comap (algebraMap F₀ K))] [IsScalarTower k (V.comap (algebraMap F₀ K)) F₀]
    (hF₀ : DenseSubfield V.valuation F₀.toSubfield) :
    residueTrdeg k V ≤ residueTrdeg k (V.comap (algebraMap F₀ K)) := by
  let φ := ValuationSubring.residueFieldComapMap F₀ V
  let ψ : ResidueField (V.comap (algebraMap F₀ K)) →ₐ[k] ResidueField V :=
    { φ with
      commutes' := fun c => by
        change φ (algebraMap k (ResidueField (V.comap (algebraMap F₀ K))) c) =
          algebraMap k (ResidueField V) c
        rw [IsScalarTower.algebraMap_apply k (V.comap (algebraMap F₀ K))
            (ResidueField (V.comap (algebraMap F₀ K))), ResidueField.algebraMap_eq,
          ValuationSubring.residueFieldComapMap_residue,
          IsScalarTower.algebraMap_apply k V (ResidueField V), ResidueField.algebraMap_eq]
        congr 1
        apply Subtype.ext
        rw [ValuationSubring.coe_restrictAlgebraMap_apply]
        have h1 : ((algebraMap k (V.comap (algebraMap F₀ K)) c : V.comap (algebraMap F₀ K)) : F₀) =
            algebraMap k F₀ c :=
          (IsScalarTower.algebraMap_apply k (V.comap (algebraMap F₀ K)) F₀ c).symm
        rw [h1, ← IsScalarTower.algebraMap_apply k F₀ K c, IsScalarTower.algebraMap_apply k V K c]
        rfl }
  have hsurj : Function.Surjective ψ := by
    intro ρ
    obtain ⟨a, rfl⟩ := residue_surjective ρ
    by_cases ha : V.valuation (a : K) = 1
    · obtain ⟨c, hc, hlt⟩ := hF₀.exists_valuation_sub_lt_one ha
      have hcV : c ∈ V := by
        refine V.mem_of_valuation_le_one c ?_
        calc V.valuation c = V.valuation ((a : K) - ((a : K) - c)) := by rw [sub_sub_cancel]
          _ ≤ max (V.valuation (a : K)) (V.valuation ((a : K) - c)) := Valuation.map_sub _ _ _
          _ ≤ 1 := max_le ha.le hlt.le
      let c' : V.comap (algebraMap F₀ K) := ⟨⟨c, hc⟩, ValuationSubring.mem_comap.mpr hcV⟩
      refine ⟨residue (V.comap (algebraMap F₀ K)) c', ?_⟩
      change φ (residue (V.comap (algebraMap F₀ K)) c') = residue V a
      rw [ValuationSubring.residueFieldComapMap_residue, ← sub_eq_zero, ← map_sub,
        residue_eq_zero_iff, V.valuation_lt_one_iff]
      have h1 : ((ValuationSubring.restrictAlgebraMap F₀ V c' - a : V) : K) = c - a := rfl
      rw [h1, Valuation.map_sub_swap]
      exact hlt
    · have hlt : V.valuation (a : K) < 1 := lt_of_le_of_ne (V.valuation_le_one a) ha
      refine ⟨0, ?_⟩
      rw [map_zero, eq_comm, residue_eq_zero_iff, V.valuation_lt_one_iff]
      exact hlt
  exact trdeg_le_of_surjective ψ hsurj

/-- **The value group in the complete case is finitely generated and free** (Volume 9, Proposition 2.7.9 of the handbook, part 1). Let `K/k` be a function field and let `V` be in the complete case, with the dense subfield `F₀`. Then `F₀/k` is a function field (`Singularity.T6CompleteCase.isFunctionField_of_isFunctionField`). The restriction `V ∩ F₀` has the same value group and the same residue field as `V`, so it is an Abhyankar valuation of `F₀/k`. Its value group is finitely generated and free (`Singularity.IsAbhyankarValuation.free_valueGroup`), and it maps onto the value group of `V`. -/
theorem _root_.Singularity.IsCompleteCase.finite_free (hK : IsFunctionField k K) (h : IsCompleteCase k V) :
    Module.Finite ℤ (Additive V.ValueGroupˣ) ∧ Module.Free ℤ (Additive V.ValueGroupˣ) := by
  obtain ⟨F₀, hF₀, htr⟩ := h
  let := comapAlgebra V F₀
  have := isScalarTower_comapAlgebra V F₀
  have hab : IsAbhyankarValuation k (V.comap (algebraMap F₀ K)) := by
    rw [isAbhyankarValuation_iff]
    refine le_antisymm (abhyankar_inequality (V.comap (algebraMap F₀ K)) (k := k)) ?_
    rw [← htr]
    exact add_le_add (rationalRank_le_comap hF₀) (residueTrdeg_le_comap hF₀)
  have hfin' := (hab.free_valueGroup (isFunctionField_of_isFunctionField hK F₀)).1
  have : Module.Finite ℤ (Additive V.ValueGroupˣ) := Module.Finite.of_surjective
    (MonoidHom.toAdditive (valueGroupComap (algebraMap F₀ K) V)).toIntLinearMap
    (valueGroupComap_surjective_of_dense hF₀)
  exact ⟨inferInstance, inferInstance⟩

/-- **The value group in the complete case is `ℤ ^ r`** (Volume 9, Proposition 2.7.9 of the handbook, part 1). Let `K/k` be a function field and let `V` be in the complete case. Then the rational rank of `V` is a natural number `r`, and the value group is isomorphic to `ℤ ^ r`. -/
theorem _root_.Singularity.IsCompleteCase.exists_valueGroup_linearEquiv (hK : IsFunctionField k K)
    (h : IsCompleteCase k V) :
    ∃ r : ℕ, rationalRank V = r ∧ Nonempty (Additive V.ValueGroupˣ ≃ₗ[ℤ] (Fin r → ℤ)) := by
  have := (h.finite_free hK).1
  have hlt : rationalRank V < ℵ₀ := by
    rw [rationalRank_eq_rank_int]
    exact Module.rank_lt_aleph0 ℤ _
  obtain ⟨r, hr⟩ := Cardinal.lt_aleph0.mp hlt
  exact ⟨r, hr, nonempty_valueGroup_linearEquiv_fin V hr⟩

/-- **A value group that is not finitely generated excludes the complete case.** Let `K/k` be a function field. If the value group of `V` is not finitely generated, then `V` is not in the complete case. -/
theorem not_isCompleteCase_of_not_finite (hK : IsFunctionField k K)
    (hV : ¬ Module.Finite ℤ (Additive V.ValueGroupˣ)) : ¬ IsCompleteCase k V :=
  fun h => hV (h.finite_free hK).1

/-- **The complete case in rational rank 1** (Volume 9, Proposition 2.7.9 of the handbook, parts 1 and 3). Let `k` be algebraically closed, let `K/k` be a function field, and let `V` be a valuation of `K/k` with residue field algebraic over `k` and rational rank 1. Then `V` is in the complete case if and only if its value group is finitely generated, that is isomorphic to `ℤ`. -/
theorem isCompleteCase_iff_finite_of_rationalRank_eq_one [IsAlgClosed k] (hK : IsFunctionField k K)
    (hr : rationalRank V = 1) (h0 : residueTrdeg k V = 0) :
    IsCompleteCase k V ↔ Module.Finite ℤ (Additive V.ValueGroupˣ) :=
  ⟨fun h => (h.finite_free hK).1, fun _ => isCompleteCase_of_rationalRank_eq_one_of_finite V hr h0⟩

end ValueGroup

section Cells

/-- **The complete part of the cell `(r, s)`**, over algebraically closed fields of characteristic `p`: local uniformization for the valuations of the cell `(r, s)` (see `Singularity.LocalUniformizationCellAlgClosed`) that are in the complete case. It is the part of the cell that `Singularity.LocalUniformizationNotCompleteCell` leaves out. It is a definition of a proposition, not an axiom. -/
def LocalUniformizationCompleteCell (p r s : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = (r + s : ℕ) →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → residueTrdeg k V = 0 → rationalRank V = r →
          IsCompleteCase k V → HasLocalUniformization k V

variable {p r s : ℕ}

/-- **The theorem of Knaf and Kuhlmann gives the complete part of each cell.** The theorem does not prove the cited statement `Singularity.LocalUniformizationCompleteCase`. -/
theorem localUniformizationCompleteCell_of_completeCase
    (h : LocalUniformizationCompleteCase.{u} p) (r s : ℕ) :
    LocalUniformizationCompleteCell.{u} p r s := by
  intro k K _ _ _ _ _ hK _ V _ _ _ _ _ hc
  exact h k K hK V hc

/-- **The complete part of the cell `(2, 2)`** (box A5 of Target T6), from the theorem of Knaf and Kuhlmann. -/
theorem localUniformizationCompleteCell_two_two (h : LocalUniformizationCompleteCase.{u} p) :
    LocalUniformizationCompleteCell.{u} p 2 2 :=
  localUniformizationCompleteCell_of_completeCase h 2 2

/-- **The complete part of the cell `(1, 3)`** (box A5 of Target T6), from the theorem of Knaf and Kuhlmann. -/
theorem localUniformizationCompleteCell_one_three (h : LocalUniformizationCompleteCase.{u} p) :
    LocalUniformizationCompleteCell.{u} p 1 3 :=
  localUniformizationCompleteCell_of_completeCase h 1 3

/-- **The two parts of a cell.** The complete part and the part outside the complete case (`Singularity.LocalUniformizationNotCompleteCell`) give the cell `(r, s)` over algebraically closed fields. -/
theorem localUniformizationCellAlgClosed_of_completeCell
    (hc : LocalUniformizationCompleteCell.{u} p r s) (hn : LocalUniformizationNotCompleteCell.{u} p r s) :
    LocalUniformizationCellAlgClosed.{u} p r s := by
  intro k K _ _ _ _ _ hK htr V _ _ hV h0 hr
  by_cases hcc : IsCompleteCase k V
  · exact hc k K hK htr V hV h0 hr hcc
  · exact hn k K hK htr V hV h0 hr hcc

/-- **Rational rank 1 with value group `ℤ`** (box A5 of Target T6). Let `k` be algebraically closed of characteristic `p`, let `K/k` be a function field, and let `V` be a valuation of `K/k` with residue field algebraic over `k`, rational rank 1 and a finitely generated value group. Then the theorem of Knaf and Kuhlmann gives local uniformization of `V`, because `V` is in the complete case (`Singularity.T6CompleteCase.isCompleteCase_of_rationalRank_eq_one_of_finite`). This covers the valuations of the cell `(1, s)` with value group `ℤ`, for example in the cell `(1, 3)`. -/
theorem hasLocalUniformization_of_rationalRank_eq_one_of_finite
    (h : LocalUniformizationCompleteCase.{u} p) {k K : Type u} [Field k] [IsAlgClosed k]
    [CharP k p] [Field K] [Algebra k K] (hK : IsFunctionField k K) (V : ValuationSubring K)
    [Algebra k V] [IsScalarTower k V K] [Module.Finite ℤ (Additive V.ValueGroupˣ)]
    (hr : rationalRank V = 1) (h0 : residueTrdeg k V = 0) : HasLocalUniformization k V :=
  h k K hK V (isCompleteCase_of_rationalRank_eq_one_of_finite V hr h0)

end Cells

end T6CompleteCase

end Singularity
