/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.EtaleGenerator
import Singularity.Valuation.RegularCenterTowers
import Singularity.Valuation.LocalUniformizationMonomial

/-!
# Monomial charts for Target T1

This file is part of the Lean proof of Target T1 (milestone S10), Level 6 of the plan: the charts. Target T1 is a case of local uniformization in characteristic `p`: a function field of transcendence degree `m + 1` over an algebraically closed field `k` with a valuation of rank 1, residue field `k` and value group `ℤ ^ m`. The statement is `Singularity.LocalUniformizationDefectOneFinitelyGenerated`.

The file proves the algebraic core of the monomial chart of Volume 9, Lemma 4.6.10 of the handbook. Let `x_1, ..., x_m` be nonzero elements of a field `K` whose values are linearly independent over `ℤ`. A chart is a pair of inverse integer matrices `B` and `C` such that the Laurent monomials `u_l = x^{b_l}` of the rows of `B` have values less than 1. Then `x_i = u^{c_i}`, so the field `k(u)` is the field `k(x)`.

## Main results

* `Singularity.hasRegularCenter_of_injective_aeval`: the general chart. Let `y_1, ..., y_n ∈ V` be algebraically independent over `k` with `K = k(y)`. Then the local ring of `k[y]` at the center of `V` is regular. So `V` has a regular center on an affine model that contains each finite subset of this local ring.
* `Singularity.MonomialChart.injective_aeval`: elements with independent values are algebraically independent.
* `Singularity.MonomialChart.mem_centerSubring_of_exponents`: an element `z ∈ k(x) ∩ V` is `z = f / g` with `f` and `g` in each ring that contains a finite set of Laurent monomials of value at most 1, and `v(g) = 1`.
* `Singularity.MonomialChart.exists_chart`: the lattice lemma for the values of `x`.
* `Singularity.MonomialChart.exists_chart_mem_centerSubring`: for each finite subset `Σ` of `k(x) ∩ V` there is a chart such that `Σ` lies in the localization of `k[u]` at the center of `V`. So `V ∩ k(x)` is the union of the local rings of the charts.
* `Singularity.MonomialChart.exists_chart_totallyOrdered`: for each finite set of Laurent monomials there is a chart in which the set is totally ordered by divisibility.

## What is not proved

* The file proves the charts in the language of subrings of `K`. It does not prove the property M of Volume 9, Section 3.45, with states and regular systems of parameters.
* Target T1 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Section 4.6, Lemma 4.6.10, and Volume 5, Lemma 2.1.4 and Theorem 2.1.5.
-/

open MvPolynomial IsLocalRing Matrix

namespace Singularity

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

section GeneralChart

variable {σ : Type*} [Fintype σ]

/-- **The general chart.** Let `V` be a valuation subring of `K` that contains `k`. Let `y_1, ..., y_n ∈ V` be algebraically independent over `k` (the map `aeval y` is injective), with `K = k(y)`. Let `s` be a finite subset of the localization of `k[y]` at the center of `V`. Then `V` has a regular center on an affine model of `K/k` that contains `s`.

The localization of the polynomial ring `k[Y_1, ..., Y_n]` at a prime ideal is a regular local ring. -/
theorem hasRegularCenter_of_injective_aeval {V : ValuationSubring K}
    (hk : ∀ c : k, algebraMap k K c ∈ V) {y : σ → K}
    (hinj : Function.Injective (aeval (R := k) y)) (hyV : ∀ i, y i ∈ V)
    (htop : IntermediateField.adjoin k (Set.range y) = ⊤) (s : Finset K)
    (hs : ∀ z ∈ s, z ∈ centerSubring V (Algebra.adjoin k (Set.range y)).toSubring) :
    HasRegularCenter k V (s : Set K) := by
  classical
  set A : Subalgebra k K := Algebra.adjoin k (Set.range y) with hAdef
  let Vk : Subalgebra k K := { V.toSubring.toSubsemiring with algebraMap_mem' := hk }
  have hAV : ∀ a ∈ A, a ∈ V := by
    have hle : A ≤ Vk := Algebra.adjoin_le fun z ⟨i, hi⟩ => hi ▸ hyV i
    exact fun a ha => hle ha
  have hrange : (aeval (R := k) y).range = A := (Algebra.adjoin_range_eq_range_aeval k y).symm
  set φ : MvPolynomial σ k →+* K := (aeval (R := k) y).toRingHom with hφ
  have hφV : ∀ p, φ p ∈ V := fun p => hAV _ (hrange ▸ ⟨p, rfl⟩)
  have hφrange : φ.range = A.toSubring := by
    ext z
    rw [RingHom.mem_range, Subalgebra.mem_toSubring, ← hrange, AlgHom.mem_range]
    rfl
  have hreg : IsRegularLocalRing (centerSubring V A.toSubring) := by
    rw [← hφrange, ← isRegularLocalRing_localization_iff_of_injective (φ := φ) hinj hφV]
    infer_instance
  have hfrac : IsFractionRing A K := by
    refine IsFractionRing.of_field A K fun z => ?_
    have hz : z ∈ IntermediateField.adjoin k (Set.range y) := by
      rw [htop]
      exact IntermediateField.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  have hfg : A.FG := by
    refine ⟨Finset.univ.image y, ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have h := hasRegularCenter_union_of_mem_centerSubring (S := ∅) hAV ⟨hfg, hfrac⟩
    (Set.empty_subset _) hreg s hs
  rwa [Set.empty_union] at h

end GeneralChart

namespace MonomialChart

variable {ι : Type*} [Fintype ι] {V : ValuationSubring K}

/-- The `k`-algebra `k[u]` of a chart: `u_l = x^{b_l}` for the rows `b_l` of `B`. -/
abbrev chartAlgebra (k : Type*) [Field k] [Algebra k K] (x : ι → K) (B : Matrix ι ι ℤ) :
    Subalgebra k K :=
  Algebra.adjoin k (Set.range fun l => laurentMonomial x (B l))

/-- The variables of a chart give back the `x_i`: `x_i = u^{c_i}`, where `c_i` is the row `i` of `C`. -/
theorem laurentMonomial_chart [DecidableEq ι] {x : ι → K} (hx : ∀ i, x i ≠ 0)
    {B C : Matrix ι ι ℤ} (hCB : C * B = 1) (i : ι) :
    laurentMonomial (fun l => laurentMonomial x (B l)) (C i) = x i := by
  rw [← laurentMonomial_vecMul hx, ← laurentMonomial_single x i]
  congr 1
  ext j
  have := congrFun (congrFun hCB i) j
  simp only [mul_apply, one_apply] at this
  simp [vecMul, dotProduct, this, Pi.single_apply, eq_comm]

/-- The values of the variables of a chart are linearly independent over `ℤ`. -/
theorem independent_chart [DecidableEq ι] {x : ι → K} (hx : ∀ i, x i ≠ 0)
    (hind : ∀ a : ι → ℤ, V.valuation (laurentMonomial x a) = 1 → a = 0)
    {B C : Matrix ι ι ℤ} (hBC : B * C = 1) (n : ι → ℤ)
    (hn : V.valuation (laurentMonomial (fun l => laurentMonomial x (B l)) n) = 1) : n = 0 := by
  rw [← laurentMonomial_vecMul hx] at hn
  have h2 := hind _ hn
  rw [← vecMul_one n, ← hBC, ← vecMul_vecMul, h2, zero_vecMul]

/-- The variables of a chart are not zero. -/
theorem chart_ne_zero {x : ι → K} (hx : ∀ i, x i ≠ 0) (B : Matrix ι ι ℤ) (l : ι) :
    laurentMonomial x (B l) ≠ 0 :=
  laurentMonomial_ne_zero hx _

/-- A chart does not change the field: `k(u) = k(x)`. -/
theorem adjoin_chart [DecidableEq ι] {x : ι → K} (hx : ∀ i, x i ≠ 0) {B C : Matrix ι ι ℤ}
    (hCB : C * B = 1) :
    IntermediateField.adjoin k (Set.range fun l => laurentMonomial x (B l)) =
      IntermediateField.adjoin k (Set.range x) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨l, rfl⟩
    change laurentMonomial x (B l) ∈ _
    rw [laurentMonomial]
    exact prod_mem fun i _ =>
      zpow_mem (IntermediateField.subset_adjoin k _ (Set.mem_range_self i)) _
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [← laurentMonomial_chart hx hCB i, laurentMonomial]
    exact prod_mem fun l _ =>
      zpow_mem (IntermediateField.subset_adjoin k _ (Set.mem_range_self l)) _

/-- A Laurent monomial `x^a` with `a C ≥ 0` is a monomial in the variables `u_l` of the chart, so it lies in `k[u]`. -/
theorem laurentMonomial_mem_chartAlgebra [DecidableEq ι] {x : ι → K} (hx : ∀ i, x i ≠ 0)
    {B C : Matrix ι ι ℤ} (hCB : C * B = 1) {a : ι → ℤ} (hnn : ∀ l, 0 ≤ (a ᵥ* C) l) :
    laurentMonomial x a ∈ chartAlgebra k x B := by
  have h2 : a = (a ᵥ* C) ᵥ* B := by rw [vecMul_vecMul, hCB, vecMul_one]
  rw [h2, laurentMonomial_vecMul hx, laurentMonomial]
  refine prod_mem fun l _ => ?_
  rw [← Int.toNat_of_nonneg (hnn l), zpow_natCast]
  exact pow_mem (Algebra.subset_adjoin (Set.mem_range_self l)) _

/-- **The lattice lemma for a chart** (Volume 5, Lemma 2.1.4 of the handbook). Let the values of `x_1, ..., x_m` be linearly independent over `ℤ`, and let `E` be a finite set of exponents `a` with `v(x^a) ≤ 1`. Then there is a chart `B, C` such that each `a ∈ E` has `a C ≥ 0`, so that `x^a ∈ k[u]`. -/
theorem exists_chart [DecidableEq ι] {x : ι → K} (hx : ∀ i, x i ≠ 0)
    (hind : ∀ a : ι → ℤ, V.valuation (laurentMonomial x a) = 1 → a = 0)
    (E : Finset (ι → ℤ)) (hE : ∀ a ∈ E, V.valuation (laurentMonomial x a) ≤ 1) :
    ∃ B C : Matrix ι ι ℤ, B * C = 1 ∧ C * B = 1 ∧
      (∀ l, V.valuation (laurentMonomial x (B l)) < 1) ∧ ∀ a ∈ E, ∀ l, 0 ≤ (a ᵥ* C) l := by
  let w := -MonomialValuation.valueHom (V := V) hx
  have hw : Function.Injective w := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    apply hind a
    have h1 : MonomialValuation.valueHom (V := V) hx a = 0 := neg_eq_zero.mp ha
    have h2 := congrArg (fun g => ((Additive.toMul g : V.ValueGroupˣ) : V.ValueGroup)) h1
    simpa [MonomialValuation.valueHom] using h2
  obtain ⟨B, C, hBC, hCB, hBpos, hEC⟩ := latticeLemma_of_injective w hw E fun a ha =>
    (MonomialValuation.valueHom_nonneg_iff hx a).mpr (hE a ha)
  exact ⟨B, C, hBC, hCB, fun l => (MonomialValuation.valueHom_pos_iff hx _).mp (hBpos l), hEC⟩

/-- **The variables of a chart are algebraically independent.** Let `y_1, ..., y_n` be nonzero elements with values that are linearly independent over `ℤ`. Then `aeval y` is injective on `k[Y_1, ..., Y_n]`, because a nonzero polynomial has a leading term of least value. -/
theorem injective_aeval [Algebra k V] [IsScalarTower k V K] {y : ι → K} (hy : ∀ i, y i ≠ 0)
    (hind : ∀ a : ι → ℤ, V.valuation (laurentMonomial y a) = 1 → a = 0) :
    Function.Injective (aeval (R := k) y) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  obtain ⟨c, α, D, F, hc, hpe, -, -, hF⟩ := MonomialValuation.exists_leadingTerm hy hind hp0
  have hF1 : V.valuation (1 + F) = 1 := Valuation.map_one_add_of_lt _ hF
  have h1F : 1 + F ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hF1
    exact zero_ne_one hF1
  rw [hpe] at hp
  exact mul_ne_zero (mul_ne_zero ((map_ne_zero _).mpr hc) (laurentMonomial_ne_zero hy α)) h1F hp

/-- **Exponents of an element of `k(x) ∩ V`** (the first step of Volume 9, Lemma 4.6.10 of the handbook). Let the values of the nonzero elements `x_1, ..., x_m` be linearly independent over `ℤ`, and let `z ∈ k(x) ∩ V`. Then there is a finite set `E` of exponents with `v(x^a) ≤ 1` for `a ∈ E`, such that `z` lies in the localization at the center of `V` of each subalgebra that contains the monomials `x^a`, `a ∈ E`. -/
theorem mem_centerSubring_of_exponents [Algebra k V] [IsScalarTower k V K] {x : ι → K}
    (hx : ∀ i, x i ≠ 0) (hind : ∀ a : ι → ℤ, V.valuation (laurentMonomial x a) = 1 → a = 0)
    {z : K} (hzx : z ∈ IntermediateField.adjoin k (Set.range x)) (hz : z ∈ V) :
    ∃ E : Finset (ι → ℤ), (∀ a ∈ E, V.valuation (laurentMonomial x a) ≤ 1) ∧
      ∀ S : Subalgebra k K, (∀ a ∈ E, laurentMonomial x a ∈ S) →
        z ∈ centerSubring V S.toSubring := by
  classical
  set v := V.valuation
  by_cases hz0 : z = 0
  · exact ⟨∅, by simp, fun S _ => hz0 ▸ Subring.zero_mem _⟩
  obtain ⟨f₀, hf₀, g₀, hg₀, hfg⟩ := IntermediateField.mem_adjoin_iff_div.mp hzx
  rw [Algebra.adjoin_range_eq_range_aeval] at hf₀ hg₀
  obtain ⟨P, rfl⟩ := hf₀
  obtain ⟨Q, rfl⟩ := hg₀
  replace hfg : z = aeval x P / aeval x Q := hfg
  have hP : P ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hfg
    exact hz0 hfg
  have hQ : Q ≠ 0 := by
    rintro rfl
    rw [map_zero, div_zero] at hfg
    exact hz0 hfg
  obtain ⟨c, α, D, F, hc, hPe, hD, hDS, hF⟩ := MonomialValuation.exists_leadingTerm hx hind hP
  obtain ⟨d, β, D', G, hd, hQe, hD', hDS', hG⟩ := MonomialValuation.exists_leadingTerm hx hind hQ
  have hF1 : v (1 + F) = 1 := Valuation.map_one_add_of_lt v hF
  have hG1 : v (1 + G) = 1 := Valuation.map_one_add_of_lt v hG
  have hG0 : 1 + G ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hG1
    exact zero_ne_one hG1
  have hxβ : laurentMonomial x β ≠ 0 := laurentMonomial_ne_zero hx β
  have hd' : algebraMap k K d ≠ 0 := (map_ne_zero _).mpr hd
  have hzeq : z * (1 + G) = algebraMap k K (c / d) * laurentMonomial x (α - β) * (1 + F) := by
    rw [hfg, hPe, hQe, laurentMonomial_sub hx, map_div₀]
    field_simp
  refine ⟨insert (α - β) (D ∪ D'), ?_, fun S hS => ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · have h2 := congrArg v hzeq
      rw [map_mul, map_mul, map_mul, hF1, hG1, mul_one, mul_one,
        MonomialValuation.valuation_algebraMap_eq_one (div_ne_zero hc hd), one_mul] at h2
      rw [← h2]
      exact V.valuation_le_one ⟨z, hz⟩
    · rcases Finset.mem_union.mp ha with ha | ha
      · exact (hD a ha).le
      · exact (hD' a ha).le
  · have hFS : F ∈ S :=
      hDS S fun a ha => hS a (Finset.mem_insert_of_mem (Finset.mem_union_left _ ha))
    have hGS : G ∈ S :=
      hDS' S fun a ha => hS a (Finset.mem_insert_of_mem (Finset.mem_union_right _ ha))
    refine ⟨_, ?_, 1 + G, Subalgebra.add_mem _ (Subalgebra.one_mem _) hGS, hG1, hzeq⟩
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (hS _ (Finset.mem_insert_self _ _))) (Subalgebra.add_mem _ (Subalgebra.one_mem _) hFS)

/-- **The monomial chart** (Volume 9, Lemma 4.6.10 of the handbook, in the language of subrings). Let the values of the nonzero elements `x_1, ..., x_m` be linearly independent over `ℤ`, and let `Σ` be a finite subset of `k(x) ∩ V`. Then there is a chart: inverse integer matrices `B` and `C` such that the monomials `u_l = x^{b_l}` have values less than 1, and each element of `Σ` lies in the localization of `k[u]` at the center of `V`. -/
theorem exists_chart_mem_centerSubring [DecidableEq ι] [Algebra k V] [IsScalarTower k V K]
    {x : ι → K} (hx : ∀ i, x i ≠ 0)
    (hind : ∀ a : ι → ℤ, V.valuation (laurentMonomial x a) = 1 → a = 0) (s : Finset K)
    (hs : ∀ z ∈ s, z ∈ IntermediateField.adjoin k (Set.range x) ∧ z ∈ V) :
    ∃ B C : Matrix ι ι ℤ, B * C = 1 ∧ C * B = 1 ∧
      (∀ l, V.valuation (laurentMonomial x (B l)) < 1) ∧
        ∀ z ∈ s, z ∈ centerSubring V (chartAlgebra k x B).toSubring := by
  classical
  choose E hE hES using fun z : s =>
    mem_centerSubring_of_exponents hx hind (hs z z.2).1 (hs z z.2).2
  obtain ⟨B, C, hBC, hCB, hpos, hEC⟩ := exists_chart hx hind (Finset.univ.biUnion E) (by
    intro a ha
    obtain ⟨z, -, hz⟩ := Finset.mem_biUnion.mp ha
    exact hE z a hz)
  refine ⟨B, C, hBC, hCB, hpos, fun z hz => hES ⟨z, hz⟩ _ fun a ha => ?_⟩
  exact laurentMonomial_mem_chartAlgebra hx hCB
    (hEC a (Finset.mem_biUnion.mpr ⟨⟨z, hz⟩, Finset.mem_univ _, ha⟩))

/-- **The valuation ring of `k(x)` is the union of the chart rings.** Each element of `k(x) ∩ V` lies in the localization of `k[u]` at the center of `V` for some chart. -/
theorem exists_chart_mem_centerSubring_single [DecidableEq ι] [Algebra k V]
    [IsScalarTower k V K] {x : ι → K} (hx : ∀ i, x i ≠ 0)
    (hind : ∀ a : ι → ℤ, V.valuation (laurentMonomial x a) = 1 → a = 0) {z : K}
    (hzx : z ∈ IntermediateField.adjoin k (Set.range x)) (hz : z ∈ V) :
    ∃ B C : Matrix ι ι ℤ, B * C = 1 ∧ C * B = 1 ∧
      (∀ l, V.valuation (laurentMonomial x (B l)) < 1) ∧
        z ∈ centerSubring V (chartAlgebra k x B).toSubring := by
  classical
  obtain ⟨B, C, hBC, hCB, hpos, h⟩ := exists_chart_mem_centerSubring hx hind {z}
    fun w hw => by
      rw [Finset.mem_singleton.mp hw]
      exact ⟨hzx, hz⟩
  exact ⟨B, C, hBC, hCB, hpos, h z (Finset.mem_singleton_self z)⟩

variable (k) in
/-- **The blowups that order a finite set of monomials** (Volume 9, Lemma 4.6.10 of the handbook, the total order). Let the values of the nonzero elements `x_1, ..., x_m` be linearly independent over `ℤ`, and let `D` be a finite set of exponents. Then there is a chart such that the monomials `x^a`, `a ∈ D`, are totally ordered by divisibility in `k[u]`: for `a, a' ∈ D`, one of `x^{a'} / x^a` and `x^a / x^{a'}` lies in `k[u]`. Also each `x^a` with `a ∈ D` and `v(x^a) ≤ 1` lies in `k[u]`. -/
theorem exists_chart_totallyOrdered [DecidableEq ι] {x : ι → K} (hx : ∀ i, x i ≠ 0)
    (hind : ∀ a : ι → ℤ, V.valuation (laurentMonomial x a) = 1 → a = 0)
    (D : Finset (ι → ℤ)) :
    ∃ B C : Matrix ι ι ℤ, B * C = 1 ∧ C * B = 1 ∧
      (∀ l, V.valuation (laurentMonomial x (B l)) < 1) ∧
      (∀ a ∈ D, V.valuation (laurentMonomial x a) ≤ 1 →
        laurentMonomial x a ∈ chartAlgebra k x B) ∧
      ∀ a ∈ D, ∀ a' ∈ D, laurentMonomial x (a' - a) ∈ chartAlgebra k x B ∨
        laurentMonomial x (a - a') ∈ chartAlgebra k x B := by
  classical
  set v := V.valuation
  let E : Finset (ι → ℤ) := (D ∪ (D ×ˢ D).image fun p => p.2 - p.1).filter
    fun a => v (laurentMonomial x a) ≤ 1
  obtain ⟨B, C, hBC, hCB, hpos, hEC⟩ := exists_chart hx hind E fun a ha =>
    (Finset.mem_filter.mp ha).2
  have hmem : ∀ a ∈ D ∪ (D ×ˢ D).image (fun p => p.2 - p.1), v (laurentMonomial x a) ≤ 1 →
      laurentMonomial x a ∈ chartAlgebra k x B := fun a ha h1 =>
    laurentMonomial_mem_chartAlgebra hx hCB (hEC a (Finset.mem_filter.mpr ⟨ha, h1⟩))
  refine ⟨B, C, hBC, hCB, hpos, fun a ha h1 => hmem a (Finset.mem_union_left _ ha) h1,
    fun a ha a' ha' => ?_⟩
  have hD1 : a' - a ∈ D ∪ (D ×ˢ D).image (fun p => p.2 - p.1) :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, a'), Finset.mem_product.mpr ⟨ha, ha'⟩, rfl⟩)
  have hD2 : a - a' ∈ D ∪ (D ×ˢ D).image (fun p => p.2 - p.1) :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a', a), Finset.mem_product.mpr ⟨ha', ha⟩, rfl⟩)
  by_cases h : v (laurentMonomial x (a' - a)) ≤ 1
  · exact Or.inl (hmem _ hD1 h)
  · refine Or.inr (hmem _ hD2 ?_)
    push Not at h
    have hprod : v (laurentMonomial x (a - a')) * v (laurentMonomial x (a' - a)) = 1 := by
      rw [← map_mul, ← laurentMonomial_add hx, sub_add_sub_cancel, sub_self, laurentMonomial_zero,
        map_one]
    by_contra h2
    push Not at h2
    have h3 : v (laurentMonomial x (a - a')) ≤ 1 := by
      calc v (laurentMonomial x (a - a')) ≤
          v (laurentMonomial x (a - a')) * v (laurentMonomial x (a' - a)) :=
            le_mul_of_one_le_right' h.le
        _ = 1 := hprod
    exact absurd h3 (not_le.mpr h2)

end MonomialChart

end Singularity
