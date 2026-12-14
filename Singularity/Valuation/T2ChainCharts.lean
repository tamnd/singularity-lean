/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2KeyChain

/-!
# The charts of a chain: the level 0 and the reduction to one step (hypothesis B12 of Target T2)

This file is a step to Target T2 of the milestone HR2 (issue #580). It works on the named hypothesis `Singularity.T2ChainM.ChainCharts` (Volume 9, Theorem 5.13.10 of the handbook, without the condition (C3) of Definition 5.13.9). This is the last open input of the hypothesis B12 (`Singularity.T2Assembly.ChainM`), because `Singularity.T2KeyChain.keyChain_holds` proves the other input `KeyChain`.

The proof of Theorem 5.13.10 in the handbook is an induction on the level `n`. The induction needs a chart with the condition (C3): a parameter `t` such that `(z_1, ..., z_r, t)` is a regular system of parameters and `Q_n(w)` is a unit times a monomial in `z` times `t`. This file states this stronger chart (`IsFullChart`), proves the level 0 (`hasFullCharts_zero`), and states the step from `n` to `n + 1` as the named hypothesis `ChartStep`. The induction then gives `ChainCharts` from `ChartStep` (`chainCharts_of_chartStep`), and so the hypothesis B12 (`chainM_of_chartStep`).

## The level 0

This is the first part of the proof of Theorem 5.13.10 in the handbook. Write `v` for the valuation and `x^a` for a Laurent monomial. The level `Γ_0` is the group of the values of the `x^a`.

1. **The leading terms.** Each `f ∈ Z` has degree 0, so `f = a` with `a ∈ L_0 = k[x^{±1}]`. Then `a = c x^α (1 + F)` with `c ∈ k^×`, and `F` is a combination of monomials `x^d` with `v(x^d) < 1` (`exists_leadingTerm_of_mem_laurentRing`).
2. **The lattice.** Each element of `S` is `v(x^{a_s})`. The lattice lemma (Volume 5, Lemma 2.1.4, `Singularity.MonomialChart.exists_chart`) gives a basis `z_l = x^{B_l}` with `v(z_l) < 1`, such that the exponents `d` of step 1 and the `a_s` have coordinates in `ℕ` in this basis.
3. **The parameter `t`.** By (P1), `Q_0 = y + b` with `b ∈ L_0`. Choose `a'` with `γ_0 < v(x^{a'})`: if `γ_0 ≥ 1`, then a power `γ_0^m` with `m ≥ 1` lies in `Γ_0`, and it is larger than `γ_0`, because `γ_0 ∉ Γ_0`. Put `t = (w + b) / x^{a'}`. Then `v(t) < 1`, and `t, z_1, ..., z_r` generate `E = k(w, x)`.
4. **The ring.** The localization `A` of `k[t, z]` at the origin is a state of `E` with the parameters `t, z_1, ..., z_r` (`Singularity.T2FiniteChainM.exists_isState_of_injective`). Each `f ∈ Z` is the unit `c(1 + F)` of `A` times `z^{α C}`, each element of `S` is a monomial in `v(z)` with exponents in `ℕ`, and `Q_0(w) = z^{a' C} t`.

## Main results

* `Singularity.T2ChainCharts.IsFullChart`: a chart of level `n` with the parameter `t` of Definition 5.13.9, (C1) and (C3).
* `Singularity.T2ChainCharts.HasFullCharts`: the full charts of level `n` exist for each `(Z, S)`.
* `Singularity.T2ChainCharts.ChartStep`: the named hypothesis, the step from level `n` to level `n + 1`.
* `Singularity.T2ChainCharts.exists_leadingTerm_of_mem_laurentRing`: the leading term of a nonzero element of `L_0`.
* `Singularity.T2ChainCharts.HasRegularCharts`: the full charts of level `n` whose ring has the dimension `r + 1`.
* `Singularity.T2ChainCharts.hasRegularCharts_zero`: the full charts of level 0, with the dimension.
* `Singularity.T2ChainCharts.hasFullCharts_zero`: the full charts of level 0.
* `Singularity.T2ChainCharts.chainCharts_of_chartStep`: `ChartStep` gives `ChainCharts`.
* `Singularity.T2ChainCharts.chainM_of_chartStep`: `ChartStep` gives the hypothesis B12.

## Comparison with the handbook

The handbook chooses `g ∈ Γ_0` with `g < γ_1` in additive notation. Here the value group is multiplicative, and the value of an element of the maximal ideal is less than 1. So the condition is `γ_0 < v(x^{a'})`. The polynomial `Q n` here is `Q_{n + 1}` in the handbook. The handbook asks that the residue field of the ring is `k`. The definition `IsFullChart` does not ask it.

## What is not proved

* The hypothesis `ChartStep` is not proved. It is the step from `n` to `n + 1` in the proof of Theorem 5.13.10, steps (a) to (g). Step (d) needs Lemma 5.13.7: a monomial transform of a regular local ring is regular. Its proof uses flatness, with [Mat, Theorems 14.4, 15.1, 17.8, 23.1 and 23.7]. These results are not in the project.
* In `IsFullChart` the set `{t, z_1, ..., z_r}` is only a part of a regular system of parameters. In the handbook it is a regular system of parameters. The two agree by the dimension formula for a state of `E`, which is not proved here.
* The other hypotheses of `Singularity.T2Assembly.T2Hypotheses` are not proved here. Target T2 is not proved here.

## References

* The handbook, Volume 9, Definition 5.13.9, Theorem 5.13.10 and Lemma 5.13.7.
* The handbook, Volume 5, Lemma 2.1.4.
-/

open Polynomial
open scoped Matrix

namespace Singularity

namespace T2ChainCharts

open T2Assembly T2ChainM

universe u

/-! ### Lemmas on states and Laurent monomials -/

section Lemmas

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {r : ℕ}

/-- A state stays a state for a smaller set of parameters. -/
theorem isState_of_subset {V : ValuationSubring K} {A : Subalgebra k K} {D D' : Finset A}
    (h : IsState V A D) (hD : D' ⊆ D) : IsState V A D' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6.mono hD⟩

/-- The value of a Laurent monomial `y^a` is `∏ ζ_i ^ a_i` when `v(y_i) = ζ_i`. -/
theorem valuation_laurentMonomial_of {V : ValuationSubring K} {ι : Type*} [Fintype ι]
    {y : ι → K} {ζ : ι → V.ValueGroupˣ} (h : ∀ i, V.valuation (y i) = ζ i) (a : ι → ℤ) :
    V.valuation (laurentMonomial y a) = ((∏ i, ζ i ^ a i : V.ValueGroupˣ) : V.ValueGroup) := by
  rw [Units.coe_prod, laurentMonomial, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow₀, h, Units.val_zpow_eq_zpow_val]

/-- For monomial data, a Laurent monomial `x^a` of value 1 has `a = 0`. Here `p` is 0 or at least 2, so the values `g_i` are linearly independent over `ℤ`. -/
theorem eq_zero_of_valuation_eq_one {p : ℕ} (hp : p = 0 ∨ 2 ≤ p) {V : ValuationSubring K}
    {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K} (hM : IsMonomialData p V g x)
    (a : Fin r → ℤ) (ha : V.valuation (laurentMonomial x a) = 1) : a = 0 := by
  have hprod : ∏ i, Additive.toMul (g i) ^ a i = 1 :=
    Units.ext (by rw [Units.val_one, ← ha, valuation_laurentMonomial_of hM.valuation_eq])
  have hsum : ∑ i, a i • g i = 0 := by
    apply Additive.toMul.injective
    rw [toMul_sum, toMul_zero]
    simpa only [toMul_zsmul] using hprod
  rcases hp with rfl | hp
  · funext i
    simpa using hM.independent a 0 (by simp [hsum]) i
  · have hli := UnionBase.linearIndependent_of_isIndependentModP hp hM.independent
    rw [Fintype.linearIndependent_iff] at hli
    funext i
    exact hli a hsum i

/-- An element `a` of `L_0 = k[x^{±1}]` times a monomial `x^N` with `N ≥ 0` is a polynomial in `x`. -/
theorem exists_mul_eq_aeval {x : Fin r → K} (hx : ∀ i, x i ≠ 0) {a : K}
    (ha : a ∈ laurentRing k x) :
    ∃ (N : Fin r → ℤ) (P : MvPolynomial (Fin r) k), (∀ i, 0 ≤ N i) ∧
      a * laurentMonomial x N = MvPolynomial.aeval x P := by
  classical
  unfold laurentRing at ha
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨0, MvPolynomial.X i, fun _ => le_rfl, by
        rw [laurentMonomial_zero, mul_one, MvPolynomial.aeval_X]⟩
    · refine ⟨Pi.single i 1, 1, fun j => ?_, ?_⟩
      · rw [Pi.single_apply]
        split_ifs <;> norm_num
      · rw [laurentMonomial_single, inv_mul_cancel₀ (hx i), map_one]
  | algebraMap c =>
    exact ⟨0, MvPolynomial.C c, fun _ => le_rfl, by
      rw [laurentMonomial_zero, mul_one, MvPolynomial.aeval_C]⟩
  | add a b _ _ ha hb =>
    obtain ⟨N₁, P₁, hN₁, h₁⟩ := ha
    obtain ⟨N₂, P₂, hN₂, h₂⟩ := hb
    obtain ⟨M₁, hM₁⟩ := T2FiniteChainM.exists_aeval_eq_mul (k := k) hx 0 N₁ (by simpa using hN₁)
    obtain ⟨M₂, hM₂⟩ := T2FiniteChainM.exists_aeval_eq_mul (k := k) hx 0 N₂ (by simpa using hN₂)
    rw [laurentMonomial_zero, one_mul] at hM₁ hM₂
    refine ⟨N₁ + N₂, P₁ * M₂ + P₂ * M₁, fun i => add_nonneg (hN₁ i) (hN₂ i), ?_⟩
    rw [map_add, map_mul, map_mul, ← h₁, ← h₂, hM₁, hM₂, laurentMonomial_add hx]
    ring
  | mul a b _ _ ha hb =>
    obtain ⟨N₁, P₁, hN₁, h₁⟩ := ha
    obtain ⟨N₂, P₂, hN₂, h₂⟩ := hb
    refine ⟨N₁ + N₂, P₁ * P₂, fun i => add_nonneg (hN₁ i) (hN₂ i), ?_⟩
    rw [map_mul, ← h₁, ← h₂, laurentMonomial_add hx]
    ring

/-- **The leading term of an element of `L_0`** (the level 0 of the proof of Theorem 5.13.10 in the handbook). Let the values of the nonzero elements `x_1, ..., x_r` be linearly independent over `ℤ`, and let `a ≠ 0` lie in `L_0 = k[x^{±1}]`. Then `a = c x^α (1 + F)` with `c ∈ k^×`, where `F` lies in each subalgebra that contains a finite set of monomials `x^d` of value less than 1, and `v(F) < 1`. -/
theorem exists_leadingTerm_of_mem_laurentRing {V : ValuationSubring K} [Algebra k V]
    [IsScalarTower k V K] {x : Fin r → K} (hx : ∀ i, x i ≠ 0)
    (hind : ∀ a : Fin r → ℤ, V.valuation (laurentMonomial x a) = 1 → a = 0) {a : K}
    (ha : a ∈ laurentRing k x) (ha0 : a ≠ 0) :
    ∃ (c : k) (α : Fin r → ℤ) (D : Finset (Fin r → ℤ)) (F : K), c ≠ 0 ∧
      a = algebraMap k K c * laurentMonomial x α * (1 + F) ∧
      (∀ d ∈ D, V.valuation (laurentMonomial x d) < 1) ∧
      (∀ R : Subalgebra k K, (∀ d ∈ D, laurentMonomial x d ∈ R) → F ∈ R) ∧
      V.valuation F < 1 := by
  obtain ⟨N, P, -, hNP⟩ := exists_mul_eq_aeval hx ha
  have hN0 := laurentMonomial_ne_zero hx N
  have hP : P ≠ 0 := by
    rintro rfl
    rw [map_zero] at hNP
    exact mul_ne_zero ha0 hN0 hNP
  obtain ⟨c, α, D, F, hc, hPe, hD, hF, hFv⟩ := MonomialValuation.exists_leadingTerm hx hind hP
  refine ⟨c, α - N, D, F, hc, ?_, hD, hF, hFv⟩
  have h := hNP.trans hPe
  rw [laurentMonomial_sub hx]
  field_simp
  linear_combination h

end Lemmas

/-! ### Full charts -/

section FullChart

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {r : ℕ}

open scoped Classical in
/-- **A full chart of level `n`** (Volume 9, Definition 5.13.9 of the handbook, with (C3)). The subalgebra `A` with the elements `z_1, ..., z_r` and `t` is a chart for `(Z, S)` (`Singularity.T2ChainM.IsChart`), and moreover:

* (C1) `A` is a state with the set `{t, z_1, ..., z_r}`, and `t` is not one of the `z_i`;
* (C3) the value `q(w)` of the polynomial `q = Q_n` is a unit of `A` times a monomial in `z` times `t`.

The handbook asks that `(z, t)` is a regular system of parameters. Here it is only a part of a regular system of parameters. -/
structure IsFullChart (V : ValuationSubring K) (E : IntermediateField k K) (w : K)
    (Γ : Subgroup V.ValueGroupˣ) (q : K[X]) (Z : Finset K[X]) (S : Finset V.ValueGroupˣ)
    (A : Subalgebra k E) (z : Fin r → A) (ζ : Fin r → V.ValueGroupˣ) (t : A) : Prop where
  /-- The conditions (C1), (C2) and (C4) of a chart. -/
  chart : IsChart V E w Γ Z S A z ζ
  /-- (C1) The ring `A` is a state with the set `{t, z_1, ..., z_r}`. -/
  isState : IsState (V.comap (algebraMap E K)) A (insert t (Finset.univ.image z))
  /-- (C1) The element `t` is not one of the `z_i`. -/
  not_mem : t ∉ Finset.univ.image z
  /-- (C3) The value `q(w)` is a unit times a monomial in `z` times `t`. -/
  key : ∃ (u : A) (β : Fin r → ℤ), IsUnit u ∧
    algebraMap E K ((u : E) * (∏ i, (z i : E) ^ β i) * (t : E)) = q.eval w

variable (k) in
/-- **The full charts of level `n`** (Volume 9, Theorem 5.13.10, part 1 of the handbook, with (C3)). For each finite set `Z` of nonzero polynomials over `L_0` of degree less than `deg Q_n` and each finite set `S` of elements of `Γ_n` of value at most 1, there is a full chart of level `n` for `(Z, S)`. -/
def HasFullCharts (V : ValuationSubring K) (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
    (w : K) (Q : ℕ → K[X]) (γ : ℕ → V.ValueGroupˣ) (n : ℕ) : Prop :=
  ∀ (Z : Finset K[X]) (S : Finset V.ValueGroupˣ),
    (∀ f ∈ Z, f ≠ 0 ∧ (∀ i, f.coeff i ∈ laurentRing k x) ∧ f.natDegree < (Q n).natDegree) →
    (∀ s ∈ S, s ∈ chainLevel V g γ n ∧ (s : V.ValueGroup) ≤ 1) →
    ∃ (A : Subalgebra k (IntermediateField.adjoin k (insert w (Set.range x))))
      (z : Fin r → A) (ζ : Fin r → V.ValueGroupˣ) (t : A),
      IsFullChart V (IntermediateField.adjoin k (insert w (Set.range x))) w (chainLevel V g γ n)
        (Q n) Z S A z ζ t

variable (k) in
/-- **The full charts of level `n` with the dimension.** This is `HasFullCharts` with one more condition: the dimension of the ring `A` is `r + 1`. With this condition, the set `{t, z_1, ..., z_r}` is a regular system of parameters, as in Definition 5.13.9 of the handbook. -/
def HasRegularCharts (V : ValuationSubring K) (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
    (w : K) (Q : ℕ → K[X]) (γ : ℕ → V.ValueGroupˣ) (n : ℕ) : Prop :=
  ∀ (Z : Finset K[X]) (S : Finset V.ValueGroupˣ),
    (∀ f ∈ Z, f ≠ 0 ∧ (∀ i, f.coeff i ∈ laurentRing k x) ∧ f.natDegree < (Q n).natDegree) →
    (∀ s ∈ S, s ∈ chainLevel V g γ n ∧ (s : V.ValueGroup) ≤ 1) →
    ∃ (A : Subalgebra k (IntermediateField.adjoin k (insert w (Set.range x))))
      (z : Fin r → A) (ζ : Fin r → V.ValueGroupˣ) (t : A),
      IsFullChart V (IntermediateField.adjoin k (insert w (Set.range x))) w (chainLevel V g γ n)
        (Q n) Z S A z ζ t ∧ ringKrullDim A = (r + 1 : ℕ)

/-- The full charts with the dimension are full charts. -/
theorem HasRegularCharts.hasFullCharts {V : ValuationSubring K} {g : Fin r → Additive V.ValueGroupˣ}
    {x : Fin r → K} {w : K} {Q : ℕ → K[X]} {γ : ℕ → V.ValueGroupˣ} {n : ℕ}
    (h : HasRegularCharts k V g x w Q γ n) : HasFullCharts k V g x w Q γ n := fun Z S hZ hS => by
  obtain ⟨A, z, ζ, t, hc, -⟩ := h Z S hZ hS
  exact ⟨A, z, ζ, t, hc⟩

end FullChart

/-- **The step of the charts** (Volume 9, Theorem 5.13.10, the step from `n` to `n + 1` in the proof, steps (a) to (g)). In the setting of `Singularity.T2ChainM.ChainCharts`, if the full charts of level `n` exist, then the full charts of level `n + 1` exist. The proof in the handbook uses Lemma 5.13.7 (a monomial transform of a regular local ring is regular) with [Mat, Theorems 14.4, 15.1, 17.8, 23.1 and 23.7]. This is a named hypothesis. It holds: `Singularity.T2ChartStep.chartStep_of_monomialTransform` derives it from Lemma 5.13.7, which `Singularity.T2MonomialTransform.monomialTransform` proves. -/
def ChartStep (p r : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
    IsT2Data r k K V → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K) (w : K)
      (Q : ℕ → K[X]) (γ : ℕ → V.ValueGroupˣ), IsMonomialData p V g x →
      AlgebraicIndependent k (fun o : Option (Fin r) => o.elim w x) → IsKeyChain k V g x w Q γ →
      ∀ n, HasFullCharts k V g x w Q γ n → HasFullCharts k V g x w Q γ (n + 1)

/-! ### The level 0 -/

section Zero

variable {p : ℕ} {k K : Type*} [Field k] [Field K] [Algebra k K]
  {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K] {r : ℕ}
  {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K} {w : K} {Q : ℕ → K[X]}
  {γ : ℕ → V.ValueGroupˣ}

/-- **The full charts of level 0 with the dimension** (Volume 9, Theorem 5.13.10, the level 0 of the proof). In Setting C, with monomial data for a number `p` that is `0` or at least 2, and `w, x` algebraically independent over `k`, the full charts of level 0 exist, and the dimension of the ring is `r + 1`. The number `p` need not be the characteristic of `k`: the proof uses only that the values of `x` are linearly independent over `ℤ`. Target T3 uses `p = 0` in the wild case (`Singularity.T3RFChain`).

The proof. Each `f ∈ Z` has degree 0, so it is a nonzero element `c x^α (1 + F)` of `L_0` (`exists_leadingTerm_of_mem_laurentRing`). The lattice lemma gives a basis `z_l = x^{B_l}` of the monomials, with `v(z_l) < 1`, in which the monomials of the `F` and the values of `S` have coordinates in `ℕ`. With `Q_0 = y + b` and `γ_0 < v(x^{a'})`, put `t = (w + b) / x^{a'}`. The ring `A` is the localization of `k[t, z]` at the origin. -/
theorem hasRegularCharts_zero_of (hp : p = 0 ∨ 2 ≤ p) (hM : IsMonomialData p V g x)
    (hind : AlgebraicIndependent k (fun o : Option (Fin r) => o.elim w x))
    (hQ : IsKeyChain k V g x w Q γ) : HasRegularCharts k V g x w Q γ 0 := by
  classical
  intro Z S hZ hS
  -- The values of the `x_i`.
  have hx0 : ∀ i, x i ≠ 0 := fun i h => by
    have := hM.valuation_eq i
    rw [h, map_zero] at this
    exact (Additive.toMul (g i)).ne_zero this.symm
  have hindx : ∀ a : Fin r → ℤ, V.valuation (laurentMonomial x a) = 1 → a = 0 :=
    eq_zero_of_valuation_eq_one hp hM
  have hlevel0 : chainLevel V g γ 0 =
      Subgroup.closure (Set.range fun i => Additive.toMul (g i)) := by
    have h0 : γ '' Set.Iio 0 = ∅ := by
      rw [Set.image_eq_empty]
      ext l
      simp
    rw [chainLevel, h0, Set.union_empty]
  have hexp : ∀ s ∈ chainLevel V g γ 0, ∃ a : Fin r → ℤ,
      V.valuation (laurentMonomial x a) = s := by
    intro s hs
    rw [hlevel0, Subgroup.mem_closure_range_iff_of_fintype] at hs
    obtain ⟨a, rfl⟩ := hs
    exact ⟨a, valuation_laurentMonomial_of hM.valuation_eq a⟩
  have hprodmem : ∀ a : Fin r → ℤ, ∏ i, Additive.toMul (g i) ^ a i ∈ chainLevel V g γ 0 :=
    fun a => by
      rw [hlevel0]
      exact Subgroup.prod_mem _ fun i _ =>
        Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) _
  -- The leading terms of the elements of `Z`.
  have hlead : ∀ f ∈ Z, ∃ (c : k) (α : Fin r → ℤ) (D : Finset (Fin r → ℤ)) (F : K), c ≠ 0 ∧
      f.eval w = algebraMap k K c * laurentMonomial x α * (1 + F) ∧
      (∀ d ∈ D, V.valuation (laurentMonomial x d) < 1) ∧
      (∀ R : Subalgebra k K, (∀ d ∈ D, laurentMonomial x d ∈ R) → F ∈ R) ∧
      V.valuation F < 1 := by
    intro f hf
    obtain ⟨hf0, hfc, hfd⟩ := hZ f hf
    rw [hQ.natDegree_zero, Nat.lt_one_iff] at hfd
    have hfC := eq_C_of_natDegree_eq_zero hfd
    have hfeq : f.eval w = f.coeff 0 := by
      rw [hfC, eval_C, coeff_C_zero]
    have hf00 : f.coeff 0 ≠ 0 := fun h => hf0 (by rw [hfC, h, map_zero])
    rw [hfeq]
    exact exists_leadingTerm_of_mem_laurentRing hx0 hindx (hfc 0) hf00
  choose! cZ αZ DZ FZ hcZ hZeq hDZ hFZ hFZv using hlead
  -- The exponents of the elements of `S`.
  have hSexp : ∀ s ∈ S, ∃ a : Fin r → ℤ, V.valuation (laurentMonomial x a) = s :=
    fun s hs => hexp s (hS s hs).1
  choose! aS haS using hSexp
  -- The lattice.
  set Eset : Finset (Fin r → ℤ) := Z.biUnion DZ ∪ S.image aS with hEset
  have hDE : ∀ f ∈ Z, ∀ d ∈ DZ f, d ∈ Eset := fun f hf d hd =>
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨f, hf, hd⟩)
  have hSE : ∀ s ∈ S, aS s ∈ Eset := fun s hs =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)
  have hEv : ∀ a ∈ Eset, V.valuation (laurentMonomial x a) ≤ 1 := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨f, hf, hd⟩ := Finset.mem_biUnion.mp ha
      exact (hDZ f hf a hd).le
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
      rw [haS s hs]
      exact (hS s hs).2
  obtain ⟨B, C, hBC, hCB, hBv, hEC⟩ := MonomialChart.exists_chart hx0 hindx Eset hEv
  set ζ : Fin r → V.ValueGroupˣ := fun l => ∏ i, Additive.toMul (g i) ^ B l i with hζ
  have hvalu : ∀ l, V.valuation (laurentMonomial x (B l)) = ζ l := fun l =>
    valuation_laurentMonomial_of hM.valuation_eq (B l)
  -- A monomial `x^{a'}` of value larger than `γ_0`.
  obtain ⟨a', ha'⟩ : ∃ a' : Fin r → ℤ,
      (γ 0 : V.ValueGroup) < V.valuation (laurentMonomial x a') := by
    by_cases hlt : (γ 0 : V.ValueGroup) < 1
    · exact ⟨0, by rwa [laurentMonomial_zero, map_one]⟩
    push Not at hlt
    have hmem1 : γ 0 ∈ chainLevel V g γ 1 := Subgroup.subset_closure
      (Set.mem_union_right _ ⟨0, Set.mem_Iio.mpr Nat.zero_lt_one, rfl⟩)
    obtain ⟨m, hm0, -, hm⟩ :=
      Subgroup.exists_pow_mem_of_relIndex_ne_zero (hQ.relIndex_ne_zero 0) hmem1
    obtain ⟨a', ha'⟩ := hexp _ (Subgroup.mem_inf.mp hm).1
    refine ⟨a', ?_⟩
    rw [ha', Units.val_pow_eq_pow_val]
    have hpow : ∀ n : ℕ, (1 : V.ValueGroup) ≤ (γ 0 : V.ValueGroup) ^ n := by
      intro n
      induction n with
      | zero => rw [pow_zero]
      | succ n ih =>
        rw [pow_succ]
        exact one_le_mul ih hlt
    have hle : (γ 0 : V.ValueGroup) ≤ (γ 0 : V.ValueGroup) ^ m := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [pow_succ]
      exact le_mul_of_one_le_left' (hpow m')
    refine lt_of_le_of_ne hle fun heq => hQ.not_mem 0 ?_
    have h1 : γ 0 ^ m = γ 0 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact heq.symm)
    rw [← h1]
    exact (Subgroup.mem_inf.mp hm).1
  -- The first polynomial `Q_0 = y + b`.
  set b := (Q 0).coeff 0 with hb
  have hQ0 : (Q 0).eval w = w + b := by
    rw [(hQ.monic 0).eq_X_add_C hQ.natDegree_zero, eval_add, eval_X, eval_C]
  -- The field `E` and its generators.
  set E := IntermediateField.adjoin k (insert w (Set.range x)) with hE
  set VE := V.comap (algebraMap E K) with hVE
  set wE : E := ⟨w, IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)⟩ with hwEdef
  set xE : Fin r → E := fun i =>
    ⟨x i, IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩ with hxEdef
  set sE : Option (Fin r) → E := fun o => o.elim wE xE with hsEdef
  have hsE : (fun o => E.val (sE o)) = (fun o : Option (Fin r) => o.elim w x) :=
    funext fun o => by cases o <;> rfl
  have hcoeLM : ∀ d, algebraMap E K (laurentMonomial xE d) = laurentMonomial x d := fun d =>
    T1DescentAssembly.map_laurentMonomial (algebraMap E K) xE d
  have hxE0 : ∀ i, xE i ≠ 0 := fun i h => hx0 i (congrArg Subtype.val h)
  have hvE1 : ∀ t : E, VE.valuation t = 1 ↔ V.valuation (algebraMap E K t) = 1 := fun t =>
    valuation_comap_eq_one_iff V (algebraMap E K) t
  have hvElt : ∀ t : E, VE.valuation t < 1 ↔ V.valuation (algebraMap E K t) < 1 := fun t =>
    valuation_comap_lt_one_iff V (algebraMap E K) t
  have hkE : ∀ c : k, algebraMap k E c ∈ VE := fun c => by
    rw [hVE, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply k V K]
    exact (algebraMap k V c).2
  have hsEind : AlgebraicIndependent k sE := by
    refine AlgebraicIndependent.of_comp E.val ?_
    convert hind using 1
    exact hsE
  have hbE : b ∈ E := by
    have hle : laurentRing k x ≤ E.toSubalgebra := Algebra.adjoin_le (by
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
      · show (x i)⁻¹ ∈ E
        exact inv_mem (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
    exact hle (hQ.coeff_mem 0 0)
  set bE : E := ⟨b, hbE⟩ with hbEdef
  -- The generators `t` and `z` of the state.
  have hm0E : laurentMonomial xE a' ≠ 0 := laurentMonomial_ne_zero hxE0 a'
  have hm0 : laurentMonomial x a' ≠ 0 := laurentMonomial_ne_zero hx0 a'
  set tE : E := (wE + bE) / laurentMonomial xE a' with htE
  have hcoeT : algebraMap E K tE = (Q 0).eval w / laurentMonomial x a' := by
    rw [htE, map_div₀, map_add, hcoeLM, hQ0]
    rfl
  have hvT : V.valuation (algebraMap E K tE) < 1 := by
    rw [hcoeT, map_div₀, hQ.valuation_eq 0,
      div_lt_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hm0))]
    exact ha'
  set uE : Fin r → E := fun l => laurentMonomial xE (B l) with huE
  set y : Option (Fin r) → E := fun o => o.elim tE uE with hydef
  have hylt : ∀ o, VE.valuation (y o) < 1 := by
    rintro (_ | l)
    · exact (hvElt _).mpr hvT
    · refine (hvElt _).mpr ?_
      change V.valuation (algebraMap E K (laurentMonomial xE (B l))) < 1
      rw [hcoeLM]
      exact hBv l
  -- The generators `t` and `z` generate `E`.
  set L := IntermediateField.adjoin k (Set.range y) with hL
  have hxL : ∀ i, xE i ∈ L := fun i => by
    rw [← MonomialChart.laurentMonomial_chart hxE0 hCB i]
    exact T2FiniteChainM.laurentMonomial_mem
      (fun l => IntermediateField.subset_adjoin k (Set.range y) ⟨some l, rfl⟩) _
  have hbL : bE ∈ L := by
    have hle : laurentRing k x ≤ (L.map E.val).toSubalgebra := Algebra.adjoin_le (by
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · show x i ∈ L.map E.val
        rw [IntermediateField.mem_map]
        exact ⟨xE i, hxL i, rfl⟩
      · show (x i)⁻¹ ∈ L.map E.val
        refine inv_mem ?_
        rw [IntermediateField.mem_map]
        exact ⟨xE i, hxL i, rfl⟩)
    have hbmap : b ∈ L.map E.val := hle (hQ.coeff_mem 0 0)
    rw [IntermediateField.mem_map] at hbmap
    obtain ⟨b', hb', heq⟩ := hbmap
    rwa [show b' = bE from Subtype.ext heq] at hb'
  have hwL : wE ∈ L := by
    have h4 : wE = y none * laurentMonomial xE a' - bE := by
      change wE = (wE + bE) / laurentMonomial xE a' * laurentMonomial xE a' - bE
      rw [div_mul_cancel₀ _ hm0E, add_sub_cancel_right]
    rw [h4]
    exact sub_mem (mul_mem (IntermediateField.subset_adjoin k _ ⟨none, rfl⟩)
      (T2FiniteChainM.laurentMonomial_mem hxL _)) hbL
  have htop : L = ⊤ := by
    rw [eq_top_iff]
    rintro t -
    have h4 : IntermediateField.adjoin k (insert w (Set.range x)) ≤ L.map E.val := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ (rfl | ⟨i, rfl⟩)
      · rw [SetLike.mem_coe, IntermediateField.mem_map]
        exact ⟨wE, hwL, rfl⟩
      · rw [SetLike.mem_coe, IntermediateField.mem_map]
        exact ⟨xE i, hxL i, rfl⟩
    have h5 := h4 t.2
    rw [IntermediateField.mem_map] at h5
    obtain ⟨t', ht', heq⟩ := h5
    rwa [show t' = t from Subtype.ext heq] at ht'
  have hinj := T2FiniteChainM.injective_aeval_of_adjoin_eq_top hsEind htop
  -- The state.
  obtain ⟨A, D, hA, hadjA, -, hD, hdim⟩ :=
    T2FiniteChainM.exists_isState_of_injective (V := VE) hkE hinj hylt htop
  rw [Fintype.card_option, Fintype.card_fin] at hdim
  have hyA : ∀ o, y o ∈ A := fun o => hadjA _ (Algebra.subset_adjoin ⟨o, rfl⟩)
  set zA : Fin r → A := fun l => ⟨uE l, hyA (some l)⟩ with hzAdef
  set tA : A := ⟨tE, hyA none⟩ with htAdef
  have hDeq : insert tA (Finset.univ.image zA) = D := by
    ext d
    rw [Finset.mem_insert, Finset.mem_image, hD]
    constructor
    · rintro (rfl | ⟨l, -, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some l, rfl⟩
    · rintro ⟨o, ho⟩
      cases o with
      | none => exact Or.inl (Subtype.ext ho)
      | some l => exact Or.inr ⟨l, Finset.mem_univ _, (Subtype.ext ho).symm⟩
  have hAfull : IsState VE A (insert tA (Finset.univ.image zA)) := hDeq ▸ hA
  have hmapmem : ∀ t : E, algebraMap E K t ∈ A.map E.val ↔ t ∈ A := fun t => by
    rw [Subalgebra.mem_map]
    constructor
    · rintro ⟨t', ht', heq⟩
      rwa [show t' = t from Subtype.ext heq] at ht'
    · exact fun ht => ⟨t, ht, rfl⟩
  have hmonA : ∀ d : Fin r → ℤ, (∀ l, 0 ≤ (d ᵥ* C) l) → laurentMonomial xE d ∈ A :=
    fun d hd => hadjA _ (Algebra.adjoin_mono (by rintro _ ⟨l, rfl⟩; exact ⟨some l, rfl⟩)
      (MonomialChart.laurentMonomial_mem_chartAlgebra hxE0 hCB hd))
  have hprodK : ∀ n : Fin r → ℤ,
      algebraMap E K (∏ l, ((zA l : A) : E) ^ n l) = laurentMonomial x (n ᵥ* B) := by
    intro n
    rw [laurentMonomial_vecMul hx0, laurentMonomial, map_prod]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [map_zpow₀]
    exact congrArg (· ^ n l) (hcoeLM (B l))
  have hCBv : ∀ a : Fin r → ℤ, (a ᵥ* C) ᵥ* B = a := fun a => by
    rw [Matrix.vecMul_vecMul, hCB, Matrix.vecMul_one]
  -- (C2) The values of `z`.
  have hval : ∀ l, V.valuation (((zA l : A) : E) : K) = ζ l := fun l => by
    change V.valuation (algebraMap E K (laurentMonomial xE (B l))) = _
    rw [hcoeLM]
    exact hvalu l
  have hclos : Subgroup.closure (Set.range ζ) = chainLevel V g γ 0 := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro _ ⟨l, rfl⟩
      exact hprodmem (B l)
    · rw [hlevel0, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      have h1 : Additive.toMul (g i) = ∏ l, ζ l ^ C i l := by
        apply Units.ext
        rw [← valuation_laurentMonomial_of hvalu (C i),
          MonomialChart.laurentMonomial_chart hx0 hCB i, hM.valuation_eq i]
      change Additive.toMul (g i) ∈ Subgroup.closure (Set.range ζ)
      rw [h1]
      exact Subgroup.prod_mem _ fun l _ =>
        Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self l)) _
  have hindep : ∀ b : Fin r → ℤ, ∏ l, ζ l ^ b l = 1 → b = 0 := by
    intro b hb
    refine MonomialChart.independent_chart hx0 hindx hBC b ?_
    rw [valuation_laurentMonomial_of hvalu b, hb, Units.val_one]
  -- (C4) The elements of `Z`.
  have hmono : ∀ f ∈ Z, ∃ (u : A) (b : Fin r → ℤ), IsUnit u ∧
      algebraMap E K ((u : E) * ∏ l, ((zA l : A) : E) ^ b l) = f.eval w := by
    intro f hf
    have hR1 : ∀ d ∈ DZ f, laurentMonomial x d ∈ A.map E.val := fun d hd => by
      rw [← hcoeLM, hmapmem]
      exact hmonA d (hEC d (hDE f hf d hd))
    obtain ⟨F', hF'A, hF'eq⟩ := Subalgebra.mem_map.mp (hFZ f hf _ hR1)
    have hF'K : algebraMap E K F' = FZ f := hF'eq
    have huA : algebraMap k E (cZ f) * (1 + F') ∈ A :=
      A.mul_mem (A.algebraMap_mem _) (A.add_mem A.one_mem hF'A)
    have huK : algebraMap E K (algebraMap k E (cZ f) * (1 + F')) =
        algebraMap k K (cZ f) * (1 + FZ f) := by
      rw [map_mul, ← IsScalarTower.algebraMap_apply, map_add, map_one, hF'K]
    have hu1 : VE.valuation (algebraMap k E (cZ f) * (1 + F')) = 1 := by
      rw [hvE1, huK, map_mul, MonomialValuation.valuation_algebraMap_eq_one (hcZ f hf), one_mul,
        Valuation.map_one_add_of_lt _ (hFZv f hf)]
    refine ⟨⟨_, huA⟩, αZ f ᵥ* C, hAfull.isUnit_of_valuation_eq_one hu1, ?_⟩
    rw [map_mul, hprodK, hCBv, hZeq f hf]
    change algebraMap E K (algebraMap k E (cZ f) * (1 + F')) * _ = _
    rw [huK]
    ring
  -- (C4) The elements of `S`.
  have hnonneg : ∀ s ∈ S, ∃ c : Fin r → ℕ, s = ∏ l, ζ l ^ c l := by
    intro s hs
    have hnn := hEC _ (hSE s hs)
    refine ⟨fun l => ((aS s ᵥ* C) l).toNat, Units.ext ?_⟩
    have h1 : ∏ l, ζ l ^ ((aS s ᵥ* C) l).toNat = ∏ l, ζ l ^ (aS s ᵥ* C) l :=
      Finset.prod_congr rfl fun l _ => by rw [← zpow_natCast, Int.toNat_of_nonneg (hnn l)]
    change (s : V.ValueGroup) = ((∏ l, ζ l ^ ((aS s ᵥ* C) l).toNat : V.ValueGroupˣ) : V.ValueGroup)
    rw [h1, ← valuation_laurentMonomial_of hvalu, ← laurentMonomial_vecMul hx0, hCBv, haS s hs]
  -- (C3) The first polynomial.
  have hkey : ∃ (u : A) (β : Fin r → ℤ), IsUnit u ∧
      algebraMap E K ((u : E) * (∏ l, ((zA l : A) : E) ^ β l) * (tA : E)) = (Q 0).eval w := by
    refine ⟨1, a' ᵥ* C, isUnit_one, ?_⟩
    rw [OneMemClass.coe_one, one_mul, map_mul, hprodK, hCBv]
    change _ * algebraMap E K tE = _
    rw [hcoeT]
    field_simp
  -- The parameter `t` is not one of the `z_l`.
  have hnot : tA ∉ Finset.univ.image zA := by
    rw [Finset.mem_image]
    rintro ⟨l, -, hl⟩
    have h2 : uE l = tE := congrArg Subtype.val hl
    apply hQ.not_mem 0
    have h3 : γ 0 = ζ l * ∏ i, Additive.toMul (g i) ^ a' i := by
      apply Units.ext
      have h5 := congrArg V.valuation hcoeT
      rw [← h2, show algebraMap E K (uE l) = laurentMonomial x (B l) from hcoeLM (B l), hvalu,
        map_div₀, hQ.valuation_eq 0, valuation_laurentMonomial_of hM.valuation_eq a'] at h5
      rw [Units.val_mul, h5, div_mul_cancel₀ _ (Units.ne_zero _)]
    rw [h3]
    refine mul_mem ?_ (hprodmem a')
    rw [← hclos]
    exact Subgroup.subset_closure ⟨l, rfl⟩
  exact ⟨A, zA, ζ, tA, ⟨⟨isState_of_subset hAfull (Finset.subset_insert _ _), hval, hclos, hindep,
    hmono, hnonneg⟩, hAfull, hnot, hkey⟩, hdim⟩

/-- **The full charts of level 0 with the dimension, for `CharP k p`** (Volume 9, Theorem 5.13.10, the level 0 of the proof). This is `hasRegularCharts_zero_of` with the characteristic `p` of `k`, which is `0` or a prime. -/
theorem hasRegularCharts_zero [CharP k p] (hM : IsMonomialData p V g x)
    (hind : AlgebraicIndependent k (fun o : Option (Fin r) => o.elim w x))
    (hQ : IsKeyChain k V g x w Q γ) : HasRegularCharts k V g x w Q γ 0 :=
  hasRegularCharts_zero_of ((CharP.char_is_prime_or_zero k p).symm.imp_right Nat.Prime.two_le) hM
    hind hQ

/-- **The full charts of level 0** (Volume 9, Theorem 5.13.10, the level 0 of the proof). In Setting C, with monomial data and `w, x` algebraically independent over `k`, the full charts of level 0 exist (`hasRegularCharts_zero`). -/
theorem hasFullCharts_zero [CharP k p] (hM : IsMonomialData p V g x)
    (hind : AlgebraicIndependent k (fun o : Option (Fin r) => o.elim w x))
    (hQ : IsKeyChain k V g x w Q γ) : HasFullCharts k V g x w Q γ 0 :=
  (hasRegularCharts_zero hM hind hQ).hasFullCharts

end Zero

/-! ### The induction -/

section Induction

/-- **The charts from the step** (Volume 9, Theorem 5.13.10, part 1 of the handbook, by induction on the level). The level 0 (`hasFullCharts_zero`) and the named hypothesis `ChartStep` give the full charts at each level, and so the hypothesis `Singularity.T2ChainM.ChainCharts`. -/
theorem chainCharts_of_chartStep {p r : ℕ} (h : ChartStep.{u} p r) : ChainCharts.{u} p r := by
  intro k K _ _ _ _ _ V _ _ hdata g x w Q γ hM hind hQ n Z S hZ hS
  have hall : ∀ n, HasFullCharts k V g x w Q γ n := by
    intro n
    induction n with
    | zero => exact hasFullCharts_zero hM hind hQ
    | succ n ih => exact h k K V hdata g x w Q γ hM hind hQ n ih
  obtain ⟨A, z, ζ, t, hc⟩ := hall n Z S hZ hS
  exact ⟨A, z, ζ, hc.chart⟩

/-- **Hypothesis B12 of Target T2 from the step of the charts** (Volume 9, Lemma 5.5.6, Theorem 5.13.10 and Theorem 5.13.11 of the handbook). The named hypothesis `ChartStep` gives `Singularity.T2Assembly.ChainM p r`. The chain comes from `Singularity.T2KeyChain.keyChain_holds`. -/
theorem chainM_of_chartStep {p r : ℕ} (h : ChartStep.{u} p r) : ChainM.{u} p r :=
  T2KeyChain.chainM_of_chainCharts (chainCharts_of_chartStep h)

end Induction

end T2ChainCharts

end Singularity
