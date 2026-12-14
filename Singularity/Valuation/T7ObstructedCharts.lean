/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7UnobstructedStep

/-!
# Charts for the obstructed step (Target T7)

This module is part of the Lean work on Target T7 of the milestone S14 (issue #685, Level 7, box B7, case D of the step). It formalizes the chart of a full monomial of Volume 9, Section 11.35 of the handbook ("Charts for the obstructed step"). The module `Singularity.Valuation.T7UnobstructedStep` reduces the form M of Target T7 to the obstructed steps (`Singularity.PropertyMObstructedStep`). This module shows that a step is unobstructed as soon as the field `K ^ p (a)` contains a unit times a monomial in a regular system of parameters, with an exponent that is not in `p ℤ ^ (m + 1)`.

The setting is the setting of `Singularity.PropertyMPthRootStep`: `k` is an algebraically closed field of characteristic `p`, `K` has transcendence degree `m + 1` over `k`, and `V` is a valuation of `K/k` with residue field `k` and rational rank `m`. A regular local ring of `K` along `V` is the ring of a state `(A₁, D)` (`Singularity.IsState`). Its regular system of parameters is `η : Option (Fin m) → A₁`, and the values of `η_1, ..., η_m` are linearly independent. So the values of `η` span a space of dimension `m`, as in Lemma 11.35.2 of the handbook, with the order of the parameters fixed.

## Main definitions

* `Singularity.T7ObstructedCharts.IsFullMonomial p A y g`: the element `g` is `u y ^ c` with a unit `u` of `A` and an exponent `c ∈ ℤ ^ ι \ p ℤ ^ ι`.

## Main results

* `Singularity.T7ObstructedCharts.exists_chart_of_isFullMonomial`: **Lemma 11.35.2**, the chart of a full monomial. Let `g = u η ^ c` with `c ∉ p ℤ ^ (m + 1)`. There is a good ring `A' ⊇ A₁` with parameters `(x', ζ - c_ζ)`, and `g = u ζ ^ {c'} x' ^ e`. If `e ∉ p ℤ ^ m`, then `g` is of type M on `A'`. If `e ∈ p ℤ ^ m`, then `p ∤ c'`, and `g₁ = g / x' ^ e - u(0) c_ζ ^ {c'}` is the last parameter of a good structure `(x', g₁)` on `A'`, so `g₁` is of type T.
* `Singularity.T7ObstructedCharts.isUnobstructedStep_of_isFullMonomial` and `Singularity.T7ObstructedCharts.isUnobstructedStep_of_isGoodRing_of_isFullMonomial`: if `K ^ p (a)` contains an element `g` that is not a `p`-th power and is a full monomial on a regular local ring along `V` (or on a good ring, in all its parameters `(x, t)`), then the step is unobstructed.
* `Singularity.T7ObstructedCharts.hasPropertyM_of_isFullMonomial`: in this case `L = K(a ^ {1/p})` has the property M (Theorem 11.29.6).
* `Singularity.T7ObstructedCharts.isUnobstructedStep_iff_exists_isFullMonomial`: a step is unobstructed if and only if some good ring with parameters `(x, t)` has a full monomial in `x, t` that lies in `K ^ p (a) \ K ^ p`. So the types M and T of Definition 11.29.2 can be replaced by one condition on monomials in all the `m + 1` parameters.
* `Singularity.T7ObstructedCharts.not_isFullMonomial_of_not_isUnobstructedStep`: in an obstructed step, no element of `K ^ p (a) \ K ^ p` is a full monomial on a regular local ring along `V` whose first `m` parameters have independent values.

## The proof

The chart. The values `τ` of `η` span a group of rank `m`, so a power `τ_0 ^ n` with `n ≠ 0` lies in the group of the other values (`exists_zpow_mem_closure`). The lattice of `Singularity.T2ChartStep.exists_lattice` gives exponents `W_q` and `ρ`, and the monomial transform `Singularity.T2MonomialTransform.monomialTransform` gives the ring `A'` with the parameters `x'_q = η ^ {W_q}` and `ζ - c_ζ` with `ζ = η ^ ρ`. The kernel of `a ↦ v(η ^ a)` is `ℤ ρ`. So `c = e W + c' ρ` with `e = cf(c)`, and `η ^ c = x' ^ e ζ ^ {c'}`. If `e ∈ p ℤ ^ m` and `p ∣ c'`, then `c ∈ p ℤ ^ (m + 1)`, which is false.

Part 2. Each nonunit of `A₁` lies in the ideal `(x')` of `A'` (the last property of the monomial transform). So `g₁ = (u - u(0)) ζ ^ {c'} + u(0) (ζ ^ {c'} - c_ζ ^ {c'})` is `X + w (ζ - c_ζ)` with `X ∈ (x')` and a unit `w`: the residue of `(ζ ^ {c'} - c_ζ ^ {c'}) / (ζ - c_ζ)` is `c' c_ζ ^ {c' - 1} ≠ 0`, as `p ∤ c'` (`exists_isUnit_zpow_sub`, Exercise 1 of Section 11.35). So `(x', g₁)` generates the maximal ideal, and it has `m + 1 = dim A'` elements. So it is a regular system of parameters.

The generator. If `e = p e₂`, then `x' ^ e = (x' ^ {e₂}) ^ p`, and the constant is a `p`-th power, because `k` is perfect. So `g₁ ∈ K ^ p (a)`, and `g₁` is not a `p`-th power, because `g` is not one (`memPthAdjoin_div_pow_sub_pow` and `not_pow_div_pow_sub_pow`).

## What is not proved

* The Lean statements assume that `g` is not a `p`-th power. The handbook proves this from `c ∉ p ℤ ^ (m + 1)` by the order of `g` along a prime `y_j` of the factorial ring `R₀`. Lean does not have the factoriality of regular local rings, so this step is not in Lean.
* The lemma assumes that the first `m` parameters have independent values. The handbook asks only that the values of all `m + 1` parameters span a space of dimension `m`. The two forms differ by an order of the parameters.
* Definition 11.35.1 (spread systems), Theorem 11.35.3, Corollary 11.35.4, Theorem 11.35.6, Corollary 11.35.7, Proposition 11.35.8 and the examples of Section 11.35 are not in Lean. They use Temkin's first integrals (Theorem 4.4.16) on a regular local ring and the module of differentials, and Theorem 11.35.6 also uses the monomial Jacobian statement in dimension two (Theorem 11.11.9). Proposition 11.33.8 uses the claim Corollary 6.10.17 and first order conditions on differentials. These are not in Lean.
* By `isUnobstructedStep_iff_exists_isFullMonomial`, the statement "each obstructed step keeps the property M" is the same as the statement for the steps with no full monomial in `K ^ p (a) \ K ^ p` on a good ring. So this module adds no new named statement. The statement `Singularity.PropertyMObstructedStep` (Problem 11.29.17, Problem 11.35.11) is solved by Theorem 7.14.1, part 1, with Theorem 5.1.1 for the tame fields, and proved in Lean as `Singularity.T7OpenProblems.propertyMObstructedStep_holds`.

## References

* The handbook, Volume 9, Section 11.35 (Lemma 11.35.2 and Exercise 1), Section 11.29 (Definition 11.29.2, Lemma 11.29.5 and Theorem 11.29.6) and Section 3.50 (Lemma 3.50.6, Step 5).
-/

open IsLocalRing

open scoped Matrix

universe u

namespace Singularity

namespace T7ObstructedCharts

open T2MonomialTransform T2ChartStep T7RamifiedStep T7UnobstructedStep T7GoodRing

/-! ### Full monomials -/

section Defs

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **A full monomial** (Volume 9, Lemma 11.35.2 of the handbook). The element `g` is `u y ^ c` with a unit `u` of `A` and an exponent `c ∈ ℤ ^ ι` that is not in `p ℤ ^ ι`. For a good ring with parameters `(x, t)` the family `y` is `(x, t)`, and an element of type M is a full monomial with the exponent `0` at `t`. -/
def IsFullMonomial (p : ℕ) (A : Subalgebra k K) {ι : Type*} [Fintype ι] (y : ι → A) (g : K) :
    Prop :=
  ∃ u : A, IsUnit u ∧ ∃ c : ι → ℤ, (¬ ∀ i, (p : ℤ) ∣ c i) ∧
    g = (u : K) * laurentMonomial (fun i => (y i : K)) c

end Defs

/-! ### The line after a division by a `p`-th power -/

section Line

variable {K : Type*} [Field K]

/-- The field `K ^ p (a)` is stable under the division by a `p`-th power and the subtraction of a `p`-th power. -/
theorem memPthAdjoin_div_pow_sub_pow {p : ℕ} [ExpChar K p] (hp : 0 < p) {a g : K}
    (hg : MemPthAdjoin p a g) (M κ : K) : MemPthAdjoin p a (g / M ^ p - κ ^ p) := by
  classical
  obtain ⟨c, rfl⟩ := hg
  refine ⟨fun i => c i / M - if i = 0 then κ else 0, ?_⟩
  have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr hp
  have h1 : ∀ i ∈ Finset.range p, (c i / M - if i = 0 then κ else 0) ^ p * a ^ i =
      c i ^ p * a ^ i / M ^ p - if i = 0 then κ ^ p else 0 := by
    intro i _
    rw [sub_pow_expChar, div_pow]
    split_ifs with hi
    · rw [hi, pow_zero, mul_one, mul_one]
    · rw [zero_pow hp.ne', sub_zero, sub_zero, div_mul_eq_mul_div]
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_ite_eq' (Finset.range p) 0,
    Finset.sum_div]
  simp only [h0, ↓reduceIte]

/-- If `g` is not a `p`-th power, then `g / M ^ p - κ ^ p` is not a `p`-th power. -/
theorem not_pow_div_pow_sub_pow {p : ℕ} [ExpChar K p] {g M : K} (hM : M ≠ 0)
    (hg : ∀ b : K, b ^ p ≠ g) (κ : K) : ∀ b : K, b ^ p ≠ g / M ^ p - κ ^ p := by
  intro b hb
  apply hg (M * (b + κ))
  rw [mul_pow, add_pow_expChar, hb, sub_add_cancel, mul_div_cancel₀ _ (pow_ne_zero p hM)]

end Line

/-! ### The first order term of a power of a unit -/

section Residue

variable {k R : Type*} [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]

/-- Let `x ≡ c` modulo the maximal ideal, with `c ∈ k ^ ×`, and let `p ∤ n` in characteristic `p`. Then `x ^ n - c ^ n = (x - c) h` with a unit `h`. The residue of `h` is `n c ^ {n - 1}`. -/
theorem exists_isUnit_pow_sub {p : ℕ} [CharP k p] {x : R} {c : k} (hc : c ≠ 0)
    (hx : x - algebraMap k R c ∈ maximalIdeal R) {n : ℕ} (hn : ¬ p ∣ n) :
    ∃ h : R, IsUnit h ∧ x ^ n - algebraMap k R c ^ n = (x - algebraMap k R c) * h := by
  refine ⟨∑ i ∈ Finset.range n, x ^ i * algebraMap k R c ^ (n - 1 - i), ?_, ?_⟩
  · rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    have hxr : residue R x = residue R (algebraMap k R c) := by
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
      exact hx
    have hsum : ∑ i ∈ Finset.range n, residue R x ^ i * residue R (algebraMap k R c) ^ (n - 1 - i)
        = ∑ _i ∈ Finset.range n, residue R (algebraMap k R c) ^ (n - 1) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hxr, ← pow_add]
      congr 1
      have := Finset.mem_range.mp hi
      omega
    rw [map_sum]
    simp only [map_mul, map_pow]
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hnk : ((n : k)) ≠ 0 := by rwa [Ne, CharP.cast_eq_zero_iff k p]
    have h1 : (n : ResidueField R) = residue R (algebraMap k R (n : k)) := by
      rw [map_natCast, map_natCast]
    have hu : ∀ d : k, d ≠ 0 → residue R (algebraMap k R d) ≠ 0 := fun d hd =>
      (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr ((isUnit_iff_ne_zero.mpr hd).map _)
    rw [h1]
    exact mul_ne_zero (hu _ hnk) (pow_ne_zero _ (hu c hc))
  · rw [← geom_sum₂_mul, mul_comm]

/-- **Exercise 1 of Section 11.35.** Let `S` be a unit with `S ≡ c` modulo the maximal ideal, with `c ∈ k ^ ×`, and let `θ ∈ ℤ` with `p ∤ θ` in characteristic `p`. Then `S ^ θ - c ^ θ = (S - c) h` with a unit `h`. -/
theorem exists_isUnit_zpow_sub {p : ℕ} [CharP k p] (S : Rˣ) {c : k} (hc : c ≠ 0)
    (hS : (S : R) - algebraMap k R c ∈ maximalIdeal R) {θ : ℤ} (hθ : ¬ (p : ℤ) ∣ θ) :
    ∃ h : R, IsUnit h ∧
      ((S ^ θ : Rˣ) : R) - algebraMap k R (c ^ θ) = ((S : R) - algebraMap k R c) * h := by
  rcases Int.eq_nat_or_neg θ with ⟨n, rfl | rfl⟩
  · have hn : ¬ p ∣ n := fun h => hθ (Int.natCast_dvd_natCast.mpr h)
    obtain ⟨h, hh, he⟩ := exists_isUnit_pow_sub hc hS hn
    refine ⟨h, hh, ?_⟩
    rw [zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, map_pow]
    exact he
  · have hn : ¬ p ∣ n := fun h => hθ (by rw [Int.dvd_neg]; exact Int.natCast_dvd_natCast.mpr h)
    have h1 : ((S⁻¹ : Rˣ) : R) * S = 1 := S.inv_mul
    have h2 : algebraMap k R c⁻¹ * algebraMap k R c = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]
    have hid : ((S⁻¹ : Rˣ) : R) - algebraMap k R c⁻¹ =
        -(((S⁻¹ : Rˣ) : R) * algebraMap k R c⁻¹) * ((S : R) - algebraMap k R c) := by
      linear_combination (algebraMap k R c⁻¹) * h1 - ((S⁻¹ : Rˣ) : R) * h2
    have hS' : ((S⁻¹ : Rˣ) : R) - algebraMap k R c⁻¹ ∈ maximalIdeal R := by
      rw [hid]
      exact Ideal.mul_mem_left _ _ hS
    obtain ⟨h, hh, he⟩ := exists_isUnit_pow_sub (inv_ne_zero hc) hS' hn
    refine ⟨-(((S⁻¹ : Rˣ) : R) * algebraMap k R c⁻¹) * h, ?_, ?_⟩
    · refine IsUnit.mul ?_ hh
      refine IsUnit.neg (IsUnit.mul (Units.isUnit _) ?_)
      exact (isUnit_iff_ne_zero.mpr (inv_ne_zero hc)).map _
    · rw [zpow_neg, zpow_natCast, ← inv_pow, zpow_neg, zpow_natCast, ← inv_pow,
        Units.val_pow_eq_pow_val, map_pow, he, hid]
      ring

end Residue

/-! ### The chart of a full monomial -/

section Chart

/-- Let `V` have rational rank `m`, and let `τ_1, ..., τ_m` be independent values. Then a power `τ_0 ^ n` with `n ≠ 0` lies in the group generated by `τ_1, ..., τ_m`. -/
theorem exists_zpow_mem_closure {K : Type*} [Field K] {V : ValuationSubring K} {m : ℕ}
    (hr : rationalRank V = m) (τ : Option (Fin m) → V.ValueGroupˣ)
    (hind : ∀ b : Fin m → ℤ, ∏ i, τ (some i) ^ b i = 1 → b = 0) :
    ∃ n : ℤ, n ≠ 0 ∧ τ none ^ n ∈ Subgroup.closure (Set.range fun i => τ (some i)) := by
  have hnot : ¬ LinearIndependent ℤ (fun o => Additive.ofMul (τ o)) := by
    intro hw
    have h1 := hw.cardinal_lift_le_rank
    rw [← rationalRank_eq_rank_int, hr] at h1
    simp only [Cardinal.mk_option, Cardinal.mk_fin, Cardinal.lift_add, Cardinal.lift_natCast,
      Cardinal.lift_one] at h1
    norm_cast at h1
    omega
  obtain ⟨g, hg, o, ho⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have hprod : ∏ o, τ o ^ g o = 1 := by
    apply Additive.ofMul.injective
    simpa [ofMul_prod, ofMul_zpow] using hg
  rw [Fintype.prod_option] at hprod
  have hn : g none ≠ 0 := by
    intro h0
    rw [h0, zpow_zero, one_mul] at hprod
    have h2 := hind (fun i => g (some i)) hprod
    rcases o with _ | i
    · exact ho h0
    · exact ho (congrFun h2 i)
  refine ⟨g none, hn, ?_⟩
  rw [eq_inv_of_mul_eq_one_left hprod]
  exact inv_mem (Subgroup.prod_mem _ fun i _ =>
    Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) _)

open scoped Classical in
set_option maxHeartbeats 3200000 in
/-- **The chart of a full monomial** (Volume 9, Lemma 11.35.2 of the handbook). Let `k` be algebraically closed of characteristic `p`, let `K` have transcendence degree `m + 1` over `k`, and let `V` have residue field `k` and rational rank `m`. Let `A₁` be a regular local ring of `K` along `V` with the regular system of parameters `η`, where the values of `η_1, ..., η_m` are independent. Let `g = u η ^ c` with a unit `u` of `A₁` and `c ∉ p ℤ ^ (m + 1)`. Then there are a good ring `A' ⊇ A₁` with parameters `(x', t')`, an element `ζ` and a constant `c_ζ ≠ 0` with `t' = ζ - c_ζ`, and exponents `e ∈ ℤ ^ m` and `c' ∈ ℤ` with `g = u ζ ^ {c'} x' ^ e`, such that:

1. if `e ∉ p ℤ ^ m`, then `g` is of type M on `A'`;
2. if `e ∈ p ℤ ^ m`, then `p ∤ c'`, and there is a constant `u(0)` with `u - u(0)` not a unit such that `g₁ = g / x' ^ e - u(0) c_ζ ^ {c'}` lies in `A'` and `A'` is a good ring with the parameters `(x', g₁)`. -/
theorem exists_chart_of_isFullMonomial {p : ℕ} {k K : Type u} [Field k] [IsAlgClosed k]
    [CharP k p] [Field K] [Algebra k K] {m : ℕ} (htr : Algebra.trdeg k K = (m + 1 : ℕ))
    {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
    (hres : Function.Surjective (algebraMap k (ResidueField V))) (hr : rationalRank V = m)
    {A1 : Subalgebra k K} {η : Option (Fin m) → A1} (hst : IsState V A1 (Finset.univ.image η))
    (hinj : Function.Injective η)
    (hfree : ∀ b : Fin m → ℤ,
      V.valuation (laurentMonomial (fun i => ((η (some i) : A1) : K)) b) = 1 → b = 0)
    {u : A1} (hu : IsUnit u) {c : Option (Fin m) → ℤ} (hc : ¬ ∀ o, (p : ℤ) ∣ c o) :
    ∃ (A' : Subalgebra k K) (x' : Fin m → A') (t' : A'), IsGoodRing V A' x' t' ∧ A1 ≤ A' ∧
      ∃ (ζ : K) (cζ : k) (e : Fin m → ℤ) (c' : ℤ), cζ ≠ 0 ∧
        (t' : K) = ζ - algebraMap k K cζ ∧
        (u : K) * laurentMonomial (fun o => ((η o : A1) : K)) c =
          (u : K) * ζ ^ c' * laurentMonomial (fun i => (x' i : K)) e ∧
        ((¬ ∀ i, (p : ℤ) ∣ e i) →
          IsTypeM p A' x' ((u : K) * laurentMonomial (fun o => ((η o : A1) : K)) c)) ∧
        ((∀ i, (p : ℤ) ∣ e i) → ¬ (p : ℤ) ∣ c' ∧
          ∃ (cu : k) (t1 : A'), ¬ IsUnit (u - algebraMap k A1 cu) ∧
            (t1 : K) = (u : K) * laurentMonomial (fun o => ((η o : A1) : K)) c /
              laurentMonomial (fun i => (x' i : K)) e - algebraMap k K (cu * cζ ^ c') ∧
            IsGoodRing V A' x' t1) := by
  obtain ⟨hreg, hess, hfr, hmem, hdom, -⟩ := id hst
  have := hreg
  have := hess
  have := hfr
  have : IsLocalRing A1 := hreg.toIsLocalRing
  have : IsNoetherianRing A1 := isNoetherianRing_of_essFiniteType k A1
  have hresA := exists_not_isUnit_sub_of_isState hres hst
  have hdim : ringKrullDim A1 = (m + 1 : ℕ) := by
    obtain ⟨n, xs, hxs, hn⟩ := exists_isTranscendenceBasis_ringKrullDim A1 hresA
    have h := hxs.lift_cardinalMk_eq_trdeg
    rw [htr] at h
    simp only [Cardinal.mk_fin, Cardinal.lift_natCast, Nat.cast_inj] at h
    rw [hn, h]
  have hcardη : (Finset.univ.image η).card = m + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_option,
      Fintype.card_fin]
  have hspanA1 : Ideal.span ((Finset.univ.image η : Finset A1) : Set A1) = maximalIdeal A1 :=
    hst.span_eq (by rw [hcardη, hdim])
  have hrspA1 : IsRegularSystemOfParameters (Finset.univ.image η) :=
    ⟨hspanA1, by rw [hcardη, hdim]⟩
  have hηmem : ∀ o, η o ∈ Finset.univ.image η := fun o =>
    Finset.mem_image_of_mem η (Finset.mem_univ o)
  set ηK : Option (Fin m) → K := fun o => ((η o : A1) : K) with hηK
  have hηK0 : ∀ o, ηK o ≠ 0 := fun o h =>
    IsRegularSystemOfParameters.ne_zero_of_mem hrspA1 (hηmem o) (Subtype.ext h)
  have hηlt : ∀ o, V.valuation (ηK o) < 1 := fun o =>
    hdom _ ((mem_maximalIdeal _).1 (hrspA1.mem_maximalIdeal (hηmem o)))
  -- The values of `η`.
  set τ : Option (Fin m) → V.ValueGroupˣ :=
    fun o => Units.mk0 (V.valuation (ηK o)) ((Valuation.ne_zero_iff _).2 (hηK0 o)) with hτ_def
  have hτ : ∀ o, V.valuation (ηK o) = τ o := fun o => rfl
  have hind : ∀ b : Fin m → ℤ, ∏ i, τ (some i) ^ b i = 1 → b = 0 := by
    intro b hb
    apply hfree b
    have h1 := T2ChainCharts.valuation_laurentMonomial_of (y := fun i => ηK (some i))
      (fun i => hτ (some i)) b
    rw [hb, Units.val_one] at h1
    exact h1
  obtain ⟨n, hn0, hnH⟩ := exists_zpow_mem_closure hr τ hind
  set H := Subgroup.closure (Set.range fun i => τ (some i)) with hH
  have he0 : H.relIndex (H ⊔ Subgroup.zpowers (τ none)) ≠ 0 := by
    rw [relIndex_sup_zpowers]
    refine (IsOfFinOrder.orderOf_pos ?_).ne'
    refine isOfFinOrder_iff_zpow_eq_one.2 ⟨n, hn0, ?_⟩
    rw [← QuotientGroup.mk_zpow, QuotientGroup.eq_one_iff]
    exact hnH
  have hτmem : ∀ o, τ o ∈ H ⊔ Subgroup.zpowers (τ none) := by
    rintro (_ | i)
    · exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
    · exact Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)
  have hSvτ : ∀ o, τ o ∈ Finset.univ.image τ := fun o =>
    Finset.mem_image_of_mem τ (Finset.mem_univ o)
  have hSvc : ∀ s ∈ Finset.univ.image τ,
      s ∈ H ⊔ Subgroup.zpowers (τ none) ∧ (s : V.ValueGroup) ≤ 1 := by
    intro s hs
    obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 hs
    exact ⟨hτmem o, by rw [← hτ o]; exact (hηlt o).le⟩
  -- The lattice.
  obtain ⟨W, ρ, ζ', cf, θf, hWv, hζ'lt, -, hind', hρv, -, hker, hdec, -, hcfnn⟩ :=
    exists_lattice V hηK0 hτ hind he0 rfl (Finset.univ.image τ) hSvc
  -- The monomial transform.
  have hρmem : laurentMonomial ηK ρ ∈ V := (ValuationSubring.valuation_le_one_iff V _).mp hρv.le
  obtain ⟨c0, hcv⟩ := exists_valuation_sub_lt_one hres hρmem
  have hc0 : c0 ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, hρv] at hcv
    exact lt_irrefl _ hcv
  have hcf0 : ∀ a, V.valuation (laurentMonomial ηK a) < 1 → cf a ≠ 0 := by
    intro a ha h0
    rw [hdec a, h0, laurentMonomial_zero, one_mul, map_zpow₀, hρv, one_zpow] at ha
    exact lt_irrefl _ ha
  have hcfs : ∀ i q, 0 ≤ cf (Pi.single i 1) q := fun i q =>
    hcfnn (Pi.single i 1) (τ i) (hSvτ i) (by rw [laurentMonomial_single, hτ]) q
  obtain ⟨B, hB⟩ : ∃ B : Option (Fin m) → Fin m → ℕ,
      B = fun i q => (cf (Pi.single i 1) q).toNat := ⟨_, rfl⟩
  have hBc : ∀ i q, (B i q : ℤ) = cf (Pi.single i 1) q := fun i q => by
    rw [hB]
    exact Int.toNat_of_nonneg (hcfs i q)
  have hηdec : ∀ i, ηK i = (∏ q, laurentMonomial ηK (W q) ^ B i q) *
      laurentMonomial ηK ρ ^ θf (Pi.single i 1) := by
    intro i
    have h := hdec (Pi.single i 1)
    rw [laurentMonomial_single] at h
    rw [h, laurentMonomial]
    congr 1
    exact Finset.prod_congr rfl fun q _ => by rw [← hBc, zpow_natCast]
  have hB0 : ∀ i, B i ≠ 0 := by
    intro i h0
    apply hcf0 (Pi.single i 1) (by rw [laurentMonomial_single]; exact hηlt i)
    funext q
    have h1 := hBc i q
    rw [h0] at h1
    simp only [Pi.zero_apply, Nat.cast_zero] at h1
    exact h1.symm
  have hWlt : ∀ q, V.valuation (laurentMonomial ηK (W q)) < 1 := fun q => by
    rw [hWv]
    exact hζ'lt q
  obtain ⟨A', ζ, hAA', hζs, hζn, hst', hinj', hdim', hnu⟩ :=
    monomialTransform k K V A1 m η hst hinj hdim hresA W ρ B (fun i => θf (Pi.single i 1)) c0
      hηdec hB0 hWlt hc0 hcv
  -- The good ring.
  obtain ⟨hreg', hess', hfr', hmem', hdom', -⟩ := id hst'
  have : IsLocalRing A' := hreg'.toIsLocalRing
  have : IsNoetherianRing A' := isNoetherianRing_of_essFiniteType k A'
  have hcardζ : (Finset.univ.image ζ).card = m + 1 := by
    rw [Finset.card_image_of_injective _ hinj', Finset.card_univ, Fintype.card_option,
      Fintype.card_fin]
  have hspan' : Ideal.span ((Finset.univ.image ζ : Finset A') : Set A') = maximalIdeal A' :=
    hst'.span_eq (by rw [hcardζ, hdim'])
  have hins : insert (ζ none) (Finset.univ.image fun q => ζ (some q)) =
      Finset.univ.image ζ := by
    ext y
    rw [Finset.mem_insert, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨l, -, rfl⟩)
      · exact ⟨none, Finset.mem_univ _, rfl⟩
      · exact ⟨some l, Finset.mem_univ _, rfl⟩
    · rintro ⟨o, -, rfl⟩
      cases o with
      | none => exact Or.inl rfl
      | some l => exact Or.inr ⟨l, Finset.mem_univ _, rfl⟩
  have hζfun : (fun q => ((ζ (some q) : A') : K)) = fun q => laurentMonomial ηK (W q) :=
    funext hζs
  have hindx : ∀ b : Fin m → ℤ,
      V.valuation (laurentMonomial (fun q => ((ζ (some q) : A') : K)) b) = 1 → b = 0 := by
    intro b hb
    have h2 : V.valuation (laurentMonomial (fun q => ((ζ (some q) : A') : K)) b) =
        ((∏ q, ζ' q ^ b q : V.ValueGroupˣ) : V.ValueGroup) := by
      rw [hζfun]
      exact T2ChainCharts.valuation_laurentMonomial_of hWv b
    exact hind' b (Units.val_eq_one.1 (h2.symm.trans hb))
  have hgood : IsGoodRing V A' (fun q => ζ (some q)) (ζ none) := by
    refine ⟨hreg', hess', hfr', hmem', hdom', hinj'.comp (Option.some_injective _), ?_, ?_,
      hindx⟩
    · rintro ⟨l, hl⟩
      exact Option.some_ne_none l (hinj' hl)
    · rw [hins]
      exact ⟨hspan', by rw [hcardζ, hdim']⟩
  -- The unit `ζ = η ^ ρ` of `A'`.
  set s : K := laurentMonomial ηK ρ with hs_def
  have hsA' : s ∈ A' := by
    have h := add_mem (ζ none).2 (A'.algebraMap_mem c0)
    rwa [hζn, sub_add_cancel] at h
  have hsinv : s⁻¹ ∈ A' := hst'.inv_mem hsA' hρv
  have hs0 : s ≠ 0 := ne_zero_of_valuation_eq_one V hρv
  let S : A'ˣ := ⟨⟨s, hsA'⟩, ⟨s⁻¹, hsinv⟩, Subtype.ext (mul_inv_cancel₀ hs0),
    Subtype.ext (inv_mul_cancel₀ hs0)⟩
  have hS : (((S : A'ˣ) : A') : K) = s := rfl
  -- The exponents `e` and `c'`.
  have hx'0 : ∀ q, ((ζ (some q) : A') : K) ≠ 0 := fun q => by
    rw [hζs]
    exact laurentMonomial_ne_zero hηK0 _
  set e := cf c with he_def
  have hvm : laurentMonomial ηK (e ᵥ* Matrix.of W) =
      laurentMonomial (fun q => laurentMonomial ηK (W q)) e :=
    laurentMonomial_vecMul' hηK0 e (Matrix.of W)
  have hval1 : V.valuation (laurentMonomial ηK (c - e ᵥ* Matrix.of W)) = 1 := by
    have hL0 : laurentMonomial (fun q => laurentMonomial ηK (W q)) (cf c) ≠ 0 :=
      laurentMonomial_ne_zero (fun q => laurentMonomial_ne_zero hηK0 _) _
    rw [laurentMonomial_sub hηK0, hvm, hdec c, map_div₀, map_mul,
      map_zpow₀, hρv, one_zpow, mul_one, div_self ((Valuation.ne_zero_iff _).2 hL0)]
  obtain ⟨θ, hθ⟩ := hker _ hval1
  have hceq : c = e ᵥ* Matrix.of W + θ • ρ := by
    rw [← hθ, add_sub_cancel]
  have hfac : laurentMonomial ηK c =
      laurentMonomial (fun q => ((ζ (some q) : A') : K)) e * s ^ θ := by
    rw [hζfun]
    conv_lhs => rw [hceq]
    rw [laurentMonomial_add hηK0, hvm, laurentMonomial_zsmul]
  have hxe0 : laurentMonomial (fun q => ((ζ (some q) : A') : K)) e ≠ 0 :=
    laurentMonomial_ne_zero hx'0 _
  refine ⟨A', fun q => ζ (some q), ζ none, hgood, hAA', s, c0, e, θ, hc0, hζn, ?_, ?_, ?_⟩
  · rw [hfac]
    ring
  · -- Part 1: type M.
    intro he
    refine ⟨Subalgebra.inclusion hAA' u * ((S ^ θ : A'ˣ) : A'),
      (hu.map (Subalgebra.inclusion hAA')).mul (Units.isUnit _), e, he, ?_⟩
    rw [Subalgebra.coe_mul, Subalgebra.coe_inclusion, coe_units_zpow, hS, hfac]
    ring
  · -- Part 2: type T.
    intro he
    have hθp : ¬ (p : ℤ) ∣ θ := by
      intro hθd
      apply hc
      intro o
      rw [hceq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine dvd_add ?_ (dvd_mul_of_dvd_left hθd _)
      simp only [Matrix.vecMul, dotProduct]
      exact Finset.dvd_sum fun q _ => dvd_mul_of_dvd_left (he q) _
    obtain ⟨cu, hcu⟩ := hresA u
    have hcu0 : cu ≠ 0 := by
      rintro rfl
      rw [map_zero, sub_zero] at hcu
      exact hcu hu
    have hζmax : ζ none ∈ maximalIdeal A' := by
      rw [← hspan']
      exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem ζ (Finset.mem_univ _)))
    have hSc : ((S : A'ˣ) : A') - algebraMap k A' c0 = ζ none := by
      apply Subtype.ext
      rw [Subalgebra.coe_sub, Subalgebra.coe_algebraMap, hS, hζn]
    obtain ⟨h, hhu, hheq⟩ := exists_isUnit_zpow_sub (p := p) S hc0 (hSc ▸ hζmax) hθp
    rw [hSc] at hheq
    set J : Ideal A' := Ideal.span (Set.range fun q => ζ (some q)) with hJ
    set G1 : A' := Subalgebra.inclusion hAA' u * ((S ^ θ : A'ˣ) : A') -
      algebraMap k A' (cu * c0 ^ θ) with hG1
    set X : A' := Subalgebra.inclusion hAA' (u - algebraMap k A1 cu) * ((S ^ θ : A'ˣ) : A')
      with hX
    have hXJ : X ∈ J := Ideal.mul_mem_right _ _ (hnu _ hcu)
    have hv : IsUnit (algebraMap k A' cu * h) :=
      ((isUnit_iff_ne_zero.mpr hcu0).map _).mul hhu
    have hG1eq : G1 = X + (algebraMap k A' cu * h) * ζ none := by
      rw [hG1, hX, map_sub, AlgHom.commutes, map_mul, mul_assoc, mul_comm h, ← hheq]
      ring
    set D1 : Finset A' := insert G1 (Finset.univ.image fun q => ζ (some q)) with hD1
    have hJD1 : J ≤ Ideal.span (D1 : Set A') := by
      rw [hJ]
      refine Ideal.span_mono ?_
      rintro _ ⟨q, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ q)))
    have hJmax : J ≤ maximalIdeal A' := by
      rw [← hspan', ← hins, hJ]
      refine Ideal.span_mono ?_
      rintro _ ⟨q, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ q)))
    have hspan1 : Ideal.span (D1 : Set A') = maximalIdeal A' := by
      refine le_antisymm ?_ ?_
      · rw [Ideal.span_le]
        intro y hy
        rw [hD1, Finset.coe_insert] at hy
        rcases hy with rfl | hy
        · rw [hG1eq]
          exact add_mem (hJmax hXJ) (Ideal.mul_mem_left _ _ hζmax)
        · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
          exact hJmax (Ideal.subset_span ⟨q, rfl⟩)
      · rw [← hspan', ← hins, Ideal.span_le]
        intro y hy
        rw [Finset.coe_insert] at hy
        rcases hy with rfl | hy
        · have h1 : ζ none = (hv.unit⁻¹ : A'ˣ) * (G1 - X) := by
            rw [hG1eq, add_sub_cancel_left]
            exact (Units.inv_mul_cancel_left hv.unit _).symm
          rw [h1]
          exact Ideal.mul_mem_left _ _ (sub_mem (Ideal.subset_span (Finset.mem_coe.mpr
            (Finset.mem_insert_self _ _))) (hJD1 hXJ))
        · exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_coe.mp hy)))
    have hcardle : D1.card ≤ m + 1 := by
      refine (Finset.card_insert_le _ _).trans ?_
      have := Finset.card_image_le (s := (Finset.univ : Finset (Fin m)))
        (f := fun q => ζ (some q))
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨-, hcard1⟩ := isPart_of_span_eq hdim' hspan1 hcardle
    have hG1nr : G1 ∉ Set.range fun q => ζ (some q) := by
      rintro ⟨q, hq⟩
      have h1 : G1 ∈ Finset.univ.image fun q => ζ (some q) :=
        Finset.mem_image.mpr ⟨q, Finset.mem_univ _, hq⟩
      rw [hD1, Finset.insert_eq_of_mem h1] at hcard1
      have := Finset.card_image_le (s := (Finset.univ : Finset (Fin m)))
        (f := fun q => ζ (some q))
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    refine ⟨hθp, cu, G1, hcu, ?_, ⟨hreg', hess', hfr', hmem', hdom',
      hinj'.comp (Option.some_injective _), hG1nr, ⟨hspan1, by rw [hcard1, hdim']⟩, hindx⟩⟩
    rw [hG1, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_inclusion, coe_units_zpow,
      hS, Subalgebra.coe_algebraMap, hfac]
    field_simp

end Chart

/-! ### The step is unobstructed -/

section Unobstructed

open scoped Classical in
/-- **A full monomial gives an unobstructed step** (Volume 9, Lemma 11.35.2 of the handbook, last claim). Let `A₁` be a regular local ring of `K` along `V` with the regular system of parameters `η`, where the values of `η_1, ..., η_m` are independent. If `g ∈ K ^ p (a)` is not a `p`-th power and is a full monomial in `η`, then the step `K(a ^ {1/p}) / K` is unobstructed. -/
theorem isUnobstructedStep_of_isFullMonomial {p : ℕ} [hp : Fact p.Prime] {k K : Type u}
    [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] {m : ℕ}
    (htr : Algebra.trdeg k K = (m + 1 : ℕ)) {V : ValuationSubring K} [Algebra k V]
    [IsScalarTower k V K] (hres : Function.Surjective (algebraMap k (ResidueField V)))
    (hr : rationalRank V = m) {A1 : Subalgebra k K} {η : Option (Fin m) → A1}
    (hst : IsState V A1 (Finset.univ.image η)) (hinj : Function.Injective η)
    (hfree : ∀ b : Fin m → ℤ,
      V.valuation (laurentMonomial (fun i => ((η (some i) : A1) : K)) b) = 1 → b = 0)
    {a g : K} (hga : MemPthAdjoin p a g) (hg : ∀ b : K, b ^ p ≠ g)
    (hmono : IsFullMonomial p A1 η g) : IsUnobstructedStep k p m V a := by
  have : ExpChar k p := ExpChar.prime hp.out
  have : ExpChar K p := expChar_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨u, hu, c, hc, rfl⟩ := hmono
  obtain ⟨A', x', t', hA', -, ζ, cζ, e, c', -, -, -, hM, hT⟩ :=
    exists_chart_of_isFullMonomial htr hres hr hst hinj hfree hu hc
  by_cases he : ∀ i, (p : ℤ) ∣ e i
  · obtain ⟨-, cu, t1, -, ht1, hA1⟩ := hT he
    refine ⟨A', x', t1, hA1, t1, ?_, ?_, Or.inr ⟨x', t1, hA1, Or.inl rfl⟩⟩
    · choose e2 he2 using he
      obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_pow_nat_eq (cu * cζ ^ c') hp.out.pos
      have hxe : laurentMonomial (fun i => (x' i : K)) e =
          laurentMonomial (fun i => (x' i : K)) e2 ^ p := by
        have h1 : e = (p : ℤ) • e2 := funext fun i => by
          rw [Pi.smul_apply, smul_eq_mul, he2 i]
        rw [h1, laurentMonomial_zsmul, zpow_natCast]
      rw [ht1, hxe, ← hκ, map_pow]
      exact memPthAdjoin_div_pow_sub_pow hp.out.pos hga _ _
    · choose e2 he2 using he
      obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_pow_nat_eq (cu * cζ ^ c') hp.out.pos
      have hx0 : ∀ i, (x' i : K) ≠ 0 := hA'.coe_ne_zero
      have hxe : laurentMonomial (fun i => (x' i : K)) e =
          laurentMonomial (fun i => (x' i : K)) e2 ^ p := by
        have h1 : e = (p : ℤ) • e2 := funext fun i => by
          rw [Pi.smul_apply, smul_eq_mul, he2 i]
        rw [h1, laurentMonomial_zsmul, zpow_natCast]
      rw [ht1, hxe, ← hκ, map_pow]
      exact not_pow_div_pow_sub_pow (laurentMonomial_ne_zero hx0 _) hg _
  · exact ⟨A', x', t', hA', _, hga, hg, Or.inl (hM he)⟩

open scoped Classical in
/-- The parameters `(x, t)` of a good ring, as one family indexed by `Option (Fin m)`, with `t` at `none`, give a state with free values at `some i`. -/
theorem isState_elim_of_isGoodRing {k K : Type*} [Field k] [Field K] [Algebra k K]
    {V : ValuationSubring K} {A : Subalgebra k K} {m : ℕ} {x : Fin m → A} {t : A}
    (hA : IsGoodRing V A x t) :
    IsState V A (Finset.univ.image fun o : Option (Fin m) => o.elim t x) ∧
      Function.Injective (fun o : Option (Fin m) => o.elim t x) ∧
      ∀ b : Fin m → ℤ, V.valuation (laurentMonomial (fun i => (x i : K)) b) = 1 → b = 0 := by
  obtain ⟨hreg, hess, hfr, hmem, hdom, hxinj, htx, hrsp, hind⟩ := hA
  refine ⟨⟨hreg, hess, hfr, hmem, hdom, ∅, Finset.disjoint_empty_right _, ?_⟩, ?_, hind⟩
  · convert hrsp using 2
    ext y
    have h := Finset.ext_iff.mp (image_elim t x) y
    simpa using h
  · rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd ⟨j, h.symm⟩ htx
    · exact absurd ⟨i, h⟩ htx
    · exact congrArg some (hxinj h)

/-- **A full monomial on a good ring gives an unobstructed step** (Volume 9, Lemma 11.35.2 of the handbook, for `y = (x, t)`). Let `A` be a good ring of `K` with parameters `(x, t)`. If `g ∈ K ^ p (a)` is not a `p`-th power and is a unit times a monomial `x ^ b t ^ c` with `(b, c) ∉ p ℤ ^ (m + 1)`, then the step `K(a ^ {1/p}) / K` is unobstructed. -/
theorem isUnobstructedStep_of_isGoodRing_of_isFullMonomial {p : ℕ} [Fact p.Prime]
    {k K : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] {m : ℕ}
    (htr : Algebra.trdeg k K = (m + 1 : ℕ)) {V : ValuationSubring K} [Algebra k V]
    [IsScalarTower k V K] (hres : Function.Surjective (algebraMap k (ResidueField V)))
    (hr : rationalRank V = m) {A : Subalgebra k K} {x : Fin m → A} {t : A}
    (hA : IsGoodRing V A x t) {a g : K} (hga : MemPthAdjoin p a g) (hg : ∀ b : K, b ^ p ≠ g)
    (hmono : IsFullMonomial p A (fun o : Option (Fin m) => o.elim t x) g) :
    IsUnobstructedStep k p m V a := by
  obtain ⟨hst, hinj, hfree⟩ := isState_elim_of_isGoodRing hA
  exact isUnobstructedStep_of_isFullMonomial htr hres hr hst hinj hfree hga hg hmono

open scoped Classical in
/-- **The property M after a full monomial** (Volume 9, Lemma 11.35.2 and Theorem 11.29.6 of the handbook). Let `L = K[z]` with `z ^ p = a` in the setting of `Singularity.PropertyMPthRootStep`, and let `W` be the valuation subring of `L` over `V`. Let `A₁` be a regular local ring of `K` along `V` with the regular system of parameters `η`, where the values of `η_1, ..., η_m` are independent. If `g ∈ K ^ p (a)` is not a `p`-th power and is a full monomial in `η`, then `L` has the property M. -/
theorem hasPropertyM_of_isFullMonomial {p r : ℕ} [hp : Fact p.Prime] {k K : Type u}
    [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] (hK : IsFunctionField k K)
    (htr : Algebra.trdeg k K = (r + 1 : ℕ)) {V : ValuationSubring K} [Algebra k V]
    [IsScalarTower k V K] (hV : ringKrullDim V = 1)
    (hres : Function.Surjective (algebraMap k (ResidueField V))) (hr : rationalRank V = r)
    {A1 : Subalgebra k K} {η : Option (Fin r) → A1} (hst : IsState V A1 (Finset.univ.image η))
    (hinj : Function.Injective η)
    (hfree : ∀ b : Fin r → ℤ,
      V.valuation (laurentMonomial (fun i => ((η (some i) : A1) : K)) b) = 1 → b = 0)
    {a g : K} (ha : ∀ b : K, b ^ p ≠ a) (hga : MemPthAdjoin p a g) (hg : ∀ b : K, b ^ p ≠ g)
    (hmono : IsFullMonomial p A1 η g) {L : Type u} [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] {z : L} (hz : z ^ p = algebraMap K L a)
    (hL : Algebra.adjoin K {z} = ⊤) {W : ValuationSubring L}
    (hW : W.comap (algebraMap K L) = V) : HasPropertyM k W :=
  hasPropertyM_of_isUnobstructedStep hK htr hV hres hr ha
    (isUnobstructedStep_of_isFullMonomial htr hres hr hst hinj hfree hga hg hmono) hz hL hW

/-- **The unobstructed steps are the steps with a full monomial** (Volume 9, Definition 11.29.2 and Lemma 11.35.2 of the handbook). The step `K(a ^ {1/p}) / K` is unobstructed if and only if there are a good ring `A` with parameters `(x, t)` and an element `g ∈ K ^ p (a) \ K ^ p` that is a unit times a monomial `x ^ b t ^ c` with `(b, c) ∉ p ℤ ^ (m + 1)`. An element of type M is such a monomial with `c = 0`, and an element of type T is a parameter of a good structure on `A`. -/
theorem isUnobstructedStep_iff_exists_isFullMonomial {p : ℕ} [hp : Fact p.Prime]
    {k K : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] {m : ℕ}
    (htr : Algebra.trdeg k K = (m + 1 : ℕ)) {V : ValuationSubring K} [Algebra k V]
    [IsScalarTower k V K] (hres : Function.Surjective (algebraMap k (ResidueField V)))
    (hr : rationalRank V = m) (a : K) :
    IsUnobstructedStep k p m V a ↔
      ∃ (A : Subalgebra k K) (x : Fin m → A) (t : A), IsGoodRing V A x t ∧
        ∃ g : K, MemPthAdjoin p a g ∧ (∀ b : K, b ^ p ≠ g) ∧
          IsFullMonomial p A (fun o : Option (Fin m) => o.elim t x) g := by
  have hp1 : ¬ (p : ℤ) ∣ 1 := fun h => hp.out.one_lt.ne'
    (by exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg p) h)
  constructor
  · rintro ⟨A, x, t, hA, g, hga, hg, ⟨u, hu, b, hb, rfl⟩ | ⟨x', t', hA', hgt | ⟨i, hgi⟩⟩⟩
    · refine ⟨A, x, t, hA, _, hga, hg, u, hu, fun o => o.elim 0 b, fun h => hb fun i => h (some i),
        ?_⟩
      simp [laurentMonomial, Fintype.prod_option]
    · refine ⟨A, x', t', hA', g, hga, hg, 1, isUnit_one, Pi.single none 1,
        fun h => hp1 (by simpa using h none), ?_⟩
      rw [laurentMonomial_single, OneMemClass.coe_one, one_mul, hgt]
      rfl
    · refine ⟨A, x', t', hA', g, hga, hg, 1, isUnit_one, Pi.single (some i) 1,
        fun h => hp1 (by simpa using h (some i)), ?_⟩
      rw [laurentMonomial_single, OneMemClass.coe_one, one_mul, hgi]
      rfl
  · rintro ⟨A, x, t, hA, g, hga, hg, hmono⟩
    exact isUnobstructedStep_of_isGoodRing_of_isFullMonomial htr hres hr hA hga hg hmono

open scoped Classical in
/-- **An obstructed step has no full monomial in its line** (Volume 9, Lemma 11.35.2 and Problem 11.29.17 of the handbook). Let the step `K(a ^ {1/p}) / K` be obstructed. Let `A₁` be a regular local ring of `K` along `V` with the regular system of parameters `η`, where the values of `η_1, ..., η_m` are independent. Then no element of `K ^ p (a) \ K ^ p` is a full monomial in `η`. -/
theorem not_isFullMonomial_of_not_isUnobstructedStep {p : ℕ} [Fact p.Prime] {k K : Type u}
    [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] {m : ℕ}
    (htr : Algebra.trdeg k K = (m + 1 : ℕ)) {V : ValuationSubring K} [Algebra k V]
    [IsScalarTower k V K] (hres : Function.Surjective (algebraMap k (ResidueField V)))
    (hr : rationalRank V = m) {a : K} (hU : ¬ IsUnobstructedStep k p m V a)
    {A1 : Subalgebra k K} {η : Option (Fin m) → A1} (hst : IsState V A1 (Finset.univ.image η))
    (hinj : Function.Injective η)
    (hfree : ∀ b : Fin m → ℤ,
      V.valuation (laurentMonomial (fun i => ((η (some i) : A1) : K)) b) = 1 → b = 0)
    {g : K} (hga : MemPthAdjoin p a g) (hg : ∀ b : K, b ^ p ≠ g) :
    ¬ IsFullMonomial p A1 η g := fun hmono =>
  hU (isUnobstructedStep_of_isFullMonomial htr hres hr hst hinj hfree hga hg hmono)

end Unobstructed

end T7ObstructedCharts

end Singularity
