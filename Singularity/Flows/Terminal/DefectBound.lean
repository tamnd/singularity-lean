/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Terminal.DoubleFlow
import Singularity.Flows.Terminal.HasseBound
import Singularity.Flows.Terminal.StableFamily

/-!
# The defect of additivity at a larger radius

A step of the route from Statement F to Statement T (Question 25.2.2 of Volume 10 of the handbook, Section 19.3), part 3b of item T4. Let `θ : K → K⟦X⟧` have `θ_0 = id`, let `τ` be a finite `p`-basis of `K` with Taylor map `T_τ`, and suppose that the double flow `Θ = θ^{(t)} ∘ θ^{(s)}` is the translated flow `Φ_ε` (`Singularity.translatedFlow`) for some `ε_i ∈ K[[s, t]]` without constant terms. Fix a radius `ρ`. If

* the Taylor map satisfies the Hasse bound `|D^{(I)} h| |τ|^I ≤ c^{2|I|} |h|`,
* each `ε_i` is bounded by `ξ |τ_i|` at the radius `ρ`, and `c^2 ξ ≤ 1`,

then the defect is bounded at `ρ`:

  `|θ_m θ_l g - C(m + l, l) θ_{m + l} g| ρ^{m + l} ≤ c^2 ξ ‖θ g‖_ρ`.

This is the bound `almostAdditive` of a convergent stable family with the constant `c^2 ξ`.

## Main results

* `Singularity.valuation_coeff_subst_sub_subst_mul_le`: a bound on a coefficient of the difference `f(a) - f(b)` of two substitutions, term by term.
* `Singularity.seriesBdd_translatedFlow_sub`: the difference `Φ_ε(g) - Φ_0(g)` is bounded by `c^2 ξ B` at the radius `ρ` when the terms `|θ_m g| ρ^m` are bounded by `B`.
* `Singularity.IsNearOrthogonalPBasis.almostAdditive_of_doubleFlow_eq`: for a `c`-near-orthogonal `p`-basis `τ` on which `Θ` and `Φ_ε` agree, the defect is at most `c^2 ξ ‖θ g‖_ρ`.

## Proof

Write `F = T_τ(θ(g))`, a series in a variable `u` for the flow and the variables `X_i` of the Taylor map, so that `Φ_ε(g) = F(s + t, ε)` and `Φ_0(g) = F(s + t, 0)`. The coefficient of `u^{m'} X^I` in `F` is `D^{(I)}(θ_{m'} g)`. The monomials with `I = 0` give the same series under both substitutions, and those with `I ≠ 0` vanish under the second one. Under the first one, `(s + t)^{m'} ε^I` is bounded by `ρ^{m'} ξ^{|I|} |τ|^I` at the radius `ρ`, so by the Hasse bound the term is bounded by `(c^2 ξ)^{|I|} |θ_{m'} g| ρ^{m'} ≤ c^2 ξ B`. By `Singularity.coeff_doubleFlow_sub_choose` the defect is the coefficient of `s^l t^m` in the difference.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

noncomputable section

namespace Singularity

open scoped NNReal

variable {K : Type*} [Field K] {v : Valuation K ℝ≥0}

/-- A product of bounded series is bounded by the product of the bounds. -/
theorem SeriesBdd.finset_prod {σ ι : Type*} {ρ : ℝ≥0} (s : Finset ι) {B : ι → ℝ≥0}
    {F : ι → MvPowerSeries σ K} (h : ∀ i ∈ s, SeriesBdd v ρ (B i) (F i)) :
    SeriesBdd v ρ (∏ i ∈ s, B i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (SeriesBdd.one : SeriesBdd v ρ 1 (1 : MvPowerSeries σ K))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A coefficient of the difference `f(a) - f(b)` of two substitutions is bounded term by term: if every `f_d (a^d - b^d)_e` has valuation at most `B / r`, so does `(f(a) - f(b))_e`. -/
theorem valuation_coeff_subst_sub_subst_mul_le {σ ω : Type*} {a b : σ → MvPowerSeries ω K}
    (ha : HasSubst a) (hb : HasSubst b) (f : MvPowerSeries σ K) (e : ω →₀ ℕ) {r B : ℝ≥0}
    (h : ∀ d : σ →₀ ℕ, v (coeff d f * (coeff e (d.prod fun s k => a s ^ k) -
      coeff e (d.prod fun s k => b s ^ k))) * r ≤ B) :
    v (coeff e (subst a f - subst b f)) * r ≤ B := by
  classical
  have hfa : (Function.support fun d => coeff d f • coeff e (d.prod fun s k => a s ^ k)).Finite :=
    coeff_subst_finite ha f e
  have hfb : (Function.support fun d => coeff d f • coeff e (d.prod fun s k => b s ^ k)).Finite :=
    coeff_subst_finite hb f e
  rw [map_sub, coeff_subst ha, coeff_subst hb,
    finsum_eq_sum_of_support_subset _ (s := hfa.toFinset ∪ hfb.toFinset)
      fun d hd => Finset.mem_union_left _ (hfa.mem_toFinset.2 hd),
    finsum_eq_sum_of_support_subset _ (s := hfa.toFinset ∪ hfb.toFinset)
      fun d hd => Finset.mem_union_right _ (hfb.mem_toFinset.2 hd),
    ← Finset.sum_sub_distrib]
  refine valuation_sum_mul_le_of_le _ _ fun d _ => ?_
  rw [smul_eq_mul, smul_eq_mul, ← mul_sub]
  exact h d

variable {ι : Type*} [Fintype ι] {θ : K →+* PowerSeries K} {T : K →+* MvPowerSeries ι K}
  {τ : ι → K} {c ξ ρ : ℝ≥0} {ε : ι → MvPowerSeries (Unit ⊕ Unit) K}

/-- **The translation is small.** Suppose that `T` satisfies the Hasse bound `|D^{(I)} h| |τ|^I ≤ c^{2|I|} |h|`, that each `ε_i` is bounded by `ξ |τ_i|` at the radius `ρ`, that `c^2 ξ ≤ 1`, and that the terms `|θ_m g| ρ^m` are bounded by `B`. Then `Φ_ε(g) - Φ_0(g)` is bounded by `c^2 ξ B` at the radius `ρ`. -/
theorem seriesBdd_translatedFlow_sub
    (hT : ∀ (h : K) (I : ι →₀ ℕ),
      v (coeff I (T h)) * ∏ i, v (τ i) ^ I i ≤ c ^ (2 * I.degree) * v h)
    (hε0 : ∀ i, constantCoeff (ε i) = 0) (hε : ∀ i, SeriesBdd v ρ (ξ * v (τ i)) (ε i))
    (hcξ : c ^ 2 * ξ ≤ 1) {g : K} {B : ℝ≥0}
    (hB : ∀ m, v (PowerSeries.coeff m (θ g)) * ρ ^ m ≤ B) :
    SeriesBdd v ρ (c ^ 2 * ξ * B)
      (translatedFlow θ T hε0 g - translatedFlow θ T (ε := 0) (fun _ => map_zero _) g) := by
  classical
  intro n
  rw [translatedFlow_apply, translatedFlow_apply]
  refine valuation_coeff_subst_sub_subst_mul_le (hasSubst_translationSubst hε0)
    (hasSubst_translationSubst fun _ => map_zero _) _ n fun d => ?_
  set a := translationSubst ε
  set a0 := translationSubst (fun _ : ι => (0 : MvPowerSeries (Unit ⊕ Unit) K))
  by_cases hd : ∀ i, d (Sum.inr i) = 0
  · -- the monomials without `X_i` are the same under both substitutions
    have : (d.prod fun s k => a s ^ k) = d.prod fun s k => a0 s ^ k := by
      refine Finsupp.prod_congr fun j hj => ?_
      rcases j with ⟨⟩ | i
      · rfl
      · exact absurd (hd i) (Finsupp.mem_support_iff.1 hj)
    rw [this, sub_self, mul_zero, map_zero, zero_mul]
    exact zero_le
  push Not at hd
  obtain ⟨i₀, hi₀⟩ := hd
  -- the others vanish under the second substitution
  have h0 : (d.prod fun s k => a0 s ^ k) = 0 :=
    Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hi₀)
      (by simp [a0, translationSubst, zero_pow hi₀])
  rw [h0, map_zero, sub_zero, map_mul, mul_assoc]
  -- the bound on `(s + t)^{m'} ε^I`
  have hX (j : Unit ⊕ Unit) : SeriesBdd v ρ ρ (X j : MvPowerSeries (Unit ⊕ Unit) K) := by
    intro α
    rw [coeff_X]
    split_ifs with h
    · simp [h]
    · simp
  have ha (j : Unit ⊕ ι) :
      SeriesBdd v ρ (Sum.elim (fun _ => ρ) (fun i => ξ * v (τ i)) j) (a j) := by
    rcases j with ⟨⟩ | i
    · simpa [a, translationSubst] using (hX (Sum.inl ())).add (hX (Sum.inr ()))
    · exact hε i
  have hprod := SeriesBdd.finset_prod (v := v) (ρ := ρ) d.support
    (B := fun j => Sum.elim (fun _ => ρ) (fun i => ξ * v (τ i)) j ^ d j)
    (F := fun j => a j ^ d j) fun j _ => (ha j).pow (d j)
  have hB' : (∏ j ∈ d.support, Sum.elim (fun _ => ρ) (fun i => ξ * v (τ i)) j ^ d j) =
      ρ ^ d (Sum.inl ()) * ∏ i, (ξ * v (τ i)) ^ d (Sum.inr i) := by
    rw [show (∏ j ∈ d.support, Sum.elim (fun _ => ρ) (fun i => ξ * v (τ i)) j ^ d j) =
        d.prod fun j k => Sum.elim (fun _ => ρ) (fun i => ξ * v (τ i)) j ^ k from rfl,
      Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sum_type]
    simp
  have hpow := hprod.mono hB'.le
  -- the coefficient of `u^{m'} X^I` in `F` is `D^{(I)}(θ_{m'} g)`
  set I := (sumSplit Unit ι d).2 with hIdef
  have hI (i : ι) : I i = d (Sum.inr i) := by simp [I, sumSplit]
  have h1 : (sumSplit Unit ι d).1 = Finsupp.single () (d (Sum.inl ())) := by
    ext
    simp [sumSplit]
  have hcoeff : coeff d (extendCoeffwise (σ := Unit) T (θ g)) =
      coeff I (T (PowerSeries.coeff (d (Sum.inl ())) (θ g))) := by
    rw [coeff_extendCoeffwise, h1]
    rfl
  have hprodξ : ∏ i, (ξ * v (τ i)) ^ d (Sum.inr i) = ξ ^ I.degree * ∏ i, v (τ i) ^ I i := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finsupp.degree_eq_sum, hI]
  have hIdeg : I.degree ≠ 0 := by
    rw [Finsupp.degree_eq_sum]
    refine (Nat.pos_of_ne_zero ?_).ne'
    exact fun h => hi₀ ((hI i₀).symm.trans
      ((Finset.sum_eq_zero_iff.1 h) i₀ (Finset.mem_univ _)))
  set h' := PowerSeries.coeff (d (Sum.inl ())) (θ g)
  calc v (coeff d (extendCoeffwise (σ := Unit) T (θ g))) *
        (v (coeff n (d.prod fun s k => a s ^ k)) * ρ ^ n.degree)
      ≤ v (coeff d (extendCoeffwise (σ := Unit) T (θ g))) *
          (ρ ^ d (Sum.inl ()) * (ξ ^ I.degree * ∏ i, v (τ i) ^ I i)) := by
        rw [← hprodξ]
        exact mul_le_mul_of_nonneg_left (hpow n) zero_le
    _ = (v (coeff I (T h')) * ∏ i, v (τ i) ^ I i) * ξ ^ I.degree * ρ ^ d (Sum.inl ()) := by
        rw [hcoeff]
        ring
    _ ≤ (c ^ (2 * I.degree) * v h') * ξ ^ I.degree * ρ ^ d (Sum.inl ()) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hT _ _) zero_le) zero_le
    _ = (c ^ 2 * ξ) ^ I.degree * (v h' * ρ ^ d (Sum.inl ())) := by
        rw [pow_mul]
        ring
    _ ≤ (c ^ 2 * ξ) ^ I.degree * B := mul_le_mul_of_nonneg_left (hB _) zero_le
    _ ≤ c ^ 2 * ξ * B :=
        mul_le_mul_of_nonneg_right (pow_le_of_le_one zero_le hcξ hIdeg) zero_le

/-- **The defect at the radius `ρ`.** Under the hypotheses of `Singularity.seriesBdd_translatedFlow_sub`, if the double flow is the translated flow `Φ_ε`, then `|θ_m θ_l g - C(m + l, l) θ_{m + l} g| ρ^{m + l} ≤ c^2 ξ B`. -/
theorem valuation_defect_le_of_doubleFlow_eq (hT0 : ∀ g, constantCoeff (T g) = g)
    (hT : ∀ (h : K) (I : ι →₀ ℕ),
      v (coeff I (T h)) * ∏ i, v (τ i) ^ I i ≤ c ^ (2 * I.degree) * v h)
    (hε0 : ∀ i, constantCoeff (ε i) = 0) (hε : ∀ i, SeriesBdd v ρ (ξ * v (τ i)) (ε i))
    (hcξ : c ^ 2 * ξ ≤ 1) (h : doubleFlow θ = translatedFlow θ T hε0) {g : K} {B : ℝ≥0}
    (hB : ∀ m, v (PowerSeries.coeff m (θ g)) * ρ ^ m ≤ B) (l m : ℕ) :
    v (PowerSeries.coeff m (θ (PowerSeries.coeff l (θ g))) -
        ((m + l).choose l : K) * PowerSeries.coeff (m + l) (θ g)) * ρ ^ (m + l) ≤
      c ^ 2 * ξ * B := by
  rw [coeff_doubleFlow_sub_choose hT0 hε0 h g l m]
  have := seriesBdd_translatedFlow_sub hT hε0 hε hcξ hB
    (Finsupp.single (Sum.inl ()) l + Finsupp.single (Sum.inr ()) m)
  rwa [map_add, Finsupp.degree_single, Finsupp.degree_single, Nat.add_comm l m] at this

/-- **The bound `almostAdditive` at the radius `ρ`.** Let `τ` be a finite `c`-near-orthogonal `p`-basis of `K`, `c ≥ 1`, and let `ε_i ∈ K[[s, t]]` have no constant terms and be bounded by `ξ |τ_i|` at the radius `ρ`, with `c^2 ξ ≤ 1`. If the double flow `θ^{(t)} ∘ θ^{(s)}` agrees with the translated flow `Φ_ε` on `τ`, then for every `g` whose terms `|θ_m g| ρ^m` are bounded, `|θ_m θ_l g - C(m + l, l) θ_{m + l} g| ρ^{m + l} ≤ c^2 ξ ‖θ g‖_ρ`. -/
theorem IsNearOrthogonalPBasis.almostAdditive_of_doubleFlow_eq {p : ℕ} [Fact p.Prime] [CharP K p]
    [DecidableEq ι] (hτ : IsNearOrthogonalPBasis p v c τ) (hc : 1 ≤ c)
    (hθ : ∀ g, PowerSeries.constantCoeff (θ g) = g) (hε0 : ∀ i, constantCoeff (ε i) = 0)
    (hε : ∀ i, SeriesBdd v ρ (ξ * v (τ i)) (ε i)) (hcξ : c ^ 2 * ξ ≤ 1)
    (h : ∀ i, doubleFlow θ (τ i) = translatedFlow θ hτ.1.isRingPBasis.taylor hε0 (τ i))
    {g : K} (hg : BddAbove (Set.range fun m : ℕ => v (PowerSeries.coeff m (θ g)) * ρ ^ m))
    (l m : ℕ) :
    v (PowerSeries.coeff m (θ (PowerSeries.coeff l (θ g))) -
        ((m + l).choose l : K) * PowerSeries.coeff (m + l) (θ g)) * ρ ^ (m + l) ≤
      c ^ 2 * ξ * familyGaussNorm v θ ρ g :=
  valuation_defect_le_of_doubleFlow_eq hτ.1.isRingPBasis.taylor_constantCoeff
    (hτ.taylor_bound_le hc) hε0 hε hcξ
    (hτ.1.isRingPBasis.doubleFlow_eq_translatedFlow hθ hε0 h) (le_familyGaussNorm hg) l m

end Singularity
