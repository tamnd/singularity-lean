/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ExchangeFailure
import Singularity.Valuation.T5CoefficientCriterion
import Singularity.Valuation.T5RegimeANonempty
import Singularity.Valuation.T5SettingSMain
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Algebra.Field.ULift

/-!
# The field `F_ex` in a field of Hahn series, for Target T5

This file is part of the Lean work on Target T5 (milestone S13, issue #678). It reduces the named statement `Singularity.T5ExchangeFailure.ExchangeFailureFieldExists` (the field `F_ex` of Setting 9.71.6 of Volume 9 of the handbook exists) to smaller named statements. Each of them is one part of Lemma 9.5.47, Theorem 9.71.8 or Theorem 9.71.9 of the handbook, for a concrete field.

## The construction

We take `m = 2`, `γ = (1, √2)`, `z = x₁` and so `ζ = 1`, as in the example after Setting 9.71.6. The big field is `𝕄 = HahnSeries ℝ k` with the valuation `ν = orderTop`. The handbook uses `k((t^{ℚΓ}))`. Both fields are algebraically closed and maximally complete, and `k((t^{ℚΓ}))` embeds into `HahnSeries ℝ k`, so the algebraic closures, the henselizations and the closures `cl` that the handbook computes are the same in both fields (the text after Setting 9.71.6).

* `FexSetting p k` records the choices (b) to (h) of Setting 9.71.6: the degree `q₁ = p^r ≥ 16`, the exponents `εⱼ` of (d), the exponents `θₙ` of (f), the tower `sₙ` of roots of `Aₙ(X) = sₙ₋₁ - cₙ` of (e), and the pseudo-limit `t₂` of the sequence `aₙ` of (g) and (h). The pseudo-limit condition is `ν(t₂ - aₙ) = ν(aₙ₊₁ - aₙ)` for each `n`. This is the form that Theorem 9.71.8, part 2, gives for each pseudo-limit.
* For a setting `S`, the element `t₁ = g₀ = ∑ⱼ t^{εⱼ}` is `S.t₁`. The field `F = k(x₁, x₂, t₁, t₂)` is the intermediate field `S.F` of `𝕄/k`. The field `Ω` is the relative algebraic closure `S.Om` of `F` in `𝕄`. The valuation rings `S.V` of `F` and `S.W` of `Ω` are the restrictions of `ν`.

## Main results

* `FexSetting.comap_W`, `FexSetting.algebraMap_mem_V`, `FexSetting.ringKrullDim_V`: `W ∩ F = V`, `k ⊆ V`, and `V` has rank one.
* `FexSetting.isValueIndependent`: the values `1` and `√2` of `x₁` and `x₂` are linearly independent over `ℚ`.
* `FexSetting.adjoin_eq_top`: `F = k(x, t₁, t₂)`.
* `FexSetting.hasFiniteDistance_u₁`: Lemma 9.5.47, part 1, for `g₀`. Each `d ∈ K₀ = k(x)` has `ν(t₁ - d) < 1 = ζ`, since the support of `d` is locally finite and the support of `t₁` accumulates at `1`. So `λ₁ < ∞`.
* `FexSetting.transcendental_u₂` and `FexSetting.hasFiniteDistance_u₂`: if `t₂ ∉ cl(t₁)` (Theorem 9.71.8, part 3), then `t₂` is transcendental over `E = k(x, t₁)` and its distance from `E` is finite.
* `FexSetting.isInClosure`: if there are `bₙ` algebraic over `U = k(x, t₂)` with `ν(t₁ - bₙ) = n + θₙ + σₙ₊₁` (Theorem 9.71.8, part 6), then `F ⊆ cl(t₂)`.
* `FexSetting.isExchangeFailureField`: the field of a setting has the properties `IsExchangeFailureField`, from the named statements below.
* `exchangeFailureFieldExists_of`: `ExchangeFailureFieldExists p` follows from `HahnAlgClosed` ([Kap42]) and from the named statements below. The choices of Setting 9.71.6 are made in Lean (`FexData.nonempty`), and the pseudo-limit `t₂` is built in Lean (`pseudoLimit`).

## The named statements

Each is a definition of a proposition, not an axiom. Each quantifies over all settings, as Theorem 9.71.8 holds for all choices of Setting 9.71.6.

* `FirstLevelImmediate p`: Lemma 9.5.47, part 2, for `g₀`. The element `t₁` is transcendental over `K₀`, and `K₀(t₁)/K₀` is immediate.
* `NoAlgebraicPointNear p`: Theorem 9.71.8, part 3. `t₂ ∉ cl(t₁)`.
* `SecondLevelImmediate p`: Theorem 9.71.8, part 4. `F/E` is immediate.
* `ReverseApproximation p`: Theorem 9.71.8, part 6. For `n ≥ 1` there is `bₙ` algebraic over `U` with `ν(t₁ - bₙ) = nζ + θₙ + σₙ₊₁`.
* `TowerInHenselization p`: Theorem 9.71.8, part 5. The algebraic part of `F^h` over `E` is infinite over `h(E)`, in the form `IsAlgebraicPartInfinite`.
* `ClosureFormFails p`: Theorem 9.71.9, part 4. Condition (C) fails.
* `TowerValuation p`: Step 1 of the proof of Theorem 9.71.8. Each root `sₙ` has `ν(sₙ) = σₙ` for `n ≥ 1`.

## What is not proved

* The named statements above. They carry the deep part of Theorems 9.71.8 and 9.71.9: the Krasner lemma of Step 4, the reverse approximation of Step 8, the degrees of the tower in `F^h`, and the failure of (C).
* `HahnAlgClosed` ([Kap42]) is a hypothesis of the final theorem, as in `Singularity.T5CoefficientCriterion`.

## References

* The handbook, Volume 9, Section 9.71 (Setting 9.71.6, Theorems 9.71.8 and 9.71.9) and Lemma 9.5.47.
* [Kap42] I. Kaplansky, Maximal fields with valuations.
-/

open IntermediateField Polynomial HahnSeries

namespace Singularity

namespace T5ExchangeFailureHahn

open T5Assembly T5Exchange T5ClassO T5ExchangeFailure T5ClosureAbsorption T5TestTwoHahn
  T5RegimeANonempty T5CoefficientCriterion

universe u

/-! ### The valuation of a subfield of the Hahn field -/

section Valuation

variable {k : Type*} [Field k] {L : Type*} [Field L]

variable (k) in
/-- The valuation ring of `L` for the valuation `ν ∘ f`, where `f : L → HahnSeries ℝ k` and `ν = orderTop`. -/
noncomputable def vsAlong (f : L →+* HahnSeries ℝ k) : ValuationSubring L :=
  (AddValuation.toValuation ((HahnSeries.addVal ℝ k).comap f)).valuationSubring

/-- The order of the valuation ring `vsAlong k f` is the reverse order of `ν ∘ f`. -/
theorem vsAlong_le_iff (f : L →+* HahnSeries ℝ k) (a b : L) :
    (vsAlong k f).valuation a ≤ (vsAlong k f).valuation b ↔ (f b).orderTop ≤ (f a).orderTop := by
  rw [vsAlong, ← (Valuation.isEquiv_valuation_valuationSubring _).le_iff_le,
    AddValuation.toValuation_apply, AddValuation.toValuation_apply, Multiplicative.ofAdd_le,
    OrderDual.toDual_le_toDual]
  change HahnSeries.addVal ℝ k (f b) ≤ HahnSeries.addVal ℝ k (f a) ↔ _
  rw [addVal_apply, addVal_apply]

theorem vsAlong_lt_iff (f : L →+* HahnSeries ℝ k) (a b : L) :
    (vsAlong k f).valuation a < (vsAlong k f).valuation b ↔ (f b).orderTop < (f a).orderTop := by
  rw [← not_le, vsAlong_le_iff, not_le]

theorem mem_vsAlong (f : L →+* HahnSeries ℝ k) (a : L) : a ∈ vsAlong k f ↔ 0 ≤ (f a).orderTop := by
  rw [← ValuationSubring.valuation_le_one_iff, ← map_one (vsAlong k f).valuation, vsAlong_le_iff,
    map_one, orderTop_one]

theorem vsAlong_eq_one_iff (f : L →+* HahnSeries ℝ k) (a : L) :
    (vsAlong k f).valuation a = 1 ↔ (f a).orderTop = 0 := by
  rw [← map_one (vsAlong k f).valuation, le_antisymm_iff, vsAlong_le_iff, vsAlong_le_iff, map_one,
    orderTop_one, ← le_antisymm_iff, eq_comm]

theorem orderTop_pow_of_eq {x : HahnSeries ℝ k} {c : ℝ} (hx : x.orderTop = c) (n : ℕ) :
    (x ^ n).orderTop = ((n * c : ℝ) : WithTop ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, orderTop_mul, ih, hx, ← WithTop.coe_add]
    congr 1
    push_cast
    ring

/-- **The values are archimedean.** -/
theorem harch_vsAlong (f : L →+* HahnSeries ℝ k) :
    ∀ e y : L, (vsAlong k f).valuation e < 1 → y ≠ 0 →
      ∃ n : ℕ, (vsAlong k f).valuation e ^ n < (vsAlong k f).valuation y := by
  intro e y he hy
  rw [← map_one (vsAlong k f).valuation, vsAlong_lt_iff, map_one, orderTop_one] at he
  have hy' : (f y).orderTop ≠ ⊤ := orderTop_ne_top.2 ((map_ne_zero f).2 hy)
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hy'
  rcases eq_or_ne (f e).orderTop ⊤ with htop | htop
  · refine ⟨1, ?_⟩
    rw [pow_one, vsAlong_lt_iff, htop]
    exact WithTop.lt_top_iff_ne_top.2 hy'
  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 htop
    have hr0 : 0 < r := by
      rw [← hr] at he
      exact_mod_cast he
    obtain ⟨n, hn⟩ := Archimedean.arch s hr0
    refine ⟨n + 1, ?_⟩
    rw [← map_pow, vsAlong_lt_iff, map_pow, orderTop_pow_of_eq hr.symm, ← hs, WithTop.coe_lt_coe]
    rw [nsmul_eq_mul] at hn
    push_cast
    nlinarith

end Valuation

/-! ### Monomials -/

section Monomial

variable {k : Type*} [Field k]

theorem single_neg_one' (a : ℝ) :
    HahnSeries.single (-a) (1 : k) = (HahnSeries.single a 1)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (by
    rw [HahnSeries.single_mul_single, mul_one, add_neg_cancel, HahnSeries.single_zero_one])).symm

theorem single_zpow' (a : ℝ) (n : ℤ) :
    HahnSeries.single a (1 : k) ^ n = HahnSeries.single (n • a) 1 := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, HahnSeries.single_pow, one_pow, natCast_zsmul]
  | negSucc m => rw [zpow_negSucc, HahnSeries.single_pow, one_pow, negSucc_zsmul, single_neg_one']

theorem prod_single' {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ∏ i ∈ s, HahnSeries.single (g i) (1 : k) = HahnSeries.single (∑ i ∈ s, g i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, HahnSeries.single_zero_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, HahnSeries.single_mul_single, mul_one]

theorem orderTop_single_one (g : ℝ) : (HahnSeries.single g (1 : k)).orderTop = g :=
  orderTop_single one_ne_zero

end Monomial

/-! ### The numbers of Setting 9.71.6 -/

section Numbers

/-- The group `Γ = ℤ√2 + ℤ` of Setting 9.71.6 for `γ = (1, √2)`. -/
noncomputable def gam : AddSubgroup ℝ := AddSubgroup.closure {√2, 1}

/-- The group `Γ` is dense in `ℝ`, because `√2` is irrational. -/
theorem dense_gam : Dense (gam : Set ℝ) :=
  dense_addSubgroupClosure_pair_iff.2 (by rw [div_one]; exact irrational_sqrt_two)

/-- The exponents `γ = (1, √2)`. -/
noncomputable def gamma : Fin 2 → ℝ := ![1, √2]

/-- `qₙ = q₁^(2^(n-1))` (Setting 9.71.6, (b)). -/
def qn (q₁ n : ℕ) : ℕ := q₁ ^ 2 ^ (n - 1)

/-- `Qₙ = q₁ ⋯ qₙ`, with `Q₀ = 1` (Setting 9.71.6, (b)). -/
def Qn (q₁ n : ℕ) : ℕ := ∏ i ∈ Finset.range n, qn q₁ (i + 1)

/-- The slope `κₙ = ζ/(qₙ - 1)` of `Aₙ`, with `ζ = 1` (Setting 9.71.6, (c)). -/
noncomputable def kap (q₁ n : ℕ) : ℝ := 1 / ((qn q₁ n : ℝ) - 1)

/-- `σₙ = εₙ/Qₙ` (Setting 9.71.6, (e)). -/
noncomputable def sig (q₁ : ℕ) (ε : ℕ → ℝ) (n : ℕ) : ℝ := ε n / Qn q₁ n

variable (k : Type*) [Field k]

/-- The generators `x₁ = t^1` and `x₂ = t^√2`. -/
noncomputable def xM : Fin 2 → HahnSeries ℝ k := fun i => single (gamma i) 1

/-- `cₙ = t^{εₙ₋₁/Qₙ₋₁}` (Setting 9.71.6, (e)). -/
noncomputable def cn (q₁ : ℕ) (ε : ℕ → ℝ) (n : ℕ) : HahnSeries ℝ k := single (sig q₁ ε (n - 1)) 1

/-- `mₙ = t^{θ₁ + ⋯ + θₙ}`, with `m₀ = 1` (Setting 9.71.6, (f)). -/
noncomputable def mn (θ : ℕ → ℝ) (n : ℕ) : HahnSeries ℝ k :=
  single (∑ i ∈ Finset.range n, θ (i + 1)) 1

/-- `aₙ = ∑_{j=1}^n mⱼ₋₁sⱼ`, with `a₀ = 0` (Setting 9.71.6, (g)). -/
noncomputable def an (θ : ℕ → ℝ) (s : ℕ → HahnSeries ℝ k) (n : ℕ) : HahnSeries ℝ k :=
  ∑ j ∈ Finset.range n, mn k θ j * s (j + 1)

theorem one_le_qn {q₁ : ℕ} (hq : 1 ≤ q₁) (n : ℕ) : 1 ≤ qn q₁ n :=
  Nat.one_le_pow _ _ hq

theorem le_qn (q₁ n : ℕ) : q₁ ≤ qn q₁ n :=
  Nat.le_self_pow (pow_ne_zero _ two_ne_zero) q₁

theorem Qn_pos {q₁ : ℕ} (hq : 1 ≤ q₁) (n : ℕ) : 0 < Qn q₁ n :=
  Finset.prod_pos fun i _ => one_le_qn hq (i + 1)

end Numbers

/-! ### Pseudo-limits in the Hahn field -/

section PseudoLimit

variable {k : Type*} [Field k]

/-- If the orders `ρₙ = ν(aₙ₊₁ - aₙ)` increase, then `aₘ` and `aₙ` have the same coefficients below `ρₙ` for `m ≥ n`. -/
theorem coeff_eq_of_lt_rho (a : ℕ → HahnSeries ℝ k)
    (h : Monotone fun n => (a (n + 1) - a n).orderTop) {n m : ℕ} (hnm : n ≤ m) {e : ℝ}
    (he : (e : WithTop ℝ) < (a (n + 1) - a n).orderTop) : (a m).coeff e = (a n).coeff e := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have h0 : (a (m + 1) - a m).coeff e = 0 := coeff_eq_zero_of_lt_orderTop (he.trans_le (h hm))
    rw [HahnSeries.coeff_sub, sub_eq_zero] at h0
    rw [h0, ih]

open Classical in
/-- The coefficients of the pseudo-limit: at `e`, the coefficient of the first `aₙ` with `e < ρₙ`. -/
noncomputable def limCoeff (a : ℕ → HahnSeries ℝ k) (e : ℝ) : k :=
  if h : ∃ n, (e : WithTop ℝ) < (a (n + 1) - a n).orderTop then (a (Nat.find h)).coeff e else 0

open Classical in
theorem limCoeff_eq (a : ℕ → HahnSeries ℝ k) (h : Monotone fun n => (a (n + 1) - a n).orderTop)
    {n : ℕ} {e : ℝ} (he : (e : WithTop ℝ) < (a (n + 1) - a n).orderTop) :
    limCoeff a e = (a n).coeff e := by
  have hex : ∃ n, (e : WithTop ℝ) < (a (n + 1) - a n).orderTop := ⟨n, he⟩
  rw [limCoeff, dif_pos hex]
  exact (coeff_eq_of_lt_rho a h (Nat.find_min' hex he) (Nat.find_spec hex)).symm

theorem limCoeff_eq_zero (a : ℕ → HahnSeries ℝ k) {e : ℝ}
    (he : ¬ ∃ n, (e : WithTop ℝ) < (a (n + 1) - a n).orderTop) : limCoeff a e = 0 := by
  rw [limCoeff, dif_neg he]

/-- **The pseudo-limit** of a sequence `(aₙ)` whose orders `ρₙ = ν(aₙ₊₁ - aₙ)` increase. Below `ρₙ` it agrees with `aₙ`. Its support is well-founded, because a decreasing sequence in it lies below some `ρₙ`, and so in the support of `aₙ`. -/
noncomputable def pseudoLimit (a : ℕ → HahnSeries ℝ k)
    (h : Monotone fun n => (a (n + 1) - a n).orderTop) : HahnSeries ℝ k where
  coeff := limCoeff a
  isPWO_support' := by
    refine Set.IsWF.isPWO ?_
    rw [Set.isWF_iff_no_descending_seq]
    intro f hf hmem
    by_cases hex : ∃ n, ((f 0 : ℝ) : WithTop ℝ) < (a (n + 1) - a n).orderTop
    · obtain ⟨n, hn⟩ := hex
      have hall : ∀ i, f i ∈ (a n).support := fun i => by
        have hle : ((f i : ℝ) : WithTop ℝ) < (a (n + 1) - a n).orderTop :=
          lt_of_le_of_lt (WithTop.coe_le_coe.2 (hf.antitone (Nat.zero_le i))) hn
        have hi : limCoeff a (f i) ≠ 0 := hmem i
        rw [limCoeff_eq a h hle] at hi
        exact hi
      exact (Set.isWF_iff_no_descending_seq.1 (a n).isWF_support) f hf hall
    · exact (hmem 0) (limCoeff_eq_zero a hex)

/-- **A pseudo-limit exists in the Hahn field** (Kaplansky): `ν(t - aₙ) = ν(aₙ₊₁ - aₙ)` for each `n`, if these orders increase strictly. -/
theorem orderTop_pseudoLimit_sub (a : ℕ → HahnSeries ℝ k)
    (h : StrictMono fun n => (a (n + 1) - a n).orderTop) (n : ℕ) :
    (pseudoLimit a h.monotone - a n).orderTop = (a (n + 1) - a n).orderTop := by
  have hlt : (a (n + 1) - a n).orderTop < (a (n + 1 + 1) - a (n + 1)).orderTop :=
    h (Nat.lt_succ_self n)
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (hlt.trans_le le_top).ne
  apply le_antisymm
  · rw [← hr]
    apply orderTop_le_of_coeff_ne_zero (g := r)
    have hr' : ((r : ℝ) : WithTop ℝ) < (a (n + 1 + 1) - a (n + 1)).orderTop := by
      rw [hr]
      exact hlt
    rw [HahnSeries.coeff_sub]
    change limCoeff a r - (a n).coeff r ≠ 0
    rw [limCoeff_eq a h.monotone hr', ← HahnSeries.coeff_sub]
    exact coeff_orderTop_ne hr.symm
  · rw [le_orderTop_iff_forall]
    intro j hj
    rw [HahnSeries.coeff_sub, sub_eq_zero]
    exact limCoeff_eq a h.monotone hj

end PseudoLimit

/-! ### The choices of Setting 9.71.6 exist -/

section Choices

theorem exists_between_gam {a b : ℝ} (h : a < b) : ∃ g ∈ gam, a < g ∧ g < b := by
  obtain ⟨g, hg, hab⟩ := dense_gam.exists_between h
  exact ⟨g, hg, hab.1, hab.2⟩

/-- For `Q > 0` and `l < 1` there is `e ∈ (l, 1)` with `e/Q ∈ Γ`, because `Γ` is dense. -/
theorem exists_mem_Ioo_div_mem_gam {Q : ℕ} (hQ : 0 < Q) {l : ℝ} (hl : l < 1) :
    ∃ e : ℝ, l < e ∧ e < 1 ∧ e / Q ∈ gam := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  obtain ⟨g, hg, h1, h2⟩ := exists_between_gam ((div_lt_div_iff_of_pos_right hQ').2 hl)
  refine ⟨g * Q, ?_, ?_, by rwa [mul_div_assoc, div_self hQ'.ne', mul_one]⟩
  · rwa [div_lt_iff₀ hQ'] at h1
  · rwa [lt_div_iff₀ hQ'] at h2

/-- The step of the choice (d) of Setting 9.71.6. -/
theorem exists_next_ε {Q : ℕ} (hQ : 0 < Q) (a : ℝ) :
    ∃ e : ℝ, (a < 1 → a < e) ∧ 0 < e ∧ e < 1 ∧ e / Q ∈ gam := by
  by_cases ha : a < 1
  · obtain ⟨e, h1, h2, h3⟩ := exists_mem_Ioo_div_mem_gam hQ (max_lt ha one_pos)
    exact ⟨e, fun _ => (le_max_left _ _).trans_lt h1, (le_max_right _ _).trans_lt h1, h2, h3⟩
  · obtain ⟨e, h1, h2, h3⟩ := exists_mem_Ioo_div_mem_gam hQ one_pos
    exact ⟨e, fun h => absurd h ha, h1, h2, h3⟩

variable {k : Type*} [Field k]

/-- **The roots of `Aₙ(X) = b` exist** in an algebraically closed field of Hahn series. -/
theorem exists_pow_sub_mul_eq [IsAlgClosed (HahnSeries ℝ k)] {q : ℕ} (hq : 2 ≤ q)
    {z : HahnSeries ℝ k} (hz : z ≠ 0) (b : HahnSeries ℝ k) :
    ∃ y : HahnSeries ℝ k, y ^ q - z * y = b := by
  have h1 : (Polynomial.X ^ q - Polynomial.C z * Polynomial.X : (HahnSeries ℝ k)[X]).natDegree =
      q := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> rw [natDegree_X_pow]
    rw [natDegree_C_mul_X _ hz]
    omega
  have h2 : (Polynomial.X ^ q - Polynomial.C z * Polynomial.X - Polynomial.C b :
      (HahnSeries ℝ k)[X]).natDegree = q := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, h1]
    rw [h1, natDegree_C]
    omega
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ q - Polynomial.C z * Polynomial.X - Polynomial.C b : (HahnSeries ℝ k)[X])
    (ne_of_gt (natDegree_pos_iff_degree_pos.1 (by omega)))
  have hy' : eval y (Polynomial.X ^ q - Polynomial.C z * Polynomial.X - Polynomial.C b) = 0 := hy
  simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C] at hy'
  exact ⟨y, sub_eq_zero.1 hy'⟩

end Choices

/-! ### The setting -/

variable (p : ℕ) (k : Type u) [Field k]

/-- **The choices (b) to (g) of Setting 9.71.6** for `m = 2`, `γ = (1, √2)` and `z = x₁`, so `ζ = 1`, inside the big field `HahnSeries ℝ k`.

* (b) `q₁ = p^r ≥ 16`.
* (d) `0 < ε₀ < ζ`, `εⱼ ∈ (max(εⱼ₋₁, ζ - 1/j), ζ) ∩ QⱼΓ` for `j ≥ 1`. We write `εⱼ ∈ QⱼΓ` as `εⱼ/Qⱼ ∈ Γ`, and `εⱼ > εⱼ₋₁` as `StrictMono ε`.
* (e) `s₀ = g₀ = ∑ⱼ t^{εⱼ}` and `sₙ^{qₙ} - zsₙ = sₙ₋₁ - cₙ` for `n ≥ 1`.
* (f) `θₙ ∈ Γ ∩ (κₙ, κₙ + ζ/qₙ)` for `n ≥ 1`. -/
structure FexData where
  /-- The first degree `q₁`. -/
  q₁ : ℕ
  /-- The exponent of `q₁ = p^r`. -/
  r : ℕ
  q₁_eq : q₁ = p ^ r
  le_q₁ : 16 ≤ q₁
  /-- The exponents `εⱼ`. -/
  ε : ℕ → ℝ
  ε_mono : StrictMono ε
  ε_zero_pos : 0 < ε 0
  ε_lt_one : ∀ j, ε j < 1
  one_sub_lt_ε : ∀ j : ℕ, 1 ≤ j → 1 - 1 / (j : ℝ) < ε j
  ε_div_mem : ∀ j, ε j / Qn q₁ j ∈ gam
  /-- The exponents `θₙ`. -/
  θ : ℕ → ℝ
  θ_mem : ∀ n, 1 ≤ n → θ n ∈ gam
  kap_lt_θ : ∀ n, 1 ≤ n → kap q₁ n < θ n
  θ_lt : ∀ n, 1 ≤ n → θ n < kap q₁ n + 1 / (qn q₁ n : ℝ)
  /-- The tower `sₙ`. -/
  s : ℕ → HahnSeries ℝ k
  s_zero : s 0 = seqSeries ε ε_mono fun _ => 1
  s_root : ∀ n, 1 ≤ n → s n ^ qn q₁ n - xM k 0 * s n = s (n - 1) - cn k q₁ ε n

/-- **The choices of Setting 9.71.6**: the choices (b) to (g) of `FexData`, and (h) `t₂` is a pseudo-limit of `(aₙ)`, that is, `ν(t₂ - aₙ) = ν(aₙ₊₁ - aₙ)` for each `n`. -/
structure FexSetting extends FexData p k where
  /-- The pseudo-limit `t₂`. -/
  t₂ : HahnSeries ℝ k
  t₂_lim : ∀ n, (t₂ - an k θ s n).orderTop = (an k θ s (n + 1) - an k θ s n).orderTop

namespace FexSetting

variable {p k} (S : FexSetting p k)

/-- The element `t₁ = g₀ = ∑ⱼ t^{εⱼ}`. -/
noncomputable def t₁ : HahnSeries ℝ k := seqSeries S.ε S.ε_mono fun _ => 1

/-- The generators `x₁, x₂, t₁, t₂` of `F`. -/
noncomputable def gens : Set (HahnSeries ℝ k) := insert S.t₂ (insert S.t₁ (Set.range (xM k)))

/-- The field `F = k(x, t₁, t₂)` inside `HahnSeries ℝ k`. -/
noncomputable def F : IntermediateField k (HahnSeries ℝ k) := adjoin k S.gens

/-- The elements `x₁, x₂` of `F`. -/
noncomputable def x : Fin 2 → S.F := fun i =>
  ⟨xM k i, subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))⟩

/-- The element `t₁` of `F`. -/
noncomputable def u₁ : S.F := ⟨S.t₁, subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩

/-- The element `t₂` of `F`. -/
noncomputable def u₂ : S.F := ⟨S.t₂, subset_adjoin k _ (Set.mem_insert _ _)⟩

/-- The field `Ω`: the relative algebraic closure of `F` in `HahnSeries ℝ k`. -/
noncomputable abbrev Om : IntermediateField S.F (HahnSeries ℝ k) :=
  algebraicClosure S.F (HahnSeries ℝ k)

/-- The valuation ring of `Ω`. -/
noncomputable def W : ValuationSubring S.Om := vsAlong k (algebraMap S.Om (HahnSeries ℝ k))

/-- The valuation ring of `F`. -/
noncomputable def V : ValuationSubring S.F := vsAlong k (algebraMap S.F (HahnSeries ℝ k))

theorem W_le_iff (a b : S.Om) :
    S.W.valuation a ≤ S.W.valuation b ↔ (b : HahnSeries ℝ k).orderTop ≤ (a : HahnSeries ℝ k).orderTop :=
  vsAlong_le_iff _ a b

theorem V_le_iff (a b : S.F) :
    S.V.valuation a ≤ S.V.valuation b ↔ (b : HahnSeries ℝ k).orderTop ≤ (a : HahnSeries ℝ k).orderTop :=
  vsAlong_le_iff _ a b

/-- `W ∩ F = V`. -/
theorem comap_W : S.W.comap (algebraMap S.F S.Om) = S.V := by
  ext a
  rw [ValuationSubring.mem_comap, W, V, mem_vsAlong, mem_vsAlong]
  rfl

/-- The constants lie in `V`. -/
theorem algebraMap_mem_V (a : k) : algebraMap k S.F a ∈ S.V := by
  rw [V, mem_vsAlong]
  change (0 : WithTop ℝ) ≤ (algebraMap k (HahnSeries ℝ k) a).orderTop
  rw [HahnSeries.algebraMap_apply]
  exact orderTop_single_le

theorem coe_x (i : Fin 2) : ((S.x i : S.F) : HahnSeries ℝ k) = single (gamma i) 1 := rfl

theorem x_ne_zero (i : Fin 2) : S.x i ≠ 0 := fun h => by
  have h' := congrArg (fun z : S.F => (z : HahnSeries ℝ k)) h
  simp only [coe_x, ZeroMemClass.coe_zero, single_eq_zero_iff] at h'
  exact one_ne_zero h'

/-- **The values of `x` are linearly independent over `ℚ`.** The values are `1` and `√2`. -/
theorem isValueIndependent : IsValueIndependent S.V S.x := by
  refine ⟨S.x_ne_zero, fun n hn => ?_⟩
  rw [V, vsAlong_eq_one_iff, map_prod] at hn
  simp only [map_zpow₀] at hn
  change (∏ i, (single (gamma i) (1 : k)) ^ n i).orderTop = 0 at hn
  simp only [single_zpow'] at hn
  rw [prod_single', orderTop_single_one, WithTop.coe_eq_zero, Fin.sum_univ_two] at hn
  simp only [gamma, Matrix.cons_val_zero, Matrix.cons_val_one, zsmul_eq_mul, mul_one] at hn
  have h1 : n 1 = 0 := by
    by_contra h
    have hirr := irrational_sqrt_two.intCast_mul h
    exact hirr.ne_int (-n 0) (by push_cast; linarith)
  have h0 : n 0 = 0 := by
    rw [h1] at hn
    exact_mod_cast (by simpa using hn : ((n 0 : ℤ) : ℝ) = 0)
  funext i
  fin_cases i
  · exact h0
  · exact h1

/-- **`V` has rank one.** -/
theorem ringKrullDim_V : ringKrullDim S.V = 1 :=
  T5SettingSMain.ringKrullDim_eq_one_of_isValueIndependent S.V (harch_vsAlong _) (by norm_num)
    S.isValueIndependent

/-- **`F = k(x, t₁, t₂)`.** -/
theorem adjoin_eq_top : adjoin k (insert S.u₂ (insert S.u₁ (Set.range S.x))) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hz : (z : HahnSeries ℝ k) ∈ (adjoin k (insert S.u₂ (insert S.u₁ (Set.range S.x)))).map
      S.F.val := by
    rw [adjoin_map]
    have : (S.F.val '' insert S.u₂ (insert S.u₁ (Set.range S.x))) = S.gens := by
      rw [Set.image_insert_eq, Set.image_insert_eq, ← Set.range_comp]
      rfl
    rw [this]
    exact z.2
  obtain ⟨w, hw, hwz⟩ := (mem_map _).1 hz
  rwa [← Subtype.ext hwz]

/-- The elements of `K₀ = k(x)` lie in `k(t^g : g ∈ Γ)`. -/
theorem coe_mem_KD {c : S.F} (hc : c ∈ adjoin k (Set.range S.x)) :
    (c : HahnSeries ℝ k) ∈ KD k gam := by
  have h1 : (c : HahnSeries ℝ k) ∈ (adjoin k (Set.range S.x)).map S.F.val :=
    (mem_map _).2 ⟨c, hc, rfl⟩
  rw [adjoin_map, ← Set.range_comp] at h1
  have h2 : adjoin k (Set.range (S.F.val ∘ S.x)) ≤
      (KD k gam).toIntermediateField (fun a => by
        rw [HahnSeries.algebraMap_apply]
        exact C_mem_KD _) := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    change single (gamma i) (1 : k) ∈ KD k gam
    refine single_one_mem_KD (AddSubgroup.subset_closure ?_)
    fin_cases i <;> simp [gamma]
  exact h2 h1

theorem coeff_t₁ (j : ℕ) : S.t₁.coeff (S.ε j) = 1 :=
  coeff_seqSeries S.ε_mono _ j

/-- **Lemma 9.5.47, part 1, for `g₀`.** Each `d ∈ K₀` has `ν(t₁ - d) < 1`. -/
theorem orderTop_t₁_sub_lt {c : S.F} (hc : c ∈ adjoin k (Set.range S.x)) :
    (S.t₁ - (c : HahnSeries ℝ k)).orderTop < 1 := by
  have hfin := isLocFin_support_of_mem_KD (S.coe_mem_KD hc) 1
  have hpre := hfin.preimage (S.ε_mono.injective.injOn)
  obtain ⟨j, hj⟩ := hpre.exists_notMem
  have hj' : (c : HahnSeries ℝ k).coeff (S.ε j) = 0 := by
    by_contra h
    exact hj ⟨(HahnSeries.mem_support _ _).2 h, S.ε_lt_one j⟩
  have hne : (S.t₁ - (c : HahnSeries ℝ k)).coeff (S.ε j) ≠ 0 := by
    rw [HahnSeries.coeff_sub, hj', sub_zero, coeff_t₁]
    exact one_ne_zero
  calc (S.t₁ - (c : HahnSeries ℝ k)).orderTop ≤ S.ε j := orderTop_le_of_coeff_ne_zero hne
    _ < 1 := by exact_mod_cast S.ε_lt_one j

/-- **The distance of `t₁` from `K₀` is finite** (`λ₁ < ∞`). -/
theorem hasFiniteDistance_u₁ : HasFiniteDistance S.V (adjoin k (Set.range S.x)) S.u₁ := by
  refine ⟨S.x 0, S.x_ne_zero 0, fun c hc => ?_⟩
  rw [V_le_iff, coe_x]
  simp only [gamma, Matrix.cons_val_zero, orderTop_single_one, WithTop.coe_one]
  exact (S.orderTop_t₁_sub_lt hc).le

theorem ε_pos (j : ℕ) : 0 < S.ε j :=
  S.ε_zero_pos.trans_le (S.ε_mono.monotone (Nat.zero_le j))

theorem one_le_q₁ : 1 ≤ S.q₁ := le_trans (by norm_num) S.le_q₁

theorem kap_pos (n : ℕ) : 0 < kap S.q₁ n := by
  have h : (16 : ℝ) ≤ qn S.q₁ n := by
    have := le_qn S.q₁ n
    exact_mod_cast S.le_q₁.trans this
  unfold kap
  exact one_div_pos.2 (by linarith)

theorem θ_pos {n : ℕ} (hn : 1 ≤ n) : 0 < S.θ n := (S.kap_pos n).trans (S.kap_lt_θ n hn)

theorem sig_pos (n : ℕ) : 0 < sig S.q₁ S.ε n :=
  div_pos (S.ε_pos n) (by exact_mod_cast Qn_pos S.one_le_q₁ n)

/-! ### The field `Ω` and the closures -/

theorem coe_algebraMap_Om (a : S.F) : ((algebraMap S.F S.Om a : S.Om) : HahnSeries ℝ k) = a := rfl

theorem mem_baseIn (u : S.F) {c : S.F} (hc : c ∈ adjoin k (insert u (Set.range S.x))) :
    algebraMap S.F S.Om c ∈ baseIn k S.Om S.x u :=
  (mem_map _).2 ⟨c, hc, rfl⟩

/-- **`t₂` is transcendental over `E`**, if `t₂ ∉ cl(t₁)`. -/
theorem transcendental_u₂
    (hF1 : ¬ MemClosure S.W (baseIn k S.Om S.x S.u₁) (algebraMap S.F S.Om S.u₂)) :
    Transcendental (adjoin k (insert S.u₁ (Set.range S.x))) S.u₂ := by
  obtain ⟨y, hy0, hy⟩ := not_not.1 hF1
  intro halg
  have h2 : IsAlgebraic (baseIn k S.Om S.x S.u₁) (algebraMap S.F S.Om S.u₂) :=
    halg.ringHom_of_comp_eq
      ((adjoin k (insert S.u₁ (Set.range S.x))).equivMap (IsScalarTower.toAlgHom k S.F S.Om))
      (algebraMap S.F S.Om) (AlgEquiv.injective _) (RingHom.ext fun _ => rfl)
  have h3 := hy _ h2
  rw [sub_self, map_zero] at h3
  exact hy0 ((Valuation.zero_iff _).1 (le_antisymm h3 zero_le))

/-- **The distance of `t₂` from `E` is finite**, if `t₂ ∉ cl(t₁)`. -/
theorem hasFiniteDistance_u₂
    (hF1 : ¬ MemClosure S.W (baseIn k S.Om S.x S.u₁) (algebraMap S.F S.Om S.u₂)) :
    HasFiniteDistance S.V (adjoin k (insert S.u₁ (Set.range S.x))) S.u₂ := by
  obtain ⟨y, hy0, hy⟩ := not_not.1 hF1
  have hyM : (y : HahnSeries ℝ k) ≠ 0 := fun h => hy0 (Subtype.ext h)
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (orderTop_ne_top.2 hyM)
  obtain ⟨N, hN⟩ := exists_nat_ge r
  refine ⟨S.x 0 ^ N, pow_ne_zero _ (S.x_ne_zero 0), fun c hc => ?_⟩
  have h := hy (algebraMap S.F S.Om c) (isAlgebraic_algebraMap
    (⟨algebraMap S.F S.Om c, S.mem_baseIn S.u₁ hc⟩ : baseIn k S.Om S.x S.u₁))
  rw [W_le_iff] at h
  rw [V_le_iff]
  have hx : ((S.x 0 ^ N : S.F) : HahnSeries ℝ k).orderTop = ((N * 1 : ℝ) : WithTop ℝ) := by
    rw [SubmonoidClass.coe_pow, coe_x]
    exact orderTop_pow_of_eq (orderTop_single_one _) N
  rw [hx]
  refine le_trans ?_ (le_trans (le_of_eq hr.symm) ?_)
  · exact h
  · rw [mul_one]
    exact_mod_cast hN

/-- **`F ⊆ cl(t₂)`**, from the reverse approximation of Theorem 9.71.8, part 6. -/
theorem isInClosure
    (h6 : ∀ n : ℕ, 1 ≤ n → ∃ b : S.Om, IsAlgebraic (baseIn k S.Om S.x S.u₂) b ∧
      ((algebraMap S.F S.Om S.u₁ - b : S.Om) : HahnSeries ℝ k).orderTop =
        ((n + S.θ n + sig S.q₁ S.ε (n + 1) : ℝ) : WithTop ℝ)) :
    IsInClosure k S.F S.W (baseIn k S.Om S.x S.u₂) := by
  set B := baseIn k S.Om S.x S.u₂ with hB
  have ht1 : algebraMap S.F S.Om S.u₁ ∈ closureField S.W B := by
    rw [mem_closureField_iff]
    rintro ⟨y, hy0, hy⟩
    have hyM : (y : HahnSeries ℝ k) ≠ 0 := fun h => hy0 (Subtype.ext h)
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (orderTop_ne_top.2 hyM)
    obtain ⟨N, hN⟩ := exists_nat_ge r
    obtain ⟨b, hb, hbv⟩ := h6 (N + 1) (by omega)
    have h := hy b hb
    rw [W_le_iff, hbv, ← hr, WithTop.coe_le_coe] at h
    have h1 := S.θ_pos (n := N + 1) (by omega)
    have h2 := S.sig_pos (N + 1 + 1)
    push_cast at h
    linarith
  have hgen : (⊤ : IntermediateField k S.F).map (IsScalarTower.toAlgHom k S.F S.Om) ≤
      closureField S.W B := by
    rw [← S.adjoin_eq_top, adjoin_map, adjoin_le_iff]
    rintro _ ⟨z, hz, rfl⟩
    rcases hz with rfl | rfl | ⟨i, rfl⟩
    · exact le_closureField (W := S.W) (S.mem_baseIn S.u₂ (subset_adjoin k _ (Set.mem_insert _ _)))
    · exact ht1
    · exact le_closureField (W := S.W) (S.mem_baseIn S.u₂
        (subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
  intro a
  exact (mem_closureField_iff).1 (hgen ((mem_map _).2 ⟨a, mem_top, rfl⟩))

end FexSetting

/-! ### The named statements -/

/-- **Lemma 9.5.47, part 2, for `g₀`** (Volume 9 of the handbook). The element `t₁ = g₀` is transcendental over `K₀ = k(x)`, and `K₀(t₁)/K₀` is immediate. The handbook cites Kaplansky (Lemma 3.52.12) for it. This is a definition of a proposition, not an axiom. -/
def FirstLevelImmediate (p : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] [IsAlgClosed (HahnSeries ℝ k)]
    (S : FexSetting p k),
    Transcendental (adjoin k (Set.range S.x)) S.u₁ ∧
      IsImmediateOver S.V (adjoin k (Set.range S.x)) (adjoin k (insert S.u₁ (Set.range S.x)))

/-- **Theorem 9.71.8, part 3** (Volume 9 of the handbook). `t₂ ∉ cl(t₁)`. This is a definition of a proposition, not an axiom. -/
def NoAlgebraicPointNear (p : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] [IsAlgClosed (HahnSeries ℝ k)]
    (S : FexSetting p k),
    ¬ MemClosure S.W (baseIn k S.Om S.x S.u₁) (algebraMap S.F S.Om S.u₂)

/-- **Theorem 9.71.8, part 4** (Volume 9 of the handbook). `F/E` is immediate, for `E = k(x, t₁)`. This is a definition of a proposition, not an axiom. -/
def SecondLevelImmediate (p : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] [IsAlgClosed (HahnSeries ℝ k)]
    (S : FexSetting p k),
    IsImmediateOver S.V (adjoin k (insert S.u₁ (Set.range S.x))) ⊤

/-- **Theorem 9.71.8, part 6** (Volume 9 of the handbook). For `n ≥ 1` there is `bₙ` algebraic over `U = k(x, t₂)` with `ν(t₁ - bₙ) = nζ + θₙ + σₙ₊₁`. The handbook also gives `bₙ ∈ F^h`. This is a definition of a proposition, not an axiom. -/
def ReverseApproximation (p : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] [IsAlgClosed (HahnSeries ℝ k)]
    (S : FexSetting p k) (n : ℕ), 1 ≤ n →
    ∃ b : S.Om, IsAlgebraic (baseIn k S.Om S.x S.u₂) b ∧
      ((algebraMap S.F S.Om S.u₁ - b : S.Om) : HahnSeries ℝ k).orderTop =
        ((n + S.θ n + sig S.q₁ S.ε (n + 1) : ℝ) : WithTop ℝ)

/-- **Theorem 9.71.8, part 5** (Volume 9 of the handbook). `[A(E) : N(E)] = ∞`, in the form `IsAlgebraicPartInfinite`. This is a definition of a proposition, not an axiom. -/
def TowerInHenselization (p : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] [IsAlgClosed (HahnSeries ℝ k)]
    (S : FexSetting p k),
    IsAlgebraicPartInfinite k S.F S.W (baseIn k S.Om S.x S.u₁)

/-- **Theorem 9.71.9, part 4** (Volume 9 of the handbook). Condition (C) fails: no `t ∈ Ω` makes `F` complete over the first level `k(x, t)`. This is a definition of a proposition, not an axiom. -/
def ClosureFormFails (p : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] [IsAlgClosed (HahnSeries ℝ k)]
    (S : FexSetting p k),
    ¬ ∃ t : S.Om, T4ClosureForm.IsCompleteOverFirstLevelIn k S.V S.W S.x t

/-- **Step 1 of the proof of Theorem 9.71.8** (Volume 9 of the handbook). Each root `sₙ` of the tower has `ν(sₙ) = σₙ = εₙ/Qₙ` for `n ≥ 1`. The handbook proves `ν(sₙ - gₙ) ≥ μₙ > σₙ` by induction on `n`, from `(sₙ - gₙ)^{qₙ} - z(sₙ - gₙ) = (sₙ₋₁ - gₙ₋₁) + zgₙ` in characteristic `p`. This is a definition of a proposition, not an axiom. -/
def TowerValuation (p : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] [IsAlgClosed (HahnSeries ℝ k)]
    (D : FexData p k) (n : ℕ), 1 ≤ n → (D.s n).orderTop = (sig D.q₁ D.ε n : ℝ)

/-! ### The setting exists -/

namespace FexData

variable {p : ℕ} {k : Type u} [Field k]

/-- **The choices (b) to (g) of Setting 9.71.6 exist.** We take `q₁ = p⁴`. The exponents `εⱼ` and `θₙ` exist because `Γ` is dense in `ℝ`, and the roots `sₙ` exist because `HahnSeries ℝ k` is algebraically closed. -/
theorem nonempty (hp : p.Prime) [IsAlgClosed (HahnSeries ℝ k)] : Nonempty (FexData p k) := by
  have h16 : 16 ≤ p ^ 4 := by
    have := Nat.pow_le_pow_left hp.two_le 4
    norm_num at this
    exact this
  have hq : 1 ≤ p ^ 4 := le_trans (by norm_num) h16
  -- The exponents `εⱼ`.
  have hnext : ∀ (j : ℕ) (a : ℝ), ∃ e : ℝ,
      (a < 1 → a < e) ∧ 0 < e ∧ e < 1 ∧ e / Qn (p ^ 4) j ∈ gam :=
    fun j a => exists_next_ε (Qn_pos hq j) a
  choose nxt hnxt using hnext
  obtain ⟨ε, hε0, hεs⟩ : ∃ ε : ℕ → ℝ, ε 0 = nxt 0 0 ∧
      ∀ j, ε (j + 1) = nxt (j + 1) (max (ε j) (1 - 1 / ((j : ℝ) + 1))) :=
    ⟨fun j => Nat.rec (nxt 0 0) (fun j e => nxt (j + 1) (max e (1 - 1 / ((j : ℝ) + 1)))) j,
      rfl, fun _ => rfl⟩
  have hεp : ∀ j, 0 < ε j ∧ ε j < 1 ∧ ε j / Qn (p ^ 4) j ∈ gam := by
    intro j
    cases j with
    | zero => rw [hε0]; exact (hnxt 0 0).2
    | succ j => rw [hεs]; exact (hnxt _ _).2
  have hmax : ∀ j : ℕ, max (ε j) (1 - 1 / ((j : ℝ) + 1)) < 1 := fun j =>
    max_lt (hεp j).2.1 (by have : 0 < 1 / ((j : ℝ) + 1) := by positivity
                           linarith)
  have hεmono : StrictMono ε := strictMono_nat_of_lt_succ fun j => by
    rw [hεs]
    exact (le_max_left _ _).trans_lt ((hnxt _ _).1 (hmax j))
  -- The exponents `θₙ`.
  have hθ : ∀ n : ℕ, ∃ g ∈ gam, kap (p ^ 4) n < g ∧ g < kap (p ^ 4) n + 1 / (qn (p ^ 4) n : ℝ) :=
    fun n => exists_between_gam (lt_add_of_pos_right _ (one_div_pos.2
      (Nat.cast_pos.2 (one_le_qn hq n))))
  choose θ hθm hθb using hθ
  -- The roots `sₙ`.
  have hz : xM k 0 ≠ 0 := by
    rw [xM, Ne, single_eq_zero_iff]
    exact one_ne_zero
  have hroot : ∀ (n : ℕ) (b : HahnSeries ℝ k), ∃ y : HahnSeries ℝ k,
      y ^ qn (p ^ 4) n - xM k 0 * y = b := fun n b =>
    exists_pow_sub_mul_eq (le_trans (by norm_num) (h16.trans (le_qn _ n))) hz b
  choose root hroot using hroot
  obtain ⟨s, hs0, hss⟩ : ∃ s : ℕ → HahnSeries ℝ k, s 0 = seqSeries ε hεmono (fun _ => 1) ∧
      ∀ n, s (n + 1) = root (n + 1) (s n - cn k (p ^ 4) ε (n + 1)) :=
    ⟨fun n => Nat.rec (seqSeries ε hεmono (fun _ => 1))
      (fun n y => root (n + 1) (y - cn k (p ^ 4) ε (n + 1))) n, rfl, fun _ => rfl⟩
  refine ⟨{
    q₁ := p ^ 4, r := 4, q₁_eq := rfl, le_q₁ := h16, ε := ε, ε_mono := hεmono,
    ε_zero_pos := (hεp 0).1, ε_lt_one := fun j => (hεp j).2.1, one_sub_lt_ε := ?_,
    ε_div_mem := fun j => (hεp j).2.2, θ := θ, θ_mem := fun n _ => hθm n,
    kap_lt_θ := fun n _ => (hθb n).1, θ_lt := fun n _ => (hθb n).2, s := s, s_zero := hs0,
    s_root := ?_ }⟩
  · intro j hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [hεs]
    push_cast
    exact (le_max_right _ _).trans_lt ((hnxt _ _).1 (hmax i))
  · intro n hn
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel, hss]
    exact hroot _ _

variable [IsAlgClosed k] [CharP k p] [IsAlgClosed (HahnSeries ℝ k)]

/-- `aₙ₊₁ - aₙ = mₙsₙ₊₁`, so `ρₙ = θ₁ + ⋯ + θₙ + σₙ₊₁`, from `TowerValuation`. -/
theorem orderTop_an_succ_sub (hT : TowerValuation.{u} p) (D : FexData p k) (n : ℕ) :
    (an k D.θ D.s (n + 1) - an k D.θ D.s n).orderTop =
      (((∑ i ∈ Finset.range n, D.θ (i + 1)) + sig D.q₁ D.ε (n + 1) : ℝ) : WithTop ℝ) := by
  rw [an, an, Finset.sum_range_succ, add_sub_cancel_left, orderTop_mul, mn, orderTop_single_one,
    hT k D (n + 1) (by omega), ← WithTop.coe_add]

/-- **Theorem 9.71.8, part 2, first half**: `ρₙ` increases strictly, since `θₙ₊₁ > κₙ₊₁ > σₙ₊₁`. -/
theorem strictMono_rho (hT : TowerValuation.{u} p) (D : FexData p k) :
    StrictMono fun n => (an k D.θ D.s (n + 1) - an k D.θ D.s n).orderTop := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [orderTop_an_succ_sub hT, orderTop_an_succ_sub hT, WithTop.coe_lt_coe, Finset.sum_range_succ]
  have hq1 : 1 ≤ D.q₁ := le_trans (by norm_num) D.le_q₁
  have hq : (16 : ℝ) ≤ qn D.q₁ (n + 1) := by exact_mod_cast D.le_q₁.trans (le_qn _ _)
  have hQ : (qn D.q₁ (n + 1) : ℝ) ≤ Qn D.q₁ (n + 1) := by
    have h := Qn_pos hq1 n
    rw [Qn, Finset.prod_range_succ]
    exact_mod_cast Nat.le_mul_of_pos_left _ h
  have hε := D.ε_lt_one (n + 1)
  have hε0 := D.ε_zero_pos.trans_le (D.ε_mono.monotone (Nat.zero_le (n + 1)))
  have hσ : sig D.q₁ D.ε (n + 1) < kap D.q₁ (n + 1) := by
    rw [sig, kap, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_lt_mul_of_pos_right hε (by linarith : (0 : ℝ) < qn D.q₁ (n + 1) - 1)]
  have hθ := D.kap_lt_θ (n + 1) (by omega)
  have hσ2 : 0 < sig D.q₁ D.ε (n + 1 + 1) :=
    div_pos (D.ε_zero_pos.trans_le (D.ε_mono.monotone (Nat.zero_le _)))
      (by exact_mod_cast Qn_pos hq1 _)
  linarith

/-- **The setting exists**, from `TowerValuation`: the pseudo-limit `t₂` of `(aₙ)` exists in `HahnSeries ℝ k`. -/
theorem nonempty_fexSetting (hp : p.Prime) (hT : TowerValuation.{u} p) :
    Nonempty (FexSetting p k) := by
  obtain ⟨D⟩ := FexData.nonempty (k := k) hp
  exact ⟨{ D with
    t₂ := pseudoLimit (an k D.θ D.s) (strictMono_rho hT D).monotone
    t₂_lim := orderTop_pseudoLimit_sub (an k D.θ D.s) (strictMono_rho hT D) }⟩

end FexData

/-! ### The reduction -/

namespace FexSetting

variable {p : ℕ} {k : Type u} [Field k] [IsAlgClosed k] [CharP k p] [IsAlgClosed (HahnSeries ℝ k)]

/-- **The field of a setting is a field where exchange fails**, from the named statements. -/
theorem isExchangeFailureField (h1 : FirstLevelImmediate.{u} p) (h3 : NoAlgebraicPointNear.{u} p)
    (h4 : SecondLevelImmediate.{u} p) (h6 : ReverseApproximation.{u} p)
    (h5 : TowerInHenselization.{u} p) (hC : ClosureFormFails.{u} p) (S : FexSetting p k) :
    IsExchangeFailureField k S.V S.W S.x S.u₁ S.u₂ := by
  have hF1 := h3 k S
  refine ⟨⟨S.isValueIndependent, (h1 k S).2, (h1 k S).1, h4 k S, S.transcendental_u₂ hF1,
    S.hasFiniteDistance_u₂ hF1, S.adjoin_eq_top⟩, S.hasFiniteDistance_u₁, hF1,
    S.isInClosure (h6 k S), h5 k S, hC k S⟩

end FexSetting

/-- **The field `F_ex` exists**, from `HahnAlgClosed` ([Kap42]) and the named statements of Lemma 9.5.47, Theorem 9.71.8 and Theorem 9.71.9. -/
theorem exchangeFailureFieldExists_of {p : ℕ} (hp : p.Prime) (hH : HahnAlgClosed.{u})
    (hT : TowerValuation.{u} p) (h1 : FirstLevelImmediate.{u} p)
    (h3 : NoAlgebraicPointNear.{u} p) (h4 : SecondLevelImmediate.{u} p)
    (h6 : ReverseApproximation.{u} p) (h5 : TowerInHenselization.{u} p)
    (hC : ClosureFormFails.{u} p) : ExchangeFailureFieldExists.{u} p := by
  have : Fact p.Prime := ⟨hp⟩
  let k := AlgebraicClosure (ULift.{u} (ZMod p))
  have : IsAlgClosed (HahnSeries ℝ k) := hH k
  obtain ⟨S⟩ := FexData.nonempty_fexSetting (k := k) hp hT
  have : IsAlgClosed S.Om := IsAlgClosure.isAlgClosed S.F
  exact ⟨k, S.F, S.Om, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, S.V,
    S.W, 2, S.x,
    S.u₁, S.u₂, S.comap_W, S.algebraMap_mem_V, S.ringKrullDim_V,
    S.isExchangeFailureField h1 h3 h4 h6 h5 hC⟩

end T5ExchangeFailureHahn

end Singularity
