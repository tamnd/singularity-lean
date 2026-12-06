/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5KrasnerChartParts
import Singularity.Valuation.T5DenseTower

/-!
# Theorem 9.85.14, Steps 1 to 4: the chart solves the problem, for Target T5

This file is a step to Target T5 (milestone S13, issue #678). It proves the named statement `T5KrasnerChartParts.ChartSolves` (Theorem 9.85.14, Steps 1 to 4, of the handbook) from the data that Steps 1 to 3 give. This statement is a part of `T5LemmaQFSteps.QFStepFourData` and of `T5KrasnerChartParts.KrasnerChoices`.

`ChartSolves` says that each polynomial chart `T = R_V[ω]_{(𝔪, ω)}` of a state `(R_V, D_V)` of `V` solves the problem `(A₀, D₀, P)` of `F`, if `(T, D_V)` is a state of `G`. This is not true for each state of `V`: the state must come from Step 3 of the proof of Theorem 9.85.14. The named statement `ChartData` holds these data:

* Step 1: a finite set `Σ' ⊆ F` with `1 ∈ Σ'`, `D₀ ⊆ Σ'` and `P ⊆ Σ'`, such that `A₀` lies in the localization at the elements of value 1 of each ring that contains the elements of `Σ'` of value at most 1. It is proved in `exists_problemSet`.
* Lemma 9.85.12: for each `s ∈ Σ'` an element `s_V ∈ V` and polynomials `p, q` over `R_V` with constant term 1 and `s q(ω) = s_V p(ω)` (`HasChartExpansion`). It is proved in `hasChartExpansion_of_approx` from `t = b + π ω` and the coefficients `c_{P,i} ∈ R_V`.
* Step 3: each `s_V` is a monomial of `(R_V, D_V)`, and the `s_V` are totally ordered by divisibility in `R_V`. It is proved in `chartData_of_approx` from the set `Σ_V`, and in `exists_chartData_of_hasPropertyM` from M(`V`).

Step 4 is `chartSolves_of_chartData`: the data give `ChartSolves`.

## Main definitions

* `HasChartExpansion`: `s q(ω) = s_V p(ω)` with `p, q` over `R_V` and `p(0) = q(0) = 1`.
* `sigmaV`: the set `Σ_V` of Step 3: `1`, the quotients `P_s(b)/Q_s(b)` and the nonzero coefficients `c_{P,i}`.
* The named statement `ChartData`, which is not an axiom: the data of Steps 1 to 3 for a state `(R_V, D_V)` of `V` and the element `ω`.

## Main results

* `exists_unit_of_hasChartExpansion`: **Lemma 9.85.12**, the element `u_P/u_Q` is a unit of the chart `T`.
* `monomial_and_dividesIn_of_chart`: **Theorem 9.85.14, Step 4**, the monomials and the divisibility go from `R_V` to `T`.
* `chartSolves_of_chartData`: **Theorem 9.85.14, Steps 1 to 4**, `ChartSolves` from `ChartData`.
* `exists_problemSet`: **Theorem 9.85.14, Step 1**, the set `Σ'`.
* `exists_chartPoly`, `hasChartExpansion_of_approx`: **Lemma 9.85.12**, `P(t) = P(b) u_P` with `u_P = 1 + Σ_{i ≥ 1} c_{P,i} ω^i`.
* `chartData_of_approx`: **Theorem 9.85.14, Step 3**, `ChartData` from a state of `V` in which `Σ_V` is monomial and totally ordered.
* `exists_chartData_of_hasPropertyM`: **Theorem 9.85.14, Step 3**, one use of M(`V`).
* `chartSolves_of_approx`: **Theorem 9.85.14, Steps 1 to 4**, `ChartSolves` from Step 1, the approximation of Step 2 and the state of Step 3.

## What is open

`ChartData` is not proved in Lean for the data of `QFStepFourData`. In Section 9.100 the state `(R_V, D_V)` comes from Lemma 9.100.5, parts 1 and 2 (item (d) of the proof of Theorem 9.100.10), and the approximation `t₁ = b + π ω` with the bounds of Step 2 comes from Construction 9.96.9, Steps 1 to 6. These are the other parts of `QFStepFourData`. Since `QFStepFourData` holds `Transcendental V ω`, its part `ChartSolves` can be replaced by `ChartData` (`chartSolves_of_chartData`).

## References

* The handbook, Volume 9, Section 9.85: Setting 9.85.11, Lemma 9.85.12 and Theorem 9.85.14. Section 9.100: the proof of Theorem 9.100.10, items (d) and (g).
-/

open Polynomial Classical

namespace Singularity

namespace T5ChartSolves

open T9Rules T5ValueAscent T2MonomialTransform T5DescentStates T5PolynomialChart
  T5KrasnerChartParts T5DenseTower

/-! ### Lemma 9.85.12 and Step 4: the chart `T` -/

section Chart

variable {k V G : Type*} [Field k] [Field V] [Field G] [Algebra k V] [Algebra V G] [Algebra k G]
  [IsScalarTower k V G] {RV : Subalgebra k V} {ω : G} {T : Subalgebra k G}

variable (RV) in
/-- **The chart expansion of an element** (Volume 9, Lemma 9.85.12 and Theorem 9.85.14, Step 4, of the handbook). The element `s ∈ G` is `s_V u_P / u_Q` with `u_P = p(ω)` and `u_Q = q(ω)` for polynomials `p, q` over `R_V` with `p(0) = q(0) = 1`. In the handbook `s = P_s(t)/Q_s(t)`, `s_V = P_s(b)/Q_s(b)` and `p = 1 + Σ_{i ≥ 1} c_{P_s,i} X^i`. -/
def HasChartExpansion (ω s : G) (sV : V) : Prop :=
  ∃ p q : RV[X], p.coeff 0 = 1 ∧ q.coeff 0 = 1 ∧
    s * aeval ω (q.map (algebraMap RV V)) = algebraMap V G sV * aeval ω (p.map (algebraMap RV V))

omit [IsScalarTower k V G] in
/-- A polynomial in `ω` over `R_V` lies in the polynomial chart `T` of `R_V` and `ω`. -/
theorem aeval_mem_of_isPolynomialChart (hT : IsPolynomialChart RV ω T) (p : RV[X]) :
    aeval ω (p.map (algebraMap RV V)) ∈ T :=
  (hT _).2 ⟨p, 1, by rw [coeff_one_zero]; exact isUnit_one,
    by rw [Polynomial.map_one, map_one, mul_one]⟩

omit [Algebra k G] [IsScalarTower k V G] in
/-- If `ω` is transcendental over `V`, then a polynomial over `R_V` with constant term 1 does not vanish at `ω`. -/
theorem aeval_ne_zero_of_coeff_zero (htr : Transcendental V ω) {p : RV[X]} (hp : p.coeff 0 = 1) :
    aeval ω (p.map (algebraMap RV V)) ≠ 0 := by
  intro h
  refine htr ⟨_, fun h0 => ?_, h⟩
  have h1 := congrArg (coeff · 0) h0
  simp [coeff_map, hp] at h1

omit [IsScalarTower k V G] in
/-- If `p` over `R_V` has the constant term 1, then `1/p(ω)` lies in the polynomial chart `T`. -/
theorem inv_aeval_mem_of_isPolynomialChart (hT : IsPolynomialChart RV ω T)
    (htr : Transcendental V ω) {p : RV[X]} (hp : p.coeff 0 = 1) :
    (aeval ω (p.map (algebraMap RV V)))⁻¹ ∈ T :=
  (hT _).2 ⟨1, p, by rw [hp]; exact isUnit_one,
    by rw [inv_mul_cancel₀ (aeval_ne_zero_of_coeff_zero htr hp), Polynomial.map_one, map_one]⟩

omit [IsScalarTower k V G] in
/-- **Lemma 9.85.12, the units `u_P`** (Volume 9 of the handbook). If `s = s_V p(ω)/q(ω)` is a chart expansion, then `s = s_V e` with a unit `e = p(ω)/q(ω)` of the polynomial chart `T`. -/
theorem exists_unit_of_hasChartExpansion (hT : IsPolynomialChart RV ω T)
    (htr : Transcendental V ω) {s : G} {sV : V} (h : HasChartExpansion RV ω s sV) :
    ∃ e : G, s = algebraMap V G sV * e ∧ e ∈ T ∧ e⁻¹ ∈ T ∧ e ≠ 0 := by
  obtain ⟨p, q, hp, hq, hs⟩ := h
  have hp0 := aeval_ne_zero_of_coeff_zero htr hp
  have hq0 := aeval_ne_zero_of_coeff_zero htr hq
  refine ⟨aeval ω (p.map (algebraMap RV V)) * (aeval ω (q.map (algebraMap RV V)))⁻¹, ?_,
    T.mul_mem (aeval_mem_of_isPolynomialChart hT p) (inv_aeval_mem_of_isPolynomialChart hT htr hq),
    ?_, mul_ne_zero hp0 (inv_ne_zero hq0)⟩
  · rw [← mul_assoc, ← hs, mul_assoc, mul_inv_cancel₀ hq0, mul_one]
  · rw [mul_inv, inv_inv]
    exact T.mul_mem (inv_aeval_mem_of_isPolynomialChart hT htr hp)
      (aeval_mem_of_isPolynomialChart hT q)

/-- **Theorem 9.85.14, Step 4** (Volume 9 of the handbook). Let `T` be the polynomial chart of `R_V` and `ω`, with `ω` transcendental over `V`, and let `(T, ι(D_V))` be a state. Let each `f i` for `i ∈ S` have a chart expansion `f i = s_V(i) u_P / u_Q`, where the `s_V(i)` are monomials of `(R_V, D_V)` and are totally ordered by divisibility in `R_V`. Then the `f i` are monomials of `(T, ι(D_V))` and are totally ordered by divisibility in `T`. -/
theorem monomial_and_dividesIn_of_chart [DecidableEq G] (WG : ValuationSubring G)
    {DV : Finset RV} (htr : Transcendental V ω) (ι : RV →+* T)
    (hι : ∀ a : RV, (ι a : G) = algebraMap V G a)
    (hT : IsPolynomialChart RV ω T) (hst : IsState WG T (DV.image ι)) {ι' : Type*}
    (S : Finset ι') (f : ι' → G) (sV : ι' → V) (hexp : ∀ i ∈ S, HasChartExpansion RV ω (f i) (sV i))
    (hmono : ∀ i ∈ S, IsMonomial RV DV (sV i))
    (hord : ∀ i ∈ S, ∀ j ∈ S, DividesIn RV (sV i) (sV j) ∨ DividesIn RV (sV j) (sV i)) :
    (∀ i ∈ S, IsMonomial T (DV.image ι) (f i)) ∧
      ∀ i ∈ S, ∀ j ∈ S, DividesIn T (f i) (f j) ∨ DividesIn T (f j) (f i) := by
  have hRT : ∀ a ∈ RV, algebraMap V G a ∈ T := fun a ha => by
    rw [← hι ⟨a, ha⟩]
    exact (ι _).2
  have hD0 : ∀ y ∈ DV.image ι, (y : G) ≠ 0 := fun y hy => hst.ne_zero hy
  have hDV : ∀ x ∈ DV, IsMonomial T (DV.image ι) (algebraMap V G x) := fun x hx => by
    rw [← hι x]
    exact isMonomial_of_mem (Finset.mem_image_of_mem ι hx)
  choose! e he heT heinv he0 using fun i (hi : i ∈ S) =>
    exists_unit_of_hasChartExpansion hT htr (hexp i hi)
  have hdiv : ∀ i ∈ S, ∀ j ∈ S, DividesIn RV (sV i) (sV j) → DividesIn T (f i) (f j) := by
    intro i hi j hj h
    have h' : algebraMap V G (sV j) / algebraMap V G (sV i) ∈ T := DividesIn.map hRT h
    show f j / f i ∈ T
    have hkey : f j / f i = algebraMap V G (sV j) / algebraMap V G (sV i) * (e j * (e i)⁻¹) := by
      rw [he j hj, he i hi]
      ring
    rw [hkey]
    exact T.mul_mem h' (T.mul_mem (heT j hj) (heinv i hi))
  refine ⟨fun i hi => ?_, fun i hi j hj => ?_⟩
  · rw [he i hi]
    exact (IsMonomial.map hRT hD0 hDV (hmono i hi)).mul hD0
      (isMonomial_of_inv_mem (heT i hi) (heinv i hi) (he0 i hi))
  · rcases hord i hi j hj with h | h
    · exact Or.inl (hdiv i hi j hj h)
    · exact Or.inr (hdiv j hj i hi h)

omit [Algebra k G] [IsScalarTower k V G] in
/-- **Lemma 9.85.12, the expansion** (Volume 9 of the handbook). Let `t = b + π ω` with `π ≠ 0`, and let `P(b) ≠ 0` with all `c_{P,i}` for `i ≥ 1` in `R_V`. Then `P(t) = P(b) p(ω)` with `p = 1 + Σ_{i ≥ 1} c_{P,i} X^i` over `R_V`. -/
theorem exists_chartPoly {t : G} {b π : V} (hπ : π ≠ 0)
    (ht : t = algebraMap V G b + algebraMap V G π * ω) {P : V[X]} (hP : P.eval b ≠ 0)
    (hc : ∀ i, 1 ≤ i → approxCoeff P b π i ∈ RV) :
    ∃ p : RV[X], p.coeff 0 = 1 ∧
      aeval t P = algebraMap V G (P.eval b) * aeval ω (p.map (algebraMap RV V)) := by
  have hω : (t - algebraMap V G b) / algebraMap V G π = ω := by
    rw [ht, add_sub_cancel_left, mul_div_cancel_left₀ _ ((_root_.map_ne_zero _).mpr hπ)]
  have h := aeval_div_eq_one_add P t b hπ hP
  rw [hω, div_eq_iff ((_root_.map_ne_zero _).mpr hP)] at h
  refine ⟨1 + ∑ i ∈ Finset.range P.natDegree,
    C (⟨approxCoeff P b π (i + 1), hc _ (Nat.le_add_left 1 i)⟩ : RV) * X ^ (i + 1), ?_, ?_⟩
  · simp [coeff_one, coeff_X_pow]
  · rw [h, mul_comm]
    congr 1
    simp [Polynomial.map_sum, map_sum]

omit [Algebra k G] [IsScalarTower k V G] in
/-- **Lemma 9.85.12, the chart expansion of a quotient** (Volume 9 of the handbook). Let `t = b + π ω` with `π ≠ 0` and `ω` transcendental over `V`. Let `P(b) ≠ 0` and `Q(b) ≠ 0`, with all `c_{P,i}` and `c_{Q,i}` for `i ≥ 1` in `R_V`. Then `P(t)/Q(t)` has a chart expansion with `s_V = P(b)/Q(b)`. -/
theorem hasChartExpansion_of_approx (htr : Transcendental V ω) {t : G} {b π : V} (hπ : π ≠ 0)
    (ht : t = algebraMap V G b + algebraMap V G π * ω) {P Q : V[X]} (hP : P.eval b ≠ 0)
    (hQ : Q.eval b ≠ 0) (hcP : ∀ i, 1 ≤ i → approxCoeff P b π i ∈ RV)
    (hcQ : ∀ i, 1 ≤ i → approxCoeff Q b π i ∈ RV) :
    HasChartExpansion RV ω (aeval t P / aeval t Q) (P.eval b / Q.eval b) := by
  obtain ⟨p, hp, hPt⟩ := exists_chartPoly hπ ht hP hcP
  obtain ⟨q, hq, hQt⟩ := exists_chartPoly hπ ht hQ hcQ
  refine ⟨p, q, hp, hq, ?_⟩
  have hq0 := aeval_ne_zero_of_coeff_zero htr hq
  have hQb : algebraMap V G (Q.eval b) ≠ 0 := (_root_.map_ne_zero _).mpr hQ
  rw [hPt, hQt, map_div₀]
  field_simp

end Chart

/-! ### Step 3: the set `Σ_V` -/

section SigmaV

variable {k V : Type*} [Field k] [Field V] [Algebra k V]

/-- **The set `Σ_V` of Theorem 9.85.14, Step 3** (Volume 9 of the handbook). It holds `1`, the quotients `s_V = P_s(b)/Q_s(b)` for `s ∈ S`, and the nonzero coefficients `c_{P,i}` of the polynomials `P_s` and `Q_s` (`P_s = num s`, `Q_s = den s`). -/
noncomputable def sigmaV {F : Type*} (S : Finset F) (num den : F → V[X]) (b π : V) : Finset V :=
  insert 1 (S.image (fun s => (num s).eval b / (den s).eval b) ∪
    (S.biUnion fun s => (Finset.range ((num s).natDegree + 1)).image (approxCoeff (num s) b π) ∪
      (Finset.range ((den s).natDegree + 1)).image (approxCoeff (den s) b π)).filter (· ≠ 0))

variable {F : Type*} {S : Finset F} {num den : F → V[X]} {b π : V}

theorem one_mem_sigmaV : (1 : V) ∈ sigmaV S num den b π := Finset.mem_insert_self _ _

theorem quot_mem_sigmaV {s : F} (hs : s ∈ S) :
    (num s).eval b / (den s).eval b ∈ sigmaV S num den b π :=
  Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image_of_mem (fun s => (num s).eval b / (den s).eval b) hs))

theorem num_coeff_mem_sigmaV {s : F} (hs : s ∈ S) {i : ℕ}
    (hi : i ∈ Finset.range ((num s).natDegree + 1)) (h0 : approxCoeff (num s) b π i ≠ 0) :
    approxCoeff (num s) b π i ∈ sigmaV S num den b π :=
  Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)⟩, h0⟩))

theorem den_coeff_mem_sigmaV {s : F} (hs : s ∈ S) {i : ℕ}
    (hi : i ∈ Finset.range ((den s).natDegree + 1)) (h0 : approxCoeff (den s) b π i ≠ 0) :
    approxCoeff (den s) b π i ∈ sigmaV S num den b π :=
  Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)⟩, h0⟩))

/-- The elements of `Σ_V` are not zero if `P_s(b) ≠ 0` and `Q_s(b) ≠ 0` for `s ∈ S`. -/
theorem ne_zero_of_mem_sigmaV (hnum : ∀ s ∈ S, (num s).eval b ≠ 0)
    (hden : ∀ s ∈ S, (den s).eval b ≠ 0) : ∀ x ∈ sigmaV S num den b π, x ≠ 0 := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact one_ne_zero
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    exact div_ne_zero (hnum s hs) (hden s hs)
  · exact (Finset.mem_filter.mp hx).2

/-- **Rule (C) for the coefficients `c_{P,i}`** (Volume 9, Theorem 9.85.14, Step 3, of the handbook). Let `(R_V, D_V)` be a state of `V`, and let `Σ_V ∋ 1` be totally ordered by divisibility in `R_V`. If the nonzero `c_{P,i}` lie in `Σ_V` and the `c_{P,i}` for `i ≥ 1` have value at most 1, then the `c_{P,i}` for `i ≥ 1` lie in `R_V`. -/
theorem approxCoeff_mem_of_ordered {WV : ValuationSubring V} {RV : Subalgebra k V}
    {DV : Finset RV} (hRV : IsState WV RV DV) {SV : Finset V} (h1 : (1 : V) ∈ SV)
    (hord : IsTotallyOrderedByDivisibility RV SV) {P : V[X]}
    (hP : ∀ i, 1 ≤ i → approxCoeff P b π i ∈ WV)
    (hmem : ∀ i ∈ Finset.range (P.natDegree + 1), approxCoeff P b π i ≠ 0 →
      approxCoeff P b π i ∈ SV) :
    ∀ i, 1 ≤ i → approxCoeff P b π i ∈ RV := by
  intro i hi
  by_cases h0 : approxCoeff P b π i = 0
  · rw [h0]
    exact RV.zero_mem
  by_cases hdeg : i ∈ Finset.range (P.natDegree + 1)
  · exact hRV.mem_of_dividesIn (hP i hi) h0 (hord _ (hmem i hdeg h0) 1 h1)
  · exfalso
    apply h0
    rw [Finset.mem_range, not_lt] at hdeg
    rw [approxCoeff, hasseDeriv_eq_zero_of_lt_natDegree P i (by omega), eval_zero, zero_mul,
      zero_div]

end SigmaV

/-! ### Steps 1 to 4 for `ChartSolves` -/

section Solves

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] (W : ValuationSubring Ω) {G : IntermediateField F Ω}

/-- **The data of Theorem 9.85.14, Steps 1 to 3, for the chart of `R_V` and `ω`** (Volume 9 of the handbook). There are a finite set `Σ' ⊆ F` and elements `s_V ∈ V` for `s ∈ Σ'` with these properties.

* Step 1: `1 ∈ Σ'`, `D₀ ⊆ Σ'` and `P ⊆ Σ'`, and `A₀` lies in the localization at the elements of value 1 of each ring `R ⊆ G` that contains the elements of `Σ'` of value at most 1 (`exists_problemSet`).
* Lemma 9.85.12: each `s ∈ Σ'` has a chart expansion `s = s_V u_P/u_Q` (`HasChartExpansion`).
* Step 3: each `s_V` is a monomial of `(R_V, D_V)`, and the `s_V` are totally ordered by divisibility in `R_V`.

This is a named statement, not an axiom. -/
def ChartData {A₀ : Subalgebra k F} (D₀ : Finset A₀) (P : Finset F) (V : IntermediateField k G)
    (RV : Subalgebra k V) (DV : Finset RV) (ω : G) : Prop :=
  ∃ (S : Finset F) (sV : F → V), 1 ∈ S ∧ (∀ x ∈ D₀, (x : F) ∈ S) ∧ P ⊆ S ∧
    (∀ R : Subalgebra k G, (∀ a ∈ S, a ∈ W.comap (algebraMap F Ω) → algebraMap F G a ∈ R) →
      ∀ a ∈ A₀, algebraMap F G a ∈ locSubalgebra (W.comap (algebraMap G Ω)) R) ∧
    (∀ s ∈ S, HasChartExpansion RV ω (algebraMap F G s) (sV s)) ∧
    (∀ s ∈ S, IsMonomial RV DV (sV s)) ∧
    ∀ s ∈ S, ∀ s' ∈ S, DividesIn RV (sV s) (sV s') ∨ DividesIn RV (sV s') (sV s)

variable {W}

/-- **Theorem 9.85.14, Steps 1 to 4** (Volume 9 of the handbook). Let `ω` be transcendental over `V`. The data of Steps 1 to 3 (`ChartData`) give `ChartSolves`: each polynomial chart `T` of `R_V` and `ω` such that `(T, D_V)` is a state of `G` solves the problem `(A₀, D₀, P)`. The proof follows Step 4 of the handbook. Each `s ∈ Σ'` is `s_V u_P/u_Q` with a unit `u_P/u_Q` of `T`, so it is a monomial of `(T, D_V)` by rule (D), and `Σ'` is totally ordered by divisibility in `T`. The elements of `Σ'` of value at most 1 lie in `T` by rule (C), and `A₀ ⊆ T` by rule (U). -/
theorem chartSolves_of_chartData {A₀ : Subalgebra k F} {D₀ : Finset A₀} {P : Finset F}
    {V : IntermediateField k G} {RV : Subalgebra k V} {DV : Finset RV} {ω : G}
    (htr : Transcendental V ω) (h : ChartData W D₀ P V RV DV ω) :
    ChartSolves W D₀ P V RV DV ω := by
  obtain ⟨S, sV, hS1, hSD, hSP, hSA, hexp, hmono, hord⟩ := h
  intro T ι hι hchart hst
  obtain ⟨hmT, hdT⟩ := monomial_and_dividesIn_of_chart (W.comap (algebraMap G Ω)) htr ι hι hchart
    hst S (fun s => algebraMap F G s) sV hexp hmono hord
  have hST : ∀ a ∈ S, a ∈ W.comap (algebraMap F Ω) → algebraMap F G a ∈ T := by
    intro a ha haW
    by_cases h0 : a = 0
    · rw [h0, map_zero]
      exact T.zero_mem
    have haW' : algebraMap F G a ∈ W.comap (algebraMap G Ω) :=
      ValuationSubring.mem_comap.mpr (ValuationSubring.mem_comap.mp haW)
    have h1 : DividesIn T (algebraMap F G a) 1 ∨ DividesIn T 1 (algebraMap F G a) := by
      simpa only [map_one] using hdT a ha 1 hS1
    exact hst.mem_of_dividesIn haW' ((_root_.map_ne_zero _).mpr h0) h1
  refine ⟨hst, fun a ha => ?_, fun x hx => hmT _ (hSD x hx), fun s hs => hmT _ (hSP hs),
    fun s hs s' hs' => hdT _ (hSP hs) _ (hSP hs')⟩
  obtain ⟨x, hx, z, hz, hvz, hxz⟩ := hSA T hST a ha
  rw [hxz, div_eq_mul_inv]
  exact T.mul_mem hx (hst.inv_mem hz hvz)

variable (W) in
/-- **Theorem 9.85.14, Step 1** (Volume 9 of the handbook). Let `(A₀, D₀)` be a state of `F` and `P ⊆ F` finite. There is a finite set `Σ' ⊆ F` with `1 ∈ Σ'`, `D₀ ⊆ Σ'` and `P ⊆ Σ'`, whose elements are `1` or lie in `A₀` or in `P`, such that `A₀` lies in the localization at the elements of value 1 of each ring `R ⊆ G` that contains the elements of `Σ'` of value at most 1. The set `Σ'` holds a finite set of generators of `A₀` (`T5ValueAscent.exists_map_mem_locSubalgebra`), as `A₀ = C_𝔮` with `C = k[g_1, …, g_l]`. -/
theorem exists_problemSet (G : IntermediateField F Ω) {A₀ : Subalgebra k F} {D₀ : Finset A₀}
    (hA₀ : IsState (W.comap (algebraMap F Ω)) A₀ D₀) (P : Finset F) :
    ∃ S : Finset F, 1 ∈ S ∧ (∀ x ∈ D₀, (x : F) ∈ S) ∧ P ⊆ S ∧
      (∀ s ∈ S, s = 1 ∨ s ∈ A₀ ∨ s ∈ P) ∧ ((∀ s ∈ P, s ≠ 0) → ∀ s ∈ S, s ≠ 0) ∧
      ∀ R : Subalgebra k G, (∀ a ∈ S, a ∈ W.comap (algebraMap F Ω) → algebraMap F G a ∈ R) →
        ∀ a ∈ A₀, algebraMap F G a ∈ locSubalgebra (W.comap (algebraMap G Ω)) R := by
  have hess : Algebra.EssFiniteType k A₀ := by obtain ⟨_, h, -⟩ := hA₀; exact h
  obtain ⟨σ, hσ⟩ := exists_map_mem_locSubalgebra (V := W.comap (algebraMap F Ω)) A₀
    (AlgHom.id k F) (fun a ha => hA₀.valuation_eq_one_of_isUnit ha)
  refine ⟨insert 1 ((σ.image fun a : A₀ => (a : F)).filter (· ≠ 0) ∪
    D₀.image (fun x : A₀ => (x : F)) ∪ P), Finset.mem_insert_self _ _, fun x hx => ?_,
    fun s hs => ?_, fun s hs => ?_, fun hP s hs => ?_, fun R hR a ha => ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hx)))
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hs)
  · rcases Finset.mem_insert.mp hs with rfl | hs
    · exact Or.inl rfl
    rcases Finset.mem_union.mp hs with hs | hs
    · rcases Finset.mem_union.mp hs with hs | hs
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hs).1
        exact Or.inr (Or.inl a.2)
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hs
        exact Or.inr (Or.inl a.2)
    · exact Or.inr (Or.inr hs)
  · rcases Finset.mem_insert.mp hs with rfl | hs
    · exact one_ne_zero
    rcases Finset.mem_union.mp hs with hs | hs
    · rcases Finset.mem_union.mp hs with hs | hs
      · exact (Finset.mem_filter.mp hs).2
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
        exact hA₀.ne_zero hx
    · exact hP s hs
  · have hσR : ∀ a ∈ σ, AlgHom.id k F a ∈ R.comap (IsScalarTower.toAlgHom k F G) := by
      intro a haσ
      by_cases h0 : (a : F) = 0
      · rw [AlgHom.id_apply, h0]
        exact Subalgebra.zero_mem _
      exact (Subalgebra.mem_comap _ _ _).mpr (hR _ (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ haσ, h0⟩)))) (hA₀.mem a.2))
    obtain ⟨x, hx, z, hz, hvz, hxz⟩ := hσ _ hσR ⟨a, ha⟩
    have hxa : a = x / z := hxz
    refine ⟨algebraMap F G x, hx, algebraMap F G z, hz, ?_, by rw [hxa, map_div₀]⟩
    exact (valuation_comap_eq_one_iff W (algebraMap G Ω) (algebraMap F G z)).mpr
      ((valuation_comap_eq_one_iff W (algebraMap F Ω) z).mp hvz)

/-- **Theorem 9.85.14, Step 3** (Volume 9 of the handbook). Let `t = b + π ω` with `b, π ∈ V`, `π ≠ 0` and `ω` transcendental over `V`. Let `Σ'` be the set of Step 1, and let each `s ∈ Σ'` be `P_s(t)/Q_s(t)` with polynomials over `V` that satisfy the hypotheses of Lemma 9.85.12 (`T5DenseTower.IsApprox`, Step 2). Let `(R_V, D_V)` be a state of `V` in which each element of `Σ_V` is a monomial and `Σ_V` is totally ordered by divisibility. Then `ChartData` holds. The coefficients `c_{P,i}` lie in `R_V` by rule (C). -/
theorem chartData_of_approx {A₀ : Subalgebra k F} {D₀ : Finset A₀} {P : Finset F}
    {V : IntermediateField k G} {RV : Subalgebra k V} {DV : Finset RV} {ω t : G} {b π : V}
    (htr : Transcendental V ω) (hπ : π ≠ 0) (ht : t = algebraMap V G b + algebraMap V G π * ω)
    {S : Finset F} (hS1 : 1 ∈ S) (hSD : ∀ x ∈ D₀, (x : F) ∈ S) (hSP : P ⊆ S)
    (hSA : ∀ R : Subalgebra k G, (∀ a ∈ S, a ∈ W.comap (algebraMap F Ω) → algebraMap F G a ∈ R) →
      ∀ a ∈ A₀, algebraMap F G a ∈ locSubalgebra (W.comap (algebraMap G Ω)) R)
    (num den : F → V[X]) (hnd : ∀ s ∈ S, algebraMap F G s = aeval t (num s) / aeval t (den s))
    (hnum : ∀ s ∈ S, IsApprox (W.comap (algebraMap G Ω)) (num s) b π)
    (hden : ∀ s ∈ S, IsApprox (W.comap (algebraMap G Ω)) (den s) b π)
    (hRV : IsState ((W.comap (algebraMap G Ω)).comap (algebraMap V G)) RV DV)
    (hmono : ∀ x ∈ sigmaV S num den b π, IsMonomial RV DV x)
    (hord : IsTotallyOrderedByDivisibility RV (sigmaV S num den b π)) :
    ChartData W D₀ P V RV DV ω := by
  refine ⟨S, fun s => (num s).eval b / (den s).eval b, hS1, hSD, hSP, hSA, fun s hs => ?_,
    fun s hs => hmono _ (quot_mem_sigmaV hs),
    fun s hs s' hs' => hord _ (quot_mem_sigmaV hs) _ (quot_mem_sigmaV hs')⟩
  rw [hnd s hs]
  exact hasChartExpansion_of_approx htr hπ ht (hnum s hs).1 (hden s hs).1
    (approxCoeff_mem_of_ordered hRV one_mem_sigmaV hord (hnum s hs).2
      fun i hi h0 => num_coeff_mem_sigmaV hs hi h0)
    (approxCoeff_mem_of_ordered hRV one_mem_sigmaV hord (hden s hs).2
      fun i hi h0 => den_coeff_mem_sigmaV hs hi h0)

/-- **Theorem 9.85.14, Step 3, one use of M(`V`)** (Volume 9 of the handbook). With the data of `chartData_of_approx`, if M(`V`) holds, then there is a state `(R_V, D_V)` of `V` with `ChartData`. -/
theorem exists_chartData_of_hasPropertyM {A₀ : Subalgebra k F} {D₀ : Finset A₀} {P : Finset F}
    {V : IntermediateField k G} {ω t : G} {b π : V}
    (hM : HasPropertyM k ((W.comap (algebraMap G Ω)).comap (algebraMap V G)))
    (htr : Transcendental V ω) (hπ : π ≠ 0) (ht : t = algebraMap V G b + algebraMap V G π * ω)
    {S : Finset F} (hS1 : 1 ∈ S) (hSD : ∀ x ∈ D₀, (x : F) ∈ S) (hSP : P ⊆ S)
    (hSA : ∀ R : Subalgebra k G, (∀ a ∈ S, a ∈ W.comap (algebraMap F Ω) → algebraMap F G a ∈ R) →
      ∀ a ∈ A₀, algebraMap F G a ∈ locSubalgebra (W.comap (algebraMap G Ω)) R)
    (num den : F → V[X]) (hnd : ∀ s ∈ S, algebraMap F G s = aeval t (num s) / aeval t (den s))
    (hnum : ∀ s ∈ S, IsApprox (W.comap (algebraMap G Ω)) (num s) b π)
    (hden : ∀ s ∈ S, IsApprox (W.comap (algebraMap G Ω)) (den s) b π) :
    ∃ (RV : Subalgebra k V) (DV : Finset RV),
      IsState ((W.comap (algebraMap G Ω)).comap (algebraMap V G)) RV DV ∧
        ChartData W D₀ P V RV DV ω := by
  obtain ⟨⟨A, D, hAD⟩, hM2⟩ := hM
  obtain ⟨RV, DV, hlater, hmono, hord⟩ := hM2 A D hAD (sigmaV S num den b π)
    (ne_zero_of_mem_sigmaV (fun s hs => (hnum s hs).1) (fun s hs => (hden s hs).1))
  exact ⟨RV, DV, hlater.1, chartData_of_approx htr hπ ht hS1 hSD hSP hSA num den hnd hnum hden
    hlater.1 hmono hord⟩

/-- **Theorem 9.85.14, Steps 1 to 4** (Volume 9 of the handbook), from the approximation. Let `t = b + π ω` with `π ≠ 0` and `ω` transcendental over `V`. Let `Σ'` be a set of Step 1, whose elements are `P_s(t)/Q_s(t)` with the hypotheses of Lemma 9.85.12 (Step 2). Let `(R_V, D_V)` be a state of `V` in which `Σ_V` is monomial and totally ordered by divisibility (Step 3). Then the chart of `R_V` and `ω` solves the problem. -/
theorem chartSolves_of_approx {A₀ : Subalgebra k F} {D₀ : Finset A₀} {P : Finset F}
    {V : IntermediateField k G} {RV : Subalgebra k V} {DV : Finset RV} {ω t : G} {b π : V}
    (htr : Transcendental V ω) (hπ : π ≠ 0) (ht : t = algebraMap V G b + algebraMap V G π * ω)
    {S : Finset F} (hS1 : 1 ∈ S) (hSD : ∀ x ∈ D₀, (x : F) ∈ S) (hSP : P ⊆ S)
    (hSA : ∀ R : Subalgebra k G, (∀ a ∈ S, a ∈ W.comap (algebraMap F Ω) → algebraMap F G a ∈ R) →
      ∀ a ∈ A₀, algebraMap F G a ∈ locSubalgebra (W.comap (algebraMap G Ω)) R)
    (num den : F → V[X]) (hnd : ∀ s ∈ S, algebraMap F G s = aeval t (num s) / aeval t (den s))
    (hnum : ∀ s ∈ S, IsApprox (W.comap (algebraMap G Ω)) (num s) b π)
    (hden : ∀ s ∈ S, IsApprox (W.comap (algebraMap G Ω)) (den s) b π)
    (hRV : IsState ((W.comap (algebraMap G Ω)).comap (algebraMap V G)) RV DV)
    (hmono : ∀ x ∈ sigmaV S num den b π, IsMonomial RV DV x)
    (hord : IsTotallyOrderedByDivisibility RV (sigmaV S num den b π)) :
    ChartSolves W D₀ P V RV DV ω :=
  chartSolves_of_chartData htr (chartData_of_approx htr hπ ht hS1 hSD hSP hSA num den hnd hnum
    hden hRV hmono hord)

end Solves

end T5ChartSolves

end Singularity
