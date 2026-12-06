/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T9Family
import Singularity.Valuation.T9PolynomialState

/-!
# The chart form of Theorem 3.58.7, for Target T5

This file is part of the Lean plan of Target T5 (milestone S13, issue #678). It gives a chart form of Theorem 3.58.7 of the handbook (Volume 9, the step of transcendental type). The theorem `Singularity.T9Family.stepOfTranscendentalType` gives only the property M of `E(t)`. The proof of M(F_ex) in the note q65 (Lemma 3.1 and repair R1) needs more: the chart `t' = (t - c)/μ`, the ring `R' = R_E[t']` localized, the fact that the parameters of `R'` come from the base `R_E`, and a set `Σ_E` that is larger than the set of Taylor coefficients. This file exports all of these.

## Main definitions

* `chartVar t c μ`: the chart `t' = (t - c)/μ`.
* `IsChart W R D t' R' ι`: the ring `R'` is `R[t']` localized at `(𝔪, t')`, with the parameters `ι(D)` from the base. It is the conclusion of Lemma 3.45.17 of the handbook for one variable.
* `IsChartStep W A₀ D₀ t S c μ`: the conclusion of the chart form of Theorem 3.58.7 for the center `c` and the scale `μ`.

## Main results

* `exists_isChart`: Lemma 3.45.17 for one variable, in the form `IsChart`.
* `IsChart.coe_mem_range`, `IsChart.isMonomial_map` and `IsChart.isTotallyOrdered_map`: the parameters of `R'` come from the base, and monomials and the total order of the base go to `R'`.
* `isChartStep_of_isTranscendentalPseudoLimit`: the chart form of Theorem 3.58.7 for a sequence.
* `stepOfTranscendentalType_chart`: the chart form of Theorem 3.58.7 for a family with each index set, for a valuation of rank one.
* `valuation_coeff_prod_X_sub_C`, `prod_X_sub_C_comp_C_mul_X`, `eval_mul_eq` and `exists_chartRelation`: the algebraic core of Lemma 3.2 of the note q65. For roots `w` with `ν(w) > ν(μ)`, the polynomial `∏_w (X - w)` at `μ X` is `μ^N Q` with `Q = X^N + Σ_{d < N} κ_d X^d` monic and `ν(κ_d) > 0`.
* `map_eq_X_pow`: the closed fibre of Proposition 3.3 of the note q65. A monic `Q` whose lower coefficients lie in an ideal `I` is `X^N` modulo `I`.
* `exists_basisSum_eq`, `eq_zero_of_basisSum_eq_zero` and `existsUnique_sum_pow_mul_aeval`: the algebraic core of (QF) in Proposition 3.3 of the note q65. For `f` monic of degree `N > 0` over `A` and `t` transcendental over `A`, the ring `A[t]` is free over `A[f(t)]` with the basis `1, t, …, t^{N-1}`.

## The proof

This is the proof of Theorem 3.58.7 in the handbook, with the order of choices of Lemma 3.1 of the note q65.

1. Write each `s ∈ S` as `g_s(t)/h_s(t)` and let `Z` be the finite set of the polynomials `g_s`, `h_s` and `g_s h_{s'}` for `s, s' ∈ S`.
2. Lemma 3.58.6 (`Singularity.T9TaylorBound.exists_taylorBound`) gives `n₀` such that for `n₀ ≤ m < n` the center `c = c_n` and the scale `μ = c_n - c_m` give the Taylor bound for `Z`.
3. For each finite set `Σ_K` of nonzero elements of `E`, the property M of `E` gives a later state `(R_E, D_E)` in which `Σ_K ∪ Σ_E` is monomial and totally ordered. Here `Σ_E` is the set of Taylor coefficients. This is the enlarged set of Lemma 3.1 of the note q65.
4. Lemma 3.45.17 (`exists_isChart`) gives the chart `R' = R_E[t']` localized, with the parameters `ι(D_E)`.
5. Steps 3 to 5 of the proof of Theorem 3.58.7 give that each `s ∈ S` is a monomial of `(R_E, D_E)` times a unit of `R'`, a monomial of `(R', ι(D_E))`, and that `S` is totally ordered in `R'`.

For (QF), write `p = Σ_{i < N} X^i q_i(f)` by division by the monic `f` and induction on the degree. For the uniqueness, reduce `Σ_{i < N} X^i q_i(f) = 0` modulo `f`. The remainder `Σ_{i < N} q_i(0) X^i` has degree less than `N`, so it is `0`, and the quotient is the same sum for the polynomials `q_i / X`. Induction on the degree of the `q_i` ends the proof.

## What is not proved

* Target T5 is not proved. No box of issue #678 is closed by this file.
* Lemma 3.2 and Proposition 3.3 of the note q65 are proved only in their algebraic core. The levels `r_n`, the additive polynomials `D_n`, the fields `V_n = K_0(r_n)` and the special states of Sections 9.85 to 9.87 are not in Lean, so the facts that `D_n` has the roots of Theorem 9.71.9, part 1, and that `R_V` is the localization of the integral closure of `R_E[y']` are not proved.
* The property M of `F_ex` (Theorem 3.4 of the note q65) is not stated as a reduction to named statements. Its proof uses Theorem 4.5 of the note h1b, Theorem 9.85.14, Theorem 9.87.18, Proposition 9.87.21 and Corollary 9.87.23, and these need the special states and the hypotheses H1a to H1c, which are not in Lean.

## References

* The handbook, Volume 9, Section 3.58 (Lemma 3.58.6 and Theorem 3.58.7) and Section 3.45 (Lemma 3.45.17).
* The note q65, Lemma 3.1, Lemma 3.2 and Proposition 3.3, and its referee report, repair R1.
-/

open Polynomial

namespace Singularity

namespace T5ChartState

open T9Rules Classical

/-! ### The chart -/

section Chart

variable {E F : Type*} [Field E] [Field F] [Algebra E F]

/-- **The chart** (Volume 9, Theorem 3.58.7, Step 2, of the handbook, and the note q65, Lemma 3.1). The new parameter `t' = (t - c)/μ` for the center `c` and the scale `μ`. -/
noncomputable def chartVar (t : F) (c μ : E) : F :=
  (t - algebraMap E F c) / algebraMap E F μ

theorem chartVar_def (t : F) (c μ : E) :
    chartVar t c μ = (t - algebraMap E F c) / algebraMap E F μ :=
  rfl

/-- The element `t` is `c + μ t'`. -/
theorem eq_add_mul_chartVar (t : F) (c : E) {μ : E} (hμ : μ ≠ 0) :
    t = algebraMap E F c + algebraMap E F μ * chartVar t c μ := by
  have : algebraMap E F μ ≠ 0 := (_root_.map_ne_zero _).mpr hμ
  rw [chartVar_def, mul_div_cancel₀ _ this, add_sub_cancel]

variable {k : Type*} [Field k] [Algebra k E] [Algebra k F] [IsScalarTower k E F]

/-- **The chart ring** (Volume 9, Lemma 3.45.17 of the handbook for one variable, Step 3 of the proof of Theorem 3.58.7, and the note q65, Lemma 3.1). Let `R` be a `k`-subalgebra of `E`, let `D` be a finite subset of `R`, and let `t' ∈ F`. The ring `R'` with the map `ι : R → R'` is the ring `R[t']` localized at `(𝔪, t')`:

* `(R', ι(D))` is a state of `F` for `W`, so the parameters of `R'` are the images of the elements of `D` in the base;
* `ι(D)` together with `t'` is a part of a regular system of parameters of `R'`, and `dim R' = dim R + 1`;
* `ι` is the inclusion `R ⊆ F`, `t' ∈ R'`, and each unit of `R` is a unit of `R'`;
* the elements of `R'` are the quotients `p(t')/q(t')` with `p, q ∈ R[X]` and `q(0)` a unit of `R`;
* for each `r ∈ R'` the element `1 + t' r` is a unit of `R'`. -/
structure IsChart (W : ValuationSubring F) (R : Subalgebra k E) (D : Finset R) (t' : F)
    (R' : Subalgebra k F) (ι : R →+* R') : Prop where
  /-- The pair `(R', ι(D))` is a state of `F`. -/
  isState : IsState W R' (D.image ι)
  /-- The map `ι` is the inclusion inside `F`. -/
  coe_map : ∀ a : R, (ι a : F) = algebraMap E F a
  /-- The chart lies in `R'`. -/
  mem_var : t' ∈ R'
  /-- The parameters `ι(D)` and the chart are a part of a regular system of parameters. -/
  isPart : ∃ _ : IsLocalRing R', IsPartOfRegularSystemOfParameters (D.image ι ∪ {⟨t', mem_var⟩})
  /-- The dimension goes up by one. -/
  ringKrullDim_eq : ringKrullDim R' = ringKrullDim R + 1
  /-- The base lies in `R'`. -/
  le : R.map (IsScalarTower.toAlgHom k E F) ≤ R'
  /-- Rule (D): units of the base are units of `R'`. -/
  isUnit_map : ∀ a : R, IsUnit a → IsUnit (ι a)
  /-- The elements of `R'` are the quotients `p(t')/q(t')` with `q(0)` a unit. -/
  mem_iff : ∀ x : F, x ∈ R' ↔ ∃ p q : R[X], IsUnit (q.coeff 0) ∧
    x * aeval t' (q.map (algebraMap R E)) = aeval t' (p.map (algebraMap R E))
  /-- The elements `1 + t' r` are units. -/
  isUnit_one_add : ∀ r : R', IsUnit (1 + ⟨t', mem_var⟩ * r)

/-- **The chart ring exists** (Volume 9, Lemma 3.45.17 of the handbook for one variable). Let `(R, D)` be a state of `E` for the restriction of `W`, and let `t' ∈ F` be transcendental over `E` with `v(t') < 1` and `F = E(t')`. Then there is a chart ring `R'` of `t'` over `(R, D)` (`IsChart`). This is `Singularity.T9PolynomialState.exists_isState_polynomial_regular`. -/
theorem exists_isChart {W : ValuationSubring F} {R : Subalgebra k E} {D : Finset R}
    (hR : IsState (W.comap (algebraMap E F)) R D) {t' : F} (ht : Transcendental E t')
    (htv : W.valuation t' < 1) (htop : IntermediateField.adjoin E {t'} = ⊤) :
    ∃ (R' : Subalgebra k F) (ι : R →+* R'), IsChart W R D t' R' ι := by
  obtain ⟨R', ι, s, hS, hpart, hdim, hcoe, hs, hle, hunit, hmem, h1⟩ :=
    T9PolynomialState.exists_isState_polynomial_regular hR ht htv htop
  subst hs
  exact ⟨R', ι, hS, hcoe, s.2, hpart, hdim, hle, hunit, hmem, h1⟩

namespace IsChart

variable {W : ValuationSubring F} {R : Subalgebra k E} {D : Finset R} {t' : F}
  {R' : Subalgebra k F} {ι : R →+* R'}

/-- **The parameters come from the base** (the note q65, Lemma 3.1, and its referee report, repair R1). Each parameter of the chart ring `R'` is the image of an element of `D`, so it lies in the base `E`. -/
theorem coe_mem_range (h : IsChart W R D t' R' ι) {y : R'} (hy : y ∈ D.image ι) :
    ∃ x ∈ D, (y : F) = algebraMap E F x := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact ⟨x, hx, h.coe_map x⟩

/-- The base lies in `R'`. -/
theorem algebraMap_mem (h : IsChart W R D t' R' ι) {a : E} (ha : a ∈ R) : algebraMap E F a ∈ R' := by
  have := (ι ⟨a, ha⟩).2
  rwa [h.coe_map] at this

/-- **Monomials go to the chart.** A monomial of `(R, D)` maps to a monomial of `(R', ι(D))`. -/
theorem isMonomial_map (h : IsChart W R D t' R' ι) {s : E} (hs : IsMonomial R D s) :
    IsMonomial R' (D.image ι) (algebraMap E F s) :=
  T9PolynomialState.isMonomial_map ι h.coe_map hs

/-- **The total order goes to the chart.** A finite set that is totally ordered by divisibility in `R` maps to a set that is totally ordered by divisibility in `R'`. -/
theorem isTotallyOrdered_map (h : IsChart W R D t' R' ι) {S : Finset E}
    (hS : IsTotallyOrderedByDivisibility R S) :
    IsTotallyOrderedByDivisibility R' (S.image (algebraMap E F)) :=
  T9PolynomialState.isTotallyOrderedByDivisibility_map ι h.coe_map hS

end IsChart

end Chart

/-! ### The chart form of Theorem 3.58.7 -/

section Step

variable {k E F : Type*} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F] [Algebra E F]
  [IsScalarTower k E F]

/-- **The conclusion of the chart form of Theorem 3.58.7** (Volume 9, Theorem 3.58.7 of the handbook, and the note q65, Lemma 3.1). Let `(A₀, D₀)` be a state of `E`, let `t ∈ F`, and let `S` be a finite subset of `F`. The center `c ∈ E` and the scale `μ ∈ E` give a chart step for `S`:

* `μ ≠ 0`, the chart `t' = (t - c)/μ` has `v(t') < 1`, it is transcendental over `E`, and `E(t') = F`;
* for each finite set `Σ_K` of nonzero elements of `E` there is a later state `(R_E, D_E)` of `(A₀, D₀)` in which `Σ_K` is monomial and totally ordered by divisibility, with a chart ring `R'` of `t'` over `(R_E, D_E)` (`IsChart`), such that each `s ∈ S` is `a u` with `a` a monomial of `(R_E, D_E)` and `u` a unit of `R'`. So each `s ∈ S` is a monomial of `(R', ι(D_E))`, and `S` is totally ordered by divisibility in `R'`.

The set `Σ_K` is chosen after `c` and `μ`, so it can contain elements that depend on `c` and `μ`. To get `Σ_E ∪ Σ_K ∪ {1}` of Lemma 3.1 of the note q65, put `1` into `Σ_K`. -/
structure IsChartStep (W : ValuationSubring F) (A₀ : Subalgebra k E) (D₀ : Finset A₀) (t : F)
    (S : Finset F) (c μ : E) : Prop where
  /-- The scale is not `0`. -/
  ne_zero : μ ≠ 0
  /-- The chart has `v(t') < 1`. -/
  valuation_lt_one : W.valuation (chartVar t c μ) < 1
  /-- The chart is transcendental over `E`. -/
  transcendental : Transcendental E (chartVar t c μ)
  /-- The chart generates `F` over `E`. -/
  adjoin_eq : IntermediateField.adjoin E {chartVar t c μ} = ⊤
  /-- The chart ring for each enlarged set `Σ_K`. -/
  exists_chart : ∀ SK : Finset E, (∀ x ∈ SK, x ≠ 0) → ∃ (R : Subalgebra k E) (D : Finset R),
    IsLaterState (W.comap (algebraMap E F)) A₀ D₀ R D ∧ (∀ x ∈ SK, IsMonomial R D x) ∧
    IsTotallyOrderedByDivisibility R SK ∧ ∃ (R' : Subalgebra k F) (ι : R →+* R'),
      IsChart W R D (chartVar t c μ) R' ι ∧
      (∀ s ∈ S, ∃ a : E, IsMonomial R D a ∧ ∃ u : R', IsUnit u ∧ s = algebraMap E F a * u) ∧
      (∀ s ∈ S, IsMonomial R' (D.image ι) s) ∧ IsTotallyOrderedByDivisibility R' S

variable {W : ValuationSubring F} {t : F}

/-- **The chart form of Theorem 3.58.7 for a sequence** (Volume 9, Lemma 3.58.6 and Theorem 3.58.7 of the handbook, and the note q65, Lemma 3.1). Let `t ∈ F` with `F = E(t)` be a limit of a pseudo Cauchy sequence `c` in `E` of transcendental type, let `E` have the property M for the restriction of `W`, and let `(A₀, D₀)` be a state of `E`. Let `S` be a finite set of nonzero elements of `F`. Then there is `n₀` such that for all `n₀ ≤ m < n` the center `c_n` and the scale `μ = c_n - c_m` give a chart step for `S` (`IsChartStep`), and `v(μ) = v(t - c_m)`. -/
theorem isChartStep_of_isTranscendentalPseudoLimit {c : ℕ → E}
    (h : IsTranscendentalPseudoLimit W c t) (hadj : IntermediateField.adjoin E {t} = ⊤)
    (hM : HasPropertyM k (W.comap (algebraMap E F))) {A₀ : Subalgebra k E} {D₀ : Finset A₀}
    (h₀ : IsState (W.comap (algebraMap E F)) A₀ D₀) (S : Finset F) (hS : ∀ s ∈ S, s ≠ 0) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ m → m < n →
      W.valuation (algebraMap E F (c n - c m)) = W.valuation (t - algebraMap E F (c m)) ∧
      IsChartStep W A₀ D₀ t S (c n) (c n - c m) := by
  -- Each element of `F = E(t)` is a quotient of two polynomials in `t`.
  have hrep : ∀ s : F, ∃ r q : E[X], s = aeval t r / aeval t q := fun s =>
    (IntermediateField.mem_adjoin_simple_iff E s).mp (by rw [hadj]; exact IntermediateField.mem_top)
  choose num den hnd using hrep
  have hnum0 : ∀ s ∈ S, num s ≠ 0 := by
    intro s hs h0
    apply hS s hs
    rw [hnd s, h0, map_zero, zero_div]
  have hden0 : ∀ s ∈ S, den s ≠ 0 := by
    intro s hs h0
    apply hS s hs
    rw [hnd s, h0, map_zero, div_zero]
  set Z : Finset E[X] := S.image num ∪ S.image den ∪
    (S ×ˢ S).image (fun p => num p.1 * den p.2) with hZ
  have hnumZ : ∀ s ∈ S, num s ∈ Z := fun s hs => by
    rw [hZ]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs))
  have hdenZ : ∀ s ∈ S, den s ∈ Z := fun s hs => by
    rw [hZ]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs))
  have hprodZ : ∀ s ∈ S, ∀ s' ∈ S, num s * den s' ∈ Z := fun s hs s' hs' => by
    rw [hZ]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(s, s'), Finset.mk_mem_product hs hs', rfl⟩)
  have hZ0 : ∀ g ∈ Z, g ≠ 0 := by
    intro g hg
    rw [hZ, Finset.mem_union, Finset.mem_union] at hg
    rcases hg with (hg | hg) | hg
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hg
      exact hnum0 s hs
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hg
      exact hden0 s hs
    · obtain ⟨⟨s, s'⟩, hp, rfl⟩ := Finset.mem_image.mp hg
      rw [Finset.mem_product] at hp
      exact mul_ne_zero (hnum0 s hp.1) (hden0 s' hp.2)
  -- Step 1: the Taylor bound (Lemma 3.58.6).
  obtain ⟨n₀, hn₀⟩ := T9TaylorBound.exists_taylorBound h Z hZ0
  refine ⟨n₀, fun m n hm hmn => ⟨T9Kaplansky.valuation_sub_eq h hmn, ?_⟩⟩
  have hT := hn₀ m n hm hmn
  set c₀ := c n with hc₀
  set μ := c n - c m with hμ
  have htop : IntermediateField.adjoin E {chartVar t c₀ μ} = ⊤ := hT.adjoin_eq.trans hadj
  refine ⟨hT.ne_zero, hT.valuation_lt_one, hT.transcendental, htop, fun SK hSK => ?_⟩
  -- Step 1: the property M of `E` for the enlarged set `Σ_K ∪ Σ_E`.
  obtain ⟨R, D, hlater, hmonoE, hordE⟩ :=
    hM.2 A₀ D₀ h₀ (SK ∪ T9Steps.taylorCoeffs Z c₀ μ) fun x hx => by
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hSK x hx
      · exact T9Steps.ne_zero_of_mem_taylorCoeffs hx
  have hE := hlater.1
  have hordT : IsTotallyOrderedByDivisibility R (T9Steps.taylorCoeffs Z c₀ μ) :=
    fun x hx y hy => hordE x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy)
  -- Step 2: the chart ring (Lemma 3.45.17).
  obtain ⟨R', ι, hC⟩ := exists_isChart hE hT.transcendental hT.valuation_lt_one htop
  have hR : ∀ a ∈ R, algebraMap E F a ∈ R' := fun a ha => hC.algebraMap_mem ha
  have hD : ∀ x ∈ D, ∃ y ∈ D.image ι, (y : F) = algebraMap E F x :=
    fun x hx => ⟨ι x, Finset.mem_image_of_mem _ hx, hC.coe_map x⟩
  -- Step 3: each `g(t)` is `g(c₀)` times a unit of `R'`.
  have hU : T9Steps.IsUnitFactor R' t Z c₀ := by
    intro g hgZ
    have ha := hT.eval_ne_zero g hgZ
    have hval := hT.valuation_eval_eq g hgZ
    have hle : ∀ i ∈ Finset.range (g.natDegree + 1), (hasseDeriv i g).eval c₀ * μ ^ i ≠ 0 →
        W.valuation (algebraMap E F ((hasseDeriv i g).eval c₀ * μ ^ i)) ≤
          W.valuation (algebraMap E F (g.eval c₀)) := by
      intro i _ _
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact le_of_eq (by simp)
      · exact (hT.valuation_term_lt g hgZ i hi).le
    have hmem := T9Steps.div_mem_of_taylor hE hR hC.mem_var hordT hgZ (hT.aeval_eq_sum g) ha hle
    have hgt : aeval t g ≠ 0 := by
      intro h0
      rw [h0, map_zero, Valuation.zero_iff, map_eq_zero] at hval
      exact ha hval
    exact ⟨ha, hgt, hmem, T9Steps.inv_div_mem_of_taylor hC.isState ha hmem hval⟩
  -- Steps 4 and 5.
  have hmono : ∀ g ∈ Z, IsMonomial R D (g.eval c₀) := fun g hgZ =>
    hmonoE _ (Finset.mem_union_right _ (T9Steps.eval_mem_taylorCoeffs hgZ (hT.eval_ne_zero g hgZ)))
  have hcomp : ∀ g ∈ Z, ∀ g' ∈ Z,
      DividesIn R (g.eval c₀) (g'.eval c₀) ∨ DividesIn R (g'.eval c₀) (g.eval c₀) :=
    fun g hgZ g' hg'Z => hordT _ (T9Steps.eval_mem_taylorCoeffs hgZ (hT.eval_ne_zero g hgZ)) _
      (T9Steps.eval_mem_taylorCoeffs hg'Z (hT.eval_ne_zero g' hg'Z))
  obtain ⟨hmonoS, hordS⟩ := T9Steps.isMonomial_and_isTotallyOrdered hC.isState hR hD hU hmono
    hcomp num den (fun s _ => hnd s) hnumZ hdenZ hprodZ
  refine ⟨R, D, hlater, fun x hx => hmonoE x (Finset.mem_union_left _ hx),
    fun x hx y hy => hordE x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy),
    R', ι, hC, fun s hs => ?_, hmonoS, hordS⟩
  -- Each `s ∈ S` is a monomial of the base times a unit of `R'`.
  have hD0 : ∀ x ∈ D, (x : E) ≠ 0 := fun x hx => hE.ne_zero hx
  obtain ⟨han, hgn, hmn, hin⟩ := hU (num s) (hnumZ s hs)
  obtain ⟨had, hgd, hmd, hid⟩ := hU (den s) (hdenZ s hs)
  have hφn : algebraMap E F ((num s).eval c₀) ≠ 0 := (_root_.map_ne_zero _).mpr han
  have hφd : algebraMap E F ((den s).eval c₀) ≠ 0 := (_root_.map_ne_zero _).mpr had
  have hu : aeval t (num s) / algebraMap E F ((num s).eval c₀) *
      (aeval t (den s) / algebraMap E F ((den s).eval c₀))⁻¹ ∈ R' := mul_mem hmn hid
  have hu' : (aeval t (num s) / algebraMap E F ((num s).eval c₀) *
      (aeval t (den s) / algebraMap E F ((den s).eval c₀))⁻¹)⁻¹ ∈ R' := by
    rw [mul_inv, inv_inv]
    exact mul_mem hin hmd
  have hu0 : aeval t (num s) / algebraMap E F ((num s).eval c₀) *
      (aeval t (den s) / algebraMap E F ((den s).eval c₀))⁻¹ ≠ 0 :=
    mul_ne_zero (div_ne_zero hgn hφn) (inv_ne_zero (div_ne_zero hgd hφd))
  refine ⟨(num s).eval c₀ / (den s).eval c₀, (hmono _ (hnumZ s hs)).div hD0 (hmono _ (hdenZ s hs)),
    ⟨_, hu⟩, isUnit_mk_of_inv_mem hu hu' hu0, ?_⟩
  show s = algebraMap E F ((num s).eval c₀ / (den s).eval c₀) *
    (aeval t (num s) / algebraMap E F ((num s).eval c₀) *
      (aeval t (den s) / algebraMap E F ((den s).eval c₀))⁻¹)
  conv_lhs => rw [hnd s]
  rw [map_div₀]
  field_simp

variable {Λ : Type*} [LinearOrder Λ] [NoMaxOrder Λ]

/-- **The chart form of Theorem 3.58.7** (Volume 9, Lemma 3.58.6 and Theorem 3.58.7 of the handbook, and the note q65, Lemma 3.1 with repair R1). Let `W` have rank one, and let `t ∈ F` with `F = E(t)` be a limit of a pseudo Cauchy family `c` in `E` of transcendental type, indexed by `Λ` with no largest element. Let `E` have the property M for the restriction of `W`, let `(A₀, D₀)` be a state of `E`, and let `S` be a finite set of nonzero elements of `F`. Then there are a strictly increasing cofinal map `e : ℕ → Λ` and `n₀` such that for all `n₀ ≤ m < n` the center `c_{e n}` and the scale `μ = c_{e n} - c_{e m}` give a chart step for `S` (`IsChartStep`), and `v(μ) = v(t - c_{e m})`.

So the chart `t' = (t - c)/μ` has `v(t') < 1`, and for each finite set `Σ_K` of nonzero elements of `E`, chosen after `c` and `μ`, there are a later state `(R_E, D_E)` of `(A₀, D₀)` in which `Σ_K` is monomial and totally ordered, and the chart ring `R' = R_E[t']` localized, with the parameters `ι(D_E)` from the base, in which each `s ∈ S` is a monomial of the base times a unit. -/
theorem stepOfTranscendentalType_chart (hdim : ringKrullDim W = 1)
    (hadj : IntermediateField.adjoin E {t} = ⊤) {c : Λ → E}
    (hcs : IsPseudoCauchyFamily W (fun ρ => algebraMap E F (c ρ)))
    (hlim : IsPseudoLimitFamily W (fun ρ => algebraMap E F (c ρ)) t)
    (htt : IsTranscendentalTypeFamily W c) (hM : HasPropertyM k (W.comap (algebraMap E F)))
    {A₀ : Subalgebra k E} {D₀ : Finset A₀} (h₀ : IsState (W.comap (algebraMap E F)) A₀ D₀)
    (S : Finset F) (hS : ∀ s ∈ S, s ≠ 0) :
    ∃ e : ℕ → Λ, StrictMono e ∧ (∀ ρ, ∃ n, ρ < e n) ∧ ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ m → m < n →
      W.valuation (algebraMap E F (c (e n) - c (e m))) =
        W.valuation (t - algebraMap E F (c (e m))) ∧
      IsChartStep W A₀ D₀ t S (c (e n)) (c (e n) - c (e m)) := by
  have := T5Bridge.mulArchimedean_valueGroup hdim
  obtain ⟨e, he, hcof, h⟩ := T9Family.exists_isTranscendentalPseudoLimit hcs hlim htt
  exact ⟨e, he, hcof, isChartStep_of_isTranscendentalPseudoLimit h hadj hM h₀ S hS⟩

end Step

/-! ### The algebraic core of Lemma 3.2 and Proposition 3.3 of the note q65 -/

section QF

/-! #### The coefficients of a product of linear factors -/

section Coefficients

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

/-- **The coefficients of `∏ (X - w)` with small roots** (the note q65, Lemma 3.2). Let `v` be a valuation on `K`, and let `s` be a finite multiset of roots `w` with `v(w) < 1`. Then each coefficient of `∏_{w ∈ s} (X - w)` has value at most `1`, and each coefficient of degree `d < |s|` has value less than `1`. In additive notation the lower coefficients have positive value. -/
theorem valuation_coeff_prod_X_sub_C (s : Multiset K) (hs : ∀ w ∈ s, v w < 1) :
    (∀ d, v ((s.map fun w => X - C w).prod.coeff d) ≤ 1) ∧
      ∀ d < Multiset.card s, v ((s.map fun w => X - C w).prod.coeff d) < 1 := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨fun d => ?_, fun d hd => absurd hd (Nat.not_lt_zero d)⟩
    rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs
    · rw [v.map_one]
    · rw [v.map_zero]; exact zero_le
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    obtain ⟨h1, h2⟩ := ih fun w hw => hs w (Multiset.mem_cons_of_mem hw)
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, Multiset.card_cons]
    have h0 : v (((s.map fun w => X - C w).prod * (X - C a)).coeff 0) < 1 := by
      rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, mul_neg, v.map_neg,
        v.map_mul]
      exact (mul_le_of_le_one_left' (h1 0)).trans_lt ha
    refine ⟨fun d => ?_, fun d hd => ?_⟩
    · cases d with
      | zero => exact h0.le
      | succ i =>
        rw [coeff_mul_X_sub_C]
        refine (v.map_sub _ _).trans (max_le (h1 i) ?_)
        rw [v.map_mul]
        exact mul_le_one' (h1 _) ha.le
    · cases d with
      | zero => exact h0
      | succ i =>
        rw [coeff_mul_X_sub_C]
        refine (v.map_sub _ _).trans_lt (max_lt (h2 i (by omega)) ?_)
        rw [v.map_mul]
        exact (mul_le_of_le_one_left' (h1 _)).trans_lt ha

/-- **The rescaling of `∏ (X - w)`** (the note q65, Lemma 3.2). For `μ ≠ 0`, the polynomial `∏_{w ∈ s} (μ X - w)` is `μ^{|s|} ∏_{w ∈ s} (X - w/μ)`. -/
theorem prod_X_sub_C_comp_C_mul_X (s : Multiset K) {μ : K} (hμ : μ ≠ 0) :
    (s.map fun w => X - C w).prod.comp (C μ * X) =
      C (μ ^ Multiset.card s) * ((s.map fun w => w / μ).map fun w => X - C w).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comp, ih, Multiset.map_cons, Multiset.map_cons,
      Multiset.prod_cons, Multiset.card_cons, sub_comp, X_comp, C_comp, pow_succ, C_mul]
    have : C μ * X - C a = C μ * (X - C (a / μ)) := by
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hμ]
    rw [this]
    ring

/-- **The rescaling at a point** (the note q65, Lemma 3.2). For `μ ≠ 0` and `x ∈ K`, the value of `∏_{w ∈ s} (X - w)` at `μ x` is `μ^{|s|}` times the value of `∏_{w ∈ s} (X - w/μ)` at `x`. With `x = t'` and `μ t' = t - c`, this is `y' = P(t - c)/μ^N = ∏_w (t' - w/μ)`. -/
theorem eval_mul_eq (s : Multiset K) {μ : K} (hμ : μ ≠ 0) (x : K) :
    (s.map fun w => X - C w).prod.eval (μ * x) =
      μ ^ Multiset.card s * ((s.map fun w => w / μ).map fun w => X - C w).prod.eval x := by
  have h := congrArg (eval x) (prod_X_sub_C_comp_C_mul_X s hμ)
  rwa [eval_comp, eval_mul, eval_C, eval_X, eval_mul, eval_C] at h

/-- **The chart relation** (the note q65, Lemma 3.2, the algebraic core). Let `v` be a valuation on `K`, let `μ ≠ 0`, and let `P = ∏_{w ∈ s} (X - w)` have roots `w` with `v(w) < v(μ)`. In additive notation `ν(w) > ν(μ)`. Put `N = |s|`. Then `P(μ X) = μ^N Q` for a monic polynomial `Q = ∏ (X - w/μ)` of degree `N` whose coefficients have value at most `1`, and whose coefficients of degree `d < N` have value less than `1`. So for `t' ∈ K` the element `y' = P(μ t')/μ^N` is `t'^N + Σ_{d < N} κ_d t'^d` with `ν(κ_d) > 0`. -/
theorem exists_chartRelation (s : Multiset K) {μ : K} (hμ : μ ≠ 0) (hs : ∀ w ∈ s, v w < v μ) :
    ∃ Q : K[X], Q.Monic ∧ Q.natDegree = Multiset.card s ∧ (∀ d, v (Q.coeff d) ≤ 1) ∧
      (∀ d < Multiset.card s, v (Q.coeff d) < 1) ∧
      (s.map fun w => X - C w).prod.comp (C μ * X) = C (μ ^ Multiset.card s) * Q := by
  have hpos : 0 < v μ := v.pos_iff.mpr hμ
  have hs' : ∀ w ∈ s.map (fun w => w / μ), v w < 1 := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hw
    rw [map_div₀, div_lt_one₀ hpos]
    exact hs u hu
  obtain ⟨h1, h2⟩ := valuation_coeff_prod_X_sub_C v _ hs'
  rw [Multiset.card_map] at h2
  refine ⟨_, monic_multiset_prod_of_monic _ _ fun w _ => monic_X_sub_C w, ?_, h1, h2,
    prod_X_sub_C_comp_C_mul_X s hμ⟩
  rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map]

end Coefficients

/-! #### The closed fibre -/

section Fibre

variable {A : Type*} [CommRing A]

/-- **The closed fibre** (the note q65, Proposition 3.3, the closed fibre `k[t']/(t'^N)`). Let `Q` be a monic polynomial of degree `N` over `A` whose coefficients of degree `d < N` lie in the ideal `I`. Then `Q` is `X^N` modulo `I`. -/
theorem map_eq_X_pow {Q : A[X]} (hQ : Q.Monic) {I : Ideal A}
    (hI : ∀ d < Q.natDegree, Q.coeff d ∈ I) : Q.map (Ideal.Quotient.mk I) = X ^ Q.natDegree := by
  ext d
  rw [coeff_map, coeff_X_pow]
  rcases lt_trichotomy d Q.natDegree with hd | rfl | hd
  · rw [ite_eq_right hd.ne, Ideal.Quotient.eq_zero_iff_mem]
    exact hI d hd
  · rw [ite_eq_left rfl, coeff_natDegree, hQ.leadingCoeff, map_one]
  · rw [ite_eq_right hd.ne', coeff_eq_zero_of_natDegree_lt hd, map_zero]

end Fibre

/-! #### The free basis of `A[X]` over `A[f]` -/

section Basis

variable {A : Type*} [CommRing A] {f : A[X]}

/-- The polynomial `Σ_{i < N} X^i q_i(f)` for `q : Fin N → A[X]`. -/
noncomputable def basisSum (f : A[X]) {N : ℕ} (q : Fin N → A[X]) : A[X] :=
  ∑ i : Fin N, X ^ (i : ℕ) * (q i).comp f

theorem basisSum_def {N : ℕ} (q : Fin N → A[X]) :
    basisSum f q = ∑ i : Fin N, X ^ (i : ℕ) * (q i).comp f :=
  rfl

/-- The sum for `q_i = a_i + X r_i` is the sum for `a` plus `f` times the sum for `r`. -/
theorem basisSum_C_add_X_mul {N : ℕ} (a : Fin N → A) (r : Fin N → A[X]) :
    basisSum f (fun i => C (a i) + X * r i) = basisSum f (fun i => C (a i)) + f * basisSum f r := by
  simp only [basisSum, Finset.mul_sum, ← Finset.sum_add_distrib, add_comp, mul_comp, C_comp, X_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- A polynomial of degree less than `N` is the sum for its coefficients. -/
theorem basisSum_C_coeff (p : A[X]) (hp : p.natDegree < f.natDegree) :
    basisSum f (fun i : Fin f.natDegree => C (p.coeff i)) = p := by
  rw [basisSum]
  conv_rhs => rw [as_sum_range' p f.natDegree hp]
  rw [← Fin.sum_univ_eq_sum_range (fun i => monomial i (p.coeff i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C_comp, ← C_mul_X_pow_eq_monomial, mul_comm]

/-- The coefficients of the sum for constants `a_i` are the `a_i`. -/
theorem coeff_basisSum_C {N : ℕ} (a : Fin N → A) (j : Fin N) :
    (basisSum f (fun i => C (a i))).coeff j = a j := by
  rw [basisSum, finsetSum_coeff, Finset.sum_eq_single j]
  · rw [C_comp, mul_comm, coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro b _ hb
    rw [C_comp, mul_comm, coeff_C_mul_X_pow, ite_eq_right]
    exact fun h => hb (Fin.ext h).symm
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- The sum for constants `a_i` has degree less than `N`. -/
theorem natDegree_basisSum_C_lt {N : ℕ} (hN : 0 < N) (a : Fin N → A) :
    (basisSum f (fun i => C (a i))).natDegree < N := by
  have : (basisSum f (fun i => C (a i))).natDegree ≤ N - 1 := by
    rw [basisSum]
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    rw [C_comp, mul_comm]
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  omega

/-- **The existence part of the free basis** (the note q65, Proposition 3.3). Let `f` be monic of degree `N > 0`. Then each polynomial `p` over `A` is `Σ_{i < N} X^i q_i(f)` for some polynomials `q_i`. -/
theorem exists_basisSum_eq (hf : f.Monic) (hN : 0 < f.natDegree) (p : A[X]) :
    ∃ q : Fin f.natDegree → A[X], basisSum f q = p := by
  have hf1 : f ≠ 1 := fun h => by
    rw [h, natDegree_one] at hN
    exact lt_irrefl 0 hN
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases hlt : n < f.natDegree
    · exact ⟨_, basisSum_C_coeff p (hn ▸ hlt)⟩
    · have hlt' : (p /ₘ f).natDegree < n := by
        rw [natDegree_divByMonic p hf, hn]
        omega
      obtain ⟨q, hq⟩ := ih _ hlt' (p /ₘ f) rfl
      refine ⟨fun i => C ((p %ₘ f).coeff i) + X * q i, ?_⟩
      rw [basisSum_C_add_X_mul (fun i => (p %ₘ f).coeff i), hq,
        basisSum_C_coeff _ (natDegree_modByMonic_lt p hf hf1), modByMonic_add_div p f]

/-- **One step of the uniqueness.** If `Σ_{i < N} X^i q_i(f) = 0` for `f` monic of degree `N > 0`, then each `q_i` has constant term `0`, and `Σ_{i < N} X^i r_i(f) = 0` for `q_i = X r_i`. -/
theorem basisSum_eq_zero_aux (hf : f.Monic) (hN : 0 < f.natDegree) {q : Fin f.natDegree → A[X]}
    (h : basisSum f q = 0) :
    (∀ i, (q i).coeff 0 = 0) ∧ basisSum f (fun i => divX (q i)) = 0 := by
  have hsplit := basisSum_C_add_X_mul (f := f) (fun i => (q i).coeff 0) (fun i => divX (q i))
  have hq : (fun i => C ((q i).coeff 0) + X * divX (q i)) = q :=
    funext fun i => by rw [add_comm, X_mul_divX_add]
  rw [hq, h] at hsplit
  have hr := natDegree_basisSum_C_lt (f := f) hN (fun i => (q i).coeff 0)
  have hg : basisSum f (fun i => divX (q i)) = 0 := by
    by_contra hg0
    have h1 := hf.natDegree_mul' hg0
    rw [eq_neg_of_add_eq_zero_right hsplit.symm, natDegree_neg] at h1
    omega
  rw [hg, mul_zero, add_zero] at hsplit
  refine ⟨fun i => ?_, hg⟩
  rw [← coeff_basisSum_C (f := f) (fun i => (q i).coeff 0) i, ← hsplit, coeff_zero]

/-- **The uniqueness part of the free basis** (the note q65, Proposition 3.3). Let `f` be monic of degree `N > 0`. If `Σ_{i < N} X^i q_i(f) = 0`, then each `q_i` is `0`. -/
theorem eq_zero_of_basisSum_eq_zero (hf : f.Monic) (hN : 0 < f.natDegree)
    {q : Fin f.natDegree → A[X]} (h : basisSum f q = 0) : ∀ i, q i = 0 := by
  suffices H : ∀ B : ℕ, ∀ q : Fin f.natDegree → A[X], (∀ i, (q i).natDegree ≤ B) →
      basisSum f q = 0 → ∀ i, q i = 0 from
    H (Finset.univ.sup fun i => (q i).natDegree) q
      (fun i => Finset.le_sup (f := fun i => (q i).natDegree) (Finset.mem_univ i)) h
  intro B
  induction B with
  | zero =>
    intro q hq h i
    rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.mp (hq i)), (basisSum_eq_zero_aux hf hN h).1 i,
      map_zero]
  | succ B ih =>
    intro q hq h i
    obtain ⟨h0, hd⟩ := basisSum_eq_zero_aux hf hN h
    have h1 : divX (q i) = 0 := ih (fun i => divX (q i)) (fun j => by
      show (divX (q j)).natDegree ≤ B
      rw [natDegree_divX_eq_natDegree_tsub_one]
      have := hq j
      omega) hd i
    rw [← X_mul_divX_add (q i), h1, h0 i, mul_zero, map_zero, add_zero]

variable {L : Type*} [CommRing L] [Algebra A L]

/-- The sum `Σ_{i < N} X^i q_i(f)` at `t` is `Σ_{i < N} t^i q_i(f(t))`. -/
theorem aeval_basisSum (t : L) {N : ℕ} (q : Fin N → A[X]) :
    aeval t (basisSum f q) = ∑ i : Fin N, t ^ (i : ℕ) * aeval (aeval t f) (q i) := by
  simp only [basisSum, map_sum, map_mul, map_pow, aeval_X, aeval_comp]

/-- **The free basis** (the note q65, Proposition 3.3, the claim that `R_E[t']` is free of rank `N` over `R_E[y']`, in the algebraic form). Let `f` be a monic polynomial of degree `N > 0` over `A`, let `t` be transcendental over `A`, and put `y = f(t)`. Then each element `p(t)` of `A[t]` is `Σ_{i < N} t^i q_i(y)` for exactly one family of polynomials `q_i` over `A`. So `A[t]` is free over `A[y]` with the basis `1, t, …, t^{N-1}`.

In the note q65, `A = R_E`, `t = t'` and `f = Q` is the monic polynomial `t'^N + Σ_{d < N} κ_d t'^d` of Lemma 3.2 (`exists_chartRelation`). Its coefficients lie in `R_E` by the choice of `Σ_K` in Lemma 3.1. -/
theorem existsUnique_sum_pow_mul_aeval (hf : f.Monic) (hN : 0 < f.natDegree) {t : L}
    (ht : Transcendental A t) (p : A[X]) :
    ∃! q : Fin f.natDegree → A[X],
      aeval t p = ∑ i : Fin f.natDegree, t ^ (i : ℕ) * aeval (aeval t f) (q i) := by
  obtain ⟨q, hq⟩ := exists_basisSum_eq hf hN p
  refine ⟨q, by rw [← hq, aeval_basisSum (f := f) t], fun q' hq' => funext fun i => ?_⟩
  have h : aeval t (basisSum f (q' - q)) = aeval t (0 : A[X]) := by
    have e : ∀ i : Fin f.natDegree, t ^ (i : ℕ) * aeval (aeval t f) ((q' - q) i) =
        t ^ (i : ℕ) * aeval (aeval t f) (q' i) - t ^ (i : ℕ) * aeval (aeval t f) (q i) :=
      fun i => by rw [Pi.sub_apply, map_sub, mul_sub]
    rw [aeval_basisSum (f := f) t, Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib,
      ← hq', ← aeval_basisSum (f := f) t, hq, sub_self, map_zero]
  have := eq_zero_of_basisSum_eq_zero hf hN (transcendental_iff_injective.mp ht h) i
  rwa [Pi.sub_apply, sub_eq_zero] at this

end Basis

end QF

end T5ChartState

end Singularity
