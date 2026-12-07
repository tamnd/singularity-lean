/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5QFChartSplit

/-!
# The Taylor data and the coefficients of `QFChartChoices`, for Target T5

This file is a step to Target T5 (milestone S13, issue #678). It works on two of the choices of `T5QFChartSplit.QFChartChoices`: the Taylor data `QFTaylorChoice` with `QFStepThreeChoice` (Lemma 9.100.5, Steps 1 to 4, with Lemmas 4.6.12 and 9.100.4 of the handbook), and the coefficients `QFCoeffChoice` (Construction 9.96.9, Step 5). It proves the parts that act on given data, and it reduces the rest to smaller named statements.

## The Taylor data

The statement `QFTaylorChoice` asks for one ring `R_V` and one element `w` such that `QFStepThreeChoice` holds for each `d ∈ K₀^×` of value below two bounds. This is stronger than what the handbook proves. In the proof of Lemma 9.100.5 the element `d` comes first, in Step 3, and the chart `u`, the element `w` and the ring `R_V` come after it, in Steps 4 to 6 (Remark 9.100.6). The element `θ = d Q(c)² / ϖ₀` of `Σ₊` depends on `d`, and Lemma 9.100.4 (d) puts it in `R₀ = k[u]_{(u)}` for the chart `u` of this `d` only. The proof of `QFChartCore` uses one `d` only (`T5QFChartSplit.exists_stepThree_of_qfTaylorChoice`). So this file replaces `QFTaylorChoice` by the weaker statement `QFTaylorChoiceOne`, with one `d`, and it proves `QFChartCore` from the choices with `QFTaylorChoiceOne` (`qfChartCore_of_qfChartChoicesOne`). It does not need the archimedean property for `d`. In rank one `QFTaylorChoice` gives `QFTaylorChoiceOne` (`qfTaylorChoiceOne_of_qfTaylorChoice`).

For `QFStepThreeChoice` this file proves:

* The bound (3b) `ν(t₂ - a) > ν(d)` from (3a) `t₂ = a + d Z₁` and `ν(Z₁) > 0` (`valuation_sub_lt_of_eq_add_mul`). So `QFStepThreeChoice` follows from the data of Lemma 9.100.3 with `ν(Z₁) > 0` in place of (3b) (`qfStepThreeChoice_of_lift`).
* The claim `ν(θ) > 0` of Step 4 (`valuation_theta_lt_one`). It holds for each choice of `c` and of a term `ϖ₀` of least value, and this is why Lemma 9.100.4 (d) applies to `θ`.
* The Taylor condition of Lemma 4.6.12 for a constant `Q` (`taylor_condition_of_natDegree_eq_zero`).

## The coefficients

The statement `QFCoeffChoice` asks that the coefficients of `Ψ_π`, `χ_v` and `χ_{1/v}` come from elements of `F ∩ R_V`. This file proves the integrality of Step 5 of Construction 9.96.9: if `ν(π) ≥ ν(β - β')` for each two distinct roots (Lemma 9.96.6, part 2) and `ν(Φ'(β)) = ν(ϖ)` for each root (Lemma 9.96.6, part 3), then each coefficient has value at least `0` (`coeff_psiPoly_mem`, `coeff_chiPoly_mem`, `coeff_chiInvPoly_mem`). The coefficients are elementary symmetric functions of elements of value at least `0`. Then rule (C) of the handbook (`mem_of_dividesIn_one`) puts each coefficient in `R_V`, if the coefficients and `1` are comparable for divisibility in `R_V`. This gives `QFCoeffChoice` (`qfCoeffChoice_of_comparable`).

`QFCoeffChoice` is not true for each ring `R_V`. It needs that the coefficients lie in the set `Σ_V` of Construction 9.96.9, Step 6, which the state makes totally ordered by divisibility. The set `T5ChartSolves.sigmaV` of `IsQFState` holds only the elements `s_V` and the `c_{P,i}`. So `qfCoeffChoice_of_comparable` keeps the comparability as a hypothesis. The state of `IsQFState` gives it when it is made for `Σ_V ∪ Ξ ∪ {1}`, as Step 6 does.

## Main definitions

* `QFTaylorChoiceOne`, `QFChartChoicesOne`: `QFTaylorChoice` and `QFChartChoices` with one element `d`.
* `qfXi`: the set of the coefficients of `Ψ_π`, `χ_v` and `χ_{1/v}`.

## Main results

* `valuation_sub_lt_of_eq_add_mul`: the bound (3b) from (3a).
* `valuation_theta_lt_one`: **Lemma 9.100.5, Step 4, the claim `ν(θ) > 0`**.
* `taylor_condition_of_natDegree_eq_zero`: the Taylor condition for a constant polynomial.
* `qfStepThreeChoice_of_lift`: `QFStepThreeChoice` with `ν(Z₁) > 0` in place of (3b).
* `qfTaylorChoiceOne_of_qfTaylorChoice`, `qfChartChoicesOne_of_qfChartChoices`: the weaker statements in rank one.
* `qfChartCore_of_qfChartChoicesOne`, `qfChartCore_of_qfChartChoicesOne_of_ringKrullDim`: `QFChartCore` from the choices with one `d`.
* `coeff_psiPoly_mem`, `coeff_chiPoly_mem`, `coeff_chiInvPoly_mem`: **Construction 9.96.9, Step 5, the integrality of `Ξ`**.
* `mem_of_dividesIn_one`: **rule (C)**: an element of value at least `0` that is comparable with `1` lies in the ring.
* `qfCoeffChoice_of_comparable`: `QFCoeffChoice` from the bounds of Lemma 9.96.6, the rationality of `Ξ` and the comparability.

## What is open

* `QFTaylorChoiceOne` itself. It needs the coordinate `V₀` of Theorem 4.6.15, part 1, the étale lift of Lemma 9.100.3 with the primitive element `t₂` (it gives `a`, `Z₁` and the ring `R₁ ∋ Z₁`), the Taylor point of Lemma 4.6.12 for `V₀` over `K₀` (in Lean, `T1Perturbation.exists_taylorPoint` gives it over a henselian monomial base), and the monomial chart of Lemma 4.6.10 that gives `w` and Lemma 9.100.4 (d) for `Σ₊`. These steps build the ring `R_V` of `IsQFState` too, so `QFTaylorChoiceOne` and `IsQFState` must be proved for the same ring.
* For `QFCoeffChoice`: the rationality of `Ξ` (the coefficients lie in `U ⊆ F ∩ V`, by the Galois argument of Step 5), the bounds of Lemma 9.96.6, parts 2 and 3, and the comparability in `R_V`.

## References

* The handbook, Volume 9, Section 9.100: Lemmas 9.100.3, 9.100.4 and 9.100.5 and Remark 9.100.6. Section 9.96: Lemma 9.96.6 and Construction 9.96.9. Section 4.6: Lemmas 4.6.10 and 4.6.12 and Theorem 4.6.15. Section 3.45: the rules (C) and (U).
-/

open Polynomial IsLocalRing Classical

namespace Singularity

namespace T5QFTaylorCoeff

open T9Rules T2MonomialTransform T5DescentStates T5PolynomialChart T5KrasnerChartParts
  T5DenseTower T5LemmaQF T5CPTwoPrime T5LemmaQFSteps T5ConstructionQF T5ChartSolves T5QFChartCore
  T5QFChartSplit Singularity.Algebra

/-! ### Steps 3 and 4 of Lemma 9.100.5 -/

section Steps

variable {F Ω Γ₀ : Type*} [Field F] [Field Ω] [Algebra F Ω] [LinearOrderedCommGroupWithZero Γ₀]

/-- **The bound (3b) from (3a)** (Volume 9, Lemma 9.100.5, Step 3, of the handbook). If `t = a + d Z` with `d ≠ 0` and `v(Z) < 1`, then `v(t - a) < v(d)`. In additive notation: `ν(Z₁) > 0` gives `ν(t₂ - a) > ν(d)`. -/
theorem valuation_sub_lt_of_eq_add_mul (v : Valuation Ω Γ₀) {t a d Z : Ω} (ht : t = a + d * Z)
    (hd : d ≠ 0) (hZ : v Z < 1) : v (t - a) < v d := by
  rw [ht, add_sub_cancel_left, map_mul]
  exact mul_lt_of_lt_one_right (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 hd)) hZ

/-- **The Taylor condition for a constant polynomial** (Volume 9, Lemma 9.100.5, Step 4, of the handbook: "if `Q` is constant, it is clear"). If `Q ≠ 0` is constant, then each point `c` is a Taylor point of `Q` for each `V₀`: the Taylor coefficients of index `j ≥ 1` are `0`, and `Q(V₀) ≠ 0`. -/
theorem taylor_condition_of_natDegree_eq_zero (v : Valuation Ω Γ₀) {Q : F[X]}
    (hQ : Q.natDegree = 0) (hQ0 : Q ≠ 0) (c : F) (V₀ : Ω) :
    ∀ j, 1 ≤ j → v (algebraMap F Ω ((taylor c Q).coeff j) * (V₀ - algebraMap F Ω c) ^ j) <
      v ((Q.map (algebraMap F Ω)).eval V₀) := by
  intro j hj
  have hQC : Q = C (Q.coeff 0) := eq_C_of_natDegree_eq_zero hQ
  have hq0 : Q.coeff 0 ≠ 0 := by
    intro h
    apply hQ0
    rw [hQC, h, C_0]
  rw [hQC, taylor_C, coeff_C, if_neg (by omega), map_zero, zero_mul, map_zero, Polynomial.map_C,
    eval_C]
  exact zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 ((_root_.map_ne_zero _).2 hq0))

/-- **Lemma 9.100.5, Step 4, the claim `ν(θ) > 0`** (Volume 9 of the handbook). Let `δ ≤ v(t₂ - α)` for each `α ∈ K₀` (in multiplicative notation), let `v(t₂ - a) < v(d) < δ`, let `c` and the coefficients of `P` and `Q` lie in `K₀`, and let `V₀ = c + ℓ e` with `v(e) ≤ 1` and `a Q(V₀) = P(V₀)`. Let `Q(c) ≠ 0` with `v(Q(c)) = v(Q(V₀))`, and let `ϖ₀ = J^{[j₀]}(c) ℓ^{j₀}` be a term of largest value among the terms `J^{[j]}(c) ℓ^j`, where `J = P Q(c) - P(c) Q`. Then `θ = d Q(c)² / ϖ₀` has `v(θ) < 1`.

The proof is the one of the handbook. The Taylor formula gives `v(J(V₀)) ≤ v(ϖ₀)`. Also `J(V₀) = Q(V₀) Q(c) (a - α₀)` with `α₀ = P(c)/Q(c) ∈ K₀`, and `v(a - α₀) = v(t₂ - α₀) > v(d)` by (3b). If `ϖ₀ = 0`, then `θ = 0`. -/
theorem valuation_theta_lt_one (v : Valuation Ω Γ₀) {K₀ : Subfield F} {δ : Γ₀} {t₂ d c ℓ : F}
    {a e V₀ : Ω} {P Q : F[X]} {j₀ : ℕ}
    (hδ : ∀ α ∈ K₀, δ ≤ v (algebraMap F Ω (t₂ - α)))
    (hta : v (algebraMap F Ω t₂ - a) < v (algebraMap F Ω d)) (hd : v (algebraMap F Ω d) < δ)
    (hc : c ∈ K₀) (hP : ∀ n, P.coeff n ∈ K₀) (hQ : ∀ n, Q.coeff n ∈ K₀)
    (hV₀ : V₀ = algebraMap F Ω c + algebraMap F Ω ℓ * e) (he : v e ≤ 1)
    (ha : a * (Q.map (algebraMap F Ω)).eval V₀ = (P.map (algebraMap F Ω)).eval V₀)
    (hQc0 : Q.eval c ≠ 0)
    (hQc : v (algebraMap F Ω (Q.eval c)) = v ((Q.map (algebraMap F Ω)).eval V₀))
    (hj₀ : ∀ j, v (algebraMap F Ω ((taylor c (step4Poly P Q c)).coeff j * ℓ ^ j)) ≤
      v (algebraMap F Ω ((taylor c (step4Poly P Q c)).coeff j₀ * ℓ ^ j₀))) :
    v (algebraMap F Ω (step4Theta P Q c ℓ d j₀)) < 1 := by
  set f := algebraMap F Ω with hf
  set J := step4Poly P Q c with hJ
  set ϖ := (taylor c J).coeff j₀ * ℓ ^ j₀ with hϖ
  set α₀ := P.eval c / Q.eval c with hα₀
  obtain ⟨h1, h2⟩ := valuation_lt_of_step3 v hδ hta hd hc hP hQ
  have hq : f (Q.eval c) ≠ 0 := (_root_.map_ne_zero f).2 hQc0
  -- `v(a - α₀) = v(t₂ - α₀)`
  have hval : v (a - f α₀) = v (f (t₂ - α₀)) := by
    have e1 : a - f α₀ = f (t₂ - α₀) - (f t₂ - a) := by rw [map_sub]; ring
    rw [e1]
    exact Valuation.map_sub_eq_of_lt_left v h1
  -- `J(V₀) = Q(V₀) Q(c) (a - α₀)`
  have hJV : (J.map f).eval V₀ = (Q.map f).eval V₀ * f (Q.eval c) * (a - f α₀) := by
    simp only [hJ, step4Poly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, eval_sub,
      eval_mul, eval_C]
    rw [← ha, hα₀, map_div₀]
    field_simp
  -- the Taylor formula at `c`
  have hexp : (J.map f).eval V₀ = ∑ j ∈ Finset.range (J.natDegree + 1),
      f ((taylor c J).coeff j * ℓ ^ j) * e ^ j := by
    rw [hf, eval_map_algebraMap, T1RationalChart.aeval_eq_sum_taylor J c V₀]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hV₀, add_sub_cancel_left, map_mul, map_pow, mul_pow]
    ring
  have hle : v ((J.map f).eval V₀) ≤ v (f ϖ) := by
    rw [hexp]
    refine Valuation.map_sum_le v fun j _ => ?_
    rw [map_mul, map_pow]
    calc v (f ((taylor c J).coeff j * ℓ ^ j)) * v e ^ j
        ≤ v (f ((taylor c J).coeff j * ℓ ^ j)) * 1 := by
          gcongr
          exact pow_le_one₀ zero_le he
      _ = v (f ((taylor c J).coeff j * ℓ ^ j)) := mul_one _
      _ ≤ v (f ϖ) := hj₀ j
  have hqpos : 0 < v (f (Q.eval c)) ^ 2 :=
    pow_pos (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 hq)) 2
  have hkey : v (f d) * v (f (Q.eval c)) ^ 2 < v (f ϖ) := by
    calc v (f d) * v (f (Q.eval c)) ^ 2 < v (f (t₂ - α₀)) * v (f (Q.eval c)) ^ 2 :=
          mul_lt_mul_of_pos_right h2 hqpos
      _ = v ((J.map f).eval V₀) := by
          rw [hJV, map_mul, map_mul, hval, ← hQc, sq, mul_comm]
      _ ≤ v (f ϖ) := hle
  rw [step4Theta, ← hJ, ← hϖ]
  by_cases hϖ0 : ϖ = 0
  · rw [hϖ0, div_zero, map_zero, map_zero]
    exact zero_lt_one
  · have hϖpos : 0 < v (f ϖ) :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 ((_root_.map_ne_zero f).2 hϖ0))
    rw [map_div₀, map_div₀, map_mul, map_mul, map_pow, map_pow]
    exact (div_lt_one₀ hϖpos).2 hkey

end Steps

/-! ### The Taylor data with one element `d` -/

section Taylor

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω]

/-- **`QFStepThreeChoice` from the data of Lemma 9.100.3** (Volume 9 of the handbook, Lemma 9.100.5, Steps 3 and 4). The bound (3b) `ν(t₂ - a) > ν(d)` of `QFStepThreeChoice` follows from `t₂ = a + d Z₁`, `d ≠ 0` and `ν(Z₁) > 0` (`valuation_sub_lt_of_eq_add_mul`). So `QFStepThreeChoice` holds if the other data are given with `ν(Z₁) > 0`, which Lemma 9.100.3, part 1, gives. -/
theorem qfStepThreeChoice_of_lift {W : ValuationSubring Ω} {G : IntermediateField F Ω}
    {V : IntermediateField k G} {RV : Subalgebra k V} {u : Finset RV} {wV : RV} {t₂ : F}
    {K₀ : Subfield F} {d : F} (c₀ : k) (Pa Qa : F[X]) (c ℓ : F) (a V₀ : Ω) (Z₁ : RV)
    (hℓ : ℓ ≠ 0) (hc₀ : c₀ ≠ 0) (hd : d ≠ 0)
    (ht₂ : algebraMap F Ω t₂ = a + algebraMap F Ω d * (((Z₁ : V) : G) : Ω))
    (hZ₁ : W.valuation (((Z₁ : V) : G) : Ω) < 1)
    (hV₀ : V₀ = algebraMap F Ω c + algebraMap F Ω ℓ * (((algebraMap k RV c₀ + wV : RV) : V) : G))
    (ha : a * (Qa.map (algebraMap F Ω)).eval V₀ = (Pa.map (algebraMap F Ω)).eval V₀)
    (hc : c ∈ K₀) (hP : ∀ n, Pa.coeff n ∈ K₀) (hQ : ∀ n, Qa.coeff n ∈ K₀)
    (hT : ∀ j, 1 ≤ j → W.valuation (algebraMap F Ω ((taylor c Qa).coeff j) *
      (V₀ - algebraMap F Ω c) ^ j) < W.valuation ((Qa.map (algebraMap F Ω)).eval V₀))
    (hR₀ : ∀ x ∈ qfSigmaPlus Pa Qa c ℓ d, W.valuation (algebraMap F Ω x) ≤ 1 →
      ∃ r : RV, ((r : V) : G) = algebraMap F G x ∧ InChartRing k u r) :
    QFStepThreeChoice W RV u wV t₂ K₀ d :=
  ⟨c₀, Pa, Qa, c, ℓ, a, V₀, Z₁, hℓ, hc₀, ht₂, hV₀, ha, hc, hP, hQ,
    valuation_sub_lt_of_eq_add_mul W.valuation ht₂ ((_root_.map_ne_zero _).2 hd) hZ₁, hT, hR₀⟩

/-- **Lemma 9.100.5, Steps 1 to 4, with one element `d`** (Volume 9 of the handbook). An element `t₂ ∈ F`, a subfield `K₀`, a nonzero lower bound `δ` for the values `w(t₂ - α)`, `α ∈ K₀`, and one element `d` with `w(d) < δ` and `QFStepThreeChoice`. In the handbook `d` is chosen in Step 3, before the chart `u`, the element `w` and the ring `R_V` (Remark 9.100.6). This is a named statement, not an axiom. -/
def QFTaylorChoiceOne (W : ValuationSubring Ω) {G : IntermediateField F Ω}
    {V : IntermediateField k G} (RV : Subalgebra k V) (u : Finset RV) (wV : RV) : Prop :=
  ∃ (t₂ : F) (K₀ : Subfield F) (δ : W.ValueGroup) (d : F),
    (∀ α ∈ K₀, δ ≤ W.valuation (algebraMap F Ω (t₂ - α))) ∧
    W.valuation (algebraMap F Ω d) < δ ∧ QFStepThreeChoice W RV u wV t₂ K₀ d

variable (k F) in
/-- **The choices of `QFChartCore` with one element `d`** (Volume 9 of the handbook: Construction 9.96.9 and Lemma 9.100.5). `T5QFChartSplit.QFChartChoices` with `QFTaylorChoiceOne` in place of `QFTaylorChoice`. This is a named statement, not an axiom.

This statement is false as stated: it fails if `F` is algebraic over `k` (`Singularity.T5RSplit.not_qfChartChoicesOne_of_isAlgebraic`), because it has no data of Setting (H). No top theorem of Target T5 takes it as a hypothesis. Use the Setting (H) forms, `Singularity.T5RSplit.qfChartChoices_of_settingH` and `Singularity.T5RSplit.lemmaQFChoices_of_settingH`. -/
def QFChartChoicesOne (W : ValuationSubring Ω) : Prop :=
  ∀ S : Finset F, (∀ s ∈ S, s ≠ 0) →
    ∃ G ∈ henselExt F W, ∃ (V : IntermediateField k G) (Φ : F[X]) (roots : Finset Ω) (b : V)
      (t₁ π : F) (ω : G) (πV : V) (num den : F → V[X]),
      IsQFLevel W S V Φ roots b t₁ π ω πV num den ∧
      ∃ (RV : Subalgebra k V) (_ : IsLocalRing RV) (u : Finset RV) (wV : RV),
        IsQFState W RV u wV (sigmaV S num den b πV) ∧ QFTaylorChoiceOne W RV u wV ∧
        QFCoeffChoice RV roots π

variable {W : ValuationSubring Ω}

/-- **`QFTaylorChoice` gives `QFTaylorChoiceOne` in rank one.** If the value group is archimedean, the element `d` is a power of the element of `K₀` of value in `(0, 1)` (`T5QFChartSplit.exists_stepThree_of_qfTaylorChoice`). -/
theorem qfTaylorChoiceOne_of_qfTaylorChoice
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {G : IntermediateField F Ω} {V : IntermediateField k G} {RV : Subalgebra k V}
    {u : Finset RV} {wV : RV} (h : QFTaylorChoice W RV u wV) : QFTaylorChoiceOne W RV u wV :=
  exists_stepThree_of_qfTaylorChoice harch h

/-- **`QFChartChoices` gives `QFChartChoicesOne` in rank one** (`qfTaylorChoiceOne_of_qfTaylorChoice`). -/
theorem qfChartChoicesOne_of_qfChartChoices
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (h : QFChartChoices k F W) : QFChartChoicesOne k F W := by
  intro S hS
  obtain ⟨G, hG, V, Φ, roots, b, t₁, π, ω, πV, num, den, hlev, RV, hloc, u, wV, hstate, htay,
    hcoef⟩ := h S hS
  exact ⟨G, hG, V, Φ, roots, b, t₁, π, ω, πV, num, den, hlev, RV, hloc, u, wV, hstate,
    qfTaylorChoiceOne_of_qfTaylorChoice harch htay, hcoef⟩

/-- **`QFChartCore` from the choices with one element `d`** (Volume 9 of the handbook: Construction 9.96.9 and Lemma 9.100.5). Let `Ω` be algebraically closed, let `HenselizationIn` hold and let the residue field of `F` be `k`. Then `QFChartChoicesOne` gives `QFChartCore`. The proof is the one of `T5QFChartSplit.qfChartCore_of_henselizationIn`, with the element `d` of `QFTaylorChoiceOne`. It does not use the archimedean property. -/
theorem qfChartCore_of_qfChartChoicesOne [IsAlgClosed Ω] (hH : HenselizationIn F W)
    (hres : ∀ x : F, W.valuation (algebraMap F Ω x) = 1 →
      ∃ c : k, W.valuation (algebraMap F Ω x - algebraMap k Ω c) < 1)
    (h : QFChartChoicesOne k F W) : QFChartCore k F W := by
  intro S hS
  obtain ⟨G, hG, V, Φ, roots, b, t₁, π, ω, πV, num, den, hlev, RV, hloc, u, wV, hstate, htay,
    hcoef⟩ := h S hS
  obtain ⟨hmonic, hirr, hmap, hb, hπ, ht₁, htr, hgen, hωv, hbV, hπV, hnd, hnum, hden⟩ := hlev
  obtain ⟨hst, hrsop, hwu, hu, hmono, hord⟩ := hstate
  obtain ⟨ϖ, hϖ, hΨ, hχ, hχi⟩ := hcoef
  obtain ⟨Ξ, hΞ, huΞ, hΨΞ, hχΞ, hχiΞ⟩ := exists_xi u hu _ _ _ hΨ hχ hχi
  obtain ⟨t₂, K₀, δ, d, hdist, hdδ, c₀, Pa, Qa, c, ℓ, a, V₀, Z₁, hℓ, hc₀, ht₂, hV₀, ha, hcK, hPK,
    hQK, hta, hT, hR₀⟩ := htay
  have hresV := exists_residue_of_isState hst fun y hy =>
    exists_residue_of_mem_henselExt hH hres hG (y : G).2 hy
  have hspan : Ideal.span (insert wV (u : Set RV)) = maximalIdeal RV := by
    rw [← Finset.coe_insert]
    exact hrsop.1
  exact ⟨G, hG, V, RV, hloc, u, wV, u, Ξ, Φ, roots, b, t₁, π, ϖ, ω, u, wV, c₀, Pa, Qa, t₂, c, ℓ,
    d, a, V₀, Z₁, K₀, δ, πV, num, den, hmonic, hirr, hmap, hb, hπ, hϖ, ht₁, htr, hgen, hωv, hbV,
    hst, hresV, hrsop, hwu, subset_refl _, hu, hΞ, hspan, huΞ, hℓ, hc₀, ht₂, hV₀, ha, hcK, hPK,
    hQK, hdist, hta, hdδ, hT, hR₀, hΨΞ, hχΞ, hχiΞ, hπV, hnd, hnum, hden, hmono, hord⟩

/-- **`QFChartCore` from the choices with one element `d`, for a valuation ring of dimension 1** (Volume 9 of the handbook: Construction 9.96.9 and Lemma 9.100.5). Under the hypotheses of `T5QFChartSplit.qfChartCore_of_ringKrullDim`, `QFChartChoicesOne` gives `QFChartCore`. Here `HenselizationIn` is `T5QFChartSplit.henselizationIn_of_ringKrullDim`. -/
theorem qfChartCore_of_qfChartChoicesOne_of_ringKrullDim [IsAlgClosed Ω]
    [Algebra.IsAlgebraic F Ω] {V : ValuationSubring F} (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1)
    (hres : ∀ x : F, W.valuation (algebraMap F Ω x) = 1 →
      ∃ c : k, W.valuation (algebraMap F Ω x - algebraMap k Ω c) < 1)
    (h : QFChartChoicesOne k F W) : QFChartCore k F W :=
  qfChartCore_of_qfChartChoicesOne (henselizationIn_of_ringKrullDim hW hV) hres h

end Taylor

/-! ### The integrality of the coefficients -/

section Integral

variable {Ω : Type*} [Field Ω] (W : ValuationSubring Ω)

/-- A factor `X - r` with `r` in the valuation ring has its coefficients in the valuation ring. -/
theorem X_sub_C_mem_lifts {r : Ω} (hr : r ∈ W) : X - C r ∈ lifts W.subtype := by
  rw [sub_eq_add_neg, ← C_neg]
  exact add_mem (X_mem_lifts _) (C_mem_lifts W.subtype ⟨-r, W.neg_mem _ hr⟩)

/-- A polynomial with its coefficients in the valuation ring: each coefficient lies in it. -/
theorem coeff_mem_of_mem_lifts {p : Polynomial Ω} (hp : p ∈ lifts W.subtype) (n : ℕ) :
    p.coeff n ∈ W := by
  obtain ⟨y, hy⟩ := (lifts_iff_coeff_lifts p).1 hp n
  rw [← hy]
  exact y.2

/-- **The coefficients of `∏ (X - r_i)`** (Volume 9, Construction 9.96.9, Step 5, of the handbook). If each `r_i` has value at least `0`, then each coefficient has value at least `0`. The coefficients are elementary symmetric functions of the `r_i`, up to sign. -/
theorem coeff_prod_X_sub_C_mem {ι : Type*} (s : Finset ι) (r : ι → Ω) (hr : ∀ i ∈ s, r i ∈ W)
    (n : ℕ) : (∏ i ∈ s, (X - C (r i))).coeff n ∈ W :=
  coeff_mem_of_mem_lifts W (Subsemiring.prod_mem _ fun i hi => X_sub_C_mem_lifts W (hr i hi)) n

variable {W}

/-- **The coefficients of `Ψ_π` have value at least `0`** (Volume 9, Construction 9.96.9, Step 5, of the handbook). If `ν(π) ≥ ν(β - β')` for each two distinct roots `β` and `β'` (Lemma 9.96.6, part 2), then each `π/(β - β')` has value at least `0`, and so does each coefficient of `Ψ_π`. -/
theorem coeff_psiPoly_mem {roots : Finset Ω} {π : Ω}
    (hπ : ∀ β ∈ roots, ∀ β' ∈ roots, β ≠ β' → W.valuation π ≤ W.valuation (β - β')) (n : ℕ) :
    (psiPoly roots π).coeff n ∈ W := by
  refine coeff_mem_of_mem_lifts W (Subsemiring.prod_mem _ fun β hβ =>
    Subsemiring.prod_mem _ fun β' hβ' => X_sub_C_mem_lifts W ?_) n
  obtain ⟨hne, hβ'r⟩ := Finset.mem_erase.1 hβ'
  have hsub : β - β' ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  rw [← W.valuation_le_one_iff, map_div₀]
  exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hsub))).2
    (hπ β hβ β' hβ'r (Ne.symm hne))

/-- **The coefficients of `χ_v` have value at least `0`** (Volume 9, Construction 9.96.9, Step 5, of the handbook). If `ν(Φ'(β)) = ν(ϖ)` for each root `β` (Lemma 9.96.6, part 3), then each `Φ'(β)/ϖ` has value `0`, and each coefficient of `χ_v` has value at least `0`. Here `Φ'(β)` is `Singularity.Algebra.nodalDiff roots β`. -/
theorem coeff_chiPoly_mem {roots : Finset Ω} {ϖ : Ω} (hϖ : ϖ ≠ 0)
    (hnd : ∀ β ∈ roots, W.valuation (nodalDiff roots β) = W.valuation ϖ) (n : ℕ) :
    (chiPoly roots ϖ).coeff n ∈ W := by
  refine coeff_mem_of_mem_lifts W (Subsemiring.prod_mem _ fun β hβ => X_sub_C_mem_lifts W ?_) n
  rw [← W.valuation_le_one_iff, map_div₀, hnd β hβ, div_self ((Valuation.ne_zero_iff _).2 hϖ)]

/-- **The coefficients of `χ_{1/v}` have value at least `0`** (Volume 9, Construction 9.96.9, Step 5, of the handbook). If `ν(Φ'(β)) = ν(ϖ)` for each root `β` (Lemma 9.96.6, part 3), then each `ϖ/Φ'(β)` has value `0`, and each coefficient of `χ_{1/v}` has value at least `0`. -/
theorem coeff_chiInvPoly_mem {roots : Finset Ω} {ϖ : Ω} (hϖ : ϖ ≠ 0)
    (hnd : ∀ β ∈ roots, W.valuation (nodalDiff roots β) = W.valuation ϖ) (n : ℕ) :
    (chiInvPoly roots ϖ).coeff n ∈ W := by
  refine coeff_mem_of_mem_lifts W (Subsemiring.prod_mem _ fun β hβ => X_sub_C_mem_lifts W ?_) n
  rw [← W.valuation_le_one_iff, map_div₀, hnd β hβ, div_self ((Valuation.ne_zero_iff _).2 hϖ)]

end Integral

/-! ### Rule (C) and the coefficients in `R_V` -/

section Coeff

/-- **Rule (C)** (Volume 9, Section 3.45 of the handbook). Let `A` be dominated by the valuation: each element of `A` that is not a unit has value less than `1` (in multiplicative notation). Let `s` have value at most `1`, and let `s` and `1` be comparable for divisibility in `A`. Then `s ∈ A`. If `1/s ∈ A`, then `1/s` has value at least `1`, so it is a unit of `A`, and `s` is its inverse. -/
theorem mem_of_dividesIn_one {k K : Type*} [Field k] [Field K] [Algebra k K]
    {Vv : ValuationSubring K} {A : Subalgebra k K}
    (hnu : ∀ a : A, ¬ IsUnit a → Vv.valuation (a : K) < 1) {s : K} (hs : Vv.valuation s ≤ 1)
    (h : DividesIn A 1 s ∨ DividesIn A s 1) : s ∈ A := by
  rcases h with h | h
  · rw [DividesIn, div_one] at h
    exact h
  · rw [DividesIn] at h
    by_cases hs0 : s = 0
    · rw [hs0]
      exact zero_mem A
    have hpos : 0 < Vv.valuation s := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hs0)
    have hu : IsUnit (⟨1 / s, h⟩ : A) := by
      by_contra hna
      have h1 := hnu _ hna
      have h2 : Vv.valuation (((⟨1 / s, h⟩ : A)) : K) = (Vv.valuation s)⁻¹ := by
        change Vv.valuation (1 / s) = _
        rw [one_div, map_inv₀]
      rw [h2] at h1
      exact absurd h1 (not_lt.2 ((one_le_inv₀ hpos).2 hs))
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    have hb' : (((⟨1 / s, h⟩ : A)) : K) * (b : K) = 1 := by
      rw [← Subalgebra.coe_mul, hb, Subalgebra.coe_one]
    change 1 / s * (b : K) = 1 at hb'
    have hbs : (b : K) = s := by
      rw [one_div, inv_mul_eq_iff_eq_mul₀ hs0, mul_one] at hb'
      exact hb'
    rw [← hbs]
    exact b.2

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω]

/-- **The set `Ξ` of Construction 9.96.9, Step 5** (Volume 9 of the handbook): the coefficients of `Ψ_π`, `χ_v` and `χ_{1/v}`. -/
def qfXi (roots : Finset Ω) (π ϖ : Ω) : Set Ω :=
  Set.range (psiPoly roots π).coeff ∪ Set.range (chiPoly roots ϖ).coeff ∪
    Set.range (chiInvPoly roots ϖ).coeff

/-- **`QFCoeffChoice` from the bounds of Lemma 9.96.6 and the comparability in `R_V`** (Volume 9 of the handbook: Construction 9.96.9, Steps 5 and 6, and Proposition 9.96.10, part 1). Let `(R_V, D_V)` be a state of `V`, and let `ϖ ∈ F^×`. Let these hold.

* `ν(π) ≥ ν(β - β')` for each two distinct roots (Lemma 9.96.6, part 2).
* `ν(Φ'(β)) = ν(ϖ)` for each root `β` (Lemma 9.96.6, part 3).
* Each element of `Ξ` comes from an element of `F` that lies in `V` (the Galois argument of Step 5: the coefficients lie in `U`).
* Each element of `V` that lies in `Ξ` is comparable with `1` for divisibility in `R_V` (the state is made for `Σ_V ⊇ Ξ ∪ {1}`, Step 6).

Then `QFCoeffChoice` holds. The elements of `Ξ` have value at least `0` (`coeff_psiPoly_mem`, `coeff_chiPoly_mem`, `coeff_chiInvPoly_mem`), so they lie in `R_V` by rule (C) (`mem_of_dividesIn_one`). -/
theorem qfCoeffChoice_of_comparable {W : ValuationSubring Ω} {G : IntermediateField F Ω}
    {V : IntermediateField k G} {RV : Subalgebra k V} {DV : Finset RV}
    (hst : IsState ((W.comap (algebraMap G Ω)).comap (algebraMap V G)) RV DV)
    {roots : Finset Ω} {π ϖ : F} (hϖ : ϖ ≠ 0)
    (hπ : ∀ β ∈ roots, ∀ β' ∈ roots, β ≠ β' →
      W.valuation (algebraMap F Ω π) ≤ W.valuation (β - β'))
    (hnd : ∀ β ∈ roots, W.valuation (nodalDiff roots β) = W.valuation (algebraMap F Ω ϖ))
    (hrat : ∀ z ∈ qfXi roots (algebraMap F Ω π) (algebraMap F Ω ϖ),
      ∃ (x : F) (y : V), (y : G) = algebraMap F G x ∧ algebraMap F Ω x = z)
    (hcomp : ∀ y : V, ((y : G) : Ω) ∈ qfXi roots (algebraMap F Ω π) (algebraMap F Ω ϖ) →
      DividesIn RV 1 y ∨ DividesIn RV y 1) :
    QFCoeffChoice RV roots π := by
  obtain ⟨-, -, -, -, hnu, -⟩ := hst
  have hϖ' : algebraMap F Ω ϖ ≠ 0 := (_root_.map_ne_zero _).2 hϖ
  -- each element of `Ξ` with value at least `0` comes from `F ∩ R_V`
  have key : ∀ z ∈ qfXi roots (algebraMap F Ω π) (algebraMap F Ω ϖ), z ∈ W →
      ∃ x : F, (∃ r : RV, ((r : V) : G) = algebraMap F G x) ∧ algebraMap F Ω x = z := by
    intro z hz hzW
    obtain ⟨x, y, hy, hx⟩ := hrat z hz
    have hyz : ((y : G) : Ω) = z := by
      rw [← hx, hy, IsScalarTower.algebraMap_apply F G Ω]
      rfl
    have hyv : ((W.comap (algebraMap G Ω)).comap (algebraMap V G)).valuation y ≤ 1 := by
      rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap,
        ValuationSubring.mem_comap]
      change ((y : G) : Ω) ∈ W
      rw [hyz]
      exact hzW
    have hyR : y ∈ RV := mem_of_dividesIn_one hnu hyv (hcomp y (by rw [hyz]; exact hz))
    exact ⟨x, ⟨⟨y, hyR⟩, hy⟩, hx⟩
  refine ⟨ϖ, hϖ, fun n => ?_, fun n => ?_, fun n => ?_⟩
  · exact key _ (Or.inl (Or.inl ⟨n, rfl⟩)) (coeff_psiPoly_mem hπ n)
  · exact key _ (Or.inl (Or.inr ⟨n, rfl⟩)) (coeff_chiPoly_mem hϖ' hnd n)
  · exact key _ (Or.inr ⟨n, rfl⟩) (coeff_chiInvPoly_mem hϖ' hnd n)

end Coeff

end T5QFTaylorCoeff

end Singularity
