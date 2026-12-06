/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5LemmaQFSteps
import Singularity.Valuation.T1RationalChart

/-!
# Lemma QF: Step 3, Proposition 4.6.13 and Lemma 9.100.4 (d), for Target T5

This file is a step to Target T5 (milestone S13, issue #678). It reduces the named statement `T5LemmaQFSteps.QFStepFourData` (Lemma 9.100.5 of the handbook up to Step 4, with Construction 9.96.9, Lemma 9.100.4 and Theorem 9.85.14) to a smaller named statement `QFChartInput`, and it proves the parts of Steps 3 and 4 of Lemma 9.100.5 that act on given data.

The statement `QFStepFourData` asks for three groups of facts that `QFChartInput` does not ask for.

* The bounds `ν(t₂ - a) > ν(t₂ - α₀)` and `ν(d) > ν(t₂ - α₀)` of Step 3. Here they come from the bound (3b) `ν(t₂ - a) > ν(d) > dist(t₂, K₀)` and from `α₀ = P(c)/Q(c) ∈ K₀` (`valuation_lt_of_step3`).
* `Q(c) ≠ 0` and `Q(V₀) = Q(c) ε_Q` with `ε_Q ≡ 1` modulo `(u)` (Lemma 9.100.4, part 1, and part 2 (b)). Here they come from the Taylor point `c` of Lemma 4.6.12 and from Lemma 9.100.4 (d) for the elements `c_{Q,j}` (`exists_epsilon_of_taylor`). The Taylor expansion is `T1RationalChart.aeval_eq_sum_taylor` (Proposition 4.6.13, Step 2).
* The residues of the `ζ_j` and the claim `θ ∈ (u)` (Lemma 9.100.4 (d) as Step 4 uses it). Here they come from the membership of the elements of `Σ₊` of value at least `0` in the ring `R₀ = k[u]_{(u)}` (`exists_residue_of_inChartRing`, `mem_span_of_inChartRing`).

## Main definitions

* `InChartRing u r`: `r` lies in the image of `R₀ = k[u]_{(u)}`, that is, `r q(u) = p(u)` with polynomials `p` and `q` over `k` and `q(0) ≠ 0`.
* `step4CQ`: the elements `c_{Q,j} = Q^{[j]}(c) ℓ^j / Q(c)` of Lemma 9.100.4, part 1.
* `qfSigmaPlus`: the set `Σ₊` of Lemma 9.100.4, part 2: the `ζ_j` and `θ` for each choice of the least term, and the `c_{Q,j}`.
* The named statement, which is not an axiom:
  * `QFChartInput`: the data of Lemma QF up to Step 4, with the bound (3b), the Taylor point of Lemma 4.6.12 and Lemma 9.100.4 (d) in place of their consequences.

## Main results

* `aeval_sub_constantCoeff_mem`: `p(u) - p(0) ∈ (u)` for a polynomial `p` over `k`.
* `exists_residue_of_inChartRing`: **Lemma 9.100.4 (d), the residue**: each element of `R₀` is a constant of `k` modulo `(u)`.
* `mem_span_of_inChartRing`: **Lemma 9.100.4 (d)**: an element of `R₀` of positive value lies in `(u)`.
* `valuation_lt_of_step3`: **Lemma 9.100.5, Step 3, the bound (3b)**.
* `exists_epsilon_of_taylor`: **Lemma 9.100.4, part 1, and part 2 (b)**: `Q(c) ≠ 0` and `Q(V₀) = Q(c) ε_Q` with `ε_Q ≡ 1` modulo `(u)`.
* `qfStepFourData_of_qfChartInput`: `QFStepFourData` from `QFChartInput`.
* `lemmaQFChoices_of_qfChartInput`: `T5CPTwoPrime.LemmaQFChoices` from `QFChartInput`.

## What is open

The statement `QFChartInput` is not proved in Lean. It holds the level and the chart of Construction 9.96.9 (Theorem 4.6.15, part 1, and Lemma 4.6.14 of Chapter 4 of the handbook), the choices of Steps 1 to 3 of Lemma 9.100.5 (the coordinate `V₀`, the elements `d` and `a`, and the bound (3b)), the Taylor point of Lemma 4.6.12 for `Q`, the monomial chart of Lemma 4.6.10 that puts `Σ₊` in `R₀` (Lemma 9.100.4 (d)), Steps 5 and 6 (the rings `R₁` and `R_V`), and Theorem 9.85.14, Steps 1 to 4 (`T5KrasnerChartParts.ChartSolves`, which `T5ChartSolves.chartSolves_of_chartData` gives from the chart data). Mathlib has no henselization inside a given field, no Kaplansky distance and no regular local rings of the étale lift, so these are kept in the named statement.

## References

* The handbook, Volume 9, Section 9.100: Lemmas 9.100.3, 9.100.4 and 9.100.5. Section 4.6: Lemma 4.6.10, Lemma 4.6.12, Proposition 4.6.13, Lemma 4.6.14 and Theorem 4.6.15. Section 9.96: Construction 9.96.9.
* The research note "cp2m3" of Target T5 and its referee reports "cp2m3-qf" and "s9100".
-/

open Polynomial IsLocalRing Classical

namespace Singularity

namespace T5ConstructionQF

open T5DescentStates T5KrasnerChartParts T5LemmaQF T5CPTwoPrime T5LemmaQFSteps

/-! ### The ring `R₀ = k[u]_{(u)}` and Lemma 9.100.4 (d) -/

section ChartRing

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]

variable (k) in
/-- **The ring `R₀ = k[u]_{(u)}` of Lemma 9.100.4** (Volume 9 of the handbook), as a property of elements. The element `r` of `R` lies in the image of `R₀`: there are polynomials `p` and `q` over `k` in the variables `u` with `q(0) ≠ 0` and `r q(u) = p(u)`. -/
def InChartRing (u : Finset R) (r : R) : Prop :=
  ∃ p q : MvPolynomial u k, MvPolynomial.constantCoeff q ≠ 0 ∧
    r * MvPolynomial.aeval (fun y : u => (y : R)) q = MvPolynomial.aeval (fun y : u => (y : R)) p

/-- A polynomial `p` over `k` has `p(g) - p(0) ∈ (g)`. -/
theorem aeval_sub_constantCoeff_mem {σ : Type*} (g : σ → R) (p : MvPolynomial σ k) :
    MvPolynomial.aeval g p - algebraMap k R (MvPolynomial.constantCoeff p) ∈
      Ideal.span (Set.range g) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have h : MvPolynomial.aeval g (p + q) - algebraMap k R (MvPolynomial.constantCoeff (p + q)) =
        (MvPolynomial.aeval g p - algebraMap k R (MvPolynomial.constantCoeff p)) +
          (MvPolynomial.aeval g q - algebraMap k R (MvPolynomial.constantCoeff q)) := by
      simp only [map_add]
      ring
    rw [h]
    exact Ideal.add_mem _ hp hq
  | mul_X p i _ =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.constantCoeff_X, mul_zero, map_zero,
      sub_zero]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- **Lemma 9.100.4 (d), the residue** (Volume 9 of the handbook). Let `(u) ⊆ m_R` in a local ring `R`. Each element `r` of `R₀ = k[u]_{(u)}` is a constant `c ∈ k` modulo `(u)`: with `r q(u) = p(u)` and `q(0) ≠ 0`, the constant is `c = p(0)/q(0)`. -/
theorem exists_residue_of_inChartRing [IsLocalRing R] {u : Finset R}
    (hu : Ideal.span (u : Set R) ≤ maximalIdeal R) {r : R} (hr : InChartRing k u r) :
    ∃ c : k, r - algebraMap k R c ∈ Ideal.span (u : Set R) := by
  obtain ⟨p, q, hq, hpq⟩ := hr
  have hg : Set.range (fun y : u => (y : R)) = (u : Set R) := Subtype.range_coe
  have hP := aeval_sub_constantCoeff_mem (k := k) (fun y : u => (y : R)) p
  have hQ := aeval_sub_constantCoeff_mem (k := k) (fun y : u => (y : R)) q
  rw [hg] at hP hQ
  have hQu : IsUnit (MvPolynomial.aeval (fun y : u => (y : R)) q) := by
    by_contra hn
    have hm := (mem_maximalIdeal _).2 hn
    have h1 := Ideal.sub_mem _ hm (hu hQ)
    rw [sub_sub_cancel] at h1
    exact (mem_maximalIdeal _).1 h1 ((IsUnit.mk0 _ hq).map (algebraMap k R))
  obtain ⟨Q', hQ'⟩ := hQu.exists_right_inv
  refine ⟨MvPolynomial.constantCoeff p / MvPolynomial.constantCoeff q, ?_⟩
  have hc : algebraMap k R (MvPolynomial.constantCoeff p) =
      algebraMap k R (MvPolynomial.constantCoeff p / MvPolynomial.constantCoeff q) *
        algebraMap k R (MvPolynomial.constantCoeff q) := by
    rw [← map_mul, div_mul_cancel₀ _ hq]
  have key : (r - algebraMap k R (MvPolynomial.constantCoeff p / MvPolynomial.constantCoeff q)) *
      MvPolynomial.aeval (fun y : u => (y : R)) q =
        (MvPolynomial.aeval (fun y : u => (y : R)) p -
          algebraMap k R (MvPolynomial.constantCoeff p)) -
        algebraMap k R (MvPolynomial.constantCoeff p / MvPolynomial.constantCoeff q) *
          (MvPolynomial.aeval (fun y : u => (y : R)) q -
            algebraMap k R (MvPolynomial.constantCoeff q)) := by
    linear_combination hpq + hc
  have hmem := Ideal.mul_mem_right Q' _
    (key ▸ Ideal.sub_mem _ hP (Ideal.mul_mem_left _ _ hQ) :
      (r - algebraMap k R (MvPolynomial.constantCoeff p / MvPolynomial.constantCoeff q)) *
        MvPolynomial.aeval (fun y : u => (y : R)) q ∈ Ideal.span (u : Set R))
  rwa [mul_assoc, hQ', mul_one] at hmem

variable {Ω Γ₀ : Type*} [Field Ω] [LinearOrderedCommGroupWithZero Γ₀]

/-- A nonzero constant of `k` has value `1` for a valuation that is at most `1` on `R`. -/
theorem valuation_algebraMap_eq_one (v : Valuation Ω Γ₀) (ρ : R →+* Ω)
    (hv1 : ∀ x, v (ρ x) ≤ 1) {c : k} (hc : c ≠ 0) : v (ρ (algebraMap k R c)) = 1 := by
  have hmul : ρ (algebraMap k R c) * ρ (algebraMap k R c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  have h1 := congrArg v hmul
  rw [map_mul, map_one] at h1
  refine le_antisymm (hv1 _) ?_
  calc (1 : Γ₀) = v (ρ (algebraMap k R c)) * v (ρ (algebraMap k R c⁻¹)) := h1.symm
    _ ≤ v (ρ (algebraMap k R c)) * 1 := by have := hv1 (algebraMap k R c⁻¹); gcongr
    _ = v (ρ (algebraMap k R c)) := mul_one _

/-- **Lemma 9.100.4 (d)** (Volume 9 of the handbook). Let `ρ : R → Ω` map the local ring `R` into the valuation ring, with the maximal ideal into the elements of positive value, and let `(u) ⊆ m_R`. An element of `R₀ = k[u]_{(u)}` of positive value lies in `(u)`. -/
theorem mem_span_of_inChartRing [IsLocalRing R] (v : Valuation Ω Γ₀) (ρ : R →+* Ω)
    {u : Finset R} (hu : Ideal.span (u : Set R) ≤ maximalIdeal R) (hv1 : ∀ x, v (ρ x) ≤ 1)
    (hvm : ∀ x ∈ maximalIdeal R, v (ρ x) < 1) {r : R} (hr : InChartRing k u r)
    (hlt : v (ρ r) < 1) : r ∈ Ideal.span (u : Set R) := by
  obtain ⟨c, hc⟩ := exists_residue_of_inChartRing hu hr
  by_cases hc0 : c = 0
  · rwa [hc0, map_zero, sub_zero] at hc
  exfalso
  have h1 := valuation_algebraMap_eq_one v ρ hv1 hc0
  have h2 : v (ρ (r - algebraMap k R c)) < 1 := hvm _ (hu hc)
  have h3 : ρ (algebraMap k R c) = ρ r - ρ (r - algebraMap k R c) := by
    rw [map_sub]
    ring
  have h4 := v.map_sub (ρ r) (ρ (r - algebraMap k R c))
  rw [← h3, h1] at h4
  exact absurd h4 (not_le.2 (max_lt hlt h2))

end ChartRing

/-! ### Step 3 and Lemma 9.100.4, part 1 -/

section Steps

variable {F Ω Γ₀ : Type*} [Field F] [Field Ω] [Algebra F Ω] [LinearOrderedCommGroupWithZero Γ₀]

/-- A polynomial with coefficients in a subfield `K₀` takes values in `K₀` at the points of `K₀`. -/
theorem eval_mem_of_coeff_mem {K₀ : Subfield F} {P : F[X]} (hP : ∀ n, P.coeff n ∈ K₀) {c : F}
    (hc : c ∈ K₀) : P.eval c ∈ K₀ := by
  rw [eval_eq_sum_range]
  exact Subfield.sum_mem _ fun n _ => mul_mem (hP n) (pow_mem hc n)

/-- **Lemma 9.100.5, Step 3, the bound (3b)** (Volume 9 of the handbook). Let `δ ≤ ν(t₂ - α)` for each `α ∈ K₀`, in multiplicative notation (`δ` is a bound for `dist(t₂, K₀)`). Let `ν(t₂ - a) > ν(d) > δ`, that is, `v(t₂ - a) < v(d) < δ`. Let `c`, the coefficients of `P` and those of `Q` lie in `K₀`. Then `α₀ = P(c)/Q(c)` lies in `K₀`, and `v(t₂ - a) < v(t₂ - α₀)` and `v(d) < v(t₂ - α₀)`. -/
theorem valuation_lt_of_step3 (v : Valuation Ω Γ₀) {K₀ : Subfield F} {δ : Γ₀} {t₂ d c : F}
    {a : Ω} {P Q : F[X]} (hδ : ∀ α ∈ K₀, δ ≤ v (algebraMap F Ω (t₂ - α)))
    (hta : v (algebraMap F Ω t₂ - a) < v (algebraMap F Ω d)) (hd : v (algebraMap F Ω d) < δ)
    (hc : c ∈ K₀) (hP : ∀ n, P.coeff n ∈ K₀) (hQ : ∀ n, Q.coeff n ∈ K₀) :
    v (algebraMap F Ω t₂ - a) < v (algebraMap F Ω (t₂ - P.eval c / Q.eval c)) ∧
      v (algebraMap F Ω d) < v (algebraMap F Ω (t₂ - P.eval c / Q.eval c)) := by
  have hα := hδ _ (div_mem (eval_mem_of_coeff_mem hP hc) (eval_mem_of_coeff_mem hQ hc))
  exact ⟨(hta.trans hd).trans_le hα, hd.trans_le hα⟩

/-- **The elements `c_{Q,j}` of Lemma 9.100.4, part 1** (Volume 9 of the handbook): `c_{Q,j} = Q^{[j]}(c) ℓ^j / Q(c)`. -/
noncomputable def step4CQ (Q : F[X]) (c ℓ : F) (j : ℕ) : F :=
  (taylor c Q).coeff j * ℓ ^ j / Q.eval c

/-- **The set `Σ₊` of Lemma 9.100.4, part 2** (Volume 9 of the handbook, Lemma 9.100.5, Step 4). It holds the elements `ζ_j = J^{[j]}(c) ℓ^j / ϖ` and `θ = d Q(c)² / ϖ` for each choice `ϖ = J^{[i]}(c) ℓ^i` of the least term, and the elements `c_{Q,j}` of part 1. Only finitely many of them are not zero, since `J^{[j]}(c) = 0` and `Q^{[j]}(c) = 0` for `j` above the degree. -/
def qfSigmaPlus (P Q : F[X]) (c ℓ d : F) : Set F :=
  Set.range (fun ij : ℕ × ℕ => step4Ratio P Q c ℓ ij.1 ij.2) ∪
    Set.range (step4Theta P Q c ℓ d) ∪ Set.range (step4CQ Q c ℓ)

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]

/-- **Lemma 9.100.4, part 1, and part 2 (b)** (Volume 9 of the handbook). Let `ρ : R → Ω` map the local ring `R` into the valuation ring, with the maximal ideal into the elements of positive value, and let `(u) ⊆ m_R`. Let `V₀ = c + ℓ ρ(e)` with `v(ρ(e)) = 1`. Let `c` be a Taylor point of `Q` for `V₀` (Lemma 4.6.12): `v(Q^{[j]}(c) (V₀ - c)^j) < v(Q(V₀))` for `j ≥ 1`. Let each `c_{Q,j}` of value at most `1` lie in `R₀ = k[u]_{(u)}` (Lemma 9.100.4 (d)). Then `Q(c) ≠ 0`, and `Q(V₀) = Q(c) ρ(ε_Q)` with `ε_Q = 1 + Σ_{j ≥ 1} c_{Q,j} e^j ≡ 1` modulo `(u)`. The expansion is the Taylor formula `T1RationalChart.aeval_eq_sum_taylor` of Proposition 4.6.13, Step 2. -/
theorem exists_epsilon_of_taylor (v : Valuation Ω Γ₀) (ρ : R →+* Ω) {u : Finset R}
    (hu : Ideal.span (u : Set R) ≤ maximalIdeal R) (hv1 : ∀ x, v (ρ x) ≤ 1)
    (hvm : ∀ x ∈ maximalIdeal R, v (ρ x) < 1) {Q : F[X]} {c ℓ : F} {e : R} {V₀ : Ω}
    (hV₀ : V₀ = algebraMap F Ω c + algebraMap F Ω ℓ * ρ e) (he : v (ρ e) = 1)
    (hT : ∀ j, 1 ≤ j → v (algebraMap F Ω ((taylor c Q).coeff j) * (V₀ - algebraMap F Ω c) ^ j) <
      v ((Q.map (algebraMap F Ω)).eval V₀))
    (hR₀ : ∀ j, v (algebraMap F Ω (step4CQ Q c ℓ j)) ≤ 1 →
      ∃ r : R, ρ r = algebraMap F Ω (step4CQ Q c ℓ j) ∧ InChartRing k u r) :
    Q.eval c ≠ 0 ∧ ∃ ε : R, ε - 1 ∈ Ideal.span (u : Set R) ∧
      (Q.map (algebraMap F Ω)).eval V₀ = algebraMap F Ω (Q.eval c) * ρ ε := by
  set QV := (Q.map (algebraMap F Ω)).eval V₀ with hQVdef
  have hsub : V₀ - algebraMap F Ω c = algebraMap F Ω ℓ * ρ e := by rw [hV₀]; ring
  have hQV0 : v QV ≠ 0 := (zero_le.trans_lt (hT 1 le_rfl)).ne'
  -- the Taylor expansion of `Q(V₀)` at `c`
  have hexp : QV = ∑ j ∈ Finset.range Q.natDegree, algebraMap F Ω ((taylor c Q).coeff (j + 1)) *
      (V₀ - algebraMap F Ω c) ^ (j + 1) + algebraMap F Ω (Q.eval c) := by
    rw [hQVdef, eval_map_algebraMap, T1RationalChart.aeval_eq_sum_taylor Q c V₀,
      Finset.sum_range_succ', taylor_coeff_zero, pow_zero, mul_one]
  have hS : v (∑ j ∈ Finset.range Q.natDegree, algebraMap F Ω ((taylor c Q).coeff (j + 1)) *
      (V₀ - algebraMap F Ω c) ^ (j + 1)) < v QV :=
    v.map_sum_lt hQV0 fun j _ => hT (j + 1) (Nat.le_add_left 1 j)
  have hQc : v (algebraMap F Ω (Q.eval c)) = v QV := by
    refine v.map_eq_of_sub_lt ?_
    have hdiff : algebraMap F Ω (Q.eval c) - QV = -∑ j ∈ Finset.range Q.natDegree,
        algebraMap F Ω ((taylor c Q).coeff (j + 1)) * (V₀ - algebraMap F Ω c) ^ (j + 1) := by
      rw [hexp]
      ring
    rw [hdiff, Valuation.map_neg]
    exact hS
  have hQc0 : Q.eval c ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero] at hQc
    exact hQV0 hQc.symm
  have hfQc : algebraMap F Ω (Q.eval c) ≠ 0 := (_root_.map_ne_zero _).2 hQc0
  refine ⟨hQc0, ?_⟩
  -- the elements `c_{Q,j}` with `j ≥ 1` have positive value
  have hcQ : ∀ j, 1 ≤ j → v (algebraMap F Ω (step4CQ Q c ℓ j)) < 1 := by
    intro j hj
    have h1 := hT j hj
    have h2 : v (algebraMap F Ω ((taylor c Q).coeff j * ℓ ^ j)) =
        v (algebraMap F Ω ((taylor c Q).coeff j) * (V₀ - algebraMap F Ω c) ^ j) := by
      simp only [hsub, mul_pow, map_mul, map_pow, he, one_pow, mul_one]
    rw [← h2, ← hQc] at h1
    rw [step4CQ, map_div₀, map_div₀]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 hfQc))).2 h1
  have hcQr : ∀ j, 1 ≤ j →
      ∃ r : R, ρ r = algebraMap F Ω (step4CQ Q c ℓ j) ∧ r ∈ Ideal.span (u : Set R) := by
    intro j hj
    obtain ⟨r, hr, hrR⟩ := hR₀ j (hcQ j hj).le
    exact ⟨r, hr, mem_span_of_inChartRing v ρ hu hv1 hvm hrR (by rw [hr]; exact hcQ j hj)⟩
  choose! r hr hru using hcQr
  refine ⟨1 + ∑ j ∈ Finset.range Q.natDegree, r (j + 1) * e ^ (j + 1), ?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hru (j + 1) (Nat.le_add_left 1 j))
  · rw [hexp, map_add, map_one, map_sum, mul_add, mul_one, Finset.mul_sum,
      add_comm (algebraMap F Ω (Q.eval c))]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, hr (j + 1) (Nat.le_add_left 1 j), hsub, step4CQ, map_div₀, map_mul,
      map_pow]
    field_simp
    ring

end Steps

/-! ### The named statement and the reduction -/

section Reduction

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω]

variable (k F) in
/-- **The data of Lemma QF up to Step 4, with the inputs of Step 3, Lemma 4.6.12 and Lemma 9.100.4 (d)** (Volume 9, Lemma 9.100.5, Steps 1 to 4, with Construction 9.96.9, Lemma 9.100.4 and Theorem 9.85.14, of the handbook). This is `T5LemmaQFSteps.QFStepFourData` with three groups of facts replaced by the facts that give them.

* In place of the bounds on `ν(t₂ - α₀)`: a subfield `K₀ ⊆ F` (the field `k(x)`) with `c ∈ K₀` and the coefficients of `P` and `Q` in `K₀`, a bound `δ ≤ v(t₂ - α)` for each `α ∈ K₀` (so `dist(t₂, K₀) < ∞`), and the bound (3b) of Step 3: `ν(t₂ - a) > ν(d) > dist(t₂, K₀)`.
* In place of `Q(c) ≠ 0` and `Q(V₀) = Q(c) ε_Q` with `ε_Q ≡ 1`: `c₀ ≠ 0`, and the Taylor point `c` of `Q` for `V₀` (Lemma 4.6.12, Step 1 of Proposition 4.6.13).
* In place of the residues of the `ζ_j` and of `θ ∈ (u)`: Lemma 9.100.4 (d), that each element of `Σ₊` (`qfSigmaPlus`) of value at least `0` lies in `R₀ = k[u]_{(u)}` (`InChartRing`).

This is a named statement, not an axiom. -/
def QFChartInput (W : ValuationSubring Ω) : Prop :=
  ∀ (A₀ : Subalgebra k F) (D₀ : Finset A₀), IsState (W.comap (algebraMap F Ω)) A₀ D₀ →
    ∀ P : Finset F, (∀ s ∈ P, s ≠ 0) →
      ∃ G ∈ henselExt F W, ∃ (V : IntermediateField k G) (RV : Subalgebra k V)
        (_ : IsLocalRing RV) (DV : Finset RV) (ξV : RV) (YV : Finset RV) (Ξ : Finset F)
        (Φ : F[X]) (roots : Finset Ω) (b : G) (t₁ π ϖ : F) (ω : G) (u : Finset RV) (wV : RV)
        (c₀ : k) (Pa Qa : F[X]) (t₂ c ℓ d : F) (a V₀ : Ω) (Z₁ : RV) (K₀ : Subfield F)
        (δ : W.ValueGroup),
        Φ.Monic ∧ Irreducible Φ ∧ Φ.map (algebraMap F Ω) = ∏ β ∈ roots, (X - C β) ∧
        (b : Ω) ∈ roots ∧ π ≠ 0 ∧ ϖ ≠ 0 ∧
        algebraMap F G t₁ = b + algebraMap F G π * ω ∧
        Transcendental V ω ∧ (∀ z : G, ∃ p q : V[X], z = aeval ω p / aeval ω q) ∧
        (W.comap (algebraMap G Ω)).valuation ω < 1 ∧
        (∀ y : V, ∃ H : F[X], (y : G) = aeval b H) ∧
        IsState ((W.comap (algebraMap G Ω)).comap (algebraMap V G)) RV DV ∧
        (∀ x : RV, ∃ c : k, x - algebraMap k RV c ∈ maximalIdeal RV) ∧
        IsRegularSystemOfParameters (insert ξV YV) ∧ ξV ∉ YV ∧ DV ⊆ YV ∧
        (∀ y ∈ YV, ∃ f : F, algebraMap F G f = ((y : V) : G)) ∧
        (∀ x ∈ Ξ, ∃ r : RV, ((r : V) : G) = algebraMap F G x) ∧
        Ideal.span (insert wV (u : Set RV)) = maximalIdeal RV ∧
        (∀ y ∈ u, ∃ x ∈ Ξ, algebraMap F G x = ((y : V) : G)) ∧
        ℓ ≠ 0 ∧ c₀ ≠ 0 ∧
        algebraMap F Ω t₂ = a + algebraMap F Ω d * (((Z₁ : V) : G) : Ω) ∧
        V₀ = algebraMap F Ω c + algebraMap F Ω ℓ * (((algebraMap k RV c₀ + wV : RV) : V) : G) ∧
        a * (Qa.map (algebraMap F Ω)).eval V₀ = (Pa.map (algebraMap F Ω)).eval V₀ ∧
        c ∈ K₀ ∧ (∀ n, Pa.coeff n ∈ K₀) ∧ (∀ n, Qa.coeff n ∈ K₀) ∧
        (∀ α ∈ K₀, δ ≤ W.valuation (algebraMap F Ω (t₂ - α))) ∧
        W.valuation (algebraMap F Ω t₂ - a) < W.valuation (algebraMap F Ω d) ∧
        W.valuation (algebraMap F Ω d) < δ ∧
        (∀ j, 1 ≤ j → W.valuation (algebraMap F Ω ((taylor c Qa).coeff j) *
          (V₀ - algebraMap F Ω c) ^ j) < W.valuation ((Qa.map (algebraMap F Ω)).eval V₀)) ∧
        (∀ x ∈ qfSigmaPlus Pa Qa c ℓ d, W.valuation (algebraMap F Ω x) ≤ 1 →
          ∃ r : RV, ((r : V) : G) = algebraMap F G x ∧ InChartRing k u r) ∧
        (∀ n, (psiPoly roots (algebraMap F Ω π)).coeff n ∈ algebraMap F Ω '' (Ξ : Set F)) ∧
        (∀ n, (chiPoly roots (algebraMap F Ω ϖ)).coeff n ∈ algebraMap F Ω '' (Ξ : Set F)) ∧
        (∀ n, (chiInvPoly roots (algebraMap F Ω ϖ)).coeff n ∈ algebraMap F Ω '' (Ξ : Set F)) ∧
        ChartSolves W D₀ P V RV DV ω

variable {W : ValuationSubring Ω}

set_option synthInstance.maxHeartbeats 200000 in
/-- **Lemma 9.100.5, Steps 3 and 4, with Lemma 9.100.4, part 1, part 2 (b) and (d)** (Volume 9 of the handbook). `QFChartInput` gives `QFStepFourData`. The bounds on `ν(t₂ - α₀)` come from (3b) (`valuation_lt_of_step3`). `Q(c) ≠ 0` and `ε_Q` come from the Taylor point (`exists_epsilon_of_taylor`). For a least term `ϖ = J^{[i]}(c) ℓ^i`, each `ζ_j` has value at least `0`, so it lies in `R₀` and has a residue in `k` (`exists_residue_of_inChartRing`), and `θ` of positive value lies in `(u)` (`mem_span_of_inChartRing`). -/
theorem qfStepFourData_of_qfChartInput (h : QFChartInput k F W) : QFStepFourData k F W := by
  intro A₀ D₀ hA₀ P hP
  obtain ⟨G, hG, V, RV, hlocV, DV, ξV, YV, Ξ, Φ, roots, b, t₁, π, ϖ, ω, u, wV, c₀, Pa, Qa, t₂, c,
    ℓ, d, a, V₀, Z₁, K₀, δ, hmonic, hirr, hmap, hb, hπ, hϖ, ht₁, htr, hgen, hωv, hbV, hstate,
    hresV, hrsop, hξY, hDY, hYF, hΞ, hspan, hu, hℓ, hc₀, ht₂, hV₀, ha, hcK, hPK, hQK, hδ, hta,
    hdδ, hT, hR₀, hΨ, hχ, hχi, hsolve⟩ := h A₀ D₀ hA₀ P hP
  let f : F →+* Ω := algebraMap F Ω
  let ρ : RV →+* Ω := (G.val.toRingHom).comp ((V.val.toRingHom).comp RV.val.toRingHom)
  have hum : Ideal.span (u : Set RV) ≤ maximalIdeal RV :=
    (Ideal.span_mono (Set.subset_insert _ _)).trans hspan.le
  have hv1 : ∀ r : RV, W.valuation (ρ r) ≤ 1 := fun r =>
    (W.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1
      (ValuationSubring.mem_comap.1 (hstate.mem r.2)))
  have hvm : ∀ r ∈ maximalIdeal RV, W.valuation (ρ r) < 1 := by
    intro r hr
    obtain ⟨-, -, -, -, hdom, -⟩ := hstate
    have h1 := hdom r ((mem_maximalIdeal r).1 hr)
    rw [valuation_comap_lt_one_iff, valuation_comap_lt_one_iff] at h1
    exact h1
  have hwm : wV ∈ maximalIdeal RV := hspan ▸ Ideal.subset_span (Set.mem_insert _ _)
  have he : W.valuation (ρ (algebraMap k RV c₀ + wV)) = 1 := by
    rw [map_add, add_comm]
    rw [Valuation.map_add_eq_of_lt_right _ (by
      rw [valuation_algebraMap_eq_one W.valuation ρ hv1 hc₀]
      exact hvm _ hwm)]
    exact valuation_algebraMap_eq_one W.valuation ρ hv1 hc₀
  -- Lemma 9.100.4, part 1, and part 2 (b)
  obtain ⟨hQc, ε, hε1, hε⟩ := exists_epsilon_of_taylor W.valuation ρ hum hv1 hvm (e := algebraMap k RV c₀ + wV) hV₀ he hT
    (fun j hj => by
      obtain ⟨r, hr, hrR⟩ := hR₀ _ (Or.inr ⟨j, rfl⟩) hj
      exact ⟨r, congrArg Subtype.val hr, hrR⟩)
  -- Step 3, the bound (3b)
  obtain ⟨hta', hd'⟩ := valuation_lt_of_step3 W.valuation hδ hta hdδ hcK hPK hQK
  refine ⟨G, hG, V, RV, hlocV, DV, ξV, YV, Ξ, Φ, roots, b, t₁, π, ϖ, ω, u, wV, c₀, Pa, Qa, t₂, c,
    ℓ, d, a, V₀, Z₁, ε, hmonic, hirr, hmap, hb, hπ, hϖ, ht₁, htr, hgen, hωv, hbV, hstate, hresV,
    hrsop, hξY, hDY, hYF, hΞ, hspan, hu, hℓ, hQc, hε1, ht₂, hV₀, ha, hε, hta', hd', ?_, hΨ, hχ,
    hχi, hsolve⟩
  -- Lemma 9.100.4 (d) for the least term
  intro i _ hi hmax
  have hϖi : f ((taylor c (step4Poly Pa Qa c)).coeff i * ℓ ^ i) ≠ 0 :=
    (map_ne_zero f).2 (mul_ne_zero hi (pow_ne_zero _ hℓ))
  have hϖv : 0 < W.valuation (f ((taylor c (step4Poly Pa Qa c)).coeff i * ℓ ^ i)) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hϖi)
  refine ⟨fun j => ?_, fun hθ => ?_⟩
  · have hle : W.valuation (f (step4Ratio Pa Qa c ℓ i j)) ≤ 1 := by
      rw [step4Ratio, map_div₀, map_div₀]
      exact (div_le_one₀ hϖv).2 (hmax j)
    obtain ⟨r, hr, hrR⟩ := hR₀ _ (Or.inl (Or.inl ⟨(i, j), rfl⟩)) hle
    exact ⟨r, hr, exists_residue_of_inChartRing hum hrR⟩
  · obtain ⟨r, hr, hrR⟩ := hR₀ _ (Or.inl (Or.inr ⟨i, rfl⟩)) hθ.le
    have hρr : ρ r = f (step4Theta Pa Qa c ℓ d i) := congrArg Subtype.val hr
    exact ⟨r, mem_span_of_inChartRing W.valuation ρ hum hv1 hvm hrR (by rw [hρr]; exact hθ), hr⟩

/-- **Lemma 9.100.5, Steps 1 to 7, with Construction 9.96.9 and Theorem 9.85.14** (Volume 9 of the handbook), from `QFChartInput`. -/
theorem lemmaQFChoices_of_qfChartInput (h : QFChartInput k F W) : LemmaQFChoices k F W :=
  lemmaQFChoices_of_qfStepFourData (qfStepFourData_of_qfChartInput h)

end Reduction

end T5ConstructionQF

end Singularity
