/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5SettingSRoot
import Singularity.Valuation.T1MonomialAlgMax
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Taylor

/-!
# The transcendental type over the henselization (Target T7)

This module is part of the work on Target T7 (issue #685), Level 7, box B7, case D. It formalizes the parts of Section 11.57 of Volume 9 of the handbook, "The transcendental type over the henselization", that do not need the Hahn field. The section shows that the sequence of truncations of a bounded arc is of transcendental type over each algebraic extension of `k(x)`, so over the henselization `K_0^h`. The proof factors a polynomial over an algebraic closure and uses that no root is a limit of the sequence.

The valued field is `Ω` with a valuation subring `V`, and the values are in multiplicative notation: the additive statement `v(a) < v(b)` of the handbook is `V.valuation b < V.valuation a` here. Pseudo Cauchy sequences, their limits and the transcendental type are the definitions `Singularity.IsPseudoCauchySeq`, `Singularity.IsPseudoLimit` and `Singularity.IsTranscendentalType`.

## Main results

* `valuation_sub_eq_gap`, `valuation_sub_of_lt` and `isPseudoLimit_iff` (the setting, Lemma 6.23.2, part 1): `v(d_l - d_n) = γ_n` for `n < l`, and `z` is a limit if and only if `v(z - d_n) = γ_n` for each `n`.
* `exists_eventually_eq_of_not_isPseudoLimit` (Lemma 11.57.1, part 1): if `θ` is no limit, then there are `n₀` and `δ` with `δ < γ_{n₀}` in the additive order and `v(θ - d_n) = δ` for `n ≥ n₀`, and `v(z - θ) = δ` for each limit `z`.
* `eventually_prod_eq_of_not_isPseudoLimit`, `eventually_prod_eq_mul_pow`, `eventually_valuation_eval_eq`, `eventually_valuation_eval_lt` and `eventually_const_or_strictAnti` (Lemma 11.57.1, part 2, and Kaplansky's lemma): the values of a polynomial along a pseudo Cauchy sequence, from its roots.
* `isPseudoLimit_iff_eventually_lt` (Exercise 1): `z` is a limit if and only if `v(z - d_n)` increases strictly for all large `n`, in the additive order.
* `exists_gap_lt_of_isAlgebraic` (Proposition 11.57.2, part 2, from part 1).
* `isTranscendentalType_of_forall_not_isPseudoLimit`, `isTranscendentalType_of_isAlgebraic` and `valuation_aeval_eq_of_isPseudoLimit` (Theorem 11.57.3, parts 1 and 2): if no element algebraic over `K` is a limit, then the sequence is of transcendental type over each algebraic extension `F` of `K`, and each limit `z` has `v(h(z)) = β(h) ≠ 0`.
* `exists_valuation_sub_lt_of_unbounded` and `isTranscendentalType_of_unbounded` (Theorem 11.57.8, part 1, the case of unbounded values): with Lemma 11.57.7 as a hypothesis, a pseudo Cauchy sequence in `K` with unbounded values and no limit in `K` is of transcendental type over each algebraic extension of `K`.
* `valuation_frob_sub`, `valuation_eval_eq_of_close`, `exists_ne_zero_le`, `exists_valuation_eval_eq` and `mem_of_close` (Lemma 11.57.7): the Frobenius identity, the Taylor argument of Step 2 that `K(y)` has the value group of `K`, and the descent from `θ ^ (p ^ e)` to `θ`, with Krasner's lemma and Volume 5, Proposition 4.5.23, as hypotheses.
* `mem_range_of_isAlgebraicallyMaximalIn` and `mem_henselization_of_isImmediate` (Theorem 11.57.8, part 2): algebraic maximality in the form for elements, and its case for the henselization of a monomial field, from `Singularity.isAlgebraicallyMaximalIn_henselization_of_hasFreeValues`.
* `example9_other_root`, `example9_factor`, `example10_trunc` and `exercise3_frob` (Examples 11.57.9 and 11.57.10, Exercises 3 and 5): the identities in characteristic `2` and `p`.

No hypothesis is a claim of the handbook. Proposition 11.57.2, part 1, Lemma 11.57.7, Krasner's lemma and Volume 5, Proposition 4.5.23, are hypotheses where they are needed, and each docstring says so.

## What is not proved

* The Hahn field, the admissible series and the bounded arcs are not in Lean. So Proposition 11.57.2, part 1, which needs Corollary 11.55.7, part 5, is not proved. It is the hypothesis `hno` of the lemmas that need it.
* The limits are taken in an algebraically closed field `Ω`. The handbook takes them in any valued field extension and passes to an algebraic closure with an extension of the valuation (Volume 3, Corollary 1.3.5). This passage is not in Lean.
* Corollary 11.57.4, Lemma 11.57.5 and Corollary 11.57.6 need the Hahn field and are not in Lean. The deduction of Corollary 11.57.6, part 2, from part 1 is `isTranscendentalType_of_isAlgebraic`.
* In Lemma 11.57.7, Step 1 (Krasner's lemma for the henselian field `K`) and the step from the value group to `y ∈ K` (Volume 5, Proposition 4.5.23) are hypotheses. The reduction of Theorem 11.57.8, part 2, to pseudo Cauchy sequences uses real suprema and is not in Lean. Part 2 itself is the existing statement `Singularity.isAlgebraicallyMaximalIn_henselization_of_hasFreeValues`, proved by another route.
* The values in Example 11.57.9 and Exercise 2, Exercises 4 and 6, and Problem 11.57.11 are not in Lean.

## References

* The handbook, Volume 9, Section 11.57 (Lemmas 11.57.1 and 11.57.7, Proposition 11.57.2, Theorems 11.57.3 and 11.57.8, Examples 11.57.9 and 11.57.10, Exercises 1, 3 and 5), and Sections 3.23, 6.23 and 11.55.
-/

open Polynomial

namespace Singularity

namespace T7TranscendentalType

/-! ### Pseudo Cauchy sequences -/

section PseudoCauchy

variable {Ω : Type*} [Field Ω] (V : ValuationSubring Ω) {d : ℕ → Ω}

/-- **The values of a pseudo Cauchy sequence** (Volume 9, Section 11.57, the setting, and
Lemma 6.23.2, part 1, of the handbook). For a pseudo Cauchy sequence `d` with the values
`γ_n = v(d_{n+1} - d_n)`, `v(d_{n+k+1} - d_n) = γ_n`. -/
theorem valuation_sub_eq_gap (hd : IsPseudoCauchySeq V d) (n k : ℕ) :
    V.valuation (d (n + k + 1) - d n) = V.valuation (d (n + 1) - d n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : n + (k + 1) + 1 = n + k + 1 + 1 := by omega
    rw [e, show d (n + k + 1 + 1) - d n = (d (n + k + 1 + 1) - d (n + k + 1)) +
      (d (n + k + 1) - d n) by ring, ← ih]
    exact V.valuation.map_add_eq_of_lt_right (hd n (n + k + 1) (n + k + 1 + 1) (by omega)
      (by omega))

/-- **The values of a pseudo Cauchy sequence** (Volume 9, Section 11.57, the setting, of the
handbook): `v(d_l - d_n) = γ_n` for `n < l`. -/
theorem valuation_sub_of_lt (hd : IsPseudoCauchySeq V d) {n l : ℕ} (h : n < l) :
    V.valuation (d l - d n) = V.valuation (d (n + 1) - d n) := by
  obtain ⟨k, rfl⟩ : ∃ k, l = n + k + 1 := ⟨l - n - 1, by omega⟩
  exact valuation_sub_eq_gap V hd n k

/-- **The limits of a pseudo Cauchy sequence** (Volume 9, Section 11.57, the setting, of the
handbook). `z` is a limit of `d` if and only if `v(z - d_n) = γ_n` for each `n`. -/
theorem isPseudoLimit_iff (hd : IsPseudoCauchySeq V d) {z : Ω} :
    IsPseudoLimit V d z ↔ ∀ n, V.valuation (z - d n) = V.valuation (d (n + 1) - d n) := by
  refine ⟨fun hz n => hz n (n + 1) (Nat.lt_add_one n), fun hz ρ σ h => ?_⟩
  rw [hz ρ, valuation_sub_of_lt V hd h]

/-- The values `γ_n` of a pseudo Cauchy sequence are not `0`. -/
theorem gap_ne_zero (hd : IsPseudoCauchySeq V d) (n : ℕ) :
    V.valuation (d (n + 1) - d n) ≠ 0 :=
  ne_of_gt (lt_of_le_of_lt zero_le (hd.strictAnti (Nat.lt_add_one n)))

/-- The step of the proof of Lemma 11.57.1, part 1: if `v(θ - d_n) ≠ γ_n`, then
`v(θ - d_{n+1}) = max (v(θ - d_n)) γ_n` in the multiplicative order. -/
theorem valuation_sub_succ (θ : Ω) {n : ℕ}
    (h : V.valuation (θ - d n) ≠ V.valuation (d (n + 1) - d n)) :
    V.valuation (θ - d (n + 1)) = max (V.valuation (θ - d n)) (V.valuation (d (n + 1) - d n)) := by
  have e : θ - d (n + 1) = (θ - d n) + -(d (n + 1) - d n) := by ring
  rw [e]
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [max_eq_right h'.le, V.valuation.map_add_eq_of_lt_right (by rwa [Valuation.map_neg]),
      Valuation.map_neg]
  · rw [max_eq_left h'.le, V.valuation.map_add_eq_of_lt_left (by rwa [Valuation.map_neg])]

/-- **Lemma 11.57.1, part 1** (Volume 9 of the handbook). Let `d` be a pseudo Cauchy sequence and
let `θ` be no limit of `d`. Then there are `n₀` and `δ` with `γ_{n₀} < δ` in the multiplicative
order (that is, `δ < γ_{n₀}` in the additive order of the handbook) and `v(θ - d_n) = δ` for each
`n ≥ n₀`. For each limit `z` of `d`, `v(z - θ) = δ`. The values need not be real. -/
theorem exists_eventually_eq_of_not_isPseudoLimit (hd : IsPseudoCauchySeq V d) {θ : Ω}
    (hθ : ¬ IsPseudoLimit V d θ) :
    ∃ n₀ δ, V.valuation (d (n₀ + 1) - d n₀) < δ ∧
      (∀ n, n₀ ≤ n → V.valuation (θ - d n) = δ) ∧
      ∀ z, IsPseudoLimit V d z → V.valuation (z - θ) = δ := by
  rw [isPseudoLimit_iff V hd] at hθ
  push Not at hθ
  obtain ⟨n₁, hn₁⟩ := hθ
  have hanti := hd.strictAnti
  set δ := V.valuation (θ - d (n₁ + 1)) with hδ
  have hδgt : V.valuation (d (n₁ + 1 + 1) - d (n₁ + 1)) < δ := by
    rw [hδ, valuation_sub_succ V θ hn₁]
    exact lt_of_lt_of_le (hanti (Nat.lt_add_one n₁)) (le_max_right _ _)
  have hconst : ∀ k, V.valuation (θ - d (n₁ + 1 + k)) = δ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hlt : V.valuation (d (n₁ + 1 + k + 1) - d (n₁ + 1 + k)) < δ :=
        lt_of_le_of_lt (hanti.antitone (by omega : n₁ + 1 ≤ n₁ + 1 + k)) hδgt
      rw [← add_assoc, valuation_sub_succ V θ (by rw [ih]; exact hlt.ne'), ih,
        max_eq_left hlt.le]
  have hev : ∀ n, n₁ + 1 ≤ n → V.valuation (θ - d n) = δ := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact hconst k
  refine ⟨n₁ + 1, δ, hδgt, hev, fun z hz => ?_⟩
  have e : z - θ = (z - d (n₁ + 1)) + -(θ - d (n₁ + 1)) := by ring
  rw [e, V.valuation.map_add_eq_of_lt_right, Valuation.map_neg, ← hδ]
  rw [Valuation.map_neg, ← hδ, hz (n₁ + 1) (n₁ + 1 + 1) (Nat.lt_add_one _)]
  exact hδgt

/-- **Exercise 1** (Volume 9, Section 11.57, of the handbook). `z` is a limit of the pseudo Cauchy
sequence `d` if and only if `v(z - d_n)` decreases strictly for all large `n` in the
multiplicative order (it increases strictly in the additive order). The values need not be
real. -/
theorem isPseudoLimit_iff_eventually_lt (hd : IsPseudoCauchySeq V d) {z : Ω} :
    IsPseudoLimit V d z ↔
      ∃ N, ∀ n, N ≤ n → V.valuation (z - d (n + 1)) < V.valuation (z - d n) := by
  refine ⟨fun hz => ⟨0, fun n _ => hz.strictAnti hd (Nat.lt_add_one n)⟩, ?_⟩
  rintro ⟨N, hN⟩
  by_contra hz
  obtain ⟨n₀, δ, -, hδ, -⟩ := exists_eventually_eq_of_not_isPseudoLimit V hd hz
  have h := hN (max N n₀) (le_max_left _ _)
  rw [hδ _ (le_max_right _ _), hδ _ (by omega)] at h
  exact lt_irrefl _ h

/-- **Lemma 11.57.1, part 2, the case with no limit** (Volume 9 of the handbook). Let no element of
the multiset `s` be a limit of `d`. Then there is `β ≠ 0` with `v(∏_{θ ∈ s} (d_n - θ)) = β` for all
large `n`, and `v(∏_{θ ∈ s} (z - θ)) = β` for each limit `z`. -/
theorem eventually_prod_eq_of_not_isPseudoLimit (hd : IsPseudoCauchySeq V d) (s : Multiset Ω)
    (hs : ∀ θ ∈ s, ¬ IsPseudoLimit V d θ) :
    ∃ N β, β ≠ 0 ∧ (∀ n, N ≤ n → V.valuation ((s.map fun θ => d n - θ).prod) = β) ∧
      ∀ z, IsPseudoLimit V d z → V.valuation ((s.map fun θ => z - θ).prod) = β := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, 1, one_ne_zero, fun n _ => by simp, fun z _ => by simp⟩
  | cons θ s ih =>
    obtain ⟨N, β, hβ, hN, hz⟩ := ih fun a ha => hs a (Multiset.mem_cons_of_mem ha)
    obtain ⟨n₀, δ, hδgt, hδ, hδz⟩ :=
      exists_eventually_eq_of_not_isPseudoLimit V hd (hs θ (Multiset.mem_cons_self θ s))
    have hδ0 : δ ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hδgt)
    refine ⟨max N n₀, δ * β, mul_ne_zero hδ0 hβ, fun n hn => ?_, fun z hzl => ?_⟩
    · rw [Multiset.map_cons, Multiset.prod_cons, map_mul, Valuation.map_sub_swap,
        hδ n (le_of_max_le_right hn), hN n (le_of_max_le_left hn)]
    · rw [Multiset.map_cons, Multiset.prod_cons, map_mul, hδz z hzl, hz z hzl]

/-- **Lemma 11.57.1, part 2, the general form** (Volume 9 of the handbook). For each multiset `s`
there is `β ≠ 0` with `v(∏_{θ ∈ s} (d_n - θ)) = β γ_n ^ k` for all large `n`, where `k` is the
number of elements of `s` that are limits of `d`. -/
theorem eventually_prod_eq_mul_pow (hd : IsPseudoCauchySeq V d)
    [DecidablePred (IsPseudoLimit V d)] (s : Multiset Ω) :
    ∃ N β, β ≠ 0 ∧ ∀ n, N ≤ n → V.valuation ((s.map fun θ => d n - θ).prod) =
      β * V.valuation (d (n + 1) - d n) ^ Multiset.card (s.filter (IsPseudoLimit V d)) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, 1, one_ne_zero, fun n _ => by simp⟩
  | cons θ s ih =>
    obtain ⟨N, β, hβ, hN⟩ := ih
    by_cases hθ : IsPseudoLimit V d θ
    · refine ⟨N, β, hβ, fun n hn => ?_⟩
      rw [Multiset.filter_cons_of_pos _ hθ, Multiset.card_cons, Multiset.map_cons,
        Multiset.prod_cons, map_mul, Valuation.map_sub_swap, hθ n (n + 1) (Nat.lt_add_one n),
        hN n hn, pow_succ', mul_left_comm]
    · obtain ⟨n₀, δ, hδgt, hδ, -⟩ := exists_eventually_eq_of_not_isPseudoLimit V hd hθ
      have hδ0 : δ ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hδgt)
      refine ⟨max N n₀, δ * β, mul_ne_zero hδ0 hβ, fun n hn => ?_⟩
      rw [Multiset.filter_cons_of_neg _ hθ, Multiset.map_cons, Multiset.prod_cons, map_mul,
        Valuation.map_sub_swap, hδ n (le_of_max_le_right hn), hN n (le_of_max_le_left hn),
        mul_assoc]

/-- In a linearly ordered commutative group with zero, `a < b` with `0 < a` gives
`a ^ k < b ^ k` for `k ≥ 1`. -/
theorem pow_lt_pow_of_lt {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {a b : Γ₀}
    (hab : a < b) (ha : 0 < a) {k : ℕ} (hk : k ≠ 0) : a ^ k < b ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [pow_succ, pow_succ]
  calc a ^ j * a ≤ b ^ j * a := mul_le_mul' (pow_le_pow_left' hab.le j) le_rfl
    _ < b ^ j * b := mul_lt_mul_of_pos_left hab (pow_pos (ha.trans hab) j)

variable [IsAlgClosed Ω]

/-- **Lemma 11.57.1, part 2, for a polynomial with no root that is a limit** (Volume 9 of the
handbook). Let `Ω` be algebraically closed, let `h ≠ 0`, and let no root of `h` be a limit of `d`.
Then there is `β ≠ 0` with `v(h(d_n)) = β` for all large `n`, and `v(h(z)) = β` for each limit
`z`. -/
theorem eventually_valuation_eval_eq (hd : IsPseudoCauchySeq V d) {h : Polynomial Ω} (hh : h ≠ 0)
    (hr : ∀ θ ∈ h.roots, ¬ IsPseudoLimit V d θ) :
    ∃ N β, β ≠ 0 ∧ (∀ n, N ≤ n → V.valuation (h.eval (d n)) = β) ∧
      ∀ z, IsPseudoLimit V d z → V.valuation (h.eval z) = β := by
  obtain ⟨N, β, hβ, hN, hz⟩ := eventually_prod_eq_of_not_isPseudoLimit V hd h.roots hr
  have hc : V.valuation h.leadingCoeff ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (leadingCoeff_ne_zero.2 hh)
  refine ⟨N, V.valuation h.leadingCoeff * β, mul_ne_zero hc hβ, fun n hn => ?_, fun z hzl => ?_⟩
  · rw [T5Perturb.eval_eq_prod_roots, map_mul, hN n hn]
  · rw [T5Perturb.eval_eq_prod_roots, map_mul, hz z hzl]

/-- **Lemma 11.57.1, part 2, for a polynomial with a root that is a limit** (Volume 9 of the
handbook). If some root of `h ≠ 0` is a limit of `d`, then `v(h(d_n))` decreases strictly for all
large `n` in the multiplicative order (it increases strictly in the additive order). -/
theorem eventually_valuation_eval_lt (hd : IsPseudoCauchySeq V d) {h : Polynomial Ω} (hh : h ≠ 0)
    (hr : ∃ θ ∈ h.roots, IsPseudoLimit V d θ) :
    ∃ N, ∀ n, N ≤ n → V.valuation (h.eval (d (n + 1))) < V.valuation (h.eval (d n)) := by
  classical
  obtain ⟨N, β, hβ, hN⟩ := eventually_prod_eq_mul_pow V hd h.roots
  obtain ⟨θ, hθ, hθl⟩ := hr
  have hk : Multiset.card (h.roots.filter (IsPseudoLimit V d)) ≠ 0 :=
    (Multiset.card_pos_iff_exists_mem.2 ⟨θ, Multiset.mem_filter.2 ⟨hθ, hθl⟩⟩).ne'
  have hc : 0 < V.valuation h.leadingCoeff * β :=
    zero_lt_iff.2 (mul_ne_zero ((Valuation.ne_zero_iff _).2 (leadingCoeff_ne_zero.2 hh)) hβ)
  refine ⟨N, fun n hn => ?_⟩
  rw [T5Perturb.eval_eq_prod_roots, T5Perturb.eval_eq_prod_roots, map_mul, map_mul,
    hN n hn, hN (n + 1) (by omega), ← mul_assoc, ← mul_assoc]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_of_lt (hd.strictAnti (Nat.lt_add_one n))
    (zero_lt_iff.2 (gap_ne_zero V hd (n + 1))) hk) hc

/-- **Kaplansky's lemma** (Volume 9, Section 11.57, after Lemma 11.57.1, of the handbook). For
each `h ≠ 0` over the algebraically closed field `Ω`, the values `v(h(d_n))` along a pseudo Cauchy
sequence are either constant for all large `n` or strictly monotone for all large `n`. The values
need not be real. -/
theorem eventually_const_or_strictAnti (hd : IsPseudoCauchySeq V d) {h : Polynomial Ω} (hh : h ≠ 0) :
    (∃ N β, ∀ n, N ≤ n → V.valuation (h.eval (d n)) = β) ∨
      ∃ N, ∀ n, N ≤ n → V.valuation (h.eval (d (n + 1))) < V.valuation (h.eval (d n)) := by
  by_cases hr : ∃ θ ∈ h.roots, IsPseudoLimit V d θ
  · exact Or.inr (eventually_valuation_eval_lt V hd hh hr)
  · push Not at hr
    obtain ⟨N, β, -, hN, -⟩ := eventually_valuation_eval_eq V hd hh hr
    exact Or.inl ⟨N, β, hN⟩

end PseudoCauchy

/-! ### The transcendental type over algebraic extensions -/

section Transcendental

variable {K F Ω : Type*} [Field K] [Field F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
  (V : ValuationSubring Ω)

omit [IsAlgClosed Ω] in
/-- The roots in `Ω` of a nonzero polynomial over `F` are algebraic over `F`. -/
theorem isAlgebraic_of_mem_roots {f : F[X]} (hf : f ≠ 0) {θ : Ω}
    (hθ : θ ∈ (f.map (algebraMap F Ω)).roots) : IsAlgebraic F θ :=
  ⟨f, hf, (T5SettingS.mem_roots_iff hf).1 hθ⟩

/-- **Theorem 11.57.3, part 2** (Volume 9 of the handbook), in the form with the hypothesis on
the roots. Let `c` be a sequence in `F` whose image in the algebraically closed field `Ω` is
pseudo Cauchy, and let no element of `Ω` that is algebraic over `F` be a limit (for `F` algebraic
over `k(x)` this is Proposition 11.57.2, part 1, a hypothesis here). Then for each `f ≠ 0` over
`F` there is `β ≠ 0` with `v(f(c_n)) = β` for all large `n` and `v(f(z)) = β` for each limit
`z ∈ Ω`. -/
theorem valuation_aeval_eq_of_isPseudoLimit {c : ℕ → F}
    (hc : IsPseudoCauchySeq V fun n => algebraMap F Ω (c n))
    (hno : ∀ θ : Ω, IsAlgebraic F θ → ¬ IsPseudoLimit V (fun n => algebraMap F Ω (c n)) θ)
    {f : F[X]} (hf : f ≠ 0) :
    ∃ N β, β ≠ 0 ∧ (∀ n, N ≤ n → V.valuation (algebraMap F Ω (f.eval (c n))) = β) ∧
      ∀ z, IsPseudoLimit V (fun n => algebraMap F Ω (c n)) z → V.valuation (aeval z f) = β := by
  have hg : f.map (algebraMap F Ω) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap F Ω).injective).2 hf
  obtain ⟨N, β, hβ, hN, hz⟩ := eventually_valuation_eval_eq V hc hg
    fun θ hθ => hno θ (isAlgebraic_of_mem_roots hf hθ)
  refine ⟨N, β, hβ, fun n hn => ?_, fun z hzl => ?_⟩
  · rw [← hN n hn, eval_map, eval₂_at_apply]
  · rw [aeval_def, ← eval_map, hz z hzl]

/-- **Theorem 11.57.3, part 1, the deduction** (Volume 9 of the handbook). Let `c` be a sequence in
`F` whose image in the algebraically closed field `Ω` is pseudo Cauchy. If no element of `Ω` that
is algebraic over `F` is a limit, then `c` is of transcendental type over `F`. The proof factors
each polynomial over `Ω` and uses Lemma 11.57.1, part 2. -/
theorem isTranscendentalType_of_forall_not_isPseudoLimit {c : ℕ → F}
    (hc : IsPseudoCauchySeq V fun n => algebraMap F Ω (c n))
    (hno : ∀ θ : Ω, IsAlgebraic F θ → ¬ IsPseudoLimit V (fun n => algebraMap F Ω (c n)) θ) :
    IsTranscendentalType V c := by
  intro f
  by_cases hf : f = 0
  · exact ⟨0, fun n _ => by simp [hf]⟩
  · obtain ⟨N, β, -, hN, -⟩ := valuation_aeval_eq_of_isPseudoLimit V hc hno hf
    exact ⟨N, fun n hn => (hN n hn).trans (hN N le_rfl).symm⟩

/-- **Theorem 11.57.3, part 1** (Volume 9 of the handbook). Let `K ⊆ F ⊆ Ω` with `F` algebraic over
`K` and `Ω` algebraically closed, and let `c` be a sequence in `F` whose image in `Ω` is pseudo
Cauchy. If no element of `Ω` that is algebraic over `K` is a limit (for `K = k(x)` and the
truncations of a bounded arc this is Proposition 11.57.2, part 1, a hypothesis here), then `c` is
of transcendental type over `F`. For `F = K_0^h` this answers Problem 11.55.10. The same deduction
gives Corollary 11.57.6, part 2, from part 1. -/
theorem isTranscendentalType_of_isAlgebraic [Algebra K F] [Algebra K Ω] [IsScalarTower K F Ω]
    [Algebra.IsAlgebraic K F] {c : ℕ → F}
    (hc : IsPseudoCauchySeq V fun n => algebraMap F Ω (c n))
    (hno : ∀ θ : Ω, IsAlgebraic K θ → ¬ IsPseudoLimit V (fun n => algebraMap F Ω (c n)) θ) :
    IsTranscendentalType V c :=
  isTranscendentalType_of_forall_not_isPseudoLimit V hc fun θ hθ =>
    hno θ (hθ.restrictScalars K)

omit [IsAlgClosed Ω] in
/-- **Proposition 11.57.2, part 2, from part 1** (Volume 9 of the handbook). Let `z` be a limit of
the pseudo Cauchy sequence `d`, and let `θ` be no limit (for `θ` algebraic over `k(x)` this is
part 1, a hypothesis here). Then there is `j` with `γ_j < v(z - θ)` in the multiplicative order,
that is, `v(z - θ) < γ_j` in the additive order. -/
theorem exists_gap_lt_of_isAlgebraic {d : ℕ → Ω} (hd : IsPseudoCauchySeq V d) {z θ : Ω}
    (hz : IsPseudoLimit V d z) (hθ : ¬ IsPseudoLimit V d θ) :
    ∃ j, V.valuation (d (j + 1) - d j) < V.valuation (z - θ) := by
  obtain ⟨n₀, δ, hδgt, -, hδz⟩ := exists_eventually_eq_of_not_isPseudoLimit V hd hθ
  exact ⟨n₀, by rw [hδz z hz]; exact hδgt⟩

omit [IsAlgClosed Ω] in
/-- **Theorem 11.57.8, part 1, the distances for unbounded values** (Volume 9 of the handbook). If
the values `γ_n` of the pseudo Cauchy sequence `d` are unbounded (each value `γ ≠ 0` has some
`γ_n < γ` in the multiplicative order), then each limit `θ` has elements `d_n` at arbitrarily
large distance. -/
theorem exists_valuation_sub_lt_of_unbounded {d : ℕ → Ω} (hd : IsPseudoCauchySeq V d)
    (hub : ∀ γ : V.ValueGroup, γ ≠ 0 → ∃ n, V.valuation (d (n + 1) - d n) < γ) {θ : Ω}
    (hθ : IsPseudoLimit V d θ) (γ : V.ValueGroup) (hγ : γ ≠ 0) :
    ∃ n, V.valuation (θ - d n) < γ := by
  obtain ⟨n, hn⟩ := hub γ hγ
  exact ⟨n, by rw [(isPseudoLimit_iff V hd).1 hθ n]; exact hn⟩

/-- **Theorem 11.57.8, part 1, the case of unbounded values** (Volume 9 of the handbook). Let
`K ⊆ F ⊆ Ω` with `F` algebraic over `K`, and let `c` be a sequence in `K` whose image in `Ω` is
pseudo Cauchy with unbounded values and no limit in `K`. Assume the conclusion of Lemma 11.57.7
for `K = K_0^h`, the hypothesis `h57`: an element of `Ω` algebraic over `K` with elements of `K` at
arbitrarily large distance lies in `K`. Then `c` is of transcendental type over `F`. -/
theorem isTranscendentalType_of_unbounded [Algebra K F] [Algebra K Ω] [IsScalarTower K F Ω]
    [Algebra.IsAlgebraic K F] {c : ℕ → K}
    (hc : IsPseudoCauchySeq V fun n => algebraMap K Ω (c n))
    (hub : ∀ γ : V.ValueGroup, γ ≠ 0 →
      ∃ n, V.valuation (algebraMap K Ω (c (n + 1)) - algebraMap K Ω (c n)) < γ)
    (hK : ∀ b : K, ¬ IsPseudoLimit V (fun n => algebraMap K Ω (c n)) (algebraMap K Ω b))
    (h57 : ∀ θ : Ω, IsAlgebraic K θ →
      (∀ γ : V.ValueGroup, γ ≠ 0 → ∃ b : K, V.valuation (θ - algebraMap K Ω b) < γ) →
      θ ∈ Set.range (algebraMap K Ω)) :
    IsTranscendentalType V fun n => algebraMap K F (c n) := by
  have hc' : IsPseudoCauchySeq V fun n => algebraMap F Ω (algebraMap K F (c n)) := by
    simpa only [← IsScalarTower.algebraMap_apply] using hc
  refine isTranscendentalType_of_isAlgebraic (K := K) V hc' fun θ hθ hθl => ?_
  simp only [← IsScalarTower.algebraMap_apply] at hθl
  obtain ⟨b, rfl⟩ := h57 θ hθ fun γ hγ => by
    obtain ⟨n, hn⟩ := exists_valuation_sub_lt_of_unbounded V hc hub hθl γ hγ
    exact ⟨c n, hn⟩
  exact hK b hθl

end Transcendental

/-! ### Lemma 11.57.7 -/

section Closure

variable {Ω : Type*} [Field Ω] (V : ValuationSubring Ω)

/-- **The Frobenius identity of the proof of Lemma 11.57.7** (Volume 9 of the handbook). In
characteristic `p`, `v(θ ^ (p ^ e) - c ^ (p ^ e)) = v(θ - c) ^ (p ^ e)`, that is,
`v(θ' - c ^ (p ^ e)) = p ^ e v(θ - c)` in the additive order. -/
theorem valuation_frob_sub (p : ℕ) [Fact p.Prime] [CharP Ω p] (θ c : Ω) (e : ℕ) :
    V.valuation (θ ^ p ^ e - c ^ p ^ e) = V.valuation (θ - c) ^ p ^ e := by
  rw [← sub_pow_char_pow, map_pow]

/-- **Step 2 of the proof of Lemma 11.57.7, the Taylor argument** (Volume 9 of the handbook). Let
`g(y) ≠ 0`, `v(c - y) ≤ 1` and `v(g^[l](y)) v(c - y) < v(g(y))` for `1 ≤ l ≤ deg g`. Then
`v(g(c)) = v(g(y))`. Indeed `g(c) = g(y) + ∑_{l ≥ 1} g^[l](y) (c - y) ^ l`, and each term of the
sum has a smaller value. -/
theorem valuation_eval_eq_of_close (g : Polynomial Ω) {y c : Ω} (hy : g.eval y ≠ 0)
    (h1 : V.valuation (c - y) ≤ 1)
    (hl : ∀ l, 1 ≤ l → l ≤ g.natDegree →
      V.valuation ((hasseDeriv l g).eval y) * V.valuation (c - y) < V.valuation (g.eval y)) :
    V.valuation (g.eval c) = V.valuation (g.eval y) := by
  have hT : g.eval c = (∑ i ∈ Finset.range g.natDegree,
      (hasseDeriv (i + 1) g).eval y * (c - y) ^ (i + 1)) + g.eval y := by
    rw [show g.eval c = (taylor y g).eval (c - y) by rw [taylor_eval, sub_add_cancel],
      eval_eq_sum_range, natDegree_taylor, Finset.sum_range_succ']
    simp only [taylor_coeff, hasseDeriv_zero', pow_zero, mul_one]
  rw [hT]
  refine V.valuation.map_add_eq_of_lt_right (V.valuation.map_sum_lt
    ((Valuation.ne_zero_iff _).2 hy) fun i hi => ?_)
  have hi' := Finset.mem_range.1 hi
  rw [map_mul, map_pow, pow_succ']
  calc V.valuation ((hasseDeriv (i + 1) g).eval y) * (V.valuation (c - y) *
        V.valuation (c - y) ^ i)
      ≤ V.valuation ((hasseDeriv (i + 1) g).eval y) * V.valuation (c - y) := by
        refine mul_le_mul' le_rfl ?_
        calc V.valuation (c - y) * V.valuation (c - y) ^ i ≤ V.valuation (c - y) * 1 :=
              mul_le_mul' le_rfl (pow_le_one' h1 i)
          _ = V.valuation (c - y) := mul_one _
    _ < V.valuation (g.eval y) := hl (i + 1) (by omega) (by omega)

/-- A finite family of nonzero values has a nonzero lower bound. -/
theorem exists_ne_zero_le {Γ₀ ι : Type*} [LinearOrderedCommGroupWithZero Γ₀] (s : Finset ι)
    (f : ι → Γ₀) (hf : ∀ i ∈ s, f i ≠ 0) : ∃ γ, γ ≠ 0 ∧ ∀ i ∈ s, γ ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a s ha ih =>
    obtain ⟨γ, hγ, hle⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine ⟨min (f a) γ, ?_, fun i hi => ?_⟩
    · rcases min_choice (f a) γ with h | h <;> rw [h]
      · exact hf a (Finset.mem_insert_self a s)
      · exact hγ
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hle i hi)

/-- **Step 2 of the proof of Lemma 11.57.7, the value group** (Volume 9 of the handbook). Let
`S ⊆ Ω` and let `y` have elements of `S` at arbitrarily large distance. Then for each `g` with
`g(y) ≠ 0` there is `c ∈ S` with `v(g(c)) = v(g(y))`. For `S = K` and `g` over `K` this shows that
`K(y)` has the value group of `K`. -/
theorem exists_valuation_eval_eq (S : Set Ω) {y : Ω}
    (hy : ∀ γ : V.ValueGroup, γ ≠ 0 → ∃ c ∈ S, V.valuation (y - c) < γ) (g : Polynomial Ω)
    (hg : g.eval y ≠ 0) : ∃ c ∈ S, V.valuation (g.eval c) = V.valuation (g.eval y) := by
  have hgy : V.valuation (g.eval y) ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  set D : ℕ → V.ValueGroup := fun l => V.valuation ((hasseDeriv l g).eval y)
  set f : ℕ → V.ValueGroup := fun l =>
    if D l = 0 then 1 else (D l)⁻¹ * V.valuation (g.eval y)
  obtain ⟨γ, hγ, hle⟩ := exists_ne_zero_le (Finset.range (g.natDegree + 1)) f fun l _ => by
    simp only [f]
    split_ifs with h
    · exact one_ne_zero
    · exact mul_ne_zero (inv_ne_zero h) hgy
  obtain ⟨γ', hγ', hle'⟩ := exists_ne_zero_le ({0, 1} : Finset ℕ) (fun l => if l = 0 then γ else 1)
    fun l _ => by split_ifs; exacts [hγ, one_ne_zero]
  obtain ⟨c, hcS, hc⟩ := hy γ' hγ'
  refine ⟨c, hcS, valuation_eval_eq_of_close V g hg ?_ fun l hl1 hl2 => ?_⟩
  · rw [Valuation.map_sub_swap]
    exact hc.le.trans (by simpa using hle' 1 (by simp))
  · have hcγ : V.valuation (c - y) < γ := by
      rw [Valuation.map_sub_swap]
      exact hc.trans_le (by simpa using hle' 0 (by simp))
    have hfl := hle l (Finset.mem_range.2 (by omega))
    by_cases hD : D l = 0
    · show D l * _ < _
      rw [hD, zero_mul]
      exact zero_lt_iff.2 hgy
    · show D l * _ < _
      have hfl' : γ ≤ (D l)⁻¹ * V.valuation (g.eval y) := by simpa [f, hD] using hfl
      calc D l * V.valuation (c - y) < D l * γ :=
            mul_lt_mul_of_pos_left hcγ (zero_lt_iff.2 hD)
        _ ≤ D l * ((D l)⁻¹ * V.valuation (g.eval y)) := mul_le_mul' le_rfl hfl'
        _ = V.valuation (g.eval y) := mul_inv_cancel_left₀ hD _

/-- The approximation passes to the powers: if `θ` has elements of `S` at arbitrarily large
distance and `S` is closed under powers, then so has `θ ^ q` in characteristic `p` for
`q = p ^ i`. -/
theorem close_pow (p : ℕ) [Fact p.Prime] [CharP Ω p] (S : Subfield Ω) {θ : Ω}
    (hθ : ∀ γ : V.ValueGroup, γ ≠ 0 → ∃ c ∈ S, V.valuation (θ - c) < γ) (i : ℕ) :
    ∀ γ : V.ValueGroup, γ ≠ 0 → ∃ c ∈ S, V.valuation (θ ^ p ^ i - c) < γ := by
  intro γ hγ
  obtain ⟨c, hcS, hc⟩ := hθ (min γ 1) (by
    rcases min_choice γ 1 with h | h <;> rw [h]
    · exact hγ
    · exact one_ne_zero)
  refine ⟨c ^ p ^ i, pow_mem hcS _, ?_⟩
  rw [valuation_frob_sub V p θ c i]
  have h1 : V.valuation (θ - c) ≤ 1 := hc.le.trans (min_le_right _ _)
  have hq : p ^ i ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hq
  rw [hj, pow_succ']
  calc V.valuation (θ - c) * V.valuation (θ - c) ^ j ≤ V.valuation (θ - c) * 1 :=
        mul_le_mul' le_rfl (pow_le_one' h1 j)
    _ = V.valuation (θ - c) := mul_one _
    _ < γ := hc.trans_le (min_le_left _ _)

/-- The value of a polynomial over a subfield `S` at a point of `S` is in `S`. -/
theorem eval_map_mem (S : Subfield Ω) (g : S[X]) {c : Ω} (hc : c ∈ S) :
    (g.map S.subtype).eval c ∈ S := by
  have e : (g.map S.subtype).eval c = S.subtype (g.eval ⟨c, hc⟩) := by
    rw [eval_map]
    exact eval₂_at_apply S.subtype ⟨c, hc⟩
  rw [e]
  exact (g.eval ⟨c, hc⟩).2

/-- **Lemma 11.57.7** (Volume 9 of the handbook), with its two cited facts as hypotheses. Let
`Ω` have characteristic `p`, let `S ⊆ Ω` be a subfield (the image of `K = K_0^h`), and let `θ` have
elements of `S` at arbitrarily large distance. Assume:

* `hKr` (Step 1, Krasner's lemma for the henselian field `K`, Volume 5, Lemma 4.10.1, with the
  choice of `c` of Step 1): an element `y` that is separable over `S` and has elements of `S` at
  arbitrarily large distance lies in `S`;
* `he`: `θ ^ (p ^ e)` is separable over `S`;
* `hM` (Volume 5, Proposition 4.5.23, with `u = x` and `s = w`): if `y ^ p ∈ S` and each
  `g(y) ≠ 0` with `g` over `S` has the value of an element of `S`, then `y ∈ S`.

Then `θ ∈ S`. The proof is the descent of Step 2, with the Taylor argument
`exists_valuation_eval_eq`. -/
theorem mem_of_close (p : ℕ) [Fact p.Prime] [CharP Ω p] (S : Subfield Ω) {θ : Ω}
    (hθ : ∀ γ : V.ValueGroup, γ ≠ 0 → ∃ c ∈ S, V.valuation (θ - c) < γ)
    (hKr : ∀ y : Ω, IsSeparable S y →
      (∀ γ : V.ValueGroup, γ ≠ 0 → ∃ c ∈ S, V.valuation (y - c) < γ) → y ∈ S)
    {e : ℕ} (he : IsSeparable S (θ ^ p ^ e))
    (hM : ∀ y : Ω, y ^ p ∈ S → (∀ g : S[X], (g.map S.subtype).eval y ≠ 0 →
      ∃ c ∈ S, V.valuation ((g.map S.subtype).eval y) = V.valuation c) → y ∈ S) :
    θ ∈ S := by
  have hstep : ∀ i, i ≤ e → θ ^ p ^ (e - i) ∈ S := by
    intro i
    induction i with
    | zero => intro _; exact hKr _ he (close_pow V p S hθ e)
    | succ i ih =>
      intro hi
      have hy : (θ ^ p ^ (e - (i + 1))) ^ p ∈ S := by
        rw [← pow_mul, ← pow_succ, show e - (i + 1) + 1 = e - i by omega]
        exact ih (by omega)
      refine hM _ hy fun g hg => ?_
      obtain ⟨c, hcS, hc⟩ := exists_valuation_eval_eq V S (close_pow V p S hθ (e - (i + 1)))
        (g.map S.subtype) hg
      exact ⟨_, eval_map_mem S g hcS, hc.symm⟩
  simpa using hstep e le_rfl

end Closure

/-! ### Algebraic maximality -/

section Maximal

/-- **Theorem 11.57.8, part 2, the form for elements** (Volume 9 of the handbook). If `K` is
algebraically maximal inside `Ω` and `y` lies in an intermediate field `E` that is algebraic and
immediate over `K`, then `y ∈ K`. -/
theorem mem_range_of_isAlgebraicallyMaximalIn {K Ω Γ₁ : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [LinearOrderedCommGroupWithZero Γ₁] {u : Valuation Ω Γ₁} (h : IsAlgebraicallyMaximalIn K u)
    (E : IntermediateField K Ω) (halg : Algebra.IsAlgebraic K E) (himm : IsImmediateIn u E)
    {y : Ω} (hy : y ∈ E) : y ∈ Set.range (algebraMap K Ω) := by
  rw [h E halg himm] at hy
  exact IntermediateField.mem_bot.1 hy

/-- **Theorem 11.57.8, part 2, for the henselization of a monomial field** (Volume 9 of the
handbook). Let `k` be algebraically closed of characteristic `p`, let `W` be a valuation ring of
the algebraically closed field `Ω` with an archimedean value group and value `1` on `k ˣ`, and let
`y_1, …, y_r` be algebraically independent over `k` with free values. If `z` lies in an
intermediate field that is algebraic and immediate over the henselization `K` of `k(y)`, then
`z ∈ K`. The algebraic maximality is `Singularity.isAlgebraicallyMaximalIn_henselization_of_hasFreeValues`,
proved there through a field of Hahn series, not by the proof of the handbook. -/
theorem mem_henselization_of_isImmediate {k Ω : Type*} [Field k] [IsAlgClosed k] [Field Ω]
    [IsAlgClosed Ω] [Algebra k Ω] {W : ValuationSubring Ω} {r : ℕ} (p : ℕ) [Fact p.Prime]
    [CharP k p] [MulArchimedean W.ValueGroupˣ]
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1) {y : Fin r → Ω}
    (hindy : AlgebraicIndependent k y) (hind : T1DescentAssembly.HasFreeValues W y)
    (E : IntermediateField (henselization W.valuation (IntermediateField.adjoin k (Set.range y))) Ω)
    (halg : Algebra.IsAlgebraic (henselization W.valuation
      (IntermediateField.adjoin k (Set.range y))) E)
    (himm : IsImmediateIn W.valuation E) {z : Ω} (hz : z ∈ E) :
    z ∈ henselization W.valuation (IntermediateField.adjoin k (Set.range y)) := by
  obtain ⟨b, rfl⟩ := mem_range_of_isAlgebraicallyMaximalIn
    (isAlgebraicallyMaximalIn_henselization_of_hasFreeValues p hk hindy hind) E halg himm hz
  exact b.2

end Maximal

/-! ### Examples and exercises -/

section Examples

variable {R : Type*} [CommRing R]

/-- **Example 11.57.9, the other root** (Volume 9 of the handbook). In characteristic `2`, if
`θ ^ 2 + θ = x₁`, then `θ + 1` is the other root of `X ^ 2 + X + x₁`. -/
theorem example9_other_root [CharP R 2] {θ x₁ : R} (hθ : θ ^ 2 + θ = x₁) :
    (θ + 1) ^ 2 + (θ + 1) + x₁ = 0 ∧ θ ^ 2 + θ + x₁ = 0 := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  constructor
  · linear_combination hθ + (θ + 1 + x₁) * h2
  · linear_combination hθ + x₁ * h2

/-- **Example 11.57.9, the product** (Volume 9 of the handbook). In characteristic `2`, with
`θ ^ 2 + θ = x₁`, `θ_J = P + c' m (1 + θ)` and `θ'_J = P + c' m θ`, where `m = x ^ {M_{J+1}}` and
`P = ψ_{<J}`, the product `(X - θ_J)(X - θ'_J)` is `Y ^ 2 + c' m Y + c' ^ 2 m ^ 2 x₁` with
`Y = X - P`. So it lies in `k(x)[X]`. -/
theorem example9_factor [CharP R 2] {θ x₁ : R} (hθ : θ ^ 2 + θ = x₁) (X P c' m : R) :
    (X - (P + c' * m * (1 + θ))) * (X - (P + c' * m * θ)) =
      (X - P) ^ 2 + c' * m * (X - P) + c' ^ 2 * m ^ 2 * x₁ := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  linear_combination (c' ^ 2 * m ^ 2) * hθ - (c' * m * (X - P) * (1 + θ)) * h2

/-- **Example 11.57.10 and Exercise 5** (Volume 9, Section 11.57, of the handbook). In
characteristic `2`, the truncations `θ_{<j} = ∑_{i < j} x₁ ^ (2 ^ i)` satisfy
`θ_{<j} ^ 2 + θ_{<j} = x₁ + x₁ ^ (2 ^ j)`. So for `h = X ^ 2 + X + x₁`, `h(θ_{<j}) = x₁ ^ (2 ^ j)`,
whose value increases strictly. -/
theorem example10_trunc [CharP R 2] (x₁ : R) (j : ℕ) :
    (∑ i ∈ Finset.range j, x₁ ^ 2 ^ i) ^ 2 + ∑ i ∈ Finset.range j, x₁ ^ 2 ^ i =
      x₁ + x₁ ^ 2 ^ j := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  induction j with
  | zero =>
    rw [Finset.sum_range_zero, pow_zero, pow_one]
    linear_combination (-x₁) * h2
  | succ j ih =>
    rw [Finset.sum_range_succ, pow_succ 2 j, pow_mul]
    linear_combination ih + (x₁ ^ 2 ^ j + (∑ i ∈ Finset.range j, x₁ ^ 2 ^ i) * x₁ ^ 2 ^ j) * h2

/-- **Exercise 3, the Frobenius identity** (Volume 9, Section 11.57, of the handbook). In
characteristic `p`, if `y ^ p = x₁`, then `(y - c) ^ p = x₁ - c ^ p` for each `c`. -/
theorem exercise3_frob (p : ℕ) [Fact p.Prime] [CharP R p] {y x₁ : R} (hy : y ^ p = x₁) (c : R) :
    (y - c) ^ p = x₁ - c ^ p := by
  rw [sub_pow_char, hy]

end Examples

end T7TranscendentalType

end Singularity
