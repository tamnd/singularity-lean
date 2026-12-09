/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.InsideDefectCount

/-!
# The zeros of the exchange polynomial of the dependent defect example

Example 16.6.5 of Volume 10 of the handbook, the state `D^∞`, steps 10 and 11. Let `Φ_u = ψ' = U^p - U Y^p - Y^{p-1}` be the exchange polynomial of step 9 (`defectExchangePoly`), over an algebraically closed field `K` of characteristic `p` with an absolute value `v`, and assume `v(U)^p = v(u)^{p-1}` with `0 < v(u) < 1`. In the example `u = t`, `U = u(s + χ)` and `v(U) = |u|^{1 - 1/p}`.

* The zeros. A zero `τ` of `Φ_u` has `τ^{p-1}(1 + Uτ) = U^p`, so `v(U) v(τ) = 1` or `v(τ) = v(u)` (`absVal_root_defectExchangePoly`). The product of the zeros gives `v(U)^p = v(U) ∏ v(τ)`, and so exactly one zero `τ_L` is large, `v(U) v(τ_L) = 1`, and the other `p - 1` have `v(τ) = v(u)` (`exists_large_root_defectExchangePoly`). These are the two segments of the Newton polygon of step 9. The derivative `Y^{p-2}` gives `v(τ)^{p-2} = v(U) ∏_{τ' ≠ τ} v(τ - τ')`, and so two different small zeros are at distance `v(u)` (`absVal_sub_eq_of_roots_defectExchangePoly`).
* Step 10. `Φ_u(u) = -U ∏ (u - τ)`, the large zero contributes `v(U) v(u - τ_L) = 1`, and each small zero contributes at most `v(u)`. When `v(Φ_u(u)) < v(u)^{p-1}`, exactly one small zero `τ_0` has `v(u - τ_0) < v(u)`, the others have `v(u - τ) = v(u)`, and `v(u - τ_0) v(u)^{p-2} = v(Φ_u(u))` (`exists_root_absVal_sub_lt_defectExchangePoly`). In the example `Φ_u(u) = ψ(U) = u^p (χ^p - uχ)` has `|ψ(U)| = |u|^{p+1} |χ|` (`absVal_eval_defectExchangePoly`), so `|u - τ_0| = |u|^3 |χ|`, that is `ν(u - τ_0) = 3 + ν(χ)` (`exists_root_absVal_sub_defectExample`).
* Step 11. For every subfield `F` of `Ω` containing `U`, in particular `l' = k(w, U)`, `0 ∈ F` and `|u - 0| = |u|`, so the disc `B_F(u)` lies in `|u - z| < |u|`, where the only zero of `ψ'` is `τ_0`. So `pot(F, u, ψ') ≤ 1` (`pot_defectExchangePoly_le_one`, `pot_adjoin_defectExchangePoly_le_one`), the first measure entry is at most `2`, less than `2p` (`fst_measure_defectExchangePoly_le`, `fst_measure_lt_defectExchangePoly`), `p pot(F, u, ψ') ≤ p = pot(l, U, ψ)` (`mul_pot_defectExchangePoly_le`), and `pot(F, u, ψ') ≤ 1 = m(ψ, u^{p-1}, r)` (`pot_defectExchangePoly_le_macLaneDegree`).

## Main results

* `absVal_root_defectExchangePoly`, `exists_large_root_defectExchangePoly` and `absVal_sub_eq_of_roots_defectExchangePoly`: the zeros of `Φ_u`.
* `exists_root_absVal_sub_lt_defectExchangePoly`, `absVal_eval_defectExchangePoly` and `exists_root_absVal_sub_defectExample`: step 10.
* `pot_defectExchangePoly_le_one`, `pot_adjoin_defectExchangePoly_le_one`, `fst_measure_lt_defectExchangePoly`, `mul_pot_defectExchangePoly_le` and `pot_defectExchangePoly_le_macLaneDegree`: step 11.

## Choices

The zeros of `Φ_u` are treated over any algebraically closed field with a valuation to `ℝ≥0`, and the book's Newton polygon of step 9 is replaced by the product of the zeros at `0` and the derivative at a zero. The book counts the small zeros near `u` by their residues `ε`; here two small zeros are at distance `v(u)` by the derivative. As in `OneVariable/InsideDefectState.lean`, the facts about `s` from Example 16.1.5 are hypotheses, and step 10 takes `ν(χ) ≥ 2` as the book does. Step 11 is stated for every intermediate field `F` containing `U`, and for `l' = k(w, U)`.

## What is not proved

The transcendence degree and the state `(l', u)` of step 8 are in `OneVariable/InsideDefectExchanged.lean`, and step 12 is in `OneVariable/InsideDefectExchangePoint.lean`. For `p = 2`, `pot(l', u, ψ') = 0` of step 13 is in `OneVariable/InsideDefectHenselization.lean`. For `p ≥ 3`, whether `pot(l', u, ψ')` is `0` or `1` is not decided.
-/

open NNReal HahnSeries Polynomial

universe u

namespace Singularity.Monomialization

open Charts Charts.CorankOnePoint KuhlmannBase

/-- A product of `n` elements of `ℝ≥0`, each at most `c > 0`, that equals `c^n` has all its factors equal to `c`. -/
theorem eq_of_multiset_prod_eq_pow {s : Multiset ℝ≥0} {c : ℝ≥0} (hc : 0 < c)
    (hle : ∀ x ∈ s, x ≤ c) (h : s.prod = c ^ Multiset.card s) {x : ℝ≥0} (hx : x ∈ s) :
    x = c := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [Multiset.prod_cons, Multiset.card_cons, pow_succ'] at h
  refine le_antisymm (hle x (by simp)) (not_lt.1 fun hlt => h.not_lt ?_)
  calc x * t.prod ≤ x * c ^ Multiset.card t :=
        mul_le_mul_of_nonneg_left (Multiset.prod_le_pow_card t c fun y hy => hle y (by simp [hy]))
          zero_le
    _ < c * c ^ Multiset.card t := mul_lt_mul_of_pos_right hlt (pow_pos hc _)

/-- A product over a multiset of a function that is constant on it is a power. -/
theorem prod_map_eq_pow_of_forall_eq {α : Type*} {s : Multiset α} {f : α → ℝ≥0} {b : ℝ≥0}
    (h : ∀ a ∈ s, f a = b) : (s.map f).prod = b ^ Multiset.card s := by
  rw [Multiset.map_congr rfl h, Multiset.map_const', Multiset.prod_replicate]

section Exchange

variable {K : Type*} [Field K] {p : ℕ} (v : Valuation K ℝ≥0) {u U : K}

/-- Example 16.6.5 of Volume 10, step 9: at a zero `τ` of `Φ_u`, `τ^{p-1}(1 + Uτ) = U^p`. -/
theorem pow_mul_one_add_of_eval_defectExchangePoly [hp : Fact p.Prime] {τ : K}
    (hτ : (defectExchangePoly U p).eval τ = 0) : τ ^ (p - 1) * (1 + U * τ) = U ^ p := by
  have hpow : τ ^ (p - 1) * τ = τ ^ p := pow_sub_one_mul hp.out.ne_zero τ
  rw [eval_defectExchangePoly] at hτ
  linear_combination -hτ + U * hpow

private theorem absVal_lt_one_of_pow_eq [hp : Fact p.Prime]
    (hUu : v U ^ p = v u ^ (p - 1)) (hu1 : v u < 1) : v U < 1 :=
  not_le.1 fun h1 => not_lt.2 (one_le_pow₀ h1 : 1 ≤ v U ^ p)
    (by rw [hUu]; exact pow_lt_one₀ zero_le hu1 (Nat.sub_ne_zero_of_lt hp.out.one_lt))

private theorem ne_zero_of_pow_eq [hp : Fact p.Prime]
    (hUu : v U ^ p = v u ^ (p - 1)) (hu0 : 0 < v u) : U ≠ 0 := by
  rintro rfl
  rw [map_zero, zero_pow hp.out.ne_zero] at hUu
  exact (pow_pos hu0 _).ne' hUu.symm

/-- Example 16.6.5 of Volume 10, step 9: if `v(U)^p = v(u)^{p-1}` and `v(u) < 1`, every zero `τ` of `Φ_u` has `v(U) v(τ) = 1` or `v(τ) = v(u)`. These are the two slopes of the Newton polygon of `Φ_u`. -/
theorem absVal_root_defectExchangePoly [hp : Fact p.Prime] (hUu : v U ^ p = v u ^ (p - 1))
    (hu1 : v u < 1) {τ : K} (hτ : (defectExchangePoly U p).eval τ = 0) :
    v U * v τ = 1 ∨ v τ = v u := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
  have hU1 := absVal_lt_one_of_pow_eq v hUu hu1
  have h := congrArg v (pow_mul_one_add_of_eval_defectExchangePoly hτ)
  rw [map_mul, map_pow, map_pow] at h
  rcases lt_trichotomy (v U * v τ) 1 with hlt | heq | hgt
  · right
    rw [v.map_add_eq_of_lt_left (by rwa [map_one, map_mul]), map_one, mul_one, hUu] at h
    exact (pow_left_inj₀ zero_le zero_le hp1).1 h
  · exact Or.inl heq
  · refine absurd ?_ (not_le.2 (one_lt_pow₀ hgt hp0))
    rw [v.map_add_eq_of_lt_right (by rwa [map_one, map_mul]), map_mul] at h
    calc (v U * v τ) ^ p = v U ^ (p - 1) * (v τ ^ (p - 1) * (v U * v τ)) := by
          rw [← pow_sub_one_mul hp0 (v U * v τ), mul_pow]; ring
      _ = v U ^ (p - 1) * v U ^ p := by rw [h]
      _ ≤ 1 := mul_le_one' (pow_le_one₀ zero_le hU1.le) (pow_le_one₀ zero_le hU1.le)

private theorem natDegree_sub_lt_defectExchangePoly [hp : Fact p.Prime] (hU : U ≠ 0) :
    (Polynomial.C (U ^ p) - X ^ (p - 1) : K[X]).natDegree < (Polynomial.C U * X ^ p).natDegree := by
  rw [natDegree_C_mul_X_pow p U hU]
  refine (natDegree_sub_le _ _).trans_lt ?_
  rw [natDegree_C, natDegree_X_pow]
  have := hp.out.two_le
  omega

private theorem defectExchangePoly_eq_sub (U : K) (p : ℕ) :
    defectExchangePoly U p = (Polynomial.C (U ^ p) - X ^ (p - 1)) - Polynomial.C U * X ^ p := by
  rw [defectExchangePoly]
  ring

/-- Example 16.6.5 of Volume 10, step 9: for `U ≠ 0`, `Φ_u` has degree `p`. -/
theorem natDegree_defectExchangePoly [hp : Fact p.Prime] (hU : U ≠ 0) :
    (defectExchangePoly U p).natDegree = p := by
  rw [defectExchangePoly_eq_sub, natDegree_sub_eq_right_of_natDegree_lt
    (natDegree_sub_lt_defectExchangePoly hU), natDegree_C_mul_X_pow p U hU]

/-- Example 16.6.5 of Volume 10, step 9: for `U ≠ 0`, the leading coefficient of `Φ_u` is `-U`. -/
theorem leadingCoeff_defectExchangePoly [hp : Fact p.Prime] (hU : U ≠ 0) :
    (defectExchangePoly U p).leadingCoeff = -U := by
  rw [defectExchangePoly_eq_sub, leadingCoeff_sub_of_degree_lt'
    (degree_lt_degree (natDegree_sub_lt_defectExchangePoly hU)), leadingCoeff_C_mul_X_pow]

/-- Example 16.6.5 of Volume 10, step 9: for `U ≠ 0`, `Φ_u ≠ 0`. -/
theorem defectExchangePoly_ne_zero [hp : Fact p.Prime] (hU : U ≠ 0) :
    defectExchangePoly U p ≠ 0 :=
  ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_defectExchangePoly hU]; exact hp.out.pos)

/-- Example 16.6.5 of Volume 10, step 9: for `U ≠ 0`, the zeros of `Φ_u` are simple. -/
theorem nodup_roots_defectExchangePoly [hp : Fact p.Prime] [CharP K p] (hU : U ≠ 0) :
    (defectExchangePoly U p).roots.Nodup := by
  classical
  refine Multiset.nodup_iff_count_le_one.2 fun τ => ?_
  rw [count_roots]
  by_contra h
  have h' := (one_lt_rootMultiplicity_iff_isRoot (defectExchangePoly_ne_zero hU)).1 (not_le.1 h)
  exact eval_derivative_ne_zero_defectExchangePoly hU h'.1 h'.2

/-- Example 16.6.5 of Volume 10, step 10: over an algebraically closed field, `Φ_u(y) = -U ∏_τ (y - τ)` over the zeros `τ` of `Φ_u`. -/
theorem eval_eq_neg_mul_prod_defectExchangePoly [hp : Fact p.Prime] [IsAlgClosed K] (hU : U ≠ 0)
    (y : K) : (defectExchangePoly U p).eval y =
      -U * ((defectExchangePoly U p).roots.map fun τ => y - τ).prod := by
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := defectExchangePoly U p))
  rw [leadingCoeff_defectExchangePoly hU] at h
  conv_lhs => rw [← h]
  rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, eval_sub, eval_X, eval_C]

/-- Example 16.6.5 of Volume 10, step 10: `v(Φ_u(y)) = v(U) ∏_τ v(y - τ)`. -/
theorem absVal_eval_defectExchangePoly_eq_prod [hp : Fact p.Prime] [IsAlgClosed K] (hU : U ≠ 0)
    (y : K) : v ((defectExchangePoly U p).eval y) =
      v U * ((defectExchangePoly U p).roots.map fun τ => v (y - τ)).prod := by
  rw [eval_eq_neg_mul_prod_defectExchangePoly hU, map_mul, Valuation.map_neg, map_multiset_prod,
    Multiset.map_map, Function.comp_def]

/-- Example 16.6.5 of Volume 10, step 9: at a zero `τ` of `Φ_u`, the derivative `Y^{p-2}` gives `τ^{p-2} = -U ∏_{τ' ≠ τ} (τ - τ')`. -/
theorem eval_derivative_eq_neg_mul_prod_defectExchangePoly [hp : Fact p.Prime] [CharP K p]
    [IsAlgClosed K] [DecidableEq K] (hU : U ≠ 0) {τ : K}
    (hτ : τ ∈ (defectExchangePoly U p).roots) :
    τ ^ (p - 2) = -U * (((defectExchangePoly U p).roots.erase τ).map fun τ' => τ - τ').prod := by
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := defectExchangePoly U p))
  rw [leadingCoeff_defectExchangePoly hU] at h
  have h2 := congrArg (fun f => (derivative f).eval τ) h
  simp only [derivative_C_mul, eval_mul, eval_C, derivative_defectExchangePoly, eval_pow,
    eval_X] at h2
  rw [eval_multiset_prod_X_sub_C_derivative hτ] at h2
  exact h2.symm

/-- Example 16.6.5 of Volume 10, step 9: if `v(U)^p = v(u)^{p-1}` and `0 < v(u) < 1`, exactly one zero `τ_L` of `Φ_u` has `v(τ_L) ≠ v(u)`, and it has `v(U) v(τ_L) = 1`. The product of the zeros is `U^{p-1}`, and with `j` small zeros `v(U)^{2p - 1 - j} = v(u)^j`, so `(p - 1)(2p - 1 - j) = pj` and `j = p - 1`. -/
theorem exists_large_root_defectExchangePoly [hp : Fact p.Prime] [IsAlgClosed K]
    (hUu : v U ^ p = v u ^ (p - 1)) (hu0 : 0 < v u) (hu1 : v u < 1) :
    ∃ τL, v U * v τL = 1 ∧
      (defectExchangePoly U p).roots.filter (fun τ => ¬ v τ = v u) = {τL} := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have hU0 := ne_zero_of_pow_eq v hUu hu0
  have hroots := Multiset.filter_add_not (fun τ => v τ = v u) (defectExchangePoly U p).roots
  have h := absVal_eval_defectExchangePoly_eq_prod v (p := p) hU0 0
  rw [eval_defectExchangePoly, zero_pow hp0, zero_pow (Nat.sub_ne_zero_of_lt hp.out.one_lt),
    mul_zero, sub_zero, sub_zero, map_pow, Multiset.map_congr (f := fun τ => v (0 - τ)) (g := v)
    rfl fun τ _ => by simp only [zero_sub, Valuation.map_neg]] at h
  generalize hS : (defectExchangePoly U p).roots.filter (fun τ => v τ = v u) = S at hroots
  generalize hL : (defectExchangePoly U p).roots.filter (fun τ => ¬ v τ = v u) = L at hroots ⊢
  have hSv : ∀ τ ∈ S, v τ = v u := fun τ hτ => by
    rw [← hS] at hτ
    exact (Multiset.mem_filter.1 hτ).2
  have hLv : ∀ τ ∈ L, v U * v τ = 1 := fun τ hτ => by
    rw [← hL, Multiset.mem_filter] at hτ
    exact (absVal_root_defectExchangePoly v hUu hu1
      ((mem_roots (defectExchangePoly_ne_zero hU0)).1 hτ.1)).resolve_right hτ.2
  have hcard : Multiset.card S + Multiset.card L = p := by
    rw [← Multiset.card_add, hroots, IsAlgClosed.card_roots_eq_natDegree,
      natDegree_defectExchangePoly hU0]
  rw [← hroots, Multiset.map_add, Multiset.prod_add, prod_map_eq_pow_of_forall_eq hSv] at h
  have hLp : (L.map v).prod * v U ^ Multiset.card L = 1 := by
    rw [← prod_map_eq_pow_of_forall_eq (s := L) (f := fun _ => v U) (b := v U) fun _ _ => rfl,
      ← Multiset.prod_map_mul]
    exact (prod_map_eq_pow_of_forall_eq (f := fun τ => v τ * v U) (b := 1) fun τ hτ =>
      (mul_comm (v τ) (v U)).trans (hLv τ hτ)).trans (one_pow _)
  have hE : v U ^ (p + Multiset.card L) = v U * v u ^ Multiset.card S := by
    calc v U ^ (p + Multiset.card L) = v U ^ p * v U ^ Multiset.card L := pow_add _ _ _
      _ = v U * v u ^ Multiset.card S * ((L.map v).prod * v U ^ Multiset.card L) := by
          rw [h]; ring
      _ = v U * v u ^ Multiset.card S := by rw [hLp, mul_one]
  have key : v u ^ ((p - 1) * (p + Multiset.card L)) =
      v u ^ ((p - 1) + p * Multiset.card S) := by
    calc v u ^ ((p - 1) * (p + Multiset.card L)) = (v U ^ p) ^ (p + Multiset.card L) := by
          rw [hUu, ← pow_mul]
      _ = (v U ^ (p + Multiset.card L)) ^ p := by rw [← pow_mul, ← pow_mul, mul_comm p]
      _ = v U ^ p * (v u ^ Multiset.card S) ^ p := by rw [hE, mul_pow]
      _ = v u ^ ((p - 1) + p * Multiset.card S) := by
          rw [hUu, ← pow_mul, pow_add, mul_comm (Multiset.card S) p]
  have hl := pow_right_injective₀ hu0 hu1.ne key
  have hL1 : Multiset.card L = 1 := by
    zify [hp1] at hl hcard
    have h3 : (2 * (p : ℤ) - 1) * ((Multiset.card L : ℤ) - 1) = 0 := by
      linear_combination hl + (p : ℤ) * hcard
    have := hp.out.two_le
    rcases mul_eq_zero.1 h3 with h4 | h4 <;> omega
  obtain ⟨τL, hτL⟩ := Multiset.card_eq_one.1 hL1
  exact ⟨τL, hLv τL (by rw [hτL]; exact Multiset.mem_singleton_self _), hτL⟩

private theorem roots_eq_add_defectExchangePoly [hp : Fact p.Prime] [IsAlgClosed K]
    (hUu : v U ^ p = v u ^ (p - 1)) (hu0 : 0 < v u) (hu1 : v u < 1) :
    ∃ τL, v U * v τL = 1 ∧ v u < v τL ∧ (defectExchangePoly U p).roots =
      (defectExchangePoly U p).roots.filter (fun τ => v τ = v u) + {τL} := by
  obtain ⟨τL, hUL, hL⟩ := exists_large_root_defectExchangePoly v hUu hu0 hu1
  refine ⟨τL, hUL, not_le.1 fun h => ?_, ?_⟩
  · exact ((mul_le_of_le_one_right zero_le (h.trans hu1.le)).trans_lt
      (absVal_lt_one_of_pow_eq v hUu hu1)).ne hUL
  · rw [← hL]
    exact (Multiset.filter_add_not _ _).symm

/-- Example 16.6.5 of Volume 10, step 9: if `v(U)^p = v(u)^{p-1}` and `0 < v(u) < 1`, two different zeros `τ, τ'` of `Φ_u` with `v(τ) = v(τ') = v(u)` have `v(τ - τ') = v(u)`. The derivative gives `v(u)^{p-2} = ∏ v(τ - τ')` over the other `p - 2` small zeros, each factor at most `v(u)`. -/
theorem absVal_sub_eq_of_roots_defectExchangePoly [hp : Fact p.Prime] [CharP K p]
    [IsAlgClosed K] (hUu : v U ^ p = v u ^ (p - 1)) (hu0 : 0 < v u) (hu1 : v u < 1) {τ τ' : K}
    (hτ : τ ∈ (defectExchangePoly U p).roots) (hτ' : τ' ∈ (defectExchangePoly U p).roots)
    (hτu : v τ = v u) (hτ'u : v τ' = v u) (hne : τ' ≠ τ) : v (τ - τ') = v u := by
  classical
  have hU0 := ne_zero_of_pow_eq v hUu hu0
  obtain ⟨τL, hUL, huL, hRS⟩ := roots_eq_add_defectExchangePoly v hUu hu0 hu1
  have hnd := (nodup_roots_defectExchangePoly (p := p) hU0).filter (fun τ => v τ = v u)
  have hτS : τ ∈ (defectExchangePoly U p).roots.filter (fun τ => v τ = v u) :=
    Multiset.mem_filter.2 ⟨hτ, hτu⟩
  have hτ'S : τ' ∈ (defectExchangePoly U p).roots.filter (fun τ => v τ = v u) :=
    Multiset.mem_filter.2 ⟨hτ', hτ'u⟩
  have hd := congrArg v (eval_derivative_eq_neg_mul_prod_defectExchangePoly hU0 hτ)
  generalize hS : (defectExchangePoly U p).roots.filter (fun τ => v τ = v u) = S
    at hRS hnd hτS hτ'S
  have hSv : ∀ x ∈ S, v x = v u := fun x hx => by
    rw [← hS] at hx
    exact (Multiset.mem_filter.1 hx).2
  have hcard : Multiset.card S + 1 = p := by
    have := congrArg Multiset.card hRS
    rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_defectExchangePoly hU0, Multiset.card_add,
      Multiset.card_singleton] at this
    exact this.symm
  have hτL : v τ < v τL := by rw [hτu]; exact huL
  rw [map_pow, map_mul, Valuation.map_neg, map_multiset_prod, Multiset.map_map, Function.comp_def,
    hRS, Multiset.erase_add_left_pos _ hτS, Multiset.map_add, Multiset.prod_add,
    Multiset.map_singleton, Multiset.prod_singleton, v.map_sub_eq_of_lt_right hτL, mul_left_comm,
    hUL, mul_one, hτu] at hd
  have hce := Multiset.card_erase_add_one hτS
  refine eq_of_multiset_prod_eq_pow hu0 (fun x hx => ?_) ?_
    (Multiset.mem_map_of_mem (fun x => v (τ - x)) ((hnd.mem_erase_iff).2 ⟨hne, hτ'S⟩))
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    exact v.map_sub_le hτu.le (hSv y (Multiset.mem_of_mem_erase hy)).le
  · rw [Multiset.card_map, ← hd, show Multiset.card (S.erase τ) = p - 2 by omega]

/-- **Example 16.6.5 of Volume 10, step 10, the zero near `u`.** If `v(U)^p = v(u)^{p-1}`, `0 < v(u) < 1` and `v(Φ_u(u)) < v(u)^{p-1}`, exactly one zero `τ_0` of `Φ_u` has `v(u - τ_0) < v(u)`: the large zero has `v(U) v(u - τ_L) = 1`, each small zero has `v(u - τ) ≤ v(u)`, and two small zeros are `v(u)` apart. Moreover `v(u - τ_0) v(u)^{p-2} = v(Φ_u(u))`. -/
theorem exists_root_absVal_sub_lt_defectExchangePoly [hp : Fact p.Prime] [CharP K p]
    [IsAlgClosed K] (hUu : v U ^ p = v u ^ (p - 1)) (hu0 : 0 < v u) (hu1 : v u < 1)
    (hψ : v ((defectExchangePoly U p).eval u) < v u ^ (p - 1)) :
    ∃ τ₀ ∈ (defectExchangePoly U p).roots,
      v (u - τ₀) * v u ^ (p - 2) = v ((defectExchangePoly U p).eval u) ∧
      ∀ τ ∈ (defectExchangePoly U p).roots, τ ≠ τ₀ → v u ≤ v (u - τ) := by
  classical
  have hU0 := ne_zero_of_pow_eq v hUu hu0
  obtain ⟨τL, hUL, huL, hRS⟩ := roots_eq_add_defectExchangePoly v hUu hu0 hu1
  have hnd := (nodup_roots_defectExchangePoly (p := p) hU0).filter (fun τ => v τ = v u)
  have hev := absVal_eval_defectExchangePoly_eq_prod v (p := p) hU0 u
  have hsmall : ∀ τ ∈ (defectExchangePoly U p).roots.filter (fun τ => v τ = v u),
      ∀ τ' ∈ (defectExchangePoly U p).roots.filter (fun τ => v τ = v u), τ' ≠ τ →
        v (τ - τ') = v u := fun τ hτ τ' hτ' hne =>
    absVal_sub_eq_of_roots_defectExchangePoly v hUu hu0 hu1 (Multiset.mem_filter.1 hτ).1
      (Multiset.mem_filter.1 hτ').1 (Multiset.mem_filter.1 hτ).2 (Multiset.mem_filter.1 hτ').2 hne
  rw [hRS, Multiset.map_add, Multiset.prod_add, Multiset.map_singleton, Multiset.prod_singleton,
    v.map_sub_eq_of_lt_right huL, mul_left_comm, hUL, mul_one] at hev
  generalize hS : (defectExchangePoly U p).roots.filter (fun τ => v τ = v u) = S
    at hRS hnd hev hsmall
  have hSv : ∀ x ∈ S, v x = v u := fun x hx => by
    rw [← hS] at hx
    exact (Multiset.mem_filter.1 hx).2
  have hcard : Multiset.card S + 1 = p := by
    have := congrArg Multiset.card hRS
    rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_defectExchangePoly hU0, Multiset.card_add,
      Multiset.card_singleton] at this
    exact this.symm
  have hle : ∀ τ ∈ S, v (u - τ) ≤ v u := fun τ hτ => v.map_sub_le le_rfl (hSv τ hτ).le
  obtain ⟨τ₀, hτ₀S, hτ₀⟩ : ∃ τ₀ ∈ S, v (u - τ₀) < v u := by
    by_contra hcon
    push Not at hcon
    refine hψ.ne ?_
    rw [hev, prod_map_eq_pow_of_forall_eq (f := fun τ => v (u - τ)) fun τ hτ =>
      le_antisymm (hle τ hτ) (hcon τ hτ), show Multiset.card S = p - 1 by omega]
  have hother : ∀ τ ∈ S, τ ≠ τ₀ → v (u - τ) = v u := fun τ hτ hne => by
    have hd : v (τ₀ - τ) = v u := hsmall τ₀ hτ₀S τ hτ hne
    have hlt : v (u - τ₀) < v (τ₀ - τ) := by rw [hd]; exact hτ₀
    rw [show u - τ = (u - τ₀) + (τ₀ - τ) by ring, v.map_add_eq_of_lt_right hlt, hd]
  refine ⟨τ₀, ?_, ?_, fun τ hτ hne => ?_⟩
  · rw [hRS]
    exact Multiset.mem_add.2 (Or.inl hτ₀S)
  · rw [hev, ← Multiset.prod_map_erase hτ₀S, prod_map_eq_pow_of_forall_eq
      (f := fun τ => v (u - τ)) (b := v u) fun τ hτ =>
        hother τ (Multiset.mem_of_mem_erase hτ) ((hnd.mem_erase_iff).1 hτ).1,
      show Multiset.card (S.erase τ₀) = p - 2 by
        have := Multiset.card_erase_add_one hτ₀S
        omega]
  · rw [hRS] at hτ
    rcases Multiset.mem_add.1 hτ with hτS | hτL
    · exact (hother τ hτS hne).ge
    · rw [Multiset.mem_singleton.1 hτL, v.map_sub_eq_of_lt_right huL]
      exact huL.le

end Exchange

/- The `k`-algebra structure on `Ω` coming from `k → κ`, as in `Examples/KuhlmannBase.lean`. -/
attribute [local instance 2000] HahnSeries.instAlgebra

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {p : ℕ}
  [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP κ p] {u s χ U : HahnSeries ℝ κ}

omit [CharP k p] [PerfectRing k p] [CharP κ p] in
/-- Example 16.6.5 of Volume 10, step 9: `|U|^p = |u|^{p-1}`, from `|U| = |us| = |u^{1 - 1/p}|`. -/
theorem absVal_pow_eq_defectExample (hu : u = single 1 1) (hso : s.order = -(p : ℝ)⁻¹)
    (hU : U = u * (s + χ)) (hχ : 0 < χ.order) : absVal U ^ p = absVal u ^ (p - 1) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  rw [absVal_defectExample hso hU hχ, absVal_sigma_defectExample hu hso, hu, ← map_pow absVal,
    ← map_pow absVal, single_pow, single_pow, one_pow, one_pow,
    show p • (1 - (p : ℝ)⁻¹) = (p - 1) • (1 : ℝ) by
      rw [nsmul_eq_mul, nsmul_eq_mul, mul_sub, mul_one, mul_inv_cancel₀ hp0,
        Nat.cast_sub hp.out.one_lt.le, Nat.cast_one, mul_one]]

omit [CharP k p] [PerfectRing k p] in
/-- **Example 16.6.5 of Volume 10, step 10, the value of `ψ(U)`.** `Φ_u(u) = ψ(U) = u^p (χ^p - uχ)`, and for `ν(χ) ≥ 2`, `|ψ(U)| = |u|^{p+1} |χ|`, that is `ν(ψ(U)) = p + 1 + ν(χ)`. -/
theorem absVal_eval_defectExchangePoly (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s)
    (hU : U = u * (s + χ)) (hχ : 2 ≤ χ.order) :
    absVal ((defectExchangePoly U p).eval u) = absVal u ^ (p + 1) * absVal χ := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  have hu0 : u ≠ 0 := hu ▸ single_ne_zero one_ne_zero
  have hχ0 : χ ≠ 0 := by
    rintro rfl
    rw [order_zero] at hχ
    norm_num at hχ
  have he : (defectExchangePoly U p).eval u = u ^ p * (χ ^ p - u * χ) := by
    rw [eval_self_defectExchangePoly, pow_defectExample hu0 hs hU rfl, hU]
    ring
  have hupos : 0 < absVal u := (Valuation.pos_iff _).2 hu0
  have hu1 : absVal u < 1 :=
    absVal_lt_one_of_order_pos (by rw [hu, order_single one_ne_zero]; exact one_pos)
  have hχa : absVal χ ≤ absVal u ^ 2 := by
    rw [hu, ← map_pow, single_pow, one_pow]
    exact absVal_le_absVal_single_one_of_le_order (by simpa using hχ)
  have hlt : absVal (χ ^ p) < absVal (u * χ) := by
    rw [map_pow, map_mul, ← pow_sub_one_mul hp.out.ne_zero]
    refine mul_lt_mul_of_pos_right ?_ ((Valuation.pos_iff _).2 hχ0)
    calc absVal χ ^ (p - 1) ≤ absVal χ :=
          pow_le_of_le_one zero_le (hχa.trans (pow_le_one₀ zero_le hu1.le))
            (Nat.sub_ne_zero_of_lt hp.out.one_lt)
      _ ≤ absVal u ^ 2 := hχa
      _ < absVal u := by rw [sq]; exact mul_lt_of_lt_one_left hupos hu1
  rw [he, map_mul, absVal.map_sub_eq_of_lt_right hlt, map_mul, map_pow, pow_succ]
  ring

omit [CharP k p] [PerfectRing k p] in
/-- **Example 16.6.5 of Volume 10, step 10.** For `ν(χ) ≥ 2`, exactly one zero `τ_0` of `ψ' = Φ_u` has `|u - τ_0| < |u|`, and `|u - τ_0| = |u|^3 |χ|`, that is `ν(u - τ_0) = 3 + ν(χ)`; every other zero `τ` has `|u - τ| ≥ |u|`. -/
theorem exists_root_absVal_sub_defectExample [IsAlgClosed (HahnSeries ℝ κ)]
    (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s) (hso : s.order = -(p : ℝ)⁻¹)
    (hU : U = u * (s + χ)) (hχ : 2 ≤ χ.order) :
    ∃ τ₀ ∈ (defectExchangePoly U p).roots, absVal (u - τ₀) = absVal u ^ 3 * absVal χ ∧
      ∀ τ ∈ (defectExchangePoly U p).roots, τ ≠ τ₀ → absVal u ≤ absVal (u - τ) := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  have hu0 : u ≠ 0 := hu ▸ single_ne_zero one_ne_zero
  have hupos : 0 < absVal u := (Valuation.pos_iff _).2 hu0
  have hu1 : absVal u < 1 :=
    absVal_lt_one_of_order_pos (by rw [hu, order_single one_ne_zero]; exact one_pos)
  have hχ0 : 0 < χ.order := by linarith
  have hev := absVal_eval_defectExchangePoly hu hs hU hχ
  obtain ⟨τ₀, hτ₀, h1, h2⟩ := exists_root_absVal_sub_lt_defectExchangePoly absVal
    (absVal_pow_eq_defectExample hu hso hU hχ0) hupos hu1 (by
      rw [hev]
      calc absVal u ^ (p + 1) * absVal χ ≤ absVal u ^ (p + 1) :=
            mul_le_of_le_one_right zero_le (absVal_lt_one_of_order_pos hχ0).le
        _ < absVal u ^ (p - 1) := pow_lt_pow_right_of_lt_one₀ hupos hu1 (by omega))
  refine ⟨τ₀, hτ₀, ?_, h2⟩
  rw [hev, show p + 1 = 3 + (p - 2) by have := hp.out.two_le; omega, pow_add,
    mul_right_comm] at h1
  exact mul_right_cancel₀ (pow_ne_zero _ hupos.ne') h1

omit [CharP k p] [PerfectRing k p] in
/-- **Example 16.6.5 of Volume 10, step 11.** For `ν(χ) ≥ 2` and every intermediate field `F` containing `U`, `pot(F, u, ψ') ≤ 1` for `ψ' = Φ_u` over `F`: `0 ∈ F`, so the disc `B_F(u)` lies in `|u - z| < |u|`, and only the zero `τ_0` of step 10 is there. -/
theorem pot_defectExchangePoly_le_one [IsAlgClosed (HahnSeries ℝ κ)]
    (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s) (hso : s.order = -(p : ℝ)⁻¹)
    (hU : U = u * (s + χ)) (hχ : 2 ≤ χ.order) {F : IntermediateField k (HahnSeries ℝ κ)}
    (hUF : U ∈ F) : pot F u (defectExchangePoly (⟨U, hUF⟩ : F) p) ≤ 1 := by
  classical
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  have hu0 : u ≠ 0 := hu ▸ single_ne_zero one_ne_zero
  have hU0 : U ≠ 0 := ne_zero_of_pow_eq absVal
    (absVal_pow_eq_defectExample hu hso hU (by linarith)) ((Valuation.pos_iff _).2 hu0)
  obtain ⟨τ₀, -, -, hτ⟩ := exists_root_absVal_sub_defectExample hu hs hso hU hχ
  have hmap : (defectExchangePoly (⟨U, hUF⟩ : F) p).map (algebraMap F (HahnSeries ℝ κ)) =
      defectExchangePoly U p := by
    simp [defectExchangePoly]
  rw [pot, hmap]
  refine (Multiset.card_le_card (t := ({τ₀} : Multiset (HahnSeries ℝ κ))) ?_).trans
    (Multiset.card_singleton τ₀).le
  refine (Multiset.le_iff_subset ?_).2 fun z hz => ?_
  · exact (nodup_roots_defectExchangePoly hU0).filter _
  rw [Multiset.mem_filter] at hz
  rw [Multiset.mem_singleton]
  by_contra hne
  exact absurd (hz.2 0 (zero_mem F)) (not_lt.2 (by rw [sub_zero]; exact_mod_cast hτ z hz.1 hne))

omit [CharP k p] [PerfectRing k p] in
/-- Example 16.6.5 of Volume 10, step 11: for `ν(χ) ≥ 2`, the first measure entry of `(F, u, ψ')` is at most `2`. -/
theorem fst_measure_defectExchangePoly_le [IsAlgClosed (HahnSeries ℝ κ)]
    (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s) (hso : s.order = -(p : ℝ)⁻¹)
    (hU : U = u * (s + χ)) (hχ : 2 ≤ χ.order) {F : IntermediateField k (HahnSeries ℝ κ)}
    (hUF : U ∈ F) : (ofLex (measure F u (defectExchangePoly (⟨U, hUF⟩ : F) p))).1 ≤ 2 := by
  have hu1 : absVal u ≠ 1 :=
    (absVal_lt_one_of_order_pos (by rw [hu, order_single one_ne_zero]; exact one_pos)).ne
  have h := pot_defectExchangePoly_le_one hu hs hso hU hχ hUF
  show 2 * pot F u _ + (if absVal u = 1 then 1 else 0) ≤ 2
  simp only [hu1, ↓reduceIte, add_zero]
  omega

/-- **Example 16.6.5 of Volume 10, step 11, the measure drops.** For `ν(χ) ≥ 2`, the first measure entry drops from `2p` for `(l, U, ψ)` to at most `2` for `(F, u, ψ')`. -/
theorem fst_measure_lt_defectExchangePoly [IsAlgClosed (HahnSeries ℝ κ)]
    (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s) (hso : s.order = -(p : ℝ)⁻¹)
    (hsc : ∀ c ∈ henselizationIn (kuhlmannBase k κ p), 1 < absVal (s - c))
    (hU : U = u * (s + χ)) (hχ : 2 ≤ χ.order) {F : IntermediateField k (HahnSeries ℝ κ)}
    (hUF : U ∈ F) : (ofLex (measure F u (defectExchangePoly (⟨U, hUF⟩ : F) p))).1 <
      (ofLex (measure (kuhlmannBase k κ p) U (defectExamplePoly k κ p))).1 := by
  refine (fst_measure_defectExchangePoly_le hu hs hso hU hχ hUF).trans_lt ?_
  show 2 < 2 * pot (kuhlmannBase k κ p) U (defectExamplePoly k κ p) +
    (if absVal U = 1 then 1 else 0)
  rw [pot_defectExample hu hs hsc hU (by linarith)]
  have := hp.out.two_le
  exact lt_of_lt_of_le (by omega) (Nat.le_add_right _ _)

/-- **Example 16.6.5 of Volume 10, step 11, part (i) of Statement X.** For `ν(χ) ≥ 2`, `p pot(F, u, ψ') ≤ p = pot(l, U, ψ)`. -/
theorem mul_pot_defectExchangePoly_le [IsAlgClosed (HahnSeries ℝ κ)]
    (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s) (hso : s.order = -(p : ℝ)⁻¹)
    (hsc : ∀ c ∈ henselizationIn (kuhlmannBase k κ p), 1 < absVal (s - c))
    (hU : U = u * (s + χ)) (hχ : 2 ≤ χ.order) {F : IntermediateField k (HahnSeries ℝ κ)}
    (hUF : U ∈ F) : p * pot F u (defectExchangePoly (⟨U, hUF⟩ : F) p) ≤
      pot (kuhlmannBase k κ p) U (defectExamplePoly k κ p) := by
  rw [pot_defectExample hu hs hsc hU (by linarith)]
  exact (Nat.mul_le_mul_left p (pot_defectExchangePoly_le_one hu hs hso hU hχ hUF)).trans
    (mul_one p).le

/-- Example 16.6.5 of Volume 10, step 11: for `ν(χ) ≥ 2`, `pot(F, u, ψ') ≤ 1 = m(ψ, u^{p-1}, r)` in the range of Corollary 16.3.3(a), the bound of Proposition 16.6.3. -/
theorem pot_defectExchangePoly_le_macLaneDegree [IsAlgClosed (HahnSeries ℝ κ)]
    (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s) (hso : s.order = -(p : ℝ)⁻¹)
    (hsc : ∀ c ∈ henselizationIn (kuhlmannBase k κ p), 1 < absVal (s - c))
    (hsd : distance (henselizationIn (kuhlmannBase k κ p)) s = 1) (hU : U = u * (s + χ))
    (hχ : 2 ≤ χ.order) {b₀ : HahnSeries ℝ κ} (hb : b₀ ^ p = u ^ (p - 1)) {r : ℝ≥0}
    (hr : 0 < r) (hUr : absVal (U ^ p - u ^ (p - 1)) ≤ r ^ p) (hru : r < absVal u)
    {F : IntermediateField k (HahnSeries ℝ κ)} (hUF : U ∈ F) :
    pot F u (defectExchangePoly (⟨U, hUF⟩ : F) p) ≤
      macLaneDegree (⟨single 1 1 ^ (p - 1), pow_mem single_one_mem_kuhlmannBase _⟩ :
        kuhlmannBase k κ p) p b₀ r (defectExamplePoly k κ p) := by
  rw [macLaneDegree_defectExample hu hs hso hsc hsd hU (by linarith) hb hr hUr hru]
  exact pot_defectExchangePoly_le_one hu hs hso hU hχ hUF

/-- **Example 16.6.5 of Volume 10, step 11, for `l' = k(w, U)`.** For `ν(χ) ≥ 2`, `pot(l', u, ψ') ≤ 1`. -/
theorem pot_adjoin_defectExchangePoly_le_one [IsAlgClosed (HahnSeries ℝ κ)]
    (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s) (hso : s.order = -(p : ℝ)⁻¹)
    (hU : U = u * (s + χ)) (hχ : 2 ≤ χ.order) :
    pot (IntermediateField.adjoin k {mapCoeff (algebraMap k κ) (kuhlmannW k p), U}) u
      (defectExchangePoly (⟨U, IntermediateField.subset_adjoin k _
        (Set.mem_insert_of_mem _ rfl)⟩ :
          IntermediateField.adjoin k {mapCoeff (algebraMap k κ) (kuhlmannW k p), U}) p) ≤ 1 :=
  pot_defectExchangePoly_le_one hu hs hso hU hχ _

end Singularity.Monomialization
