/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5CaseBDistances

/-!
# Target T5: Case B for every prime (Section 9.41)

This module is part of Target T5 (issue #678), Part T5-R. It formalizes Part B of Section 9.41 of the handbook: Lemma 9.41.3 (the strict chain of values of Hasse derivatives), the steps of the proof of Theorem 9.41.4 (Case B of Remark 9.33.34 for every prime under (H0) and (H2)), and the parts of Corollary 9.41.5 that follow from Theorem 9.41.4. The facts on distances (Lemma 9.41.1) are in `Singularity.T5CaseBDistances`.

We work in `M = HahnSeries ℝ k` over a field `k` of characteristic `p`, with the valuation `ν = HahnSeries.orderTop`.

## Main definitions

* `FarFromLowDegree L' p z`: every nonzero polynomial `G` over `L'` of degree less than `p` splits in `M`, and every root `θ` of `G` has `ν(z - θ) < 0`. Lemma 9.41.2 says this for `L' = L'_Δ` and `z = Z`.
* `LPD Γ₀ Δ p Y`: the field `L'_Δ = L_Δ(u^{g/p} : g ∈ Γ₀)`.
* `H0 Γ₀ p δ` and `H2 Γ₀ p δ`: the conditions (H0) and (H2) of Section 9.33.
* `CaseBAt L Δ p`: the conclusion of Theorem 9.41.4 for the field `L`. For every `x` with `x^p ∈ L \ L^p` some `d ∈ L` has `ν(x - d) ∉ Δ`.
* `FarFromLowDegreeStatement p` (**Lemma 9.41.2**, open) and `CaseBEveryPrimeStatement p` (**Theorem 9.41.4**, open).

## Main results

* `hasseDeriv_eval_ne_zero` and `orderTop_hasseDeriv_eval_lt`: **Lemma 9.41.3** from the conclusion of Lemma 9.41.2. If `F` has its coefficients in `L'`, `1 ≤ deg F < p` and `FarFromLowDegree L' p z`, then `κ_i = ν(F^{[i]}(z))` is finite for `i ≤ deg F`, and `κ_i < κ_{i+1}` for `i < deg F`.
* `orderTop_eval_lt_derivative`: the main step. If `G = C ∏ (X - θ_j)` with `ν(z - θ_j) < 0`, then `ν(G(z)) < ν(G'(z))`.
* `eval_add_eq_sum_hasseDeriv`: Taylor's formula `F(z + w) = ∑ F^{[i]}(z) w^i`.
* `exists_gap` and `orderTop_hasseDeriv_eval_add`: **Step 2 of Theorem 9.41.4.** If `ν(w)` is close to `0`, then `ν(F^{[i]}(z + w)) = κ_i` for every `i`.
* `distNA_component` and `distGE_component`: **Steps 3 to 5 of Theorem 9.41.4**, the distances of the components.
* `exists_sub_orderTop_not_mem`: **Steps 4 and 5 of Theorem 9.41.4 with formula (33.7).** A sum `∑ u^{a_σ} x_σ` over different cosets of `Δ`, with one component of a small distance that is not attained and the component at `0` of a large distance, has `ν(x - d) ∉ Δ` for some `d ∈ F`.
* `exists_recurring_ne_zero_of_H2`: (H2) gives a recurring class `ρ ≠ 0`, the hypothesis of Lemma 9.41.2.
* `mem_of_pow_mem_of_caseBAt` and `mem_of_pow_mem_of_statement`: **Corollary 9.41.5, part 2.** If `x ∈ H_Δ` and `x^p ∈ L_Δ`, then `x ∈ L_Δ`.
* `exists_orderTop_not_mem_of_caseBAt` and `exists_orderTop_not_mem_of_statement`: **Corollary 9.41.5, part 1.** If `y ∉ L_Δ` and `y^{p^s} ∈ L_Δ`, then `L_Δ(y)` has an element of value outside `Δ`, so `L_Δ(y)/L_Δ` is not immediate.
* `noImmediateSqrt_of_caseBAt`: for `p = 2`, Case B at `L_Δ = h(B_Δ)` gives `NoImmediateSqrt k Δ` of `Singularity.T5AlgMaxSplit` (Theorem 9.21.9 for `C_Δ`). This is the route of Section 9.41 to Theorem 9.21.9. `Singularity.T5NoImmediateSqrt.noImmediateSqrt` proves `NoImmediateSqrt k Δ` directly for each `Δ` of odd index, so `AlgMaxStatement` does not need Case B.

## What is not proved

* Lemma 9.41.2 is open (`FarFromLowDegreeStatement`). Its proof needs the defect formula for henselian fields and Lemma 9.41.1, part 3.
* Theorem 9.41.4 is open (`CaseBEveryPrimeStatement`). The steps above are proved. The missing parts are Lemma 9.41.2, the decomposition of `L'_Δ` into components in `L_Δ` (Lemma 9.41.1, part 3) and the series `T_ρ` of Step 1.
* Corollary 9.41.5, parts 3 to 5, are not linked. Part 3 needs Theorem 9.33.24 and the removal lemma, and part 4 needs Proposition 9.33.40. These are not in Lean.
* Target T5 is not proved.

## References

* The handbook, Section 9.41 (Lemmas 9.41.2 and 9.41.3, Theorem 9.41.4, Corollary 9.41.5), Section 9.33 (Remark 9.33.34, formula (33.7)) and Section 9.21 (Theorem 9.21.9).
* The plan of Target T5 (issue #678).
-/

namespace Singularity.T5CaseBEveryPrime

open Set Filter Topology HahnSeries
open Singularity.T5ConditionNR Singularity.T5TestTwoHahn Singularity.T5RegimeANonempty
  Singularity.T5HenselInClosure Singularity.T5CaseBDistances

variable {k : Type*} [Field k]

/-! ### Values of polynomials at `z` (Lemma 9.41.3) -/

section Chain

/-- `ν(nx) = ν(x)` when `p` does not divide `n`. -/
theorem orderTop_natCast_mul {p : ℕ} [CharP k p] {n : ℕ} (hn : ¬p ∣ n) (y : HahnSeries ℝ k) :
    ((n : HahnSeries ℝ k) * y).orderTop = y.orderTop := by
  have hn0 : (n : k) ≠ 0 := fun h => hn ((CharP.cast_eq_zero_iff k p n).1 h)
  rw [← map_natCast (HahnSeries.C (Γ := ℝ) (R := k)) n, C_apply, orderTop_mul,
    orderTop_single hn0, WithTop.coe_zero, zero_add]

/-- The main step of Lemma 9.41.3 for a monic product. If `ν(z - θ) < 0` for every `θ ∈ s`, then `P = ∏_{θ ∈ s} (X - θ)` has `P(z) ≠ 0` and `ν(P(z)) < ν(P'(z))`. Indeed `P'(z)/P(z) = ∑ 1/(z - θ)`, and each summand has a positive value. -/
theorem eval_prod_ne_zero_and_lt (z : HahnSeries ℝ k) (s : Multiset (HahnSeries ℝ k))
    (hs : ∀ θ ∈ s, (z - θ).orderTop < 0) :
    (s.map fun a => Polynomial.X - Polynomial.C a).prod.eval z ≠ 0 ∧
      ((s.map fun a => Polynomial.X - Polynomial.C a).prod.eval z).orderTop <
        ((Polynomial.derivative (s.map fun a => Polynomial.X - Polynomial.C a).prod).eval
          z).orderTop := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.eval_one,
      Polynomial.derivative_one, Polynomial.eval_zero, orderTop_zero]
    exact ⟨one_ne_zero, WithTop.lt_top_iff_ne_top.2 (orderTop_ne_top.2 one_ne_zero)⟩
  | cons a s ih =>
    obtain ⟨hq0, hlt⟩ := ih fun θ hθ => hs θ (Multiset.mem_cons_of_mem hθ)
    have ha := hs a (Multiset.mem_cons_self a s)
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.derivative_mul,
      Polynomial.derivative_X_sub_C, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hza : z - a ≠ 0 := by
      intro h
      rw [h, orderTop_zero] at ha
      exact not_top_lt ha
    refine ⟨mul_ne_zero hza hq0, ?_⟩
    obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 (orderTop_ne_top.2 hza)
    obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.1 (orderTop_ne_top.2 hq0)
    have hv0 : v < 0 := by
      rw [← hv] at ha
      exact_mod_cast ha
    rw [orderTop_mul, ← hv, ← hw]
    refine lt_orderTop_add ?_ ?_
    · rw [← hw, ← WithTop.coe_add, WithTop.coe_lt_coe]
      linarith
    · rw [orderTop_mul, ← hv]
      exact coe_add_lt_coe_add (by rw [hw]; exact hlt)

/-- **The main step of Lemma 9.41.3.** Let `G ≠ 0` split in `M`, and let every root `θ` of `G` have `ν(z - θ) < 0`. Then `G(z) ≠ 0` and `ν(G(z)) < ν(G'(z))`. -/
theorem orderTop_eval_lt_derivative {G : Polynomial (HahnSeries ℝ k)} (hG0 : G ≠ 0)
    (hcard : Multiset.card G.roots = G.natDegree) {z : HahnSeries ℝ k}
    (hfar : ∀ θ ∈ G.roots, (z - θ).orderTop < 0) :
    G.eval z ≠ 0 ∧ (G.eval z).orderTop < ((Polynomial.derivative G).eval z).orderTop := by
  have hG := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hc0 : G.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hG0
  obtain ⟨h0, hlt⟩ := eval_prod_ne_zero_and_lt z G.roots hfar
  rw [← hG, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_C]
  refine ⟨mul_ne_zero hc0 h0, ?_⟩
  rw [orderTop_mul, orderTop_mul, orderTop_eq_order hc0]
  exact coe_add_lt_coe_add hlt

variable (p : ℕ) in
/-- The conclusion of **Lemma 9.41.2** for a field `L'` and an element `z`. Every nonzero polynomial `G` over `L'` of degree less than `p` splits in `M`, and every root `θ` of `G` has `ν(z - θ) < 0`. The roots of `G` are the elements `θ ∈ M` of degree less than `p` over `L'`, so this is the claim `ν(Z - θ) < 0` of Lemma 9.41.2. The splitting holds when `k` is algebraically closed. -/
def FarFromLowDegree (L' : Subfield (HahnSeries ℝ k)) (z : HahnSeries ℝ k) : Prop :=
  ∀ G : Polynomial (HahnSeries ℝ k), (∀ n, G.coeff n ∈ L') → G ≠ 0 → G.natDegree < p →
    Multiset.card G.roots = G.natDegree ∧ ∀ θ ∈ G.roots, (z - θ).orderTop < 0

/-- `p` does not divide `l choose i` when `l < p`. -/
theorem not_dvd_choose {p : ℕ} (hp : p.Prime) {l i : ℕ} (hl : l < p) (hi : i ≤ l) :
    ¬p ∣ l.choose i := by
  intro h
  have h1 : p ∣ l.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hi, mul_assoc]
    exact h.mul_right _
  exact absurd ((hp.dvd_factorial).1 h1) (not_le.2 hl)

theorem not_dvd_of_pos_of_lt {p n : ℕ} (hn : 0 < n) (hnp : n < p) : ¬p ∣ n := fun h =>
  absurd (Nat.le_of_dvd hn h) (not_le.2 hnp)

theorem coeff_hasseDeriv_mem {L' : Subfield (HahnSeries ℝ k)} {F : Polynomial (HahnSeries ℝ k)}
    (hF : ∀ n, F.coeff n ∈ L') (i n : ℕ) : (Polynomial.hasseDeriv i F).coeff n ∈ L' := by
  rw [Polynomial.hasseDeriv_coeff]
  exact mul_mem (natCast_mem L' _) (hF _)

/-- `F^{[i]} ≠ 0` for `i ≤ deg F < p`: its coefficient at `deg F - i` is `(deg F choose i)` times the leading coefficient of `F`. -/
theorem hasseDeriv_ne_zero {p : ℕ} [Fact p.Prime] [CharP k p] {F : Polynomial (HahnSeries ℝ k)} (hF0 : F ≠ 0)
    (hl : F.natDegree < p) {i : ℕ} (hi : i ≤ F.natDegree) : Polynomial.hasseDeriv i F ≠ 0 := by
  have := charP_hahn (k := k) p
  intro h
  have hc := congrArg (fun P => Polynomial.coeff P (F.natDegree - i)) h
  simp only [Polynomial.hasseDeriv_coeff, Nat.sub_add_cancel hi, Polynomial.coeff_zero] at hc
  rcases mul_eq_zero.1 hc with h1 | h1
  · exact not_dvd_choose Fact.out hl hi ((CharP.cast_eq_zero_iff (HahnSeries ℝ k) p _).1 h1)
  · exact Polynomial.leadingCoeff_ne_zero.2 hF0 h1

theorem natDegree_hasseDeriv_lt {p : ℕ} {F : Polynomial (HahnSeries ℝ k)} (hl : F.natDegree < p)
    (i : ℕ) : (Polynomial.hasseDeriv i F).natDegree < p :=
  lt_of_le_of_lt ((Polynomial.natDegree_hasseDeriv_le F i).trans (Nat.sub_le _ _)) hl

/-- The derivative of `F^{[i]}` is `(i + 1) F^{[i+1]}`. -/
theorem derivative_hasseDeriv (F : Polynomial (HahnSeries ℝ k)) (i : ℕ) :
    Polynomial.derivative (Polynomial.hasseDeriv i F) =
      ((i + 1 : ℕ) : HahnSeries ℝ k) • Polynomial.hasseDeriv (i + 1) F := by
  rw [← Polynomial.hasseDeriv_one', ← LinearMap.comp_apply, Polynomial.hasseDeriv_comp,
    Nat.choose_one_right, add_comm 1 i, LinearMap.smul_apply, Nat.cast_smul_eq_nsmul]

/-- **Lemma 9.41.3, the finiteness.** If `F ≠ 0` has its coefficients in `L'` and degree less than `p`, and `FarFromLowDegree L' z` holds, then `F^{[i]}(z) ≠ 0` for `i ≤ deg F`. So `κ_i = ν(F^{[i]}(z))` is finite. -/
theorem hasseDeriv_eval_ne_zero {p : ℕ} [Fact p.Prime] [CharP k p] {L' : Subfield (HahnSeries ℝ k)} {z : HahnSeries ℝ k}
    (hfar : FarFromLowDegree p L' z) {F : Polynomial (HahnSeries ℝ k)} (hF : ∀ n, F.coeff n ∈ L')
    (hF0 : F ≠ 0) (hl : F.natDegree < p) {i : ℕ} (hi : i ≤ F.natDegree) :
    (Polynomial.hasseDeriv i F).eval z ≠ 0 := by
  have hG0 := hasseDeriv_ne_zero hF0 hl hi
  intro h0
  have hz : z ∈ (Polynomial.hasseDeriv i F).roots := (Polynomial.mem_roots hG0).2 h0
  have h := (hfar _ (coeff_hasseDeriv_mem hF i) hG0 (natDegree_hasseDeriv_lt hl i)).2 z hz
  rw [sub_self, orderTop_zero] at h
  exact not_top_lt h

/-- **Lemma 9.41.3, the chain.** Under the hypotheses of `hasseDeriv_eval_ne_zero`, `κ_i < κ_{i+1}` for `i < deg F`. -/
theorem orderTop_hasseDeriv_eval_lt {p : ℕ} [Fact p.Prime] [CharP k p] {L' : Subfield (HahnSeries ℝ k)} {z : HahnSeries ℝ k}
    (hfar : FarFromLowDegree p L' z) {F : Polynomial (HahnSeries ℝ k)} (hF : ∀ n, F.coeff n ∈ L')
    (hF0 : F ≠ 0) (hl : F.natDegree < p) {i : ℕ} (hi : i < F.natDegree) :
    ((Polynomial.hasseDeriv i F).eval z).orderTop <
      ((Polynomial.hasseDeriv (i + 1) F).eval z).orderTop := by
  have hG0 := hasseDeriv_ne_zero hF0 hl hi.le
  obtain ⟨hcard, hθ⟩ := hfar _ (coeff_hasseDeriv_mem hF i) hG0 (natDegree_hasseDeriv_lt hl i)
  have h := (orderTop_eval_lt_derivative hG0 hcard hθ).2
  rwa [derivative_hasseDeriv, Polynomial.eval_smul, smul_eq_mul,
    orderTop_natCast_mul (not_dvd_of_pos_of_lt (Nat.succ_pos i) (by omega))] at h

end Chain

/-! ### Taylor's formula and Step 2 of Theorem 9.41.4 -/

section Taylor

/-- **Taylor's formula** `F(z + w) = ∑_i F^{[i]}(z) w^i`. -/
theorem eval_add_eq_sum_hasseDeriv (F : Polynomial (HahnSeries ℝ k)) (z w : HahnSeries ℝ k) :
    F.eval (z + w) = ∑ i ∈ Finset.range (F.natDegree + 1),
      (Polynomial.hasseDeriv i F).eval z * w ^ i := by
  rw [add_comm, ← Polynomial.taylor_eval, Polynomial.eval_eq_sum_range, Polynomial.natDegree_taylor]
  simp only [Polynomial.taylor_coeff]

/-- A finite strict chain has a positive gap. -/
theorem exists_gap (κ : ℕ → ℝ) : ∀ l : ℕ, (∀ i < l, κ i < κ (i + 1)) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ i < l, κ i + ε ≤ κ (i + 1)
  | 0, _ => ⟨1, one_pos, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | l + 1, h => by
    obtain ⟨ε, hε, hgap⟩ := exists_gap κ l fun i hi => h i (Nat.lt_succ_of_lt hi)
    have hl := h l (Nat.lt_succ_self l)
    refine ⟨min ε (κ (l + 1) - κ l), lt_min hε (by linarith), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · linarith [hgap i hi, min_le_left ε (κ (l + 1) - κ l)]
    · linarith [min_le_right ε (κ (i + 1) - κ i)]

theorem le_orderTop_nsmul (n : ℕ) (x : HahnSeries ℝ k) : x.orderTop ≤ (n • x).orderTop := by
  induction n with
  | zero => rw [zero_smul, orderTop_zero]; exact le_top
  | succ n ih => rw [succ_nsmul]; exact le_orderTop_add ih le_rfl

theorem lt_orderTop_sum {ι : Type*} (s : Finset ι) (f : ι → HahnSeries ℝ k) (c : ℝ)
    (h : ∀ i ∈ s, (c : WithTop ℝ) < (f i).orderTop) : (c : WithTop ℝ) < (∑ i ∈ s, f i).orderTop :=
  Finset.sum_induction f (fun z => (c : WithTop ℝ) < z.orderTop)
    (fun _ _ ha hb => lt_orderTop_add ha hb) (by rw [orderTop_zero]; exact WithTop.coe_lt_top c) h

/-- **Step 2 of Theorem 9.41.4.** Let `F` have degree `l`, let `κ_i = ν(F^{[i]}(z))` be finite with gaps at least `ε`, and let `ν(w) > -ε`. Then `ν(F^{[i]}(z + w)) = κ_i` for every `i ≤ l`. In the proof `z = Z` and `w = -w_M`, so `z + w = Z_M` and `b_i = F^{[i]}(Z_M)` has the value `κ_i`. -/
theorem orderTop_hasseDeriv_eval_add {F : Polynomial (HahnSeries ℝ k)} {l : ℕ}
    (hl : F.natDegree = l) {z w : HahnSeries ℝ k} {κ : ℕ → ℝ}
    (hκ : ∀ i ≤ l, ((Polynomial.hasseDeriv i F).eval z).orderTop = κ i) {ε : ℝ}
    (hgap : ∀ i < l, κ i + ε ≤ κ (i + 1)) (hw : ((-ε : ℝ) : WithTop ℝ) < w.orderTop) {i : ℕ}
    (hi : i ≤ l) : ((Polynomial.hasseDeriv i F).eval (z + w)).orderTop = κ i := by
  have hmono : ∀ j, i + j ≤ l → κ i + j * ε ≤ κ (i + j) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hgap (i + j) (by omega)
      push_cast
      rw [← add_assoc]
      linarith
  rw [eval_add_eq_sum_hasseDeriv, Finset.sum_range_succ', Polynomial.hasseDeriv_zero',
    pow_zero, mul_one, add_comm]
  rw [orderTop_add_eq_left, hκ i hi]
  rw [hκ i hi]
  refine lt_orderTop_sum _ _ _ fun j _ => ?_
  have hcomp : Polynomial.hasseDeriv (j + 1) (Polynomial.hasseDeriv i F) =
      ((j + 1 + i).choose (j + 1)) • Polynomial.hasseDeriv (j + 1 + i) F := by
    rw [← LinearMap.comp_apply, Polynomial.hasseDeriv_comp, LinearMap.smul_apply]
  rw [hcomp, Polynomial.eval_smul, smul_mul_assoc]
  refine lt_of_lt_of_le ?_ (le_orderTop_nsmul _ _)
  by_cases hjl : l < j + 1 + i
  · rw [Polynomial.hasseDeriv_eq_zero_of_lt_natDegree F _ (by rw [hl]; exact hjl),
      Polynomial.eval_zero,
      zero_mul, orderTop_zero]
    exact WithTop.coe_lt_top _
  by_cases hw0 : w = 0
  · rw [hw0, zero_pow (Nat.succ_ne_zero j), mul_zero, orderTop_zero]
    exact WithTop.coe_lt_top _
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 (orderTop_ne_top.2 hw0)
  have hc' : -ε < c := by
    rw [← hc] at hw
    exact_mod_cast hw
  have hij : i + (j + 1) ≤ l := by omega
  rw [orderTop_mul, show j + 1 + i = i + (j + 1) by ring, hκ _ hij, orderTop_pow hc.symm,
    ← WithTop.coe_add, WithTop.coe_lt_coe]
  have h1 := hmono (j + 1) hij
  have h2 : ((j + 1 : ℕ) : ℝ) * (-ε) < ((j + 1 : ℕ) : ℝ) * c :=
    mul_lt_mul_of_pos_left hc' (by positivity)
  linarith

end Taylor

/-! ### Steps 3 to 5 of Theorem 9.41.4 -/

section Components

variable {F : Subfield (HahnSeries ℝ k)}

/-- **Step 4 of Theorem 9.41.4.** The component `x_{σ₁} = (b_0)_{σ₁} + t + r` has the distance `D` of the term `t` of `ρ₁`, not attained, when `(b_0)_{σ₁} ∈ F` and the other terms `r` have a larger distance (Lemma 9.41.1, parts 5 and 6). -/
theorem distNA_component {b t r : HahnSeries ℝ k} {D D' : ℝ} (hb : b ∈ F) (ht : DistNA F t D)
    (hr : DistGE F r D') (hD : D < D') : DistNA F (b + t + r) D := by
  rw [add_comm b t]
  exact (ht.add_mem hb).add_distGE hr hD

/-- **Step 5 of Theorem 9.41.4.** The component `x_0 = (b_0)_0 + t + r` has a distance at least `κ` when `(b_0)_0 ∈ F` and the terms `t` and `r` have distances at least `κ` (Lemma 9.41.1, part 5). -/
theorem distGE_component {b t r : HahnSeries ℝ k} {κ : ℝ} (hb : b ∈ F) (ht : DistGE F t κ)
    (hr : DistGE F r κ) : DistGE F (b + t + r) κ :=
  ((distGE_of_mem hb κ).add ht).add hr

/-- **Steps 4 and 5 of Theorem 9.41.4, with formula (33.7).** Let `x = ∑_σ u^{a_σ} x_σ` with shifts `a_σ` in pairwise different cosets of `Δ`, components `x_σ ∈ H_Δ`, and `F ⊆ H_Δ`. Let `a_{i₀} = 0`, let the component at `σ₁ ≠ i₀` have the distance `D` to `F`, not attained, and let `D(x_{i₀}) ≥ a_{σ₁} + D`. Then some `d ∈ F` has `ν(x - d) = m` with `m ∉ Δ`. -/
theorem exists_sub_orderTop_not_mem {ι : Type*} [DecidableEq ι] {Δ : AddSubgroup ℝ}
    (hH : F ≤ HD k Δ) (s : Finset ι) (a : ι → ℝ) (x : ι → HahnSeries ℝ k)
    (ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i - a j ∉ Δ) (hx : ∀ i ∈ s, x i ∈ HD k Δ) {i0 σ1 : ι}
    (hi0 : i0 ∈ s) (hσ1 : σ1 ∈ s) (hne : σ1 ≠ i0) (ha0 : a i0 = 0) {D κ : ℝ}
    (h1 : DistNA F (x σ1) D) (hκ : a σ1 + D ≤ κ) (h0 : DistGE F (x i0) κ) :
    ∃ d ∈ F, ∃ m : ℝ, m ∉ Δ ∧ m < κ ∧
      ((∑ i ∈ s, single (a i) (1 : k) * x i) - d).orderTop = m := by
  have hx1 := h1.ne_zero
  have hlt1 : (x σ1).order < D := by
    have := h1.orderTop_lt
    rwa [orderTop_eq_order hx1, WithTop.coe_lt_coe] at this
  obtain ⟨d, hd, hdlt⟩ := h0 (a σ1 + (x σ1).order) (by linarith)
  set x' : ι → HahnSeries ℝ k := fun i => x i - if i = i0 then d else 0 with hx'
  have hsum : ∑ i ∈ s, single (a i) (1 : k) * x' i =
      (∑ i ∈ s, single (a i) (1 : k) * x i) - d := by
    simp only [hx', mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      hi0, ↓reduceIte, ha0, single_zero_one, one_mul]
  have hx'H : ∀ i ∈ s, x' i ∈ HD k Δ := fun i hi => by
    refine sub_mem (hx i hi) ?_
    split_ifs
    · exact hH hd
    · exact zero_mem _
  have hx'1 : x' σ1 = x σ1 := by simp [hx', hne]
  have hle := orderTop_sum_shift_le s a x' ha hx'H hσ1
  rw [hx'1, orderTop_single_mul hx1] at hle
  have hS0 : ∑ i ∈ s, single (a i) (1 : k) * x' i ≠ 0 := by
    intro h
    rw [h, orderTop_zero] at hle
    exact WithTop.not_top_le_coe _ hle
  obtain ⟨j, hj, hxj, hval⟩ := exists_orderTop_sum_shift s a x' ha hx'H hS0
  have hji : j ≠ i0 := by
    rintro rfl
    have hxj' : x' j = x j - d := by simp [hx']
    have hxj0 : x j - d ≠ 0 := by rwa [hxj'] at hxj
    rw [hval, ha0, zero_add, hxj', ← orderTop_eq_order hxj0] at hle
    exact absurd hdlt (not_lt.2 hle)
  refine ⟨d, hd, a j + (x' j).order, fun hm => ?_, ?_, by rw [← hsum, hval]⟩
  · have hmem : a j ∈ Δ := by
      have := sub_mem hm (order_mem_of_mem_HD (hx'H j hj) hxj)
      rwa [add_sub_cancel_right] at this
    exact ha j hj i0 hi0 hji (by rw [ha0, sub_zero]; exact hmem)
  · rw [hval, WithTop.coe_le_coe] at hle
    linarith

end Components

/-! ### The statements of Section 9.41 -/

section Statements

variable (k) in
/-- The field `L'_Δ = L_Δ(u^{g/p} : g ∈ Γ₀)` of Section 9.41. -/
noncomputable def LPD (Γ₀ Δ : AddSubgroup ℝ) (p : ℕ) (Y : HahnSeries ℝ k) :
    Subfield (HahnSeries ℝ k) :=
  Subfield.closure ((LD Δ Y : Set (HahnSeries ℝ k)) ∪
    {x | ∃ g ∈ Γ₀, x = single (g / p) (1 : k)})

theorem LD_le_LPD (Γ₀ Δ : AddSubgroup ℝ) (p : ℕ) (Y : HahnSeries ℝ k) : LD Δ Y ≤ LPD k Γ₀ Δ p Y :=
  fun _ hx => Subfield.subset_closure (Or.inl hx)

theorem ySeries_support_subset {p : ℕ} {Γ₀ Δ : AddSubgroup ℝ} (hΓ : Γ₀ ≤ Δ) {δ : ℕ → ℝ}
    (hδ : IsExponentSeq Γ₀ δ) (a : ℕ → k) : (ySeries p hδ a).support ⊆ Δ := by
  intro g hg
  obtain ⟨n, rfl⟩ := support_ySeries hδ a hg
  exact hΓ (neg_mem (hδ.mem n))

/-- **(H0)** of Section 9.33: the class `0` of `Γ₀/pΓ₀` does not recur. -/
def H0 (Γ₀ : AddSubgroup ℝ) (p : ℕ) (δ : ℕ → ℝ) : Prop :=
  ¬IsRecurring Γ₀ p δ 0

/-- **(H2)** of Section 9.33: there are two recurring classes whose difference is not `0` in `Γ₀/pΓ₀`. -/
def H2 (Γ₀ : AddSubgroup ℝ) (p : ℕ) (δ : ℕ → ℝ) : Prop :=
  ∃ g ∈ Γ₀, ∃ g' ∈ Γ₀, IsRecurring Γ₀ p δ g ∧ IsRecurring Γ₀ p δ g' ∧ g - g' ∉ pPow p 1 Γ₀

/-- (H2) gives a recurring class `ρ ≠ 0`. This is the hypothesis of Lemmas 9.41.2 and 9.41.3. -/
theorem exists_recurring_ne_zero_of_H2 {Γ₀ : AddSubgroup ℝ} {p : ℕ} {δ : ℕ → ℝ}
    (h : H2 Γ₀ p δ) : ∃ g ∈ Γ₀, g ∉ pPow p 1 Γ₀ ∧ IsRecurring Γ₀ p δ g := by
  obtain ⟨g, hg, g', hg', hr, hr', hne⟩ := h
  by_cases hgp : g ∈ pPow p 1 Γ₀
  · refine ⟨g', hg', fun hg'p => hne (sub_mem hgp hg'p), hr'⟩
  · exact ⟨g, hg, hgp, hr⟩

variable (p : ℕ) in
/-- The conclusion of **Theorem 9.41.4** for a field `L` and a group `Δ`. For every `x ∈ M` with `x^p ∈ L` and `x^p` not a `p`-th power in `L`, some `d ∈ L` has `ν(x - d) = m` with `m ∉ Δ`. -/
def CaseBAt (L : Subfield (HahnSeries ℝ k)) (Δ : AddSubgroup ℝ) : Prop :=
  ∀ x : HahnSeries ℝ k, x ^ p ∈ L → (∀ b ∈ L, b ^ p ≠ x ^ p) →
    ∃ d ∈ L, ∃ m : ℝ, m ∉ Δ ∧ (x - d).orderTop = m

/-- **Lemma 9.41.2 (open).** Let `Δ` be admissible, and let `R` contain a class `ρ ≠ 0`. Then `Z` is far from every element of degree less than `p` over `L'_Δ`. This statement is not proved here. Its proof needs the defect formula for henselian fields and Lemma 9.41.1, part 3. -/
def FarFromLowDegreeStatement (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type) [Field k] [CharP k p] [IsAlgClosed k] {ι : Type} [Finite ι]
    (Γ₀ : AddSubgroup ℝ) (_ : Module.Basis ι ℤ Γ₀) {δ : ℕ → ℝ} (hδ : IsExponentSeq Γ₀ δ)
    (a : ℕ → k), (∀ n, a n ≠ 0) → (∃ g ∈ Γ₀, g ∉ pPow p 1 Γ₀ ∧ IsRecurring Γ₀ p δ g) →
    ∀ Δ : AddSubgroup ℝ, IsAdmissible Γ₀ p Δ →
      FarFromLowDegree p (LPD k Γ₀ Δ p (ySeries p hδ a))
        (rootSeries hδ (Fact.out : p.Prime).pos a)

/-- **Theorem 9.41.4 (open).** Assume (H0) and (H2), let `p` be prime and let `Δ` be admissible. Then `L_Δ` has Case B: for every `c ∈ L_Δ \ L_Δ^p` some `d ∈ L_Δ` has `ν(c^{1/p} - d) ∉ Δ`. This statement is not proved here. The steps proved above are Lemma 9.41.3 from Lemma 9.41.2, Step 2 and Steps 3 to 5. -/
def CaseBEveryPrimeStatement (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type) [Field k] [CharP k p] [IsAlgClosed k] {ι : Type} [Finite ι]
    (Γ₀ : AddSubgroup ℝ) (_ : Module.Basis ι ℤ Γ₀) {δ : ℕ → ℝ} (hδ : IsExponentSeq Γ₀ δ)
    (a : ℕ → k), (∀ n, a n ≠ 0) → H0 Γ₀ p δ → H2 Γ₀ p δ →
    ∀ Δ : AddSubgroup ℝ, IsAdmissible Γ₀ p Δ → CaseBAt p (LD Δ (ySeries p hδ a)) Δ

/-- **Lemma 9.41.3 from Lemma 9.41.2.** Under (H2), let `Δ` be admissible and let `F ≠ 0` be a polynomial over `L'_Δ` of degree less than `p`. Then `F^{[i]}(Z) ≠ 0` for `i ≤ deg F`, and `ν(F^{[i]}(Z)) < ν(F^{[i+1]}(Z))` for `i < deg F`. -/
theorem hasseChain_of_statement {p : ℕ} [Fact p.Prime] (h : FarFromLowDegreeStatement p)
    {k : Type} [Field k] [CharP k p] [IsAlgClosed k] {ι : Type} [Finite ι]
    {Γ₀ : AddSubgroup ℝ} (bΓ : Module.Basis ι ℤ Γ₀) {δ : ℕ → ℝ} (hδ : IsExponentSeq Γ₀ δ)
    {a : ℕ → k} (ha : ∀ n, a n ≠ 0) (hH2 : H2 Γ₀ p δ) {Δ : AddSubgroup ℝ}
    (hΔ : IsAdmissible Γ₀ p Δ) {F : Polynomial (HahnSeries ℝ k)}
    (hF : ∀ n, F.coeff n ∈ LPD k Γ₀ Δ p (ySeries p hδ a)) (hF0 : F ≠ 0) (hl : F.natDegree < p) :
    (∀ i ≤ F.natDegree,
      (Polynomial.hasseDeriv i F).eval (rootSeries hδ (Fact.out : p.Prime).pos a) ≠ 0) ∧
    ∀ i < F.natDegree,
      ((Polynomial.hasseDeriv i F).eval (rootSeries hδ (Fact.out : p.Prime).pos a)).orderTop <
        ((Polynomial.hasseDeriv (i + 1) F).eval
          (rootSeries hδ (Fact.out : p.Prime).pos a)).orderTop := by
  have hfar := h k Γ₀ bΓ hδ a ha (exists_recurring_ne_zero_of_H2 hH2) Δ hΔ
  exact ⟨fun i hi => hasseDeriv_eval_ne_zero hfar hF hF0 hl hi,
    fun i hi => orderTop_hasseDeriv_eval_lt hfar hF hF0 hl hi⟩

end Statements

/-! ### Corollary 9.41.5, parts 1 and 2 -/

section Corollary

variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-- In characteristic `p`, `x^p = b^p` gives `x = b`. -/
theorem eq_of_pow_eq {x b : HahnSeries ℝ k} (h : b ^ p = x ^ p) : b = x := by
  have := charP_hahn (k := k) p
  have h0 : (b - x) ^ p = 0 := by rw [sub_pow_char, h, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.1 h0)

/-- **Corollary 9.41.5, part 2, from Case B.** If `L ⊆ H_Δ` has Case B, `x ∈ H_Δ` and `x^p ∈ L`, then `x ∈ L`. -/
theorem mem_of_pow_mem_of_caseBAt {L : Subfield (HahnSeries ℝ k)} {Δ : AddSubgroup ℝ}
    (h : CaseBAt p L Δ) (hL : L ≤ HD k Δ) {x : HahnSeries ℝ k} (hx : x ∈ HD k Δ)
    (hxp : x ^ p ∈ L) : x ∈ L := by
  by_cases hb : ∃ b ∈ L, b ^ p = x ^ p
  · obtain ⟨b, hbL, hbx⟩ := hb
    exact eq_of_pow_eq hbx ▸ hbL
  push Not at hb
  obtain ⟨d, hd, m, hm, hxd⟩ := h x hxp hb
  exact absurd (mem_of_orderTop_eq (sub_mem hx (hL hd)) hxd) hm

/-- **Corollary 9.41.5, part 1, from Case B.** Let `L` have Case B, let `y ∉ L` and `y^{p^s} ∈ L`. Then the field `L(y)` has an element whose value is a real number outside `Δ`. If `L ⊆ H_Δ`, the values of `L` lie in `Δ`, so `L(y)/L` is not immediate. So `L` has no proper immediate purely inseparable algebraic extension. -/
theorem exists_orderTop_not_mem_of_caseBAt {L : Subfield (HahnSeries ℝ k)} {Δ : AddSubgroup ℝ}
    (h : CaseBAt p L Δ) {y : HahnSeries ℝ k} (hy : y ∉ L) {s : ℕ} (hs : y ^ p ^ s ∈ L) :
    ∃ z ∈ Subfield.closure (insert y (L : Set (HahnSeries ℝ k))), ∃ m : ℝ, m ∉ Δ ∧
      z.orderTop = m := by
  classical
  have hex : ∃ s : ℕ, y ^ p ^ s ∈ L := ⟨s, hs⟩
  set s0 := Nat.find hex with hs0
  have hs0L : y ^ p ^ s0 ∈ L := Nat.find_spec hex
  have hs0pos : s0 ≠ 0 := by
    intro h0
    rw [h0, pow_zero, pow_one] at hs0L
    exact hy hs0L
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hs0pos
  set x := y ^ p ^ t with hx
  have hxp : x ^ p = y ^ p ^ s0 := by rw [hx, ← pow_mul, ← pow_succ, ht]
  have hxL : x ∉ L := fun hxL => by
    have := Nat.find_min hex (show t < s0 by omega)
    exact this hxL
  have hb : ∀ b ∈ L, b ^ p ≠ x ^ p := fun b hbL hbx => hxL (eq_of_pow_eq hbx ▸ hbL)
  obtain ⟨d, hd, m, hm, hxd⟩ := h x (by rw [hxp]; exact hs0L) hb
  refine ⟨x - d, sub_mem (pow_mem (Subfield.subset_closure (mem_insert y _)) _)
    (Subfield.subset_closure (mem_insert_of_mem y hd)), m, hm, hxd⟩

end Corollary

section CorollaryStatement

/-- **Corollary 9.41.5, part 2, from Theorem 9.41.4.** Assume (H0) and (H2), and let `Δ` be admissible. If `x ∈ H_Δ` and `x^p ∈ L_Δ`, then `x ∈ L_Δ`. -/
theorem mem_of_pow_mem_of_statement {p : ℕ} [Fact p.Prime] (h : CaseBEveryPrimeStatement p)
    {k : Type} [Field k] [CharP k p] [IsAlgClosed k] {ι : Type} [Finite ι]
    {Γ₀ : AddSubgroup ℝ} (bΓ : Module.Basis ι ℤ Γ₀) {δ : ℕ → ℝ} (hδ : IsExponentSeq Γ₀ δ)
    {a : ℕ → k} (ha : ∀ n, a n ≠ 0) (hH0 : H0 Γ₀ p δ) (hH2 : H2 Γ₀ p δ) {Δ : AddSubgroup ℝ}
    (hΔ : IsAdmissible Γ₀ p Δ) {x : HahnSeries ℝ k} (hx : x ∈ HD k Δ)
    (hxp : x ^ p ∈ LD Δ (ySeries p hδ a)) : x ∈ LD Δ (ySeries p hδ a) :=
  mem_of_pow_mem_of_caseBAt (h k Γ₀ bΓ hδ a ha hH0 hH2 Δ hΔ)
    (T5RegimeAMembers.henselization_le_HD (ySeries_support_subset hΔ.1 hδ a)) hx hxp

/-- **Corollary 9.41.5, part 1, from Theorem 9.41.4.** Assume (H0) and (H2), and let `Δ` be admissible. If `y ∉ L_Δ` and `y^{p^s} ∈ L_Δ`, then `L_Δ(y)` has an element of value outside `Δ`. So `L_Δ` has no proper immediate purely inseparable algebraic extension. -/
theorem exists_orderTop_not_mem_of_statement {p : ℕ} [Fact p.Prime]
    (h : CaseBEveryPrimeStatement p) {k : Type} [Field k] [CharP k p] [IsAlgClosed k] {ι : Type}
    [Finite ι] {Γ₀ : AddSubgroup ℝ} (bΓ : Module.Basis ι ℤ Γ₀) {δ : ℕ → ℝ}
    (hδ : IsExponentSeq Γ₀ δ) {a : ℕ → k} (ha : ∀ n, a n ≠ 0) (hH0 : H0 Γ₀ p δ)
    (hH2 : H2 Γ₀ p δ) {Δ : AddSubgroup ℝ} (hΔ : IsAdmissible Γ₀ p Δ) {y : HahnSeries ℝ k}
    (hy : y ∉ LD Δ (ySeries p hδ a)) {s : ℕ} (hs : y ^ p ^ s ∈ LD Δ (ySeries p hδ a)) :
    ∃ z ∈ Subfield.closure (insert y (LD Δ (ySeries p hδ a) : Set (HahnSeries ℝ k))),
      ∃ m : ℝ, m ∉ Δ ∧ z.orderTop = m :=
  exists_orderTop_not_mem_of_caseBAt (h k Γ₀ bΓ hδ a ha hH0 hH2 Δ hΔ) hy hs

end CorollaryStatement

/-! ### The case `p = 2`: Case B gives Theorem 9.21.9 for `C_Δ` -/

section TestTwo

open Singularity.T5TestTwoExponents Singularity.T5AlgMaxSplit

variable [CharP k 2] [IsAlgClosed k]

/-- **Case B gives Theorem 9.21.9 for `C_Δ`.** Let `Γ₀ ≤ Δ`, and let `L_Δ = h(B_Δ)` have Case B for `p = 2`. Then `C_Δ` has no immediate extension by a square root: `NoImmediateSqrt k Δ`.

Proof. Let `η² ∈ C_Δ`, and let `η` have no best approximation in `C_Δ`. The values `ν(η - e)` for `e ∈ C_Δ` are bounded by some `U`, since otherwise `η ∈ C_Δ`. Take `c ∈ B_Δ` near `η²` and `η' = √c`. Then `ν(η - η') > U`. If `c` is a square in `L_Δ`, then `η' ∈ L_Δ ⊆ C_Δ`, against the bound. Otherwise Case B gives `d ∈ L_Δ` with `m = ν(η' - d) ∉ Δ`, and `m = ν(η - d)`. A better approximation `e ∈ C_Δ` of `η` gives `ν(e - d) = m`, but `e - d ∈ H_Δ`. -/
theorem noImmediateSqrt_of_caseBAt {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ)
    (h : CaseBAt 2 (T5RegimeANonempty.henselization (BD k Δ)) Δ) : NoImmediateSqrt k Δ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro η hη hnb
  have hηC : η ∉ CD k Δ := not_mem_of_noBestApprox hnb
  -- a bound `U` for the values `ν(η - e)`
  have hU : ∃ U : ℝ, ∀ e ∈ CD k Δ, (η - e).orderTop < U := by
    by_contra hU
    push Not at hU
    apply hηC
    rw [mem_closureField]
    intro R
    obtain ⟨e, he, hRe⟩ := hU (R + 1)
    obtain ⟨b, hb, hRb⟩ := (mem_closureField.1 he) R
    refine ⟨b, hb, ?_⟩
    have : η - b = (η - e) + (e - b) := by abel
    rw [this]
    exact lt_orderTop_add (lt_of_lt_of_le (WithTop.coe_lt_coe.2 (by linarith)) hRe) hRb
  obtain ⟨U, hU⟩ := hU
  obtain ⟨c, hc, hcη⟩ := (mem_closureField.1 hη) (2 * U)
  set η' := sqrtHahn c with hη'
  have hη'sq : η' ^ 2 = c := sqrtHahn_sq c
  have hLC : T5RegimeANonempty.henselization (BD k Δ) ≤ CD k Δ :=
    henselization_le_closureField (BD k Δ)
  have hBL : BD k Δ ≤ T5RegimeANonempty.henselization (BD k Δ) := le_henselization _
  -- `ν(η - η') > U`
  have hclose : (U : WithTop ℝ) < (η - η').orderTop := by
    have := charP_hahn (k := k) 2
    by_cases h0 : η - η' = 0
    · rw [h0, orderTop_zero]
      exact WithTop.coe_lt_top U
    obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 (orderTop_ne_top.2 h0)
    have hsq : (η - η') ^ 2 = η ^ 2 - c := by rw [sub_pow_char, hη'sq]
    have h2 := orderTop_pow hv.symm 2
    rw [hsq] at h2
    rw [h2, WithTop.coe_lt_coe] at hcη
    rw [← hv, WithTop.coe_lt_coe]
    push_cast at hcη
    linarith
  by_cases hsq : ∃ b ∈ T5RegimeANonempty.henselization (BD k Δ), b ^ 2 = η' ^ 2
  · obtain ⟨b, hbL, hbη⟩ := hsq
    have hη'L : η' ∈ CD k Δ := hLC (eq_of_pow_eq (p := 2) hbη ▸ hbL)
    exact absurd hclose (not_lt.2 (hU η' hη'L).le)
  push Not at hsq
  obtain ⟨d, hd, m, hm, hmd⟩ := h η' (by rw [hη'sq]; exact hBL hc) hsq
  have hdC : d ∈ CD k Δ := hLC hd
  -- `ν(η - d) = m`
  have hηd : (η - d).orderTop = m := by
    have hlt : (η - d).orderTop < (η' - η).orderTop := by
      rw [orderTop_sub_comm η' η]
      exact lt_trans (hU d hdC) hclose
    have : η' - d = (η' - η) + (η - d) := by abel
    rw [← hmd, this, orderTop_add_eq_right hlt]
  obtain ⟨e, he, hlt⟩ := hnb d hdC
  have hed : (e - d).orderTop = m := by
    have : e - d = (η - d) + -(η - e) := by abel
    rw [this, orderTop_add_eq_left (by rw [orderTop_neg]; exact hlt), hηd]
  exact hm (mem_of_orderTop_eq (CD_le_HD hΔ (sub_mem he hdC)) hed)

end TestTwo

end Singularity.T5CaseBEveryPrime
