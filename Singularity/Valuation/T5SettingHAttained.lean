/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5SettingH

/-!
# Setting H: independent pairs, attained obstructions and the case split

This file is part of the Lean plan of Target T5 (milestone S13, issue #678), Level 9, the henselian rationality T5-HR, on the line of box A4. It proves Lemma 9.28.39, part 2, in the form that Setting H needs, so Theorems 9.35.20 and 9.35.21 hold without the hypothesis `hlam`. It proves Lemma 9.35.6, the attained case of Theorem 9.35.17 for the nine term family, the case split of Theorem 9.35.18, and parts of Lemma 9.35.19, parts 1 and 6.

## Main results

* **The algebraic point test.** `IsAPT ν B A s` says that for each `r` algebraic over `B` some `a ∈ A` is closer to `s` than `r`. `isAPT_of_le` is Lemma 9.28.39, part 1. `isAPT_of_isFrame` gives the test from a frame and the condition (H).
* **Lemma 9.28.39, part 2.** `isAPT_closure`: if `s₁ ∈ N` is a t-element over `A ≤ N` and `s₂` passes the test over `N` relative to `A`, then `s₁` passes the test over `A(s₂)` relative to `A`. `isLUB_valSet_iff_of_independent`: for each `B ≥ A` algebraic over `A(s₂)`, `dist(s₁, B) = dist(s₁, A)`. The proof uses the Taylor expansion at `s₁` (`exists_lt_of_cleared`) and the comparison of the values of polynomials with the same coefficient values (`eval_ne_zero_of_val_coeff_eq`).
* **The condition `hlam` in Setting H.** `isLUB_hK0_of_independent`: `dist(t₁, h(K₀)) = λ₁`. With it, `nsmul_dist_eq_independent` is Theorem 9.35.20 and `not_double_unattained_independent` is Theorem 9.35.21, both without `hlam`.
* **Lemma 9.35.6.** `exists_val_of_attained`: with (Sm), `[g]` contains an element of value `p(δ + ν(W)) < 0`. `not_isNsmulValue_of_attained`: this value is not in `pΓ`. `ramified_of_attained` combines them. `sm_of_zero`: (Sm) holds when `a₀ = 0`.
* **Theorem 9.35.17 for the nine term family.** `not_double_obstruction_settingH`: in Setting H, if `[g]` is a defect class or trivial and (Sm) holds in both frames, then the two frames are not both obstructed, attained or not.
* **Theorem 9.35.4, case (i), and the case split.** `exists_dominant_of_lt` is case (i) for each sign of `χ`. `dominant_or_meets` and `meetsOrDominant_of_not_obstructed`: a frame that is not obstructed, with `λ` a value of the base, gives `F(W) ∈ [g]` with `M(F) = {1}`, or `[g]` meets the base. Case (iii) is empty by Lemma 9.35.5, part 1.
* **Theorem 9.35.18 for the nine term family.** `meetsOrDominant_settingH`: one of the two frames gives `MeetsOrDominant`.
* **Lemma 9.35.19, part 1.** `exists_val_eq_of_le_H`: each value of `H` is a value of `K₀`. `inf_eq_hK0`: `N₁ ∩ B₂ = h(K₀)` from the two named propositions `HK0AlgMaximal` and `InterAlgOverK0`.
* **Lemma 9.35.19, part 6.** `nineTerm_forms` is the easy direction, and `nineTerm_injective` is the uniqueness of the coefficients. `bothForms_iff` is the equivalence from the named proposition `NineTermConverse`.

## The choices

* The valuation is an abstract `AddValuation` on the algebraically closed field `Ω` with values in `WithTop ℝ`, and the frame axioms are the fields of `IsFrame`, as in `Singularity.T5FrameSuprema`. Setting H is `Singularity.T5SettingH.SettingH`.
* "Algebraic over `B`" is the root of a nonzero polynomial with coefficients in `B` (`coeffs B`). The hypothesis that each element of `B₂` is algebraic over `h(K₀)(t₂)` stands for `B₂ = h(K₀(t₂))`. The hypothesis `hT₁` that `t₁` is a t-element over `h(K₀)` is part of Setting H.
* A class `[g]` is ramified if it contains an element of negative value outside `pΓ`. The defect hypothesis `hdef` says that each element of `[g]` of negative value has a value in `pΓ` (Lemma 9.28.1, parts 3 and 4).
* The residue hypothesis `hres` (the residue field does not grow on the elements algebraic over the base) and the hypothesis `hhens` (Lemma 4.2.19) are the inputs of `Singularity.T5FrameNormalization`.

## What is not proved

* Target T5 is not proved. No box of issue #678 is closed by this file.
* `HK0AlgMaximal` (each `y ∈ H` algebraic over `K₀` lies in `h(K₀)`, from (M1) of Section 3.55) and `InterAlgOverK0` (each element of `N₁ ∩ B₂` is algebraic over `K₀`, from the transcendence degree of `K₀(t₁, t₂)`) are named propositions here. `Singularity.T5SettingHAlgMax` proves `HK0AlgMaximal` when `Γ` has a finite basis over `ℤ` and `InterAlgOverK0` in Setting H, and `Singularity.T5SettingHAlgMax.inf_eq_hK0_of_basis` is `inf_eq_hK0` without them. `HK0AlgMaximal` is false for some `Γ` that is not finitely generated.
* `NineTermConverse`, the converse of Lemma 9.35.19, part 6, is a named proposition here. `Singularity.T5RegularDisjoint` proves it with a special case of Lang, Algebra, Chapter VIII, Theorem 4.12, when `A` is algebraically closed in `N₁` and each element of `B₂` is separable over `A(t₂)` (`nineTermConverse_of_algClosed`, `nineTermConverse_settingH`).
* That `B₂` is algebraic over `h(K₀)(t₂)` is a hypothesis. The transitivity of algebraicity from `h(K₀(t₂))` is not formalized.
* That `F(W)` with `M(F) = {1}` is a t-coordinate (Lemma 9.26.10, part 2), case (0) of Theorem 9.35.4, and Theorem 9.28.27 are not in Lean. So Theorem 9.35.18 is proved only in its frame part.

## References

* The handbook, Volume 9, Section 9.35 (Lemmas 9.35.5, 9.35.6 and 9.35.19, Theorems 9.35.3, 9.35.4, 9.35.17, 9.35.18, 9.35.20 and 9.35.21), Section 9.28 (Lemma 9.28.39, Definition 9.28.38) and Section 3.60 (Setting H).
* The fifth, sixth and seventh research notes on the dominant index question and their referee reports.
* S. Lang, Algebra, revised third edition, Springer, 2002, Chapter VIII, Theorem 4.12.
* The plan of Target T5 (issue #678).
-/

open Polynomial

namespace Singularity

namespace T5SettingHAttained

open Set
open T5FrameSuprema T5FrameClassification T5FrameNormalization T5DominantCounterexample T5SettingH

/-! ### The algebraic point test relative to a field -/

section Defs

variable {Ω : Type*} [Field Ω]

/-- **The algebraic point test relative to `A`.** For each `r` algebraic over `B`, some `a ∈ A` is closer to `s` than `r`. If `dist(s, A)` is finite, this says `ν(s - r) < dist(s, A)` for each `r` algebraic over `B`. For `B = A` it says that `s` is a t-element over `A` (Definition 9.26.2). -/
def IsAPT (ν : AddValuation Ω (WithTop ℝ)) (B A : Subfield Ω) (s : Ω) : Prop :=
  ∀ r : Ω, (∃ f ∈ coeffs B, f ≠ 0 ∧ f.eval r = 0) → ∃ a ∈ A, ν (s - r) < ν (s - a)

end Defs

/-! ### Polynomials with a dominant constant term -/

section Dominant

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)}

/-- The constant term of `P` is nonzero, and it has a smaller value than each other term of `P` at `ρ`. -/
def ConstDominant (ν : AddValuation Ω (WithTop ℝ)) (ρ : Ω) (P : Polynomial Ω) : Prop :=
  P.coeff 0 ≠ 0 ∧ ∀ j, 1 ≤ j → ν (P.coeff 0) < ν (P.coeff j * ρ ^ j)

theorem ConstDominant.le {ρ : Ω} {P : Polynomial Ω} (hP : ConstDominant ν ρ P) (j : ℕ) :
    ν (P.coeff 0) ≤ ν (P.coeff j * ρ ^ j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · exact (hP.2 j hj).le

theorem ConstDominant.mul {ρ : Ω} {P Q : Polynomial Ω} (hP : ConstDominant ν ρ P)
    (hQ : ConstDominant ν ρ Q) : ConstDominant ν ρ (P * Q) := by
  refine ⟨by rw [mul_coeff_zero]; exact mul_ne_zero hP.1 hQ.1, fun j hj => ?_⟩
  have hP0 : ν (P.coeff 0) ≠ ⊤ := (AddValuation.ne_top_iff ν).2 hP.1
  have hQ0 : ν (Q.coeff 0) ≠ ⊤ := (AddValuation.ne_top_iff ν).2 hQ.1
  rw [mul_coeff_zero, coeff_mul, Finset.sum_mul, AddValuation.map_mul]
  refine AddValuation.map_lt_sum ν (WithTop.add_ne_top.2 ⟨hP0, hQ0⟩) fun x hx => ?_
  have hx' : x.1 + x.2 = j := by simpa using hx
  have hrw : P.coeff x.1 * Q.coeff x.2 * ρ ^ j =
      (P.coeff x.1 * ρ ^ x.1) * (Q.coeff x.2 * ρ ^ x.2) := by
    rw [← hx', pow_add]; ring
  rw [hrw, AddValuation.map_mul]
  rcases Nat.eq_zero_or_pos x.1 with h1 | h1
  · exact WithTop.add_lt_add_of_le_of_lt hP0 (hP.le _) (hQ.2 _ (by omega))
  · exact WithTop.add_lt_add_of_lt_of_le hQ0 (hP.2 _ h1) (hQ.le _)

theorem constDominant_C {ρ c : Ω} (hc : c ≠ 0) : ConstDominant ν ρ (C c) := by
  refine ⟨by rwa [coeff_C_zero], fun j hj => ?_⟩
  rw [coeff_C_zero, coeff_C_of_ne_zero (by omega), zero_mul, AddValuation.map_zero]
  exact lt_top_iff_ne_top.2 ((AddValuation.ne_top_iff ν).2 hc)

theorem constDominant_X_sub_C {ρ σ : Ω} (h : ν σ < ν ρ) : ConstDominant ν ρ (X - C σ) := by
  have hσ : σ ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at h
    exact not_top_lt h
  have h0 : (X - C σ).coeff 0 = -σ := by simp
  refine ⟨by rw [h0]; exact neg_ne_zero.2 hσ, fun j hj => ?_⟩
  rw [h0, AddValuation.map_neg]
  rcases eq_or_lt_of_le hj with rfl | hj2
  · simpa using h
  · rw [coeff_sub, coeff_X_of_ne_one (by omega), coeff_C_of_ne_zero (by omega), sub_zero, zero_mul,
      AddValuation.map_zero]
    exact h.trans_le le_top

theorem constDominant_prod {ρ : Ω} (m : Multiset Ω) (hm : ∀ σ ∈ m, ν σ < ν ρ) :
    ConstDominant ν ρ (m.map fun σ => X - C σ).prod := by
  induction m using Multiset.induction_on with
  | empty => simpa using constDominant_C (ν := ν) (ρ := ρ) one_ne_zero
  | cons σ m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact (constDominant_X_sub_C (hm σ (Multiset.mem_cons_self σ m))).mul
      (ih fun τ hτ => hm τ (Multiset.mem_cons_of_mem hτ))

/-- **Step 4 and Step 5 of Lemma 9.28.39, part 2, without the Gauss valuation.** Let the coefficients of `H` and `H'` have the same values, let `H' ≠ 0`, and let each root `σ` of `H'` have `ν(σ) < ν(ρ)`. Then `ρ` is not a root of `H`. -/
theorem eval_ne_zero_of_val_coeff_eq [IsAlgClosed Ω] {H H' : Polynomial Ω} {ρ : Ω}
    (hval : ∀ j, ν (H.coeff j) = ν (H'.coeff j)) (hH' : H' ≠ 0)
    (hroots : ∀ σ ∈ H'.roots, ν σ < ν ρ) : H.eval ρ ≠ 0 := by
  intro hρ
  have hQ : ConstDominant ν ρ H' := by
    rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := H'))]
    exact (constDominant_C (leadingCoeff_ne_zero.2 hH')).mul (constDominant_prod _ hroots)
  obtain ⟨h0, hj⟩ := hQ
  have hH0 : ν (H.coeff 0) ≠ ⊤ := by rw [hval 0]; exact (AddValuation.ne_top_iff ν).2 h0
  have hlt : ∀ j, 1 ≤ j → ν (H.coeff 0) < ν (H.coeff j * ρ ^ j) := fun j hj' => by
    rw [hval 0, AddValuation.map_mul, hval j, ← AddValuation.map_mul]
    exact hj j hj'
  rw [eval_eq_sum_range, Finset.sum_range_succ'] at hρ
  have hsum : ν (H.coeff 0) <
      ν (∑ i ∈ Finset.range H.natDegree, H.coeff (i + 1) * ρ ^ (i + 1)) :=
    AddValuation.map_lt_sum ν hH0 fun i _ => hlt (i + 1) (by omega)
  have heq : H.coeff 0 = -∑ i ∈ Finset.range H.natDegree, H.coeff (i + 1) * ρ ^ (i + 1) := by
    linear_combination hρ
  rw [heq, AddValuation.map_neg] at hsum
  exact lt_irrefl _ hsum

/-- If each root `z` of `P` has `ν(x - z) = ν(y - z)`, then `ν(P(x)) = ν(P(y))`. -/
theorem val_eval_eq_of_roots [IsAlgClosed Ω] (P : Polynomial Ω) {x y : Ω}
    (h : ∀ z ∈ P.roots, ν (x - z) = ν (y - z)) : ν (P.eval x) = ν (P.eval y) := by
  have key : ∀ m : Multiset Ω, (∀ z ∈ m, ν (x - z) = ν (y - z)) →
      ν (m.map fun z => x - z).prod = ν (m.map fun z => y - z).prod := by
    intro m
    induction m using Multiset.induction_on with
    | empty => intro _; simp
    | cons z m ih =>
      intro hm
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
        AddValuation.map_mul, AddValuation.map_mul, hm z (Multiset.mem_cons_self z m),
        ih fun w hw => hm w (Multiset.mem_cons_of_mem hw)]
  rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := P)),
    eval_mul, eval_mul, eval_C, eval_C]
  simp only [eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C]
  rw [AddValuation.map_mul, AddValuation.map_mul, key _ h]

/-- For a finite set `Z` of elements that each have an element of `A` closer to `s`, a single `a ∈ A` is closer to `s` than each `z ∈ Z`. -/
theorem exists_forall_lt_of_finset {A : Subfield Ω} {s : Ω} (Z : Finset Ω)
    (h : ∀ z ∈ Z, ∃ a ∈ A, ν (s - z) < ν (s - a)) :
    ∃ a ∈ A, ∀ z ∈ Z, ν (s - z) < ν (s - a) := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact ⟨0, A.zero_mem, by simp⟩
  | insert z Z hz ih =>
    obtain ⟨a₁, ha₁, h₁⟩ := ih fun y hy => h y (Finset.mem_insert_of_mem hy)
    obtain ⟨a₂, ha₂, h₂⟩ := h z (Finset.mem_insert_self z Z)
    rcases le_total (ν (s - a₁)) (ν (s - a₂)) with hle | hle
    · refine ⟨a₂, ha₂, fun y hy => ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact h₂
      · exact (h₁ y hy).trans_le hle
    · refine ⟨a₁, ha₁, fun y hy => ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact h₂.trans_le hle
      · exact h₁ y hy

end Dominant

/-! ### Clearing the denominators over `A(s)` -/

section Clear

variable {Ω : Type*} [Field Ω]

theorem eval_mem_of_coeff_mem {R : Type*} [CommRing R] {S : Subring R} {P : Polynomial R}
    (hP : ∀ i, P.coeff i ∈ S) {x : R} (hx : x ∈ S) : P.eval x ∈ S := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hP i) (pow_mem hx i)

/-- Each element of the field `A(s)` is `P(s) / Q(s)` with `P, Q ∈ A[X]` and `Q(s) ≠ 0`. -/
theorem exists_div_of_mem_closure {A : Subfield Ω} {s c : Ω}
    (hc : c ∈ Subfield.closure ((A : Set Ω) ∪ {s})) :
    ∃ P ∈ coeffs A, ∃ Q ∈ coeffs A, Q.eval s ≠ 0 ∧ c = P.eval s / Q.eval s := by
  let F : Subfield Ω :=
    { carrier := {c | ∃ P ∈ coeffs A, ∃ Q ∈ coeffs A, Q.eval s ≠ 0 ∧ c = P.eval s / Q.eval s}
      mul_mem' := by
        rintro _ _ ⟨P₁, hP₁, Q₁, hQ₁, hq₁, rfl⟩ ⟨P₂, hP₂, Q₂, hQ₂, hq₂, rfl⟩
        refine ⟨P₁ * P₂, mul_mem hP₁ hP₂, Q₁ * Q₂, mul_mem hQ₁ hQ₂,
          by rw [eval_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
        rw [eval_mul, eval_mul, div_mul_div_comm]
      one_mem' := ⟨1, one_mem _, 1, one_mem _, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨P₁, hP₁, Q₁, hQ₁, hq₁, rfl⟩ ⟨P₂, hP₂, Q₂, hQ₂, hq₂, rfl⟩
        refine ⟨P₁ * Q₂ + Q₁ * P₂, add_mem (mul_mem hP₁ hQ₂) (mul_mem hQ₁ hP₂), Q₁ * Q₂,
          mul_mem hQ₁ hQ₂, by rw [eval_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
        rw [div_add_div _ _ hq₁ hq₂, eval_add, eval_mul, eval_mul, eval_mul]
      zero_mem' := ⟨0, zero_mem _, 1, one_mem _, by simp, by simp⟩
      neg_mem' := by
        rintro _ ⟨P, hP, Q, hQ, hq, rfl⟩
        exact ⟨-P, neg_mem hP, Q, hQ, hq, by rw [eval_neg, neg_div]⟩
      inv_mem' := by
        rintro _ ⟨P, hP, Q, hQ, hq, rfl⟩
        by_cases hp : P.eval s = 0
        · exact ⟨0, zero_mem _, 1, one_mem _, by simp, by simp [hp]⟩
        · exact ⟨Q, hQ, P, hP, hp, by rw [inv_div]⟩ }
  have hsub : (A : Set Ω) ∪ {s} ⊆ F := by
    rintro x (hx | rfl)
    · exact ⟨C x, C_mem_coeffs hx, 1, one_mem _, by simp, by simp⟩
    · exact ⟨X, X_mem_coeffs A, 1, one_mem _, by simp, by simp⟩
  exact Subfield.closure_le.2 hsub hc

/-- **Step 1 of Lemma 9.28.39, part 2.** Let `y` be algebraic over `A(s)`. Then there is `Φ ∈ A[X][Y]` with `Φ(s, Y) ≠ 0` and `Φ(s, y) = 0`. The outer variable of `Φ` is `Y`, and `Φ(s, Y)` is `Φ.map (evalRingHom s)`. -/
theorem exists_cleared {A : Subfield Ω} {s y : Ω}
    (hy : ∃ f ∈ coeffs (Subfield.closure ((A : Set Ω) ∪ {s})), f ≠ 0 ∧ f.eval y = 0) :
    ∃ Φ : Polynomial (Polynomial Ω), (∀ i, Φ.coeff i ∈ coeffs A) ∧ Φ.map (evalRingHom s) ≠ 0 ∧
      (Φ.map (evalRingHom s)).eval y = 0 := by
  classical
  obtain ⟨f, hf, hf0, hfy⟩ := hy
  have key : ∀ t : Finset ℕ, ∃ Φ : Polynomial (Polynomial Ω), (∀ i, Φ.coeff i ∈ coeffs A) ∧ ∃ d ∈ coeffs A,
      d.eval s ≠ 0 ∧ Φ.map (evalRingHom s) = C (d.eval s) * ∑ i ∈ t, monomial i (f.coeff i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨0, fun i => by simp, 1, one_mem _, by simp, by simp⟩
    | insert i t hi ih =>
      obtain ⟨Φ, hΦ, d, hd, hd0, hΦd⟩ := ih
      obtain ⟨P, hP, Q, hQ, hq, hPQ⟩ := exists_div_of_mem_closure (mem_coeffs.1 hf i)
      refine ⟨Φ * C Q + C (P * d) * X ^ i, fun k => ?_, d * Q, mul_mem hd hQ,
        by rw [eval_mul]; exact mul_ne_zero hd0 hq, ?_⟩
      · rw [coeff_add, coeff_mul_C, coeff_C_mul_X_pow]
        split_ifs
        · exact add_mem (mul_mem (hΦ k) hQ) (mul_mem hP hd)
        · rw [add_zero]; exact mul_mem (hΦ k) hQ
      · have hC : C (P.eval s) = C (Q.eval s) * C (f.coeff i) := by
          rw [← C_mul, hPQ, mul_div_cancel₀ _ hq]
        rw [Finset.sum_insert hi, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
          Polynomial.map_pow, map_C, map_C, map_X, hΦd, ← C_mul_X_pow_eq_monomial]
        simp only [coe_evalRingHom, eval_mul, C_mul]
        rw [hC]
        ring
  obtain ⟨Φ, hΦ, d, -, hd0, hΦd⟩ := key f.support
  rw [← as_sum_support f] at hΦd
  refine ⟨Φ, hΦ, ?_, ?_⟩
  · rw [hΦd]
    exact mul_ne_zero (C_ne_zero.2 hd0) hf0
  · rw [hΦd, eval_mul, hfy, mul_zero]

end Clear

/-! ### Lemma 9.28.39: the symmetry of independent pairs -/

section Symmetry

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)}

/-- **Lemma 9.28.39, part 1.** If `s₂` passes the algebraic point test over `N ⊇ A` relative to `A`, then `s₂` is a t-element over `A`. -/
theorem isAPT_of_le {A N : Subfield Ω} {s : Ω} (hAN : A ≤ N) (h : IsAPT ν N A s) :
    IsAPT ν A A s :=
  fun r ⟨f, hf, hf0, hfr⟩ => h r ⟨f, coeffs_mono hAN hf, hf0, hfr⟩

/-- An element that passes the algebraic point test over `B` is transcendental over `B`. -/
theorem not_isAlg_of_isAPT {A B : Subfield Ω} {s : Ω} (h : IsAPT ν B A s) :
    ¬ ∃ f ∈ coeffs B, f ≠ 0 ∧ f.eval s = 0 := by
  intro hs
  obtain ⟨a, -, ha⟩ := h s hs
  rw [sub_self, AddValuation.map_zero] at ha
  exact not_top_lt ha

/-- **The input of Lemma 9.28.39 from a frame and the condition (H).** Let `(N, L, s)` be a frame with `λ = dist(s, N)`, and let (H) `dist(s, A) = λ` hold. Then `s` passes the algebraic point test over `N` relative to `A`. -/
theorem isAPT_of_isFrame {A N L : Subfield Ω} {s : Ω} {lam : ℝ} (hF : IsFrame ν N L s lam)
    (hH : IsLUB (valSet ν A s) (lam : WithTop ℝ)) : IsAPT ν N A s := fun r hr => by
  obtain ⟨_, ⟨a, ha, rfl⟩, hlt⟩ := (lt_isLUB_iff hH).1 (hF.apt r hr)
  exact ⟨a, ha, hlt⟩

/-- **Lemma 9.28.39, part 2, Steps 2 to 5.** Let `A ≤ N`, `s₁ ∈ N`, let `s₁` be a t-element over `A`, and let `s₂` pass the algebraic point test over `N` relative to `A`. Let `α` be a root of `Φ(s₂, Y) ≠ 0` with `Φ ∈ A[X][Y]`. Then some `a ∈ A` is closer to `s₁` than `α`. -/
theorem exists_lt_of_cleared [IsAlgClosed Ω] {A N : Subfield Ω} {s₁ s₂ α : Ω} (hAN : A ≤ N)
    (hs₁ : s₁ ∈ N) (h₁ : IsAPT ν A A s₁) (h₂ : IsAPT ν N A s₂) {Φ : Polynomial (Polynomial Ω)}
    (hΦ : ∀ i, Φ.coeff i ∈ coeffs A) (hΦ0 : Φ.map (evalRingHom s₂) ≠ 0)
    (hα : (Φ.map (evalRingHom s₂)).eval α = 0) : ∃ a ∈ A, ν (s₁ - α) < ν (s₁ - a) := by
  classical
  by_contra hcon
  push Not at hcon
  set T := taylor (C s₁) Φ with hTdef
  -- Step 2: the Taylor coefficients `G_j = T.coeff j` lie in `N[X]`.
  have hT : ∀ j, T.coeff j ∈ coeffs N := fun j => by
    rw [hTdef, taylor_coeff]
    refine eval_mem_of_coeff_mem (fun n => ?_) (C_mem_coeffs hs₁)
    rw [hasseDeriv_coeff]
    exact mul_mem (natCast_mem _ _) (coeffs_mono hAN (hΦ _))
  have hev : ∀ x j, (T.coeff j).eval x = (taylor s₁ (Φ.map (evalRingHom x))).coeff j := by
    intro x j
    have h := map_taylor Φ (C s₁) (evalRingHom x)
    rw [coe_evalRingHom, eval_C] at h
    rw [← h, coeff_map, coe_evalRingHom]
  -- Step 3: the choice of `a ∈ A`.
  let Z : Finset Ω := (Finset.range (T.natDegree + 1)).biUnion fun j => (T.coeff j).roots.toFinset
  have hZ : ∀ j, ∀ z ∈ (T.coeff j).roots, z ∈ Z := by
    intro j z hz
    refine Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le ?_),
      Multiset.mem_toFinset.2 hz⟩
    exact le_natDegree_of_ne_zero (mem_roots'.1 hz).1
  obtain ⟨a, haA, ha⟩ := exists_forall_lt_of_finset (ν := ν) (A := A) (s := s₂) Z fun z hz => by
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hz
    rw [Multiset.mem_toFinset, mem_roots'] at hj
    exact h₂ z ⟨T.coeff j, hT j, hj.1, hj.2⟩
  have hval : ∀ j, ν ((taylor s₁ (Φ.map (evalRingHom s₂))).coeff j) =
      ν ((taylor s₁ (Φ.map (evalRingHom a))).coeff j) := by
    intro j
    rw [← hev, ← hev]
    refine val_eval_eq_of_roots _ fun z hz => ?_
    have hlt := ha z (hZ j z hz)
    rw [show a - z = (s₂ - z) - (s₂ - a) by ring, AddValuation.map_sub_eq_of_lt_left ν hlt]
  -- Step 5: the comparison.
  have hH' : taylor s₁ (Φ.map (evalRingHom a)) ≠ 0 := by
    intro h0
    apply hΦ0
    rw [← taylor_eq_zero s₁]
    ext j
    rw [coeff_zero, ← AddValuation.top_iff ν, hval j, h0, coeff_zero, AddValuation.map_zero]
  refine eval_ne_zero_of_val_coeff_eq (ρ := α - s₁) hval hH' (fun σ hσ => ?_)
    (by rw [taylor_eval, sub_add_cancel, hα])
  have hσ := (mem_roots'.1 hσ).2
  rw [IsRoot, taylor_eval] at hσ
  have hΦa : Φ.map (evalRingHom a) ∈ coeffs A := mem_coeffs.2 fun i => by
    rw [coeff_map, coe_evalRingHom]
    exact eval_mem_of_mem_coeffs (hΦ i) haA
  have hΦa0 : Φ.map (evalRingHom a) ≠ 0 := by
    rintro h0
    rw [h0, map_zero] at hH'
    exact hH' rfl
  obtain ⟨a', ha', hlt⟩ := h₁ (σ + s₁) ⟨_, hΦa, hΦa0, hσ⟩
  rw [show s₁ - (σ + s₁) = -σ by ring, AddValuation.map_neg] at hlt
  rw [AddValuation.map_sub_swap]
  exact hlt.trans_le (hcon a' ha')

/-- **Lemma 9.28.39, part 2 (the algebraic point test).** Let `A ≤ N`, `s₁ ∈ N`, let `s₁` be a t-element over `A`, and let `s₂` pass the algebraic point test over `N` relative to `A`. Then for each `α` algebraic over `A(s₂)` some `a ∈ A` is closer to `s₁` than `α`. -/
theorem isAPT_closure [IsAlgClosed Ω] {A N : Subfield Ω} {s₁ s₂ : Ω} (hAN : A ≤ N)
    (hs₁ : s₁ ∈ N) (h₁ : IsAPT ν A A s₁) (h₂ : IsAPT ν N A s₂) :
    IsAPT ν (Subfield.closure ((A : Set Ω) ∪ {s₂})) A s₁ := fun α hα => by
  obtain ⟨Φ, hΦ, hΦ0, hΦα⟩ := exists_cleared hα
  exact exists_lt_of_cleared hAN hs₁ h₁ h₂ hΦ hΦ0 hΦα

/-- If each `y ∈ B` has an element of `A ≤ B` at least as close to `s`, then `dist(s, B) = dist(s, A)`. -/
theorem isLUB_valSet_iff {A B : Subfield Ω} {s : Ω} (hAB : A ≤ B)
    (h : ∀ y ∈ B, ∃ a ∈ A, ν (s - y) ≤ ν (s - a)) {γ : WithTop ℝ} :
    IsLUB (valSet ν B s) γ ↔ IsLUB (valSet ν A s) γ := by
  have hub : upperBounds (valSet ν B s) = upperBounds (valSet ν A s) := by
    ext x
    refine ⟨fun hx _ ⟨a, ha, hax⟩ => hx ⟨a, hAB ha, hax⟩, fun hx _ ⟨y, hy, hyx⟩ => ?_⟩
    obtain ⟨a, ha, hle⟩ := h y hy
    rw [← hyx]
    exact hle.trans (hx ⟨a, ha, rfl⟩)
  unfold IsLUB
  rw [hub]

/-- **Lemma 9.28.39, part 2 (the distance).** In the setting of `isAPT_closure`, let `B` contain `A`, and let each element of `B` be algebraic over `A(s₂)`, as for `B = h(A(s₂))`. Then `dist(s₁, B) = dist(s₁, A)`. -/
theorem isLUB_valSet_iff_of_independent [IsAlgClosed Ω] {A N B : Subfield Ω} {s₁ s₂ : Ω}
    (hAN : A ≤ N) (hs₁ : s₁ ∈ N) (h₁ : IsAPT ν A A s₁) (h₂ : IsAPT ν N A s₂) (hAB : A ≤ B)
    (hB : ∀ y ∈ B, ∃ f ∈ coeffs (Subfield.closure ((A : Set Ω) ∪ {s₂})), f ≠ 0 ∧ f.eval y = 0)
    {γ : WithTop ℝ} : IsLUB (valSet ν B s₁) γ ↔ IsLUB (valSet ν A s₁) γ :=
  isLUB_valSet_iff hAB fun y hy =>
    let ⟨a, ha, hlt⟩ := isAPT_closure hAN hs₁ h₁ h₂ y (hB y hy)
    ⟨a, ha, hlt.le⟩

end Symmetry

/-! ### Lemma 9.35.6, attained obstructions with a small constant term -/

section Attained

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ} [hp : Fact p.Prime]
  [CharP Ω p] {B L : Subfield Ω} {W : Ω} {lam : ℝ}

/-- **Lemma 9.35.6, the value.** Let `(B, L, W)` be a frame and `g = a₀ + a₁ W + η ^ p W ^ p`. Let `δ = ν(η - b₀)` with `b₀ ∈ B`, `χ = p(δ + λ) < 0` and `ξ = ν(η + a₁) + λ ≥ χ`. Let (Sm) hold: some `a₀' ∈ [a₀]` has `ν(a₀') > p(δ + ν(W))`. Then `[g]` contains an element `e` with `ν(e) = p(δ + ν(W)) < 0`. -/
theorem exists_val_of_attained (hF : IsFrame ν B L W lam) {g a₀ a₁ η b₀ a₀' : Ω} {δ : ℝ}
    (hg : g = a₀ + a₁ * W + η ^ p * W ^ p) (hb₀ : b₀ ∈ B) (hat : ν (η - b₀) = δ)
    (hχ : (p : ℝ) * (δ + lam) < 0)
    (hξ : p • ((δ : WithTop ℝ) + lam) ≤ ν (η + a₁) + lam) (ha₀' : a₀' ∈ asClass p L a₀)
    (hSm : p • ((δ : WithTop ℝ) + ν W) < ν a₀') :
    ∃ e ∈ asClass p L g, ν e = p • ((δ : WithTop ℝ) + ν W) ∧ ν e < 0 := by
  obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt (val_lt_of_isFrame hF))
  rw [← hw] at hSm ⊢
  have hwl : w < lam := by
    have := val_lt_of_isFrame hF
    rwa [← hw, WithTop.coe_lt_coe] at this
  have hP : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hdl : δ + lam < 0 := neg_of_mul_neg_right hχ (by linarith)
  obtain ⟨c, hc, rfl⟩ := ha₀'
  set e := (a₀ + (c ^ p - c)) + (a₁ + b₀) * W + ((η - b₀) ^ p * W ^ p) with he
  have hmem : e ∈ asClass p L g := by
    refine ⟨c - b₀ * W, sub_mem hc (mul_mem (hF.le hb₀) hF.mem), ?_⟩
    rw [he, hg, sub_pow_char, sub_pow_char, mul_pow]
    ring
  -- The value of the last term.
  have h3 : ν ((η - b₀) ^ p * W ^ p) = ((p * (δ + w) : ℝ) : WithTop ℝ) := by
    rw [AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow, hat, ← hw, ← smul_add,
      nsmul_coe_add]
  -- The middle term is larger.
  have hm1 : p * (δ + w) - w < p * (δ + lam) - lam := by nlinarith
  have hm2 : p * (δ + w) - w < δ := by nlinarith
  have hmin : ((min (p * (δ + lam) - lam) δ : ℝ) : WithTop ℝ) ≤ ν (a₁ + b₀) := by
    have h := AddValuation.map_add ν (η + a₁) (-(η - b₀))
    rw [show η + a₁ + -(η - b₀) = a₁ + b₀ by ring, AddValuation.map_neg, hat] at h
    refine le_trans ?_ h
    rw [WithTop.coe_min]
    refine min_le_min ?_ le_rfl
    rw [nsmul_coe_add] at hξ
    exact (coe_le_add_coe_iff _ _ _).1 hξ
  have h2 : ((p * (δ + w) : ℝ) : WithTop ℝ) < ν ((a₁ + b₀) * W) := by
    rw [AddValuation.map_mul, ← hw]
    refine lt_of_lt_of_le ?_ (add_le_add hmin le_rfl)
    rw [← WithTop.coe_add, WithTop.coe_lt_coe]
    have := lt_min hm1 hm2
    linarith
  have h1 : ((p * (δ + w) : ℝ) : WithTop ℝ) < ν (a₀ + (c ^ p - c)) := by
    rwa [nsmul_coe_add] at hSm
  have h12 : ν ((η - b₀) ^ p * W ^ p) < ν ((a₀ + (c ^ p - c)) + (a₁ + b₀) * W) := by
    rw [h3]
    exact lt_of_lt_of_le (lt_min h1 h2) (AddValuation.map_add ν _ _)
  have hval : ν e = ((p * (δ + w) : ℝ) : WithTop ℝ) := by
    rw [he, AddValuation.map_add_eq_of_lt_right ν h12, h3]
  refine ⟨e, hmem, by rw [hval, nsmul_coe_add], ?_⟩
  rw [hval, ← WithTop.coe_zero, WithTop.coe_lt_coe]
  nlinarith

/-- **Lemma 9.35.6, the value is not in `pΓ`.** Let `(B, L, W)` be a frame with the same values on `L` as on `B` (`hval`), let the residue field not grow on the elements algebraic over `B` (`hres`), let `η ^ p ∈ B`, and let `δ = dist(η, B)` be finite and attained at `b₀ ∈ B`. Then `p(δ + ν(W))` is not `p` times a value of `L`. -/
theorem not_isNsmulValue_of_attained (hF : IsFrame ν B L W lam)
    (hval : ∀ c ∈ L, ∃ b ∈ B, ν b = ν c)
    (hres : ∀ y : Ω, (∃ f ∈ coeffs B, f ≠ 0 ∧ f.eval y = 0) → ν y = 0 → ∃ c ∈ B, 0 < ν (y - c))
    {η b₀ : Ω} {δ : ℝ} (hu : η ^ p ∈ B) (hδ : IsLUB (valSet ν B η) (δ : WithTop ℝ))
    (hb₀ : b₀ ∈ B) (hat : ν (η - b₀) = δ) :
    ¬ IsNsmulValue ν p L (p • ((δ : WithTop ℝ) + ν W)) := by
  rintro ⟨y, hy, hyv⟩
  have hnot := (not_value_of_attained (p := p) hres (exists_poly_of_pow_mem hp.out.pos hu) hδ hb₀
    hat).1
  obtain ⟨b, hb, hbv⟩ := hval y hy
  obtain ⟨bW, hbW, hbWv⟩ := hval W hF.mem
  have hWtop : ν W ≠ ⊤ := ne_top_of_lt (val_lt_of_isFrame hF)
  have hbW0 : bW ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at hbWv
    exact hWtop hbWv.symm
  have h1 : ν b = (δ : WithTop ℝ) + ν W := by
    rw [hbv]
    exact nsmul_injective_of_ne_zero hp.out.ne_zero hyv
  have h2 : ν (b * bW⁻¹) + ν W = (δ : WithTop ℝ) + ν W := by
    rw [← h1, ← hbWv, ← AddValuation.map_mul, mul_assoc, inv_mul_cancel₀ hbW0, mul_one]
  exact hnot _ (mul_mem hb (inv_mem hbW)) (add_right_cancel_of_ne_top hWtop h2)

/-- **Lemma 9.35.6 (attained obstructions with a small constant term are ramified).** In the setting of `exists_val_of_attained` and `not_isNsmulValue_of_attained`, the class `[g]` contains an element `e` of negative value that is not `p` times a value of `L`. So `[g]` is ramified (Lemma 9.28.1, parts 3 and 4), and `℘(θ) = g` is not a defect step over `L`. -/
theorem ramified_of_attained (hF : IsFrame ν B L W lam) (hval : ∀ c ∈ L, ∃ b ∈ B, ν b = ν c)
    (hres : ∀ y : Ω, (∃ f ∈ coeffs B, f ≠ 0 ∧ f.eval y = 0) → ν y = 0 → ∃ c ∈ B, 0 < ν (y - c))
    {g a₀ a₁ η b₀ a₀' : Ω} {δ : ℝ} (hg : g = a₀ + a₁ * W + η ^ p * W ^ p) (hu : η ^ p ∈ B)
    (hδ : IsLUB (valSet ν B η) (δ : WithTop ℝ)) (hb₀ : b₀ ∈ B) (hat : ν (η - b₀) = δ)
    (hχ : (p : ℝ) * (δ + lam) < 0)
    (hξ : p • ((δ : WithTop ℝ) + lam) ≤ ν (η + a₁) + lam) (ha₀' : a₀' ∈ asClass p L a₀)
    (hSm : p • ((δ : WithTop ℝ) + ν W) < ν a₀') :
    ∃ e ∈ asClass p L g, ν e < 0 ∧ ¬ IsNsmulValue ν p L (ν e) := by
  obtain ⟨e, he, hev, hneg⟩ := exists_val_of_attained hF hg hb₀ hat hχ hξ ha₀' hSm
  exact ⟨e, he, hneg, hev ▸ not_isNsmulValue_of_attained hF hval hres hu hδ hb₀ hat⟩

omit [CharP Ω p] in
/-- **(Sm) for a zero constant term.** If `a₀ = 0`, then (Sm) holds for every finite `δ`, since `ν(0) = ∞`. -/
theorem sm_of_zero (hF : IsFrame ν B L W lam) (δ : ℝ) :
    ∃ a₀' ∈ asClass p L 0, p • ((δ : WithTop ℝ) + ν W) < ν a₀' := by
  refine ⟨0, self_mem_asClass 0, ?_⟩
  obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt (val_lt_of_isFrame hF))
  rw [← hw, nsmul_coe_add, AddValuation.map_zero]
  exact WithTop.coe_lt_top _

end Attained

/-! ### Case (i) of Theorem 9.35.4 and the case split of Theorem 9.35.18 -/

section Split

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ} [hp : Fact p.Prime]
  [CharP Ω p] {B L : Subfield Ω} {W : Ω} {lam : ℝ} {A₀ v η : Ω} {δ : ℝ}

/-- **Theorem 9.35.4, case (i).** Let `(B, L, W)` be a frame, `g = A₀ + v W + η ^ p W ^ p`, and `δ = dist(η, B)` finite. If `ν(η + v) < δ` and `ξ = ν(η + v) + λ < χ = p(δ + λ)`, then `[g]` contains `F_b(W)` with `b ∈ B`, `M(F_b) = {1}` and `μ(F_b) = ξ`. That `F_b(W)` is a t-coordinate is Lemma 9.26.10, part 2, which is not in Lean. -/
theorem exists_dominant_of_lt (hF : IsFrame ν B L W lam)
    (hδ : IsLUB (valSet ν B η) (δ : WithTop ℝ)) (hrδ : ν (η + v) < δ)
    (hκτ : ν (η + v) + lam < p • ((δ : WithTop ℝ) + lam)) :
    ∃ b ∈ B, (fPoly p A₀ (v + b) (η - b)).eval W ∈ asClass p L ((fPoly p A₀ v η).eval W) ∧
      dominantSet ν lam W (fPoly p A₀ (v + b) (η - b)) = {1} ∧
      minWeight ν lam W (fPoly p A₀ (v + b) (η - b)) = ν (η + v) + lam := by
  obtain ⟨b, hb, hb1, hb2⟩ := exists_lt_nsmul_and_lt (p := p) (x := ν (η + v) + lam)
    (y := ν (η + v)) (lam := lam) hδ (ne_top_of_lt hκτ) hκτ hrδ
  have hvb : ν (v + b) = ν (η + v) := by
    rw [show v + b = (η + v) + -(η - b) by ring,
      AddValuation.map_add_eq_of_lt_left ν (by rw [AddValuation.map_neg]; exact hb2)]
  have hdom : ν (v + b) + lam < p • (ν (η - b) + lam) := by rw [hvb]; exact hb1
  refine ⟨b, hb, ?_, dominantSet_fPoly hdom, ?_⟩
  · rw [asClass_eq_of_sub (mul_mem (hF.le hb) hF.mem) (eval_fPoly_shift A₀ v η b W)]
    exact self_mem_asClass _
  · rw [minWeight_fPoly, min_eq_left hdom.le, hvb]

/-- **The case split of Theorem 9.35.18 in one frame.** Let `(B, L, W)` be a frame, `g = A₀ + v W + η ^ p W ^ p` with `A₀, v, η ^ p ∈ B`, and let `δ = dist(η, B)` be finite. Let `λ` be a value of `B` (`hlam`), let the residue field not grow on the elements algebraic over `B` (`hres`), and let each element of `L` of positive value lie in `℘(L)` (`hhens`, Lemma 4.2.19). If the frame is not obstructed, that is, not `χ < 0 ≤ ξ - χ`, then `[g]` contains `F_b(W)` with `b ∈ B` and `M(F_b) = {1}` (case (i) of Theorem 9.35.4), or `[g]` meets `B` (case (ii)). Case (iii) is empty by Lemma 9.35.5, part 1. -/
theorem dominant_or_meets (hF : IsFrame ν B L W lam) (hA : A₀ ∈ B) (hv : v ∈ B) (hu : η ^ p ∈ B)
    (hδ : IsLUB (valSet ν B η) (δ : WithTop ℝ)) (hlam : ∃ m ∈ B, ν m = lam)
    (hres : ∀ y : Ω, (∃ f ∈ coeffs B, f ≠ 0 ∧ f.eval y = 0) → ν y = 0 → ∃ c ∈ B, 0 < ν (y - c))
    (hhens : ∀ x ∈ L, 0 < ν x → ∃ y ∈ L, y ^ p - y = x)
    (hnobs : ¬ ((p : ℝ) * (δ + lam) < 0 ∧
      p • ((δ : WithTop ℝ) + lam) ≤ ν (η + v) + lam)) :
    (∃ b ∈ B, (fPoly p A₀ (v + b) (η - b)).eval W ∈ asClass p L ((fPoly p A₀ v η).eval W) ∧
      dominantSet ν lam W (fPoly p A₀ (v + b) (η - b)) = {1} ∧
      minWeight ν lam W (fPoly p A₀ (v + b) (η - b)) = ν (η + v) + lam) ∨
    ∃ b ∈ B, b ∈ asClass p L ((fPoly p A₀ v η).eval W) := by
  have hP : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hle : ν (η + v) ≤ δ := hδ.1 ⟨-v, neg_mem hv, by rw [sub_neg_eq_add]⟩
  rcases hle.lt_or_eq with hlt | heq
  · left
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
    have hrδ : r < δ := by rw [← hr] at hlt; exact WithTop.coe_lt_coe.1 hlt
    refine exists_dominant_of_lt hF hδ hlt ?_
    rw [← hr, nsmul_coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe]
    by_contra hcon
    rw [not_lt] at hcon
    refine hnobs ⟨?_, ?_⟩
    · nlinarith
    · rw [← hr, nsmul_coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
      exact hcon
  · rcases lt_trichotomy ((p : ℝ) * (δ + lam)) 0 with hχ | hχ | hχ
    · exfalso
      refine hnobs ⟨hχ, ?_⟩
      rw [heq, nsmul_coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
      have : δ + lam < 0 := neg_of_mul_neg_right hχ (by linarith)
      nlinarith
    · exfalso
      have hdl : δ = -lam := by
        have := (mul_eq_zero.1 hχ).resolve_left (by linarith)
        linarith
      obtain ⟨m, hm, hmv⟩ := hlam
      have hm0 : m ≠ 0 := by
        rintro rfl
        rw [AddValuation.map_zero] at hmv
        exact WithTop.top_ne_coe hmv
      have hnot := (not_value_of_attained (p := p) hres (exists_poly_of_pow_mem hp.out.pos hu) hδ
        (neg_mem hv) (by rw [sub_neg_eq_add, heq])).1
      refine hnot m⁻¹ (inv_mem hm) ?_
      rw [hdl, AddValuation.map_inv, hmv]
      rfl
    · right
      refine meets_of_pos hF hA hv hu hδ hχ ?_ hhens
      rw [heq, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_lt_coe]
      exact pos_of_mul_pos_right hχ (by linarith)

end Split

/-! ### Setting H -/

section SettingH

variable {k : Type*} [Field k] {p : ℕ} [CharP k p] [hp : Fact p.Prime] [IsAlgClosed k]
  {Γ : AddSubgroup ℝ} {Ω : Type*} [Field Ω] [CharP Ω p] [IsAlgClosed Ω]
  {ν : AddValuation Ω (WithTop ℝ)} {B₂ N₁ N₂ : Subfield Ω} {t₁ t₂ : Ω} {lam₁ lam₂ : ℝ}

omit [CharP k p] hp [IsAlgClosed k] [CharP Ω p] [IsAlgClosed Ω] in
/-- **The values of `H` are values of `K₀`.** In Setting H, let `K₀ ≤ B` and `L ≤ H`. Then each value of `L` is a value of `B`: for `c = x ∈ H` of order `g ∈ Γ`, the monomial `x ^ g ∈ K₀` has the same value. -/
theorem exists_val_eq_of_le_H (S : SettingH k Γ Ω ν) {B L : Subfield Ω} (hK : S.K0 ≤ B)
    (hL : L ≤ S.H) : ∀ c ∈ L, ∃ b ∈ B, ν b = ν c := by
  intro c hc
  obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.1 (hL hc)
  by_cases hy0 : y = 0
  · exact ⟨0, zero_mem B, by rw [hy0, map_zero S.emb]⟩
  obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.1 (HahnSeries.orderTop_ne_top.2 hy0)
  have hgΓ : g ∈ Γ := T5TestTwoHahn.mem_HD.1 hy (HahnSeries.coeff_orderTop_ne hg.symm)
  refine ⟨S.emb (HahnSeries.single g 1),
    hK (Subfield.mem_map.2 ⟨_, T5TestTwoHahn.single_one_mem_KD hgΓ, rfl⟩), ?_⟩
  rw [S.val_emb, S.val_emb, HahnSeries.orderTop_single one_ne_zero, hg]

omit [CharP k p] hp [IsAlgClosed k] [CharP Ω p] in
/-- **Lemma 9.28.39, part 2, in Setting H (the condition `hlam`).** Let `F₁ = (B₂, N₂, t₁)` and `F₂ = (N₁, N₂, t₂)` be frames with `h(K₀) ≤ N₁ ⊓ B₂` and `t₁ ∈ N₁`. Let `t₁` be a t-element over `h(K₀)`, let (H) `dist(t₂, h(K₀)) = λ₂` hold, and let each element of `B₂` be algebraic over `h(K₀)(t₂)`, as for `B₂ = h(K₀(t₂))`. Then `dist(t₁, h(K₀)) = λ₁`. -/
theorem isLUB_hK0_of_independent (S : SettingH k Γ Ω ν) (hF₁ : IsFrame ν B₂ N₂ t₁ lam₁)
    (hF₂ : IsFrame ν N₁ N₂ t₂ lam₂) (hCN : S.hK0 ≤ N₁) (hCB : S.hK0 ≤ B₂) (ht₁ : t₁ ∈ N₁)
    (hT₁ : IsAPT ν S.hK0 S.hK0 t₁) (hH : IsLUB (valSet ν S.hK0 t₂) (lam₂ : WithTop ℝ))
    (hB₂ : ∀ y ∈ B₂, ∃ f ∈ coeffs (Subfield.closure ((S.hK0 : Set Ω) ∪ {t₂})), f ≠ 0 ∧
      f.eval y = 0) :
    IsLUB (valSet ν S.hK0 t₁) (lam₁ : WithTop ℝ) :=
  (isLUB_valSet_iff_of_independent hCN ht₁ hT₁ (isAPT_of_isFrame hF₂ hH) hCB hB₂).1 hF₁.isLUB

/-- **Theorem 9.35.20 in Setting H, without the hypothesis `hlam`.** This is `T5SettingH.nsmul_dist_eq_hK0`, with `dist(t₁, h(K₀)) = λ₁` from `isLUB_hK0_of_independent`. -/
theorem nsmul_dist_eq_independent (S : SettingH k Γ Ω ν) (hF₁ : IsFrame ν B₂ N₂ t₁ lam₁)
    (hF₂ : IsFrame ν N₁ N₂ t₂ lam₂) (hN : N₁ ≤ N₂) (hNH : N₁ ≤ S.H) (ht₁ : t₁ ∈ N₁)
    (hCN : S.hK0 ≤ N₁) (hCB : S.hK0 ≤ B₂) (hT₁ : IsAPT ν S.hK0 S.hK0 t₁)
    (hH : IsLUB (valSet ν S.hK0 t₂) (lam₂ : WithTop ℝ))
    (hB₂ : ∀ y ∈ B₂, ∃ f ∈ coeffs (Subfield.closure ((S.hK0 : Set Ω) ∪ {t₂})), f ≠ 0 ∧
      f.eval y = 0)
    {h a e η : Ω} (hh : h ∈ S.hK0) (ha : a ∈ S.hK0) (he : e ∈ S.hK0)
    (hη : η ^ p = h + a * t₁ + e * t₁ ^ p) {δ₂ : ℝ}
    (hδ₂ : IsLUB (valSet ν N₁ η) (δ₂ : WithTop ℝ)) (hna : ∀ c ∈ N₁, ν (η - c) ≠ δ₂) :
    a ≠ 0 ∧ p • (δ₂ : WithTop ℝ) = ν a + lam₁ ∧ IsLUB (valSet ν N₂ η) (δ₂ : WithTop ℝ) :=
  nsmul_dist_eq_hK0 S hF₁ hN (S.K0_le_hK0.trans hCN) hNH ht₁ hCB
    (isLUB_hK0_of_independent S hF₁ hF₂ hCN hCB ht₁ hT₁ hH hB₂) hh ha he hη hδ₂ hna

/-- **Theorem 9.35.21 in Setting H, without the hypotheses `hlam₁` and `hlam₂`.** This is `T5SettingH.not_double_unattained_hK0`, with `dist(t₁, h(K₀)) = λ₁` from `isLUB_hK0_of_independent` and `dist(t₂, h(K₀)) = λ₂` from (H). -/
theorem not_double_unattained_independent (S : SettingH k Γ Ω ν)
    (hF₁ : IsFrame ν B₂ N₂ t₁ lam₁) (hF₂ : IsFrame ν N₁ N₂ t₂ lam₂) (hN₁ : N₁ ≤ N₂)
    (hB₂ : B₂ ≤ N₂) (hN₂H : N₂ ≤ S.H) (ht₁ : t₁ ∈ N₁) (ht₂ : t₂ ∈ B₂) (hCN : S.hK0 ≤ N₁)
    (hCB : S.hK0 ≤ B₂) (hT₁ : IsAPT ν S.hK0 S.hK0 t₁)
    (hH : IsLUB (valSet ν S.hK0 t₂) (lam₂ : WithTop ℝ))
    (hB₂alg : ∀ y ∈ B₂, ∃ f ∈ coeffs (Subfield.closure ((S.hK0 : Set Ω) ∪ {t₂})), f ≠ 0 ∧
      f.eval y = 0)
    {a b : Ω} (ha : a ∈ S.hK0) (hb : b ∈ S.hK0)
    {h e r c η₂ : Ω} (hh : h ∈ S.hK0) (he : e ∈ S.hK0) (hr : r ∈ B₂) (hc : c ∈ B₂)
    (hη₂ : η₂ ^ p = h + a * t₁ + e * t₁ ^ p)
    {h' e' r' c' η₁ : Ω} (hh' : h' ∈ S.hK0) (he' : e' ∈ S.hK0) (hr' : r' ∈ N₁)
    (hc' : c' ∈ N₁) (hη₁ : η₁ ^ p = h' + b * t₂ + e' * t₂ ^ p) {δ₁ δ₂ : ℝ}
    (hδ₂ : IsLUB (valSet ν N₁ η₂) (δ₂ : WithTop ℝ)) (hna₂ : ∀ c ∈ N₁, ν (η₂ - c) ≠ δ₂)
    (hδ₁ : IsLUB (valSet ν B₂ η₁) (δ₁ : WithTop ℝ)) (hna₁ : ∀ c ∈ B₂, ν (η₁ - c) ≠ δ₁)
    (hξ₂ : p • ((δ₂ : WithTop ℝ) + lam₂) ≤ ν (η₂ + (r + c * t₁ + b * t₁ ^ p)) + lam₂)
    (hξ₁ : p • ((δ₁ : WithTop ℝ) + lam₁) ≤ ν (η₁ + (r' + c' * t₂ + a * t₂ ^ p)) + lam₁) :
    False :=
  not_double_unattained_hK0 S hF₁ hF₂ hN₁ hB₂ (S.K0_le_hK0.trans hCN) (S.K0_le_hK0.trans hCB)
    (hN₁.trans hN₂H) (hB₂.trans hN₂H) ht₁ ht₂ hCN hCB
    (isLUB_hK0_of_independent S hF₁ hF₂ hCN hCB ht₁ hT₁ hH hB₂alg) hH ha hb hh he hr hc hη₂ hh' he'
    hr' hc' hη₁ hδ₂ hna₂ hδ₁ hna₁ hξ₂ hξ₁

/-- **Theorem 9.35.17 for the nine term family in Setting H.** Take the frames and the data of `not_double_unattained_independent`, and let `g = a₀ + a₁ t₂ + η₂ ^ p t₂ ^ p` in `F₂` and `g = a₀' + a₁' t₁ + η₁ ^ p t₁ ^ p` in `F₁`, with `a₁ = r + c t₁ + b t₁ ^ p` and `a₁' = r' + c' t₂ + a t₂ ^ p`. Let the residue field not grow on the elements algebraic over `N₁` or over `B₂` (`hres₂`, `hres₁`), let (Sm) hold in both frames, and let `[g]` be a defect class or trivial: each element of `[g]` of negative value has a value in `pΓ` (`hdef`). Then `F₁` and `F₂` are not both obstructed. If `δ₂` or `δ₁` is attained, Lemma 9.35.6 makes `[g]` ramified. Otherwise Theorem 9.35.21 applies. -/
theorem not_double_obstruction_settingH (S : SettingH k Γ Ω ν)
    (hF₁ : IsFrame ν B₂ N₂ t₁ lam₁) (hF₂ : IsFrame ν N₁ N₂ t₂ lam₂) (hN₁ : N₁ ≤ N₂)
    (hB₂ : B₂ ≤ N₂) (hN₂H : N₂ ≤ S.H) (ht₁ : t₁ ∈ N₁) (ht₂ : t₂ ∈ B₂) (hCN : S.hK0 ≤ N₁)
    (hCB : S.hK0 ≤ B₂) (hT₁ : IsAPT ν S.hK0 S.hK0 t₁)
    (hH : IsLUB (valSet ν S.hK0 t₂) (lam₂ : WithTop ℝ))
    (hB₂alg : ∀ y ∈ B₂, ∃ f ∈ coeffs (Subfield.closure ((S.hK0 : Set Ω) ∪ {t₂})), f ≠ 0 ∧
      f.eval y = 0)
    (hres₁ : ∀ y : Ω, (∃ f ∈ coeffs B₂, f ≠ 0 ∧ f.eval y = 0) → ν y = 0 →
      ∃ c ∈ B₂, 0 < ν (y - c))
    (hres₂ : ∀ y : Ω, (∃ f ∈ coeffs N₁, f ≠ 0 ∧ f.eval y = 0) → ν y = 0 →
      ∃ c ∈ N₁, 0 < ν (y - c))
    {a b : Ω} (ha : a ∈ S.hK0) (hb : b ∈ S.hK0)
    {h e r c η₂ : Ω} (hh : h ∈ S.hK0) (he : e ∈ S.hK0) (hr : r ∈ B₂) (hc : c ∈ B₂)
    (hη₂ : η₂ ^ p = h + a * t₁ + e * t₁ ^ p)
    {h' e' r' c' η₁ : Ω} (hh' : h' ∈ S.hK0) (he' : e' ∈ S.hK0) (hr' : r' ∈ N₁)
    (hc' : c' ∈ N₁) (hη₁ : η₁ ^ p = h' + b * t₂ + e' * t₂ ^ p)
    {g a₀ a₀' : Ω} (hg₂ : g = a₀ + (r + c * t₁ + b * t₁ ^ p) * t₂ + η₂ ^ p * t₂ ^ p)
    (hg₁ : g = a₀' + (r' + c' * t₂ + a * t₂ ^ p) * t₁ + η₁ ^ p * t₁ ^ p)
    (hdef : ∀ x ∈ asClass p N₂ g, ν x < 0 → IsNsmulValue ν p N₂ (ν x)) {δ₁ δ₂ : ℝ}
    (hδ₂ : IsLUB (valSet ν N₁ η₂) (δ₂ : WithTop ℝ)) (hδ₁ : IsLUB (valSet ν B₂ η₁) (δ₁ : WithTop ℝ))
    (hSm₂ : ∃ x ∈ asClass p N₂ a₀, p • ((δ₂ : WithTop ℝ) + ν t₂) < ν x)
    (hSm₁ : ∃ x ∈ asClass p N₂ a₀', p • ((δ₁ : WithTop ℝ) + ν t₁) < ν x)
    (hχ₂ : (p : ℝ) * (δ₂ + lam₂) < 0)
    (hξ₂ : p • ((δ₂ : WithTop ℝ) + lam₂) ≤ ν (η₂ + (r + c * t₁ + b * t₁ ^ p)) + lam₂)
    (hχ₁ : (p : ℝ) * (δ₁ + lam₁) < 0)
    (hξ₁ : p • ((δ₁ : WithTop ℝ) + lam₁) ≤ ν (η₁ + (r' + c' * t₂ + a * t₂ ^ p)) + lam₁) :
    False := by
  by_cases hat₂ : ∃ b₀ ∈ N₁, ν (η₂ - b₀) = δ₂
  · obtain ⟨b₀, hb₀, hat⟩ := hat₂
    obtain ⟨x, hx, hSm⟩ := hSm₂
    have hu : η₂ ^ p ∈ N₁ := by
      rw [hη₂]
      exact add_mem (add_mem (hCN hh) (mul_mem (hCN ha) ht₁)) (mul_mem (hCN he) (pow_mem ht₁ p))
    obtain ⟨y, hy, hneg, hnot⟩ := ramified_of_attained hF₂
      (exists_val_eq_of_le_H S (S.K0_le_hK0.trans hCN) hN₂H) hres₂ hg₂ hu hδ₂ hb₀ hat hχ₂ hξ₂ hx
      hSm
    exact hnot (hdef y hy hneg)
  by_cases hat₁ : ∃ b₀ ∈ B₂, ν (η₁ - b₀) = δ₁
  · obtain ⟨b₀, hb₀, hat⟩ := hat₁
    obtain ⟨x, hx, hSm⟩ := hSm₁
    have hu : η₁ ^ p ∈ B₂ := by
      rw [hη₁]
      exact add_mem (add_mem (hCB hh') (mul_mem (hCB hb) ht₂)) (mul_mem (hCB he') (pow_mem ht₂ p))
    obtain ⟨y, hy, hneg, hnot⟩ := ramified_of_attained hF₁
      (exists_val_eq_of_le_H S (S.K0_le_hK0.trans hCB) hN₂H) hres₁ hg₁ hu hδ₁ hb₀ hat hχ₁ hξ₁ hx
      hSm
    exact hnot (hdef y hy hneg)
  push Not at hat₂ hat₁
  exact not_double_unattained_independent S hF₁ hF₂ hN₁ hB₂ hN₂H ht₁ ht₂ hCN hCB hT₁ hH hB₂alg ha
    hb hh he hr hc hη₂ hh' he' hr' hc' hη₁ hδ₂ hat₂ hδ₁ hat₁ hξ₂ hξ₁

end SettingH

/-! ### Theorem 9.35.18 for the nine term family -/

section MeetsOrDominant

variable {Ω : Type*} [Field Ω]

/-- The conclusion of the case split in one frame `(B, L, W)`: `[g]` contains `F(W)` for some `F ∈ B[X]` with `M(F) = {1}`, or `[g]` meets `B`. With Lemma 9.26.10, part 2, the first case gives a t-coordinate of `L` over `B` in `[g]`. -/
def MeetsOrDominant (ν : AddValuation Ω (WithTop ℝ)) (p : ℕ) (B L : Subfield Ω) (W : Ω)
    (lam : ℝ) (g : Ω) : Prop :=
  (∃ F ∈ coeffs B, F.eval W ∈ asClass p L g ∧ dominantSet ν lam W F = {1}) ∨
    ∃ b ∈ B, b ∈ asClass p L g

variable {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]
  {B L : Subfield Ω} {W : Ω} {lam : ℝ}

/-- **The case split of Theorem 9.35.18 in one frame, for `g`.** This is `dominant_or_meets` for `g = a₀ + a₁ W + η ^ p W ^ p`. -/
theorem meetsOrDominant_of_not_obstructed (hF : IsFrame ν B L W lam) {g a₀ a₁ η : Ω} {δ : ℝ}
    (hg : g = a₀ + a₁ * W + η ^ p * W ^ p) (hA : a₀ ∈ B) (hv : a₁ ∈ B) (hu : η ^ p ∈ B)
    (hδ : IsLUB (valSet ν B η) (δ : WithTop ℝ)) (hlam : ∃ m ∈ B, ν m = lam)
    (hres : ∀ y : Ω, (∃ f ∈ coeffs B, f ≠ 0 ∧ f.eval y = 0) → ν y = 0 → ∃ c ∈ B, 0 < ν (y - c))
    (hhens : ∀ x ∈ L, 0 < ν x → ∃ y ∈ L, y ^ p - y = x)
    (hnobs : ¬ ((p : ℝ) * (δ + lam) < 0 ∧ p • ((δ : WithTop ℝ) + lam) ≤ ν (η + a₁) + lam)) :
    MeetsOrDominant ν p B L W lam g := by
  have hg' : (fPoly p a₀ a₁ η).eval W = g := by rw [eval_fPoly, hg]
  rcases dominant_or_meets hF hA hv hu hδ hlam hres hhens hnobs with
    ⟨b, hb, hmem, hdom, -⟩ | ⟨b, hb, hmem⟩
  · refine Or.inl ⟨_, fPoly_mem_coeffs hA (add_mem hv hb) ?_, hg' ▸ hmem, hdom⟩
    rw [sub_pow_char]
    exact sub_mem hu (pow_mem hb p)
  · exact Or.inr ⟨b, hb, hg' ▸ hmem⟩

end MeetsOrDominant

section SettingHSplit

variable {k : Type*} [Field k] {p : ℕ} [CharP k p] [hp : Fact p.Prime] [IsAlgClosed k]
  {Γ : AddSubgroup ℝ} {Ω : Type*} [Field Ω] [CharP Ω p] [IsAlgClosed Ω]
  {ν : AddValuation Ω (WithTop ℝ)} {B₂ N₁ N₂ : Subfield Ω} {t₁ t₂ : Ω} {lam₁ lam₂ : ℝ}

/-- **Theorem 9.35.18 for the nine term family in Setting H (the frame part).** Take the data of `not_double_obstruction_settingH`, with all coefficients in `h(K₀)`, `a₀ ∈ N₁` and `a₀' ∈ B₂`. Let `λ₁` be a value of `B₂` and `λ₂` a value of `N₁`, and let each element of `N₂` of positive value lie in `℘(N₂)`. Then in `F₂` or in `F₁`, `[g]` contains `F(W)` with `M(F) = {1}`, or `[g]` meets the base of the frame. The step from this to a t-coordinate (Lemma 9.26.10, part 2) and to Theorem 9.28.27 is not in Lean. -/
theorem meetsOrDominant_settingH (S : SettingH k Γ Ω ν)
    (hF₁ : IsFrame ν B₂ N₂ t₁ lam₁) (hF₂ : IsFrame ν N₁ N₂ t₂ lam₂) (hN₁ : N₁ ≤ N₂)
    (hB₂ : B₂ ≤ N₂) (hN₂H : N₂ ≤ S.H) (ht₁ : t₁ ∈ N₁) (ht₂ : t₂ ∈ B₂) (hCN : S.hK0 ≤ N₁)
    (hCB : S.hK0 ≤ B₂) (hT₁ : IsAPT ν S.hK0 S.hK0 t₁)
    (hH : IsLUB (valSet ν S.hK0 t₂) (lam₂ : WithTop ℝ))
    (hB₂alg : ∀ y ∈ B₂, ∃ f ∈ coeffs (Subfield.closure ((S.hK0 : Set Ω) ∪ {t₂})), f ≠ 0 ∧
      f.eval y = 0)
    (hres₁ : ∀ y : Ω, (∃ f ∈ coeffs B₂, f ≠ 0 ∧ f.eval y = 0) → ν y = 0 →
      ∃ c ∈ B₂, 0 < ν (y - c))
    (hres₂ : ∀ y : Ω, (∃ f ∈ coeffs N₁, f ≠ 0 ∧ f.eval y = 0) → ν y = 0 →
      ∃ c ∈ N₁, 0 < ν (y - c))
    (hlam₁ : ∃ m ∈ B₂, ν m = lam₁) (hlam₂ : ∃ m ∈ N₁, ν m = lam₂)
    (hhens : ∀ x ∈ N₂, 0 < ν x → ∃ y ∈ N₂, y ^ p - y = x)
    {a b : Ω} (ha : a ∈ S.hK0) (hb : b ∈ S.hK0)
    {h e r c η₂ : Ω} (hh : h ∈ S.hK0) (he : e ∈ S.hK0) (hr : r ∈ S.hK0) (hc : c ∈ S.hK0)
    (hη₂ : η₂ ^ p = h + a * t₁ + e * t₁ ^ p)
    {h' e' r' c' η₁ : Ω} (hh' : h' ∈ S.hK0) (he' : e' ∈ S.hK0) (hr' : r' ∈ S.hK0)
    (hc' : c' ∈ S.hK0) (hη₁ : η₁ ^ p = h' + b * t₂ + e' * t₂ ^ p)
    {g a₀ a₀' : Ω} (ha₀ : a₀ ∈ N₁) (ha₀' : a₀' ∈ B₂)
    (hg₂ : g = a₀ + (r + c * t₁ + b * t₁ ^ p) * t₂ + η₂ ^ p * t₂ ^ p)
    (hg₁ : g = a₀' + (r' + c' * t₂ + a * t₂ ^ p) * t₁ + η₁ ^ p * t₁ ^ p)
    (hdef : ∀ x ∈ asClass p N₂ g, ν x < 0 → IsNsmulValue ν p N₂ (ν x)) {δ₁ δ₂ : ℝ}
    (hδ₂ : IsLUB (valSet ν N₁ η₂) (δ₂ : WithTop ℝ)) (hδ₁ : IsLUB (valSet ν B₂ η₁) (δ₁ : WithTop ℝ))
    (hSm₂ : ∃ x ∈ asClass p N₂ a₀, p • ((δ₂ : WithTop ℝ) + ν t₂) < ν x)
    (hSm₁ : ∃ x ∈ asClass p N₂ a₀', p • ((δ₁ : WithTop ℝ) + ν t₁) < ν x) :
    MeetsOrDominant ν p N₁ N₂ t₂ lam₂ g ∨ MeetsOrDominant ν p B₂ N₂ t₁ lam₁ g := by
  have hu₂ : η₂ ^ p ∈ N₁ := by
    rw [hη₂]
    exact add_mem (add_mem (hCN hh) (mul_mem (hCN ha) ht₁)) (mul_mem (hCN he) (pow_mem ht₁ p))
  have hu₁ : η₁ ^ p ∈ B₂ := by
    rw [hη₁]
    exact add_mem (add_mem (hCB hh') (mul_mem (hCB hb) ht₂)) (mul_mem (hCB he') (pow_mem ht₂ p))
  have hv₂ : r + c * t₁ + b * t₁ ^ p ∈ N₁ :=
    add_mem (add_mem (hCN hr) (mul_mem (hCN hc) ht₁)) (mul_mem (hCN hb) (pow_mem ht₁ p))
  have hv₁ : r' + c' * t₂ + a * t₂ ^ p ∈ B₂ :=
    add_mem (add_mem (hCB hr') (mul_mem (hCB hc') ht₂)) (mul_mem (hCB ha) (pow_mem ht₂ p))
  by_cases h₂ : (p : ℝ) * (δ₂ + lam₂) < 0 ∧
      p • ((δ₂ : WithTop ℝ) + lam₂) ≤ ν (η₂ + (r + c * t₁ + b * t₁ ^ p)) + lam₂
  · by_cases h₁ : (p : ℝ) * (δ₁ + lam₁) < 0 ∧
        p • ((δ₁ : WithTop ℝ) + lam₁) ≤ ν (η₁ + (r' + c' * t₂ + a * t₂ ^ p)) + lam₁
    · exact (not_double_obstruction_settingH S hF₁ hF₂ hN₁ hB₂ hN₂H ht₁ ht₂ hCN hCB hT₁ hH
        hB₂alg hres₁ hres₂ ha hb hh he (hCB hr) (hCB hc) hη₂ hh' he' (hCN hr') (hCN hc') hη₁ hg₂
        hg₁ hdef hδ₂ hδ₁ hSm₂ hSm₁ h₂.1 h₂.2 h₁.1 h₁.2).elim
    · exact Or.inr (meetsOrDominant_of_not_obstructed hF₁ hg₁ ha₀' hv₁ hu₁ hδ₁ hlam₁ hres₁
        hhens h₁)
  · exact Or.inl (meetsOrDominant_of_not_obstructed hF₂ hg₂ ha₀ hv₂ hu₂ hδ₂ hlam₂ hres₂ hhens h₂)

end SettingHSplit

/-! ### Lemma 9.35.19, parts 1 and 6 -/

section Part1

variable {k : Type*} [Field k] {Γ : AddSubgroup ℝ} {Ω : Type*} [Field Ω]
  {ν : AddValuation Ω (WithTop ℝ)}

/-- **The algebraic maximality of `h(K₀)` in `H`, as a proposition.** Each element of `H` that is algebraic over `K₀` lies in `h(K₀)`. The handbook gets it from (M1) of Section 3.55 (Lemma 9.35.19, part 1). This is a definition of a proposition, not an axiom. -/
def HK0AlgMaximal (S : SettingH k Γ Ω ν) : Prop :=
  ∀ y ∈ S.H, (∃ f ∈ coeffs S.K0, f ≠ 0 ∧ f.eval y = 0) → y ∈ S.hK0

/-- **The transcendence degree step of Lemma 9.35.19, part 1, as a proposition.** Each element of `N₁ ⊓ B₂` is algebraic over `K₀`. The handbook gets it from the transcendence degree `2` of `K₀(t₁, t₂)` over `K₀`. This is a definition of a proposition, not an axiom. -/
def InterAlgOverK0 (S : SettingH k Γ Ω ν) (N₁ B₂ : Subfield Ω) : Prop :=
  ∀ y ∈ N₁ ⊓ B₂, ∃ f ∈ coeffs S.K0, f ≠ 0 ∧ f.eval y = 0

/-- **Lemma 9.35.19, part 1 (`N₁ ∩ B₂ = h(K₀)`), from its two open steps.** -/
theorem inf_eq_hK0 (S : SettingH k Γ Ω ν) {N₁ B₂ : Subfield Ω} (hmax : HK0AlgMaximal S)
    (htr : InterAlgOverK0 S N₁ B₂) (hN₁H : N₁ ≤ S.H) (hCN : S.hK0 ≤ N₁) (hCB : S.hK0 ≤ B₂) :
    N₁ ⊓ B₂ = S.hK0 :=
  le_antisymm (fun y hy => hmax y (hN₁H hy.1) (htr y hy)) (le_inf hCN hCB)

end Part1

section Part6

variable {Ω : Type*} [Field Ω]

/-- The nine term element `∑ c_{ij} t₁ ^ i t₂ ^ j` with `i, j ∈ {0, 1, p}`, indexed by `Fin 3`. -/
def nineTerm (p : ℕ) (c : Fin 3 → Fin 3 → Ω) (t₁ t₂ : Ω) : Ω :=
  ∑ i, ∑ j, c i j * t₁ ^ (![0, 1, p] i) * t₂ ^ (![0, 1, p] j)

theorem nineTerm_eq_t₂ (p : ℕ) (c : Fin 3 → Fin 3 → Ω) (t₁ t₂ : Ω) :
    nineTerm p c t₁ t₂ = (c 0 0 + c 1 0 * t₁ + c 2 0 * t₁ ^ p) +
      (c 0 1 + c 1 1 * t₁ + c 2 1 * t₁ ^ p) * t₂ + (c 0 2 + c 1 2 * t₁ + c 2 2 * t₁ ^ p) * t₂ ^ p := by
  simp only [nineTerm, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, pow_zero, pow_one]
  ring

theorem nineTerm_eq_t₁ (p : ℕ) (c : Fin 3 → Fin 3 → Ω) (t₁ t₂ : Ω) :
    nineTerm p c t₁ t₂ = (c 0 0 + c 0 1 * t₂ + c 0 2 * t₂ ^ p) +
      (c 1 0 + c 1 1 * t₂ + c 1 2 * t₂ ^ p) * t₁ + (c 2 0 + c 2 1 * t₂ + c 2 2 * t₂ ^ p) * t₁ ^ p := by
  rw [nineTerm_eq_t₂]
  ring

/-- **Lemma 9.35.19, part 6, the easy direction.** An element of the nine term family with coefficients in `A ≤ N₁ ⊓ B₂` has the form `a₀ + a₁ t₂ + u t₂ ^ p` with `a₀, a₁, u ∈ N₁` and the form `a₀' + a₁' t₁ + u' t₁ ^ p` with `a₀', a₁', u' ∈ B₂`. -/
theorem nineTerm_forms {p : ℕ} {A N₁ B₂ : Subfield Ω} {t₁ t₂ : Ω} (hAN : A ≤ N₁) (hAB : A ≤ B₂)
    (ht₁ : t₁ ∈ N₁) (ht₂ : t₂ ∈ B₂) {c : Fin 3 → Fin 3 → Ω} (hc : ∀ i j, c i j ∈ A) :
    (∃ a₀ ∈ N₁, ∃ a₁ ∈ N₁, ∃ u ∈ N₁, nineTerm p c t₁ t₂ = a₀ + a₁ * t₂ + u * t₂ ^ p) ∧
      ∃ a₀ ∈ B₂, ∃ a₁ ∈ B₂, ∃ u ∈ B₂, nineTerm p c t₁ t₂ = a₀ + a₁ * t₁ + u * t₁ ^ p := by
  have hN : ∀ j, c 0 j + c 1 j * t₁ + c 2 j * t₁ ^ p ∈ N₁ := fun j =>
    add_mem (add_mem (hAN (hc 0 j)) (mul_mem (hAN (hc 1 j)) ht₁))
      (mul_mem (hAN (hc 2 j)) (pow_mem ht₁ p))
  have hB : ∀ i, c i 0 + c i 1 * t₂ + c i 2 * t₂ ^ p ∈ B₂ := fun i =>
    add_mem (add_mem (hAB (hc i 0)) (mul_mem (hAB (hc i 1)) ht₂))
      (mul_mem (hAB (hc i 2)) (pow_mem ht₂ p))
  exact ⟨⟨_, hN 0, _, hN 1, _, hN 2, nineTerm_eq_t₂ p c t₁ t₂⟩,
    ⟨_, hB 0, _, hB 1, _, hB 2, nineTerm_eq_t₁ p c t₁ t₂⟩⟩

/-- If `x` is transcendental over `N` and `p ≥ 2`, then `a + b x + d x ^ p = 0` with `a, b, d ∈ N` forces `a = b = d = 0`. -/
theorem eq_zero_of_transcendental {p : ℕ} (hp2 : 2 ≤ p) {N : Subfield Ω} {x : Ω}
    (hx : ¬ ∃ f ∈ coeffs N, f ≠ 0 ∧ f.eval x = 0) {a b d : Ω} (ha : a ∈ N) (hb : b ∈ N)
    (hd : d ∈ N) (h : a + b * x + d * x ^ p = 0) : a = 0 ∧ b = 0 ∧ d = 0 := by
  set f : Polynomial Ω := C a + C b * X + C d * X ^ p with hf
  have hfN : f ∈ coeffs N :=
    add_mem (add_mem (C_mem_coeffs ha) (mul_mem (C_mem_coeffs hb) (X_mem_coeffs N)))
      (mul_mem (C_mem_coeffs hd) (pow_mem (X_mem_coeffs N) p))
  have hf0 : f = 0 := by
    by_contra hne
    exact hx ⟨f, hfN, hne, by rw [hf]; simpa using h⟩
  have hp0 : p ≠ 0 := by omega
  have hp1 : p ≠ 1 := by omega
  have h0 := congrArg (fun q => coeff q 0) hf0
  have h1 := congrArg (fun q => coeff q 1) hf0
  have h2 := congrArg (fun q => coeff q p) hf0
  simp [hf, coeff_X, coeff_X_pow, coeff_C, hp0, Ne.symm hp0, Ne.symm hp1] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- **Lemma 9.35.19, part 6, the uniqueness.** Let `t₁ ∈ N₁` be transcendental over `A`, and `t₂` transcendental over `N₁ ≥ A`. Then the coefficients of a nine term element are unique. -/
theorem nineTerm_injective {p : ℕ} (hp2 : 2 ≤ p) {A N₁ : Subfield Ω} {t₁ t₂ : Ω} (hAN : A ≤ N₁)
    (ht₁ : t₁ ∈ N₁) (hT₁ : ¬ ∃ f ∈ coeffs A, f ≠ 0 ∧ f.eval t₁ = 0)
    (hT₂ : ¬ ∃ f ∈ coeffs N₁, f ≠ 0 ∧ f.eval t₂ = 0) {c c' : Fin 3 → Fin 3 → Ω}
    (hc : ∀ i j, c i j ∈ A) (hc' : ∀ i j, c' i j ∈ A)
    (h : nineTerm p c t₁ t₂ = nineTerm p c' t₁ t₂) : c = c' := by
  have hd : ∀ i j, c i j - c' i j ∈ A := fun i j => sub_mem (hc i j) (hc' i j)
  have hN : ∀ j, (c 0 j - c' 0 j) + (c 1 j - c' 1 j) * t₁ + (c 2 j - c' 2 j) * t₁ ^ p ∈ N₁ :=
    fun j => add_mem (add_mem (hAN (hd 0 j)) (mul_mem (hAN (hd 1 j)) ht₁))
      (mul_mem (hAN (hd 2 j)) (pow_mem ht₁ p))
  have h0 : nineTerm p c t₁ t₂ - nineTerm p c' t₁ t₂ = 0 := sub_eq_zero.2 h
  rw [nineTerm_eq_t₂, nineTerm_eq_t₂] at h0
  obtain ⟨e0, e1, e2⟩ := eq_zero_of_transcendental hp2 hT₂ (hN 0) (hN 1) (hN 2)
    (by rw [← h0]; ring)
  have hrow : ∀ j, (c 0 j - c' 0 j) + (c 1 j - c' 1 j) * t₁ + (c 2 j - c' 2 j) * t₁ ^ p = 0 → ∀ i, c i j = c' i j := by
    intro j hj i
    obtain ⟨f0, f1, f2⟩ := eq_zero_of_transcendental hp2 hT₁ (hd 0 j) (hd 1 j) (hd 2 j) hj
    fin_cases i
    · exact sub_eq_zero.1 f0
    · exact sub_eq_zero.1 f1
    · exact sub_eq_zero.1 f2
  ext i j
  fin_cases j
  · exact hrow 0 e0 i
  · exact hrow 1 e1 i
  · exact hrow 2 e2 i

/-- **The converse of Lemma 9.35.19, part 6, as a proposition.** If an element has the form `a₀ + a₁ t₂ + u t₂ ^ p` with `a₀, a₁, u ∈ N₁` and the form `a₀' + a₁' t₁ + u' t₁ ^ p` with `a₀', a₁', u' ∈ B₂`, then it lies in the nine term family with coefficients in `A`. The handbook proves it from the linear disjointness of `N₁` and `B₂` over `A = h(K₀)` (Lang, Algebra, Chapter VIII, Theorem 4.12) and part 1. This is a definition of a proposition, not an axiom. `Singularity.T5RegularDisjoint.nineTermConverse_of_algClosed` proves it when `A` is algebraically closed in `N₁` and each element of `B₂` is separable over `A(t₂)`. -/
def NineTermConverse (p : ℕ) (A N₁ B₂ : Subfield Ω) (t₁ t₂ : Ω) : Prop :=
  ∀ a₀ ∈ N₁, ∀ a₁ ∈ N₁, ∀ u ∈ N₁, ∀ a₀' ∈ B₂, ∀ a₁' ∈ B₂, ∀ u' ∈ B₂,
    a₀ + a₁ * t₂ + u * t₂ ^ p = a₀' + a₁' * t₁ + u' * t₁ ^ p →
      ∃ c : Fin 3 → Fin 3 → Ω, (∀ i j, c i j ∈ A) ∧ a₀ + a₁ * t₂ + u * t₂ ^ p = nineTerm p c t₁ t₂

/-- **Lemma 9.35.19, part 6, from `NineTermConverse`.** An element `g` has both forms if and only if it lies in the nine term family with coefficients in `A`. -/
theorem bothForms_iff {p : ℕ} {A N₁ B₂ : Subfield Ω} {t₁ t₂ : Ω} (hAN : A ≤ N₁) (hAB : A ≤ B₂)
    (ht₁ : t₁ ∈ N₁) (ht₂ : t₂ ∈ B₂) (hconv : NineTermConverse p A N₁ B₂ t₁ t₂) (g : Ω) :
    ((∃ a₀ ∈ N₁, ∃ a₁ ∈ N₁, ∃ u ∈ N₁, g = a₀ + a₁ * t₂ + u * t₂ ^ p) ∧
      ∃ a₀ ∈ B₂, ∃ a₁ ∈ B₂, ∃ u ∈ B₂, g = a₀ + a₁ * t₁ + u * t₁ ^ p) ↔
    ∃ c : Fin 3 → Fin 3 → Ω, (∀ i j, c i j ∈ A) ∧ g = nineTerm p c t₁ t₂ := by
  constructor
  · rintro ⟨⟨a₀, ha₀, a₁, ha₁, u, hu, rfl⟩, ⟨a₀', ha₀', a₁', ha₁', u', hu', hg⟩⟩
    exact hconv a₀ ha₀ a₁ ha₁ u hu a₀' ha₀' a₁' ha₁' u' hu' hg
  · rintro ⟨c, hc, rfl⟩
    exact nineTerm_forms hAN hAB ht₁ ht₂ hc

end Part6

end T5SettingHAttained

end Singularity
