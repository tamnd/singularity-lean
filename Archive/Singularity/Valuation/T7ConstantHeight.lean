/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7RigidDegreeEight
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Constant heights along bounded arcs (Target T7)

This module is part of the work on Target T7 (issue #685), Level 7, box B7, case D. It formalizes the combinatorial and algebraic core of Section 11.55 of Volume 9 of the handbook, "Constant heights along bounded arcs". The section proves that no infinite formal toric process along a bounded arc keeps a constant height `h ≥ 2`, for each prime `p`. It works with a Hahn field, admissible series, a bounded arc `ψ` with the bound `Λ` and formal toric processes. These objects are not in Lean. So this module proves the parts of the proofs that do not need them: the base `p` digits and the theorem of Lucas, the choice of a level, Taylor's formula for the rows with Hasse derivatives, the contraction of the sets of exponents, the identity (E) and the Frobenius identities in a commutative ring of characteristic `p`, and the inequalities between the values as statements on real numbers. It uses the classes `cls ρ`, the monomials `x ^ ρ` (`xc`) and the results of `T7RigidShape` (Section 11.47), `T7RigidDegreeFour` (Section 11.50) and `T7RigidDegreeEight` (Section 11.52).

## Main results

* `dig`, `DigitLE`, `DigitLT`, `digitLE_iff`, `le_of_digitLE`, `eq_of_forall_dig_eq`, `dig_add_pow`, `not_dvd_of_digitLE` and `eq_or_eq_of_digitLE_add_pow` (the digits of the setting): the order `l ≼ l'` on the base `p` digits and its three facts.
* `not_dvd_choose_iff_digitLE`, `choose_cast_ne_zero` and `choose_cast_eq_zero` (the theorem of Lucas, as the setting uses it): `C(l', l) ≢ 0 (mod p)` if and only if `l ≼ l'`.
* `upSet`, `CondOne`, `CondTwo`, `IsLevel`, `chosenLevel`, `isLevel_chosenLevel`, `exists_level` and `not_isLevel_of_eq_one` (Lemma 11.55.3): for `h ≥ 2` and `Z ⊆ {1, …, h}` with `h ∈ Z` there is a level `l < h` with the properties (C1) and (C2), and for `h = 1` there is none.
* `eval_add_eq_sum_hasseDeriv`, `hasseDeriv_eval_add`, `hasseDeriv_eval_add_filter`, `row`, `projL` and `row_eval_add` (Lemma 11.55.4): Taylor's formula `H_l(φ + η) = ∑_{l' ⪰ l} C(l', l) π_l(H_{l'}(φ) η ^ {l' - l})` in a commutative ring of characteristic `p`, for a projection `π` that is linear over the `p`-th powers.
* `wordVec`, `wordVec_bounds`, `wordVec_append_singleton`, `compSupp`, `wordSupp`, `wordSupp_append_singleton`, `step_word`, `abs_le_of_word_step`, `finite_of_contraction_words` and `not_injective_of_contraction_words` (Lemma 11.55.1 and Exercise 4): the words, the exponents of `ψ_u`, and the contraction of supports for words of any length, for each prime `p`.
* `tauCls`, `kappaCls`, `smul_kappaCls`, `weight_kappaCls`, `mul_sum_frob`, `mul_frob_pow`, `bound_A_step`, `bound_word_one_step` and `bound_word_step` (Lemma 11.55.2 and the identity (E)): the formula (E), the classes of a product with a `p`-th power, and the passage of the bounds from the level `s + 1` to the level `s`.
* `eventually_const_of_antitone`, `heights_eventually_one_iff`, `step_two`, `deep_bound_le`, `exists_deep_index_le`, `step_three`, `step_four_low`, `step_four_high`, `step_seven_high`, `step_seven_low`, `step_seven_eq`, `step_seven_not_lt`, `step_six_inj`, `step_nine_values`, `step_ten_dvd`, `step_ten_choose`, `step_ten_values`, `step_ten_pow` and `step_ten_word` (the bookkeeping of Theorem 11.55.5): the steps that do not need the Hahn field.
* `example8_card`, `example8_group_seven`, `example8_group_five`, `example8_group_three`, `example8_group_six` and `example8_group_powers` (Example 11.55.8): the `128` sets `Z` for `h = 8` and the five groups of levels, by `decide +kernel`.
* `exercise1_two`, `exercise1_three`, `exercise2_levels`, `exercise2_six`, `exercise3_levels` and `exercise5_cube` (Exercises 1, 2, 3 and 5), and `not_isLevel_of_eq_one` (Exercise 6).

No hypothesis is a claim of the handbook. The facts on the supports of Hahn series and on the values are hypotheses of the lemmas, and each docstring says which step of the handbook gives them.

## What is not proved

* The Hahn field, the admissible series, the projections `e_ρ` and `π` as maps on series, the components `φ_σ` of a series and the formal toric processes with their leading lines and heights are not in Lean. So Lemmas 11.55.1 and 11.55.2 are in Lean as the contraction of the sets of exponents, the identities of the proof and the bounds, and Lemma 11.55.4 is in Lean for an abstract projection `π` in a commutative ring of characteristic `p`. The bound on the values in Lemma 11.55.4 is not in Lean.
* Theorem 11.55.5 is in Lean at the level of its steps only. The facts on the rows `X_l ^ (j)` and `V_l` (their values and initial terms) are hypotheses of the step lemmas.
* Proposition 11.55.6 and Corollary 11.55.7 need the processes, Theorem 11.45.4 and the Hahn field, and they are not in Lean.
* The claims of Example 11.55.9 and of Exercise 5 on the leading lines and on the pairs that stop are not in Lean. Only the identity `(ζ - c) ^ 3 = ζ ^ 3 - c ^ 3` of Exercise 5 is.
* Problem 11.55.10 is not in this module.

## References

* The handbook, Volume 9, Section 11.55 (Lemmas 11.55.1 to 11.55.4, Theorem 11.55.5, Example 11.55.8, Exercises 1 to 6), and Sections 11.45, 11.47, 11.50 and 11.52.
-/

open Finset

namespace Singularity

namespace T7ConstantHeight

open T7RigidShape T7RigidDegreeEight Filter Topology

/-! ### Base `p` digits -/

section Digits

variable {p : ℕ}

/-- The digit of `n` at the place `a` in base `p`. -/
def dig (p n a : ℕ) : ℕ :=
  n / p ^ a % p

theorem dig_zero (p n : ℕ) : dig p n 0 = n % p := by
  simp [dig]

theorem dig_succ (p n a : ℕ) : dig p n (a + 1) = dig p (n / p) a := by
  rw [dig, dig, pow_succ', ← Nat.div_div_eq_div_mul]

theorem dig_lt (hp : 0 < p) (n a : ℕ) : dig p n a < p :=
  Nat.mod_lt _ hp

theorem dig_zero_left (p a : ℕ) : dig p 0 a = 0 := by
  simp [dig]

theorem dig_eq_zero_of_lt {n a : ℕ} (h : n < p ^ a) : dig p n a = 0 := by
  simp [dig, Nat.div_eq_of_lt h]

theorem dig_eq_zero_of_le (hp : 2 ≤ p) {n a : ℕ} (h : n < a) : dig p n a = 0 :=
  dig_eq_zero_of_lt (h.trans (Nat.lt_pow_self (by omega)))

/-- **The order of the digits** (Volume 9, Section 11.55, the setting, of the handbook). `l ≼ l'`
if each base `p` digit of `l` is at most the digit of `l'` at the same place. The places `a > l`
carry the digit `0` of `l`, so the definition checks only the places `a ≤ l`
(`digitLE_iff`). -/
def DigitLE (p l l' : ℕ) : Prop :=
  ∀ a ∈ Finset.range (l + 1), dig p l a ≤ dig p l' a

instance (p l l' : ℕ) : Decidable (DigitLE p l l') :=
  inferInstanceAs (Decidable (∀ a ∈ Finset.range (l + 1), dig p l a ≤ dig p l' a))

/-- `l ≺ l'`: `l ≼ l'` and `l ≠ l'`. -/
def DigitLT (p l l' : ℕ) : Prop :=
  DigitLE p l l' ∧ l ≠ l'

instance (p l l' : ℕ) : Decidable (DigitLT p l l') :=
  inferInstanceAs (Decidable (DigitLE p l l' ∧ l ≠ l'))

theorem digitLE_iff (hp : 2 ≤ p) {l l' : ℕ} : DigitLE p l l' ↔ ∀ a, dig p l a ≤ dig p l' a := by
  refine ⟨fun h a => ?_, fun h a _ => h a⟩
  by_cases ha : a < l + 1
  · exact h a (Finset.mem_range.2 ha)
  · rw [dig_eq_zero_of_le hp (by omega)]
    exact Nat.zero_le _

theorem digitLE_iff_mod_div (hp : 2 ≤ p) {l l' : ℕ} :
    DigitLE p l l' ↔ l % p ≤ l' % p ∧ DigitLE p (l / p) (l' / p) := by
  rw [digitLE_iff hp, digitLE_iff hp]
  constructor
  · intro h
    refine ⟨?_, fun a => ?_⟩
    · simpa [dig_zero] using h 0
    · simpa [dig_succ] using h (a + 1)
  · rintro ⟨h0, h⟩ a
    cases a with
    | zero => simpa [dig_zero] using h0
    | succ a => simpa [dig_succ] using h a

theorem digitLE_refl (p l : ℕ) : DigitLE p l l := fun _ _ => le_rfl

theorem digitLE_zero_left (p l : ℕ) : DigitLE p 0 l := fun a _ => by
  rw [dig_zero_left]
  exact Nat.zero_le _

theorem DigitLE.trans (hp : 2 ≤ p) {l l' l'' : ℕ} (h₁ : DigitLE p l l') (h₂ : DigitLE p l' l'') :
    DigitLE p l l'' := by
  rw [digitLE_iff hp] at h₁ h₂ ⊢
  exact fun a => (h₁ a).trans (h₂ a)

/-- **The digits determine the number** (Volume 9, Section 11.55, the setting, of the
handbook). -/
theorem eq_of_forall_dig_eq (hp : 2 ≤ p) {n m : ℕ} (h : ∀ a, dig p n a = dig p m a) : n = m := by
  have key : ∀ N : ℕ, ∀ n m : ℕ, n < p ^ N → m < p ^ N → (∀ a, dig p n a = dig p m a) → n = m := by
    intro N
    induction N with
    | zero =>
      intro n m hn hm _
      simp only [pow_zero, Nat.lt_one_iff] at hn hm
      rw [hn, hm]
    | succ N ih =>
      intro n m hn hm h
      have hp0 : 0 < p := by omega
      have h1 : n / p = m / p := ih _ _ (Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← pow_succ]))
        (Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← pow_succ])) fun a => by
          rw [← dig_succ, ← dig_succ]
          exact h (a + 1)
      have h0 : n % p = m % p := by simpa [dig_zero] using h 0
      rw [← Nat.mod_add_div n p, ← Nat.mod_add_div m p, h0, h1]
  exact key (n + m + 1) n m (lt_of_lt_of_le (by omega) (Nat.lt_pow_self (by omega)).le)
    (lt_of_lt_of_le (by omega) (Nat.lt_pow_self (by omega)).le) h

/-- **`l ≼ l'` implies `l ≤ l'`** (Volume 9, Section 11.55, the setting, of the handbook). -/
theorem le_of_digitLE (hp : 2 ≤ p) {l l' : ℕ} (h : DigitLE p l l') : l ≤ l' := by
  have key : ∀ N : ℕ, ∀ l l' : ℕ, l < p ^ N → DigitLE p l l' → l ≤ l' := by
    intro N
    induction N with
    | zero =>
      intro l l' hl _
      simp only [pow_zero, Nat.lt_one_iff] at hl
      omega
    | succ N ih =>
      intro l l' hl h
      rw [digitLE_iff_mod_div hp] at h
      have h1 := ih _ _ (Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← pow_succ])) h.2
      rw [← Nat.mod_add_div l p, ← Nat.mod_add_div l' p]
      have := Nat.mul_le_mul_left p h1
      omega
  exact key l l l' (Nat.lt_pow_self (by omega)) h

theorem DigitLE.antisymm (hp : 2 ≤ p) {l l' : ℕ} (h₁ : DigitLE p l l') (h₂ : DigitLE p l' l) :
    l = l' :=
  le_antisymm (le_of_digitLE hp h₁) (le_of_digitLE hp h₂)

theorem lt_of_digitLT (hp : 2 ≤ p) {l l' : ℕ} (h : DigitLT p l l') : l < l' :=
  lt_of_le_of_ne (le_of_digitLE hp h.1) h.2

/-- **The digits of `l + p ^ b`** (Volume 9, Section 11.55, the setting, of the handbook). If the
digit of `l` at the place `b` is at most `p - 2`, then `l + p ^ b` differs from `l` only at the
place `b`, by `1`. -/
theorem dig_add_pow (hp : 2 ≤ p) {l b : ℕ} (hb : dig p l b + 1 < p) (a : ℕ) :
    dig p (l + p ^ b) a = dig p l a + if a = b then 1 else 0 := by
  have hp0 : 0 < p := by omega
  induction b generalizing l a with
  | zero =>
    rw [dig_zero] at hb
    have e : l + p ^ 0 = (l % p + 1) + p * (l / p) := by
      rw [pow_zero]
      have := Nat.mod_add_div l p
      omega
    cases a with
    | zero =>
      rw [dig_zero, dig_zero, e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
      simp
    | succ a =>
      rw [dig_succ, dig_succ, e, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt hb]
      simp
  | succ b ih =>
    rw [dig_succ] at hb
    have e : l + p ^ (b + 1) = l % p + p * (l / p + p ^ b) := by
      rw [pow_succ']
      have := Nat.mod_add_div l p
      rw [mul_add]
      omega
    cases a with
    | zero =>
      rw [dig_zero, dig_zero, e, Nat.add_mul_mod_self_left, Nat.mod_mod]
      simp
    | succ a =>
      rw [dig_succ, dig_succ, e, Nat.add_mul_div_left _ _ hp0,
        Nat.div_eq_of_lt (Nat.mod_lt _ hp0), zero_add, ih hb a]
      simp

theorem digitLE_add_pow (hp : 2 ≤ p) {l b : ℕ} (hb : dig p l b + 1 < p) :
    DigitLE p l (l + p ^ b) := by
  rw [digitLE_iff hp]
  intro a
  rw [dig_add_pow hp hb]
  exact Nat.le_add_right _ _

/-- If `l ≼ z` and the digit of `l` at the place `b` is less than that of `z`, then
`l + p ^ b ≼ z`. -/
theorem digitLE_add_pow_of_lt (hp : 2 ≤ p) {l z b : ℕ} (h : DigitLE p l z)
    (hb : dig p l b < dig p z b) : dig p l b + 1 < p ∧ DigitLE p (l + p ^ b) z := by
  have hb' : dig p l b + 1 < p := lt_of_le_of_lt hb (dig_lt (by omega) _ _)
  refine ⟨hb', ?_⟩
  rw [digitLE_iff hp] at h ⊢
  intro a
  rw [dig_add_pow hp hb']
  split_ifs with ha
  · subst ha
    omega
  · simpa using h a

/-- **A digit step** (Volume 9, Section 11.55, the proof of Lemma 11.55.3, of the handbook). If
`l ≺ z`, there is a place `b` at which the digit of `l` is less than that of `z`, and then
`l + p ^ b ≼ z`. -/
theorem exists_digit_step (hp : 2 ≤ p) {l z : ℕ} (h : DigitLT p l z) :
    ∃ b, dig p l b < dig p z b ∧ dig p l b + 1 < p ∧ DigitLE p (l + p ^ b) z := by
  have h' := (digitLE_iff hp).1 h.1
  by_contra hne
  push Not at hne
  refine h.2 (eq_of_forall_dig_eq hp fun a => ?_)
  by_contra hna
  have hlt : dig p l a < dig p z a := lt_of_le_of_ne (h' a) hna
  obtain ⟨h1, h2⟩ := digitLE_add_pow_of_lt hp h.1 hlt
  exact hne a hlt h1 h2

/-- **The first digit fact of the setting** (Volume 9, Section 11.55, of the handbook). If
`l ≼ l'` and `p ∤ l`, then `p ∤ l'`. -/
theorem not_dvd_of_digitLE (hp : 2 ≤ p) {l l' : ℕ} (h : DigitLE p l l') (hl : ¬ p ∣ l) :
    ¬ p ∣ l' := by
  have h0 := (digitLE_iff hp).1 h 0
  rw [dig_zero, dig_zero] at h0
  rw [Nat.dvd_iff_mod_eq_zero] at hl ⊢
  omega

/-- **The second digit fact of the setting** (Volume 9, Section 11.55, of the handbook). If
`l ≼ l'' ≼ l + p ^ a` and the digit of `l` at the place `a` is at most `p - 2`, then `l'' = l` or
`l'' = l + p ^ a`. -/
theorem eq_or_eq_of_digitLE_add_pow (hp : 2 ≤ p) {l l'' a : ℕ} (ha : dig p l a + 1 < p)
    (h₁ : DigitLE p l l'') (h₂ : DigitLE p l'' (l + p ^ a)) : l'' = l ∨ l'' = l + p ^ a := by
  rw [digitLE_iff hp] at h₁ h₂
  have e := dig_add_pow hp ha
  have hb : ∀ b, b ≠ a → dig p l'' b = dig p l b := by
    intro b hb
    have := h₂ b
    rw [e] at this
    simp only [hb, ↓reduceIte, add_zero] at this
    exact le_antisymm this (h₁ b)
  have hla := h₂ a
  rw [e] at hla
  simp only [↓reduceIte] at hla
  rcases Nat.lt_or_ge (dig p l a) (dig p l'' a) with hlt | hge
  · right
    refine eq_of_forall_dig_eq hp fun b => ?_
    rw [e]
    split_ifs with hba
    · subst hba
      omega
    · rw [add_zero, hb b hba]
  · left
    refine eq_of_forall_dig_eq hp fun b => ?_
    by_cases hba : b = a
    · subst hba
      exact le_antisymm hge (h₁ b)
    · exact hb b hba

theorem digitLE_one_iff (hp : 2 ≤ p) {z : ℕ} : DigitLE p 1 z ↔ ¬ p ∣ z := by
  rw [digitLE_iff_mod_div hp, Nat.mod_eq_of_lt (by omega : 1 < p), Nat.div_eq_of_lt (by omega),
    Nat.dvd_iff_mod_eq_zero]
  simp only [digitLE_zero_left, and_true]
  omega

end Digits

/-! ### The theorem of Lucas -/

section Lucas

variable {p : ℕ}

theorem dvd_choose_of_lt_prime (hp : p.Prime) {a b : ℕ} (ha : a < p) :
    p ∣ a.choose b ↔ a < b := by
  constructor
  · intro h
    by_contra hab
    push Not at hab
    have e := Nat.choose_mul_factorial_mul_factorial hab
    have : p ∣ a.factorial := e ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    rw [hp.dvd_factorial] at this
    omega
  · intro h
    rw [Nat.choose_eq_zero_of_lt h]
    exact dvd_zero p

/-- **The theorem of Lucas, as the setting uses it** (Volume 9, Section 11.55, of the handbook).
`C(l', l) ≢ 0 (mod p)` if and only if `l ≼ l'`. The proof uses
`Choose.choose_modEq_choose_mod_mul_choose_div_nat` of Mathlib. -/
theorem not_dvd_choose_iff_digitLE [hp : Fact p.Prime] {l l' : ℕ} :
    ¬ p ∣ l'.choose l ↔ DigitLE p l l' := by
  have hp2 : 2 ≤ p := hp.out.two_le
  induction l' using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rcases Nat.eq_zero_or_pos l with rfl | hl
      · simp only [Nat.choose_self, Nat.dvd_one, digitLE_refl, iff_true]
        exact hp.out.one_lt.ne'
      · rw [Nat.choose_eq_zero_of_lt hl]
        simp only [dvd_zero, not_true_eq_false, false_iff]
        intro h
        have := le_of_digitLE hp2 h
        omega
    · have hL := (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n) (k := l))
      have ih' : ¬ p ∣ (n / p).choose (l / p) ↔ DigitLE p (l / p) (n / p) :=
        ih (n / p) (Nat.div_lt_self hn hp.out.one_lt)
      rw [hL.dvd_iff dvd_rfl, hp.out.dvd_mul, dvd_choose_of_lt_prime hp.out (Nat.mod_lt _ (by omega)),
        digitLE_iff_mod_div hp2, ← ih']
      omega

/-- **The binomial coefficients of Lemma 11.55.4 are nonzero** (Volume 9 of the handbook). In a
ring of characteristic `p`, `C(l', l) ≠ 0` if `l ≼ l'`. -/
theorem choose_cast_ne_zero (R : Type*) [AddMonoidWithOne R] [Fact p.Prime] [CharP R p]
    {l l' : ℕ} (h : DigitLE p l l') : (l'.choose l : R) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff R p]
  exact not_dvd_choose_iff_digitLE.2 h

/-- In a ring of characteristic `p`, `C(l', l) = 0` unless `l ≼ l'`. -/
theorem choose_cast_eq_zero (R : Type*) [AddMonoidWithOne R] [Fact p.Prime] [CharP R p]
    {l l' : ℕ} (h : ¬ DigitLE p l l') : (l'.choose l : R) = 0 := by
  rw [CharP.cast_eq_zero_iff R p]
  by_contra h'
  exact h (not_dvd_choose_iff_digitLE.1 h')

end Lucas

/-! ### Lemma 11.55.3: the choice of a level -/

section Level

variable {p : ℕ}

/-- `U(l) = {z ∈ Z : l ≺ z}`. -/
def upSet (p : ℕ) (Z : Finset ℕ) (l : ℕ) : Finset ℕ :=
  Z.filter (DigitLT p l)

theorem mem_upSet {Z : Finset ℕ} {l z : ℕ} : z ∈ upSet p Z l ↔ z ∈ Z ∧ DigitLT p l z :=
  Finset.mem_filter

/-- **The property (C1) of Lemma 11.55.3** (Volume 9 of the handbook). Each `z ∈ U(l)` is
`l + p ^ a` with the digit of `l` at the place `a` at most `p - 2`, that is, the digit plus `1` is
less than `p`. The bound `a < z` holds for each such `a`, and it makes the property decidable. -/
def CondOne (p : ℕ) (Z : Finset ℕ) (l : ℕ) : Prop :=
  ∀ z ∈ upSet p Z l, ∃ a < z, z = l + p ^ a ∧ dig p l a + 1 < p

/-- **The property (C2) of Lemma 11.55.3** (Volume 9 of the handbook). If `p ∣ l`, then some
`z ∈ U(l)` is `l + p ^ a` with `a ≥ 1`. -/
def CondTwo (p : ℕ) (Z : Finset ℕ) (l : ℕ) : Prop :=
  p ∣ l → ∃ z ∈ upSet p Z l, ∃ a < z, 1 ≤ a ∧ z = l + p ^ a

/-- **A level of Lemma 11.55.3** (Volume 9 of the handbook): `l < h` with `U(l) ≠ ∅` and the
properties (C1) and (C2). -/
def IsLevel (p h : ℕ) (Z : Finset ℕ) (l : ℕ) : Prop :=
  l < h ∧ (upSet p Z l).Nonempty ∧ CondOne p Z l ∧ CondTwo p Z l

instance (p : ℕ) (Z : Finset ℕ) (l : ℕ) : Decidable (CondOne p Z l) :=
  inferInstanceAs (Decidable (∀ z ∈ upSet p Z l, ∃ a < z, z = l + p ^ a ∧ dig p l a + 1 < p))

instance (p : ℕ) (Z : Finset ℕ) (l : ℕ) : Decidable (CondTwo p Z l) :=
  inferInstanceAs (Decidable (p ∣ l → ∃ z ∈ upSet p Z l, ∃ a < z, 1 ≤ a ∧ z = l + p ^ a))

instance (p h : ℕ) (Z : Finset ℕ) (l : ℕ) : Decidable (IsLevel p h Z l) :=
  inferInstanceAs (Decidable (l < h ∧ (upSet p Z l).Nonempty ∧ CondOne p Z l ∧ CondTwo p Z l))

/-- The set `O` of the proof of Lemma 11.55.3: the `l < h` with `p ∤ l` and `U(l) ≠ ∅`. -/
def oddCands (p h : ℕ) (Z : Finset ℕ) : Finset ℕ :=
  (Finset.range h).filter fun l => ¬ p ∣ l ∧ (upSet p Z l).Nonempty

/-- The set `E` of the proof of Lemma 11.55.3: the `l < h` with `p ∣ l` and `U(l) ≠ ∅`. -/
def evenCands (p h : ℕ) (Z : Finset ℕ) : Finset ℕ :=
  (Finset.range h).filter fun l => p ∣ l ∧ (upSet p Z l).Nonempty

/-- **The level of the proof of Lemma 11.55.3** (Volume 9 of the handbook). The largest element
of `O` if `O ≠ ∅`, and the largest element of `E` if `O = ∅`. The largest element is maximal for
`≼`, because `l ≺ l'` implies `l < l'`. -/
def chosenLevel (p h : ℕ) (Z : Finset ℕ) : ℕ :=
  if (oddCands p h Z).Nonempty then (oddCands p h Z).sup id else (evenCands p h Z).sup id

theorem lt_pow_of_le {z a : ℕ} (hp : 2 ≤ p) (h : p ^ a ≤ z) : a < z :=
  lt_of_lt_of_le (Nat.lt_pow_self (by omega)) h

/-- **Lemma 11.55.3, the choice of a level** (Volume 9 of the handbook). Let `p` be a prime, let
`h ≥ 2`, and let `Z ⊆ {1, …, h}` with `h ∈ Z`. Then `chosenLevel p h Z` is a level: it is less than
`h`, `U(l) ≠ ∅`, and (C1) and (C2) hold. -/
theorem isLevel_chosenLevel (hp : p.Prime) {h : ℕ} {Z : Finset ℕ} (hh : 2 ≤ h)
    (hZ : ∀ z ∈ Z, 1 ≤ z ∧ z ≤ h) (hhZ : h ∈ Z) : IsLevel p h Z (chosenLevel p h Z) := by
  have hp2 : 2 ≤ p := hp.two_le
  unfold chosenLevel
  split_ifs with hO
  · -- Case 1: `O ≠ ∅`.
    obtain ⟨l, hlO, hsup⟩ := Finset.exists_mem_eq_sup _ hO id
    rw [hsup]
    change IsLevel p h Z l
    simp only [oddCands, Finset.mem_filter, Finset.mem_range] at hlO
    obtain ⟨hlh, hlp, hU⟩ := hlO
    refine ⟨hlh, hU, ?_, fun h' => absurd h' hlp⟩
    intro z hz
    rw [mem_upSet] at hz
    obtain ⟨b, hb, hb', hle⟩ := exists_digit_step hp2 hz.2
    by_cases hzb : l + p ^ b = z
    · exact ⟨b, lt_pow_of_le hp2 (by omega), hzb.symm, hb'⟩
    · exfalso
      have hlt : DigitLT p (l + p ^ b) z := ⟨hle, hzb⟩
      have hmem : l + p ^ b ∈ oddCands p h Z := by
        simp only [oddCands, Finset.mem_filter, Finset.mem_range]
        refine ⟨lt_of_lt_of_le (lt_of_digitLT hp2 hlt) (hZ z hz.1).2,
          not_dvd_of_digitLE hp2 (digitLE_add_pow hp2 hb') hlp,
          ⟨z, mem_upSet.2 ⟨hz.1, hlt⟩⟩⟩
      have h1 : id (l + p ^ b) ≤ (oddCands p h Z).sup id := Finset.le_sup hmem
      rw [hsup] at h1
      have h2 : l + p ^ b ≤ l := h1
      have := Nat.one_le_pow b p (by omega)
      omega
  · -- Case 2: `O = ∅`.
    have hO' : ∀ l < h, ¬ p ∣ l → upSet p Z l = ∅ := by
      intro l hl hlp
      by_contra hne
      exact hO ⟨l, by
        simp only [oddCands, Finset.mem_filter, Finset.mem_range]
        exact ⟨hl, hlp, Finset.nonempty_iff_ne_empty.2 hne⟩⟩
    have hone : ∀ z ∈ Z, ¬ p ∣ z → z = 1 := by
      intro z hz hzp
      by_contra hz1
      have h1 : 1 < z := by have := (hZ z hz).1; omega
      have := hO' 1 (lt_of_lt_of_le h1 (hZ z hz).2) (fun h => by
        have := Nat.le_of_dvd one_pos h
        omega)
      rw [Finset.eq_empty_iff_forall_notMem] at this
      exact this z (mem_upSet.2 ⟨hz, (digitLE_one_iff hp2).2 hzp, by omega⟩)
    have hE : (evenCands p h Z).Nonempty := ⟨0, by
      simp only [evenCands, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, dvd_zero p, ⟨h, mem_upSet.2 ⟨hhZ, digitLE_zero_left p h, by omega⟩⟩⟩⟩
    obtain ⟨l, hlE, hsup⟩ := Finset.exists_mem_eq_sup _ hE id
    rw [hsup]
    change IsLevel p h Z l
    simp only [evenCands, Finset.mem_filter, Finset.mem_range] at hlE
    obtain ⟨hlh, hlp, hU⟩ := hlE
    have hC1 : CondOne p Z l := by
      intro z hz
      rw [mem_upSet] at hz
      by_cases hzp : p ∣ z
      · obtain ⟨b, hb, hb', hle⟩ := exists_digit_step hp2 hz.2
        have hb0 : b ≠ 0 := by
          rintro rfl
          rw [dig_zero, dig_zero, Nat.mod_eq_zero_of_dvd hzp] at hb
          omega
        by_cases hzb : l + p ^ b = z
        · exact ⟨b, lt_pow_of_le hp2 (by omega), hzb.symm, hb'⟩
        · exfalso
          have hlt : DigitLT p (l + p ^ b) z := ⟨hle, hzb⟩
          have hmem : l + p ^ b ∈ evenCands p h Z := by
            simp only [evenCands, Finset.mem_filter, Finset.mem_range]
            refine ⟨lt_of_lt_of_le (lt_of_digitLT hp2 hlt) (hZ z hz.1).2,
              dvd_add hlp (dvd_pow_self p hb0), ⟨z, mem_upSet.2 ⟨hz.1, hlt⟩⟩⟩
          have h1 : id (l + p ^ b) ≤ (evenCands p h Z).sup id := Finset.le_sup hmem
          rw [hsup] at h1
          have h2 : l + p ^ b ≤ l := h1
          have := Nat.one_le_pow b p (by omega)
          omega
      · have hz1 := hone z hz.1 hzp
        subst hz1
        have hl0 : l = 0 := by
          have := lt_of_digitLT hp2 hz.2
          omega
        subst hl0
        exact ⟨0, by omega, by simp, by rw [dig_zero_left]; omega⟩
    refine ⟨hlh, hU, hC1, fun _ => ?_⟩
    obtain ⟨z, hz⟩ := hU
    obtain ⟨a, haz, hza, ha⟩ := hC1 z hz
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · -- `z = l + 1`, so `z = 1` and `l = 0`.
      have hzp : ¬ p ∣ z := by
        intro hzp
        rw [hza, pow_zero] at hzp
        have := (Nat.dvd_add_right hlp).1 hzp
        have := Nat.le_of_dvd one_pos this
        omega
      have hz1 := hone z (mem_upSet.1 hz).1 hzp
      rw [pow_zero] at hza
      have hl0 : l = 0 := by omega
      subst hl0
      have hhU : h ∈ upSet p Z 0 := mem_upSet.2 ⟨hhZ, digitLE_zero_left p h, by omega⟩
      obtain ⟨a', ha'h, hha', _⟩ := hC1 h hhU
      refine ⟨h, hhU, a', ha'h, ?_, hha'⟩
      rcases Nat.eq_zero_or_pos a' with rfl | h'
      · simp at hha'
        omega
      · exact h'
    · exact ⟨z, hz, a, haz, ha0, hza⟩

/-- **Lemma 11.55.3** (Volume 9 of the handbook). For `h ≥ 2` and `Z ⊆ {1, …, h}` with `h ∈ Z`
there is a level. -/
theorem exists_level (hp : p.Prime) {h : ℕ} {Z : Finset ℕ} (hh : 2 ≤ h)
    (hZ : ∀ z ∈ Z, 1 ≤ z ∧ z ≤ h) (hhZ : h ∈ Z) : ∃ l, IsLevel p h Z l :=
  ⟨_, isLevel_chosenLevel hp hh hZ hhZ⟩

/-- **Lemma 11.55.3, the case `h = 1`, and Exercise 6** (Volume 9 of the handbook). For `h = 1`
no level exists: the only candidate is `l = 0`, and (C2) fails. This is the step of the proof of
Theorem 11.55.5 that fails for `h = 1`. -/
theorem not_isLevel_of_eq_one (hp : 2 ≤ p) {Z : Finset ℕ} (hZ : ∀ z ∈ Z, 1 ≤ z ∧ z ≤ 1)
    (l : ℕ) : ¬ IsLevel p 1 Z l := by
  rintro ⟨hl, -, -, hC2⟩
  have hl0 : l = 0 := by omega
  subst hl0
  obtain ⟨z, hz, a, -, ha, hza⟩ := hC2 (dvd_zero p)
  have hz1 := (hZ z (mem_upSet.1 hz).1).2
  have : p ≤ p ^ a := Nat.le_self_pow (by omega) p
  omega

end Level

/-! ### Lemma 11.55.4: Taylor's formula for the rows -/

section Taylor

open Polynomial

variable {R : Type*} [CommRing R]

/-- **Taylor's formula with Hasse derivatives** (Volume 9, Section 11.45, as the proof of
Lemma 11.55.4 uses it, of the handbook). If `deg F < N`, then
`F(φ + η) = ∑_{i < N} F^[i](φ) η ^ i`. -/
theorem eval_add_eq_sum_hasseDeriv (F : R[X]) {N : ℕ} (hN : F.natDegree < N) (φ η : R) :
    F.eval (φ + η) = ∑ i ∈ range N, (hasseDeriv i F).eval φ * η ^ i := by
  rw [show φ + η = η + φ from add_comm _ _, ← taylor_eval,
    eval_eq_sum_range' (by rwa [natDegree_taylor])]
  simp only [taylor_coeff]

/-- **Taylor's formula for a Hasse derivative** (Volume 9, the proof of Lemma 11.55.4, of the
handbook). With the rule `(F^[l])^[i] = C(l + i, l) F^[l + i]` (`Polynomial.hasseDeriv_comp`),
`F^[l](φ + η) = ∑_{i < N} C(i + l, l) F^[i + l](φ) η ^ i` if `deg F < N`. The index `l' = i + l`
is the index of the handbook. -/
theorem hasseDeriv_eval_add (F : R[X]) (l : ℕ) {N : ℕ} (hN : F.natDegree < N) (φ η : R) :
    (hasseDeriv l F).eval (φ + η) =
      ∑ i ∈ range N, ((i + l).choose l : R) * (hasseDeriv (i + l) F).eval φ * η ^ i := by
  rw [eval_add_eq_sum_hasseDeriv _
    (lt_of_le_of_lt ((natDegree_hasseDeriv_le F l).trans (Nat.sub_le _ _)) hN)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : hasseDeriv i (hasseDeriv l F) = (i + l).choose i • hasseDeriv (i + l) F := by
    rw [← LinearMap.comp_apply, hasseDeriv_comp, LinearMap.smul_apply]
  rw [e, eval_smul, nsmul_eq_mul, Nat.choose_symm_add]

/-- **Taylor's formula and the theorem of Lucas** (Volume 9, the proof of Lemma 11.55.4, of the
handbook). In characteristic `p` only the indices `l' = i + l` with `l ≼ l'` remain. -/
theorem hasseDeriv_eval_add_filter {p : ℕ} [Fact p.Prime] [CharP R p] (F : R[X]) (l : ℕ)
    {N : ℕ} (hN : F.natDegree < N) (φ η : R) :
    (hasseDeriv l F).eval (φ + η) =
      ∑ i ∈ (range N).filter (fun i => DigitLE p l (i + l)),
        ((i + l).choose l : R) * (hasseDeriv (i + l) F).eval φ * η ^ i := by
  rw [hasseDeriv_eval_add F l hN, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · rw [choose_cast_eq_zero R h, zero_mul, zero_mul]

/-- The map `π_l` of Lemma 11.55.4: the projection `π` if `p ∣ l`, and the identity if `p ∤ l`. -/
def projL (p : ℕ) (π : R →+ R) (l : ℕ) (a : R) : R :=
  if p ∣ l then π a else a

/-- **The rows** (Volume 9, Section 11.55, the setting, of the handbook). `H_l(φ) = F^[l](φ)` if
`p ∤ l`, and `H_l(φ) = π(F^[l](φ))` if `p ∣ l`. Here `π` is an abstract additive map of the ring
`R`, in the place of the projection `π = ∑_{ρ ≠ 0} e_ρ` of the Hahn field. -/
noncomputable def row (p : ℕ) (π : R →+ R) (F : R[X]) (l : ℕ) (φ : R) : R :=
  projL p π l ((hasseDeriv l F).eval φ)

/-- **Lemma 11.55.4, Taylor's formula for the rows** (Volume 9 of the handbook). Let `R` be a
commutative ring of characteristic `p`, and let `π` be an additive map with
`π(a c ^ p) = π(a) c ^ p` (it is linear over the `p`-th powers) and `π ∘ π = π`. Then
`H_l(φ + η) = ∑_{l' ⪰ l} C(l', l) π_l(H_{l'}(φ) η ^ {l' - l})`, with `l' = i + l`. The
coefficients are nonzero by `choose_cast_ne_zero`. The maps `e_ρ` and `π` of the Hahn field have
these two properties, but they are not in Lean, and the bound on the values is not in Lean. -/
theorem row_eval_add {p : ℕ} [hp : Fact p.Prime] [CharP R p] (π : R →+ R)
    (hπ : ∀ a c : R, π (a * c ^ p) = π a * c ^ p) (hππ : ∀ a, π (π a) = π a)
    (F : R[X]) (l : ℕ) {N : ℕ} (hN : F.natDegree < N) (φ η : R) :
    row p π F l (φ + η) =
      ∑ i ∈ (range N).filter (fun i => DigitLE p l (i + l)),
        ((i + l).choose l : R) * projL p π l (row p π F (i + l) φ * η ^ i) := by
  have hp2 := hp.out.two_le
  unfold row
  rw [hasseDeriv_eval_add_filter (p := p) F l hN]
  by_cases hl : p ∣ l
  · simp only [projL, hl, ↓reduceIte, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
    congr 1
    split_ifs with hil
    · obtain ⟨c, hc⟩ : p ∣ i := (Nat.dvd_add_left hl).1 hil
      rw [hc, pow_mul', hπ, hπ, hππ]
    · rfl
  · simp only [projL, hl, ↓reduceIte]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : ¬ p ∣ i + l := not_dvd_of_digitLE hp2 (Finset.mem_filter.1 hi).2 hl
    simp only [this, ↓reduceIte, mul_assoc]

end Taylor

/-! ### Lemma 11.55.1: words and the contraction of supports -/

section Words

variable {κ : Type*} {p : ℕ}

/-- **The vector `ū` of a word** (Volume 9, Section 11.55, the setting, of the handbook). For a
word `u = (σ_1, …, σ_r)` in `C_p`, `ū = ∑_i p ^ (i - 1) σ_i`. -/
def wordVec : List (κ → Fin p) → κ → ℤ
  | [] => 0
  | σ :: u => cls σ + (p : ℤ) • wordVec u

@[simp]
theorem wordVec_nil : wordVec ([] : List (κ → Fin p)) = 0 :=
  rfl

@[simp]
theorem wordVec_cons (σ : κ → Fin p) (u : List (κ → Fin p)) :
    wordVec (σ :: u) = cls σ + (p : ℤ) • wordVec u :=
  rfl

/-- **The vector of `u σ`** (Volume 9, Section 11.55, the setting, of the handbook):
`(u σ)‾ = ū + p ^ r σ`, where `r` is the length of `u`. -/
theorem wordVec_append_singleton (u : List (κ → Fin p)) (σ : κ → Fin p) :
    wordVec (u ++ [σ]) = wordVec u + ((p : ℤ) ^ u.length) • cls σ := by
  induction u with
  | nil =>
    funext i
    simp
  | cons τ u ih =>
    funext i
    simp only [List.cons_append, wordVec_cons, ih, List.length_cons, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring

/-- **Exercise 4, the second fact on words** (Volume 9, Section 11.55, of the handbook). Each
coordinate of `ū` lies in `[0, p ^ r - 1]`. -/
theorem wordVec_bounds (u : List (κ → Fin p)) (i : κ) :
    0 ≤ wordVec u i ∧ wordVec u i + 1 ≤ (p : ℤ) ^ u.length := by
  induction u with
  | nil => simp
  | cons σ u ih =>
    simp only [wordVec_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cls_apply,
      List.length_cons, pow_succ]
    have h1 : ((σ i : ℕ) : ℤ) + 1 ≤ p := by
      have := (σ i).isLt
      omega
    have h0 : (0 : ℤ) ≤ ((σ i : ℕ) : ℤ) := Int.natCast_nonneg _
    have hp' : (0 : ℤ) ≤ p := Int.natCast_nonneg _
    have h2 : (p : ℤ) * (wordVec u i + 1) ≤ (p : ℤ) * (p : ℤ) ^ u.length :=
      mul_le_mul_of_nonneg_left ih.2 hp'
    have h3 := mul_nonneg hp' ih.1
    constructor <;> linarith

/-- The exponents of the components `φ_σ` of an element with the exponents `S`: the vectors
`B` with `p B + σ ∈ S`, that is, the vectors `(A - σ) / p` for `A ∈ S` with `A ≡ σ`. -/
def compSupp (p : ℕ) (S : Set (κ → ℤ)) (σ : κ → Fin p) : Set (κ → ℤ) :=
  {B | (p : ℤ) • B + cls σ ∈ S}

/-- The exponents of `ψ_u` for a word `u`, if `ψ` has the exponents `S`: the vectors `B` with
`p ^ r B + ū ∈ S`, that is, the vectors `(A' - ū) / p ^ r` for `A' ∈ S` with
`A' - ū ∈ p ^ r ℤ ^ m`. -/
def wordSupp (S : Set (κ → ℤ)) (u : List (κ → Fin p)) : Set (κ → ℤ) :=
  {B | ((p : ℤ) ^ u.length) • B + wordVec u ∈ S}

theorem wordSupp_nil (S : Set (κ → ℤ)) : wordSupp S ([] : List (κ → Fin p)) = S := by
  ext B
  simp [wordSupp]

/-- **Exercise 4, the first fact on words** (Volume 9, Section 11.55, of the handbook). The
exponents of `ψ_{u σ} = (ψ_u)_σ` are the exponents of the component `σ` of `ψ_u`. With
`wordSupp_nil` this is the induction on `r` of the setting: the exponents of `ψ_u` are the vectors
`(A' - ū) / p ^ r`. -/
theorem wordSupp_append_singleton (S : Set (κ → ℤ)) (u : List (κ → Fin p)) (σ : κ → Fin p) :
    wordSupp S (u ++ [σ]) = compSupp p (wordSupp S u) σ := by
  ext B
  simp only [wordSupp, compSupp, Set.mem_ofPred_eq, wordVec_append_singleton, List.length_append,
    List.length_singleton]
  have e : ((p : ℤ) ^ (u.length + 1)) • B + (wordVec u + ((p : ℤ) ^ u.length) • cls σ) =
      ((p : ℤ) ^ u.length) • ((p : ℤ) • B + cls σ) + wordVec u := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]

/-- **The contraction of values in Lemma 11.55.1** (Volume 9 of the handbook). If
`q A = q L + A' - U` (that is, `A = L + (A' - ū) / p ^ r` with `q = p ^ r` and `U = ū`) and
`w(L) ≥ ((q - 1) Λ + w(U)) / q`, then `q (Λ - w(A)) ≤ Λ - w(A')`. -/
theorem step_word (w : (κ → ℤ) →+ ℝ) {Λ : ℝ} {q : ℕ} (hq : 0 < q) {A A' L U : κ → ℤ}
    (hA : (q : ℤ) • A = (q : ℤ) • L + A' - U) (hL : (((q : ℝ) - 1) * Λ + w U) / q ≤ w L) :
    q * (Λ - w A) ≤ Λ - w A' := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have e := congrArg w hA
  rw [map_sub, map_add, map_zsmul, map_zsmul] at e
  simp only [zsmul_eq_mul] at e
  push_cast at e
  rw [div_le_iff₀ hq'] at hL
  linarith

/-- **The bound on the coordinates in Lemma 11.55.1 and Exercise 4** (Volume 9 of the handbook).
If `q a = q l + a' - u` with `q ≥ 2` and `0 ≤ u ≤ q - 1`, `|l| ≤ C`, `|a'| ≤ K` and
`K ≥ 2 C + 2`, then `|a| ≤ K`. This is the bound `|A_s| ≤ |L| + 1 + |A_{s+1}| / 2` of the proof,
coordinate by coordinate. -/
theorem abs_le_of_word_step {q a l a' u C K : ℤ} (hq : 2 ≤ q) (h : q * a = q * l + a' - u)
    (hu0 : 0 ≤ u) (hu1 : u + 1 ≤ q) (hl : |l| ≤ C) (ha' : |a'| ≤ K) (hK : 2 * C + 2 ≤ K) :
    |a| ≤ K := by
  rw [abs_le] at hl ha' ⊢
  have hC : 0 ≤ C := by linarith [hl.1, hl.2]
  have h2 : 2 * (K - C) ≤ q * (K - C) := mul_le_mul_of_nonneg_right hq (by linarith)
  constructor
  · by_contra hc
    push Not at hc
    have h1 : q * a ≤ q * (-K - 1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h3 : q * (-C) ≤ q * l := mul_le_mul_of_nonneg_left hl.1 (by omega)
    nlinarith
  · by_contra hc
    push Not at hc
    have h1 : q * (K + 1) ≤ q * a := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h3 : q * l ≤ q * C := mul_le_mul_of_nonneg_left hl.2 (by omega)
    nlinarith

variable [Fintype κ] [DecidableEq κ]

/-- **The contraction of supports, abstract form** (Volume 9, the proof of Lemma 11.55.1, of the
handbook). Let `Ex ⊆ ℤ ^ m` be a set of exponents with values in `[γ₀, Λ)`. Let each `A ∈ Ex` lie
in the finite set `T₀`, or be `A = L + (A' - U) / q` with `q ≥ 2`, `0 ≤ U ≤ q - 1` coordinate
by coordinate, `L` in the finite set `Ls`, `w(L) ≥ ((q - 1) Λ + w(U)) / q` and `A' ∈ Ex`. Then
`Ex` is finite. -/
theorem finite_of_contraction_pow (w : (κ → ℤ) →+ ℝ) {Λ γ₀ : ℝ} (Ex : Set (κ → ℤ))
    (T₀ Ls : Finset (κ → ℤ)) (hlow : ∀ A ∈ Ex, γ₀ ≤ w A) (hup : ∀ A ∈ Ex, w A < Λ)
    (hstep : ∀ A ∈ Ex, A ∈ T₀ ∨ ∃ q : ℕ, 2 ≤ q ∧ ∃ U : κ → ℤ, (∀ i, 0 ≤ U i ∧ U i + 1 ≤ q) ∧
      ∃ L ∈ Ls, ∃ A' ∈ Ex, (q : ℤ) • A = (q : ℤ) • L + A' - U ∧
        (((q : ℝ) - 1) * Λ + w U) / q ≤ w L) :
    Ex.Finite := by
  obtain ⟨C, hC0, hC⟩ := T7RigidDegreeFour.exists_bound Ls
  obtain ⟨C₀, -, hC₀⟩ := T7RigidDegreeFour.exists_bound T₀
  obtain ⟨K, hK₀, hK₁⟩ : ∃ K : ℤ, C₀ ≤ K ∧ 2 * C + 2 ≤ K :=
    ⟨max C₀ (2 * C + 2), le_max_left _ _, le_max_right _ _⟩
  have key : ∀ N : ℕ, ∀ A ∈ Ex, Λ - γ₀ < 2 ^ N * (Λ - w A) → ∀ i, |A i| ≤ K := by
    intro N
    induction N with
    | zero =>
      intro A hA h
      have := hlow A hA
      simp only [pow_zero, one_mul] at h
      linarith
    | succ N ih =>
      intro A hA h i
      have hpos : 0 < Λ - w A := by linarith [hup A hA]
      rcases hstep A hA with hT | ⟨q, hq, U, hU, L, hL, A', hA', hEq, hw⟩
      · exact (hC₀ A hT i).trans hK₀
      · have h6 := step_word w (by omega) hEq hw
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
        have h7 : 2 * (Λ - w A) ≤ Λ - w A' :=
          le_trans (mul_le_mul_of_nonneg_right hq2 hpos.le) h6
        have h' : Λ - γ₀ < 2 ^ N * (Λ - w A') := by
          calc Λ - γ₀ < 2 ^ (N + 1) * (Λ - w A) := h
            _ = 2 ^ N * (2 * (Λ - w A)) := by ring
            _ ≤ 2 ^ N * (Λ - w A') := mul_le_mul_of_nonneg_left h7 (by positivity)
        have hA'i := ih A' hA' h' i
        have hi := congrFun hEq i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
        exact abs_le_of_word_step (by exact_mod_cast hq) hi (hU i).1 (hU i).2 (hC L hL i) hA'i hK₁
  have hsub : Ex ⊆ Set.Icc (fun _ => -K) (fun _ => K) := by
    intro A hA
    have hpos : 0 < Λ - w A := by linarith [hup A hA]
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((Λ - γ₀) / (Λ - w A)) (by norm_num : (1 : ℝ) < 2)
    rw [div_lt_iff₀ hpos] at hN
    have hb := key N A hA hN
    exact ⟨fun i => (abs_le.1 (hb i)).1, fun i => (abs_le.1 (hb i)).2⟩
  exact (Set.finite_Icc _ _).subset hsub

/-- **Lemma 11.55.1, the contraction for words** (Volume 9 of the handbook). Let `p ≥ 2`, and let
`Ex ⊆ ℤ ^ m` be a set of exponents with values in `[γ₀, Λ)`. Let each `A ∈ Ex` lie in the finite
set `T₀` (the exponents of `α`), or be `A = L + (A' - ū) / p ^ r` for a word `u` of length
`r ≥ 1`, an exponent `L` in the finite set `Ls` (the exponents of the `χ_u`) with
`w(L) ≥ ((p ^ r - 1) Λ + w(ū)) / p ^ r` and `A' ∈ Ex`. Then `Ex` is finite. In the proof of the
lemma `Ex` is the set of the exponents of `ψ`, and these closure facts follow from
`w(ψ + α + ∑ χ_u ψ_u) ≥ Λ`. -/
theorem finite_of_contraction_words (hp : 2 ≤ p) (w : (κ → ℤ) →+ ℝ) {Λ γ₀ : ℝ}
    (Ex : Set (κ → ℤ)) (T₀ Ls : Finset (κ → ℤ)) (hlow : ∀ A ∈ Ex, γ₀ ≤ w A)
    (hup : ∀ A ∈ Ex, w A < Λ)
    (hstep : ∀ A ∈ Ex, A ∈ T₀ ∨ ∃ u : List (κ → Fin p), u ≠ [] ∧ ∃ L ∈ Ls, ∃ A' ∈ Ex,
      ((p : ℤ) ^ u.length) • A = ((p : ℤ) ^ u.length) • L + A' - wordVec u ∧
        (((p : ℝ) ^ u.length - 1) * Λ + w (wordVec u)) / (p : ℝ) ^ u.length ≤ w L) :
    Ex.Finite := by
  refine finite_of_contraction_pow w Ex T₀ Ls hlow hup fun A hA => ?_
  rcases hstep A hA with hT | ⟨u, hu, L, hL, A', hA', hEq, hw⟩
  · exact Or.inl hT
  · refine Or.inr ⟨p ^ u.length, le_trans hp (Nat.le_self_pow (fun h => hu (List.eq_nil_of_length_eq_zero h)) p),
      wordVec u, fun i => ?_, L, hL, A', hA', by push_cast; exact hEq, by push_cast; exact hw⟩
    have := wordVec_bounds u i
    push_cast
    exact this

/-- **Lemma 11.55.1, the contradiction** (Volume 9 of the handbook). The exponents `M_{i+1}` of a
bounded arc are infinitely many and distinct, so they cannot satisfy the closure of
`finite_of_contraction_words`. -/
theorem not_injective_of_contraction_words (hp : 2 ≤ p) (w : (κ → ℤ) →+ ℝ) {Λ γ₀ : ℝ}
    (M : ℕ → κ → ℤ) (hM : Function.Injective M) (T₀ Ls : Finset (κ → ℤ))
    (hlow : ∀ i, γ₀ ≤ w (M i)) (hup : ∀ i, w (M i) < Λ)
    (hstep : ∀ i, M i ∈ T₀ ∨ ∃ u : List (κ → Fin p), u ≠ [] ∧ ∃ L ∈ Ls, ∃ i',
      ((p : ℤ) ^ u.length) • M i = ((p : ℤ) ^ u.length) • L + M i' - wordVec u ∧
        (((p : ℝ) ^ u.length - 1) * Λ + w (wordVec u)) / (p : ℝ) ^ u.length ≤ w L) : False := by
  have hfin := finite_of_contraction_words hp w (Set.range M) T₀ Ls
    (by rintro _ ⟨i, rfl⟩; exact hlow i) (by rintro _ ⟨i, rfl⟩; exact hup i) (by
      rintro _ ⟨i, rfl⟩
      rcases hstep i with h | ⟨u, hu, L, hL, i', h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨u, hu, L, hL, M i', ⟨i', rfl⟩, h1, h2⟩)
  exact Set.infinite_range_of_injective hM hfin

end Words

/-! ### The identity (E) and Lemma 11.55.2 -/

section Frobenius

variable {κ : Type*} {p : ℕ}

/-- **The class `τ(σ)` of the setting** (Volume 9, Section 11.55, of the handbook). For `σ` and
`ρ` in `C_p`, `τ(σ) = ρ - σ` is the element of `C_p` with `σ + τ(σ) - ρ ∈ p ℤ ^ m`. -/
def tauCls (σ ρ : κ → Fin p) : κ → Fin p :=
  ρ - σ

/-- **The vector `κ(σ)` of the setting** (Volume 9, Section 11.55, of the handbook):
`κ(σ) = (σ + τ(σ) - ρ) / p`. Its coordinate is `0` if `σ_i ≤ ρ_i` and `1` otherwise
(`smul_kappaCls`). -/
def kappaCls (σ ρ : κ → Fin p) : κ → ℤ :=
  fun i => if (σ i : ℕ) ≤ (ρ i : ℕ) then 0 else 1

/-- **`σ + τ(σ) - ρ = p κ(σ)`** (Volume 9, Section 11.55, the setting, of the handbook). -/
theorem smul_kappaCls (σ ρ : κ → Fin p) :
    cls σ + cls (tauCls σ ρ) = cls ρ + (p : ℤ) • kappaCls σ ρ := by
  funext i
  simp only [tauCls, kappaCls, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cls_apply, Pi.sub_apply]
  have hσ := (σ i).isLt
  split_ifs with h
  · rw [Fin.coe_sub_iff_le.2 (Fin.le_def.2 h)]
    omega
  · rw [Fin.coe_sub_iff_lt.2 (Fin.lt_def.2 (by omega))]
    omega

/-- **The value of `κ(σ)`** (Volume 9, Section 11.55, the setting, of the handbook):
`p w(κ(σ)) = w(σ) + w(τ(σ)) - w(ρ)`. This gives the bound of the setting after (E). -/
theorem weight_kappaCls (w : (κ → ℤ) →+ ℝ) (σ ρ : κ → Fin p) :
    p * w (kappaCls σ ρ) = w (cls σ) + w (cls (tauCls σ ρ)) - w (cls ρ) := by
  have e := congrArg w (smul_kappaCls σ ρ)
  rw [map_add, map_add, map_zsmul] at e
  simp only [zsmul_eq_mul, Int.cast_natCast] at e
  linarith

variable {S : Type*} [CommRing S]

/-- **The identity (E)** (Volume 9, Section 11.55, the setting, of the handbook). In a commutative
ring of characteristic `p`, with the monomials `x ^ ρ = xc X ρ`,
`(∑_σ x ^ σ e_σ ^ p) (∑_τ x ^ τ b_τ ^ p) = ∑_ρ x ^ ρ (∑_σ x ^ κ(σ) e_σ b_{τ(σ)}) ^ p`. So, for
`φ = ∑_σ x ^ σ φ_σ ^ p` and `X = ∑_τ x ^ τ X_τ ^ p`, the class `ρ` of `X φ` is
`e_ρ(X φ) = x ^ ρ (∑_σ x ^ κ(σ) X_{τ(σ)} φ_σ) ^ p`. For `p = 2` this is
`T7RigidShape.mul_sum_sq`. -/
theorem mul_sum_frob [Fintype κ] [DecidableEq κ] [Fact p.Prime] [CharP S p]
    (X : Multiplicative (κ → ℤ) →* S) (e b : (κ → Fin p) → S) :
    (∑ σ, xc X σ * e σ ^ p) * ∑ τ, xc X τ * b τ ^ p =
      ∑ ρ, xc X ρ * (∑ σ, X (Multiplicative.ofAdd (kappaCls σ ρ)) * e σ * b (tauCls σ ρ)) ^ p := by
  have hx : ∀ σ ρ : κ → Fin p, xc X σ * xc X (tauCls σ ρ) =
      xc X ρ * X (Multiplicative.ofAdd (kappaCls σ ρ)) ^ p := by
    intro σ ρ
    have e : Multiplicative.ofAdd (cls σ) * Multiplicative.ofAdd (cls (tauCls σ ρ)) =
        Multiplicative.ofAdd (cls ρ) * Multiplicative.ofAdd (kappaCls σ ρ) ^ p := by
      rw [← ofAdd_add, ← ofAdd_nsmul, ← ofAdd_add, smul_kappaCls, natCast_zsmul]
    rw [xc, xc, xc, ← map_mul X, e, map_mul X, map_pow X]
  have hσ : ∀ σ, ∑ τ, xc X σ * e σ ^ p * (xc X τ * b τ ^ p) =
      ∑ ρ, xc X ρ * (X (Multiplicative.ofAdd (kappaCls σ ρ)) * e σ * b (tauCls σ ρ)) ^ p := by
    intro σ
    rw [← (Equiv.subRight σ).sum_comp]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have h := hx σ ρ
    simp only [tauCls] at h ⊢
    simp only [Equiv.subRight_apply, mul_pow]
    linear_combination (e σ ^ p * b (ρ - σ) ^ p) * h
  rw [Finset.sum_mul_sum, Finset.sum_congr rfl fun σ _ => hσ σ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [sum_pow_char, Finset.mul_sum]

/-- **The class of a product with a `p`-th power** (Volume 9, Section 11.55, the setting, of the
handbook). `(∑_ρ x ^ ρ b_ρ ^ p) c ^ p = ∑_ρ x ^ ρ (b_ρ c) ^ p`, that is,
`e_ρ(X φ) = x ^ ρ (X_ρ φ ^ (1 / p)) ^ p` if `φ` is a `p`-th power. With `c = ψ ^ (p ^ (i - 1))`
this is `e_0(A_i ψ ^ (p ^ i)) = (A_{i, 0} ψ ^ (p ^ (i - 1))) ^ p` in the proof of
Lemma 11.55.2. -/
theorem mul_frob_pow [Fintype κ] [DecidableEq κ] (X : Multiplicative (κ → ℤ) →* S) (b : (κ → Fin p) → S)
    (c : S) : (∑ ρ, xc X ρ * b ρ ^ p) * c ^ p = ∑ ρ, xc X ρ * (b ρ * c) ^ p := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [mul_pow, mul_assoc]

/-- **Lemma 11.55.2, the first check** (Volume 9 of the handbook). If
`w(A_{i+1}) ≥ (p ^ (s+1) - p ^ (i+1)) Λ`, then `w(A_{i+1}) / p ≥ (p ^ s - p ^ i) Λ`. With the bound
`w(φ_0) ≥ w(φ) / p` on the components (a fact of the Hahn field, a hypothesis here) this is
`w(A_{i+1, 0}) ≥ (p ^ s - p ^ i) Λ`, the bound at the level `s`. -/
theorem bound_A_step (hp : 0 < p) (s i : ℕ) {Λ a : ℝ}
    (hA : ((p : ℝ) ^ (s + 1) - (p : ℝ) ^ (i + 1)) * Λ ≤ a) :
    ((p : ℝ) ^ s - (p : ℝ) ^ i) * Λ ≤ a / p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [le_div_iff₀ hp']
  calc ((p : ℝ) ^ s - (p : ℝ) ^ i) * Λ * p = ((p : ℝ) ^ (s + 1) - (p : ℝ) ^ (i + 1)) * Λ := by
        ring
    _ ≤ a := hA

/-- **Lemma 11.55.2, the second check** (Volume 9 of the handbook). If
`w(A_0) ≥ (p ^ (s+1) - 1) Λ` and the coefficient `c` of the word `σ` has the value at least
`(w(A_0) + w(σ)) / p` (by (E), a fact of the Hahn field), then `c` satisfies the bound for the word
`σ` of length `1` at the level `s`. -/
theorem bound_word_one_step [Fintype κ] (hp : 0 < p) (w : (κ → ℤ) →+ ℝ) (s : ℕ)
    (σ : κ → Fin p) {Λ a c : ℝ} (hA : ((p : ℝ) ^ (s + 1) - 1) * Λ ≤ a)
    (hc : (a + w (cls σ)) / p ≤ c) :
    (((p : ℝ) ^ (s + [σ].length) - 1) * Λ + w (wordVec [σ])) / (p : ℝ) ^ [σ].length ≤ c := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  simp only [List.length_singleton, pow_one, wordVec_cons, wordVec_nil, smul_zero, add_zero]
  exact le_trans ((div_le_div_iff_of_pos_right hp').2 (by linarith)) hc

/-- **Lemma 11.55.2, the third check** (Volume 9 of the handbook). If the coefficient `χ_u` of a
word `u` of length `r` satisfies the bound `((p ^ (s+1+r) - 1) Λ + w(ū)) / p ^ r` at the level
`s + 1`, and the coefficient `c` of the word `u σ` has the value at least `(w(χ_u) + w(σ)) / p`
(by (E)), then `c` satisfies the bound for `u σ` at the level `s`, with
`(u σ)‾ = ū + p ^ r σ`. The bounds pass from one level to the next one without loss. -/
theorem bound_word_step (hp : 0 < p) (w : (κ → ℤ) →+ ℝ) (s : ℕ) (u : List (κ → Fin p))
    (σ : κ → Fin p) {Λ χ c : ℝ}
    (hχ : (((p : ℝ) ^ (s + 1 + u.length) - 1) * Λ + w (wordVec u)) / (p : ℝ) ^ u.length ≤ χ)
    (hc : (χ + w (cls σ)) / p ≤ c) :
    (((p : ℝ) ^ (s + (u ++ [σ]).length) - 1) * Λ + w (wordVec (u ++ [σ]))) /
      (p : ℝ) ^ (u ++ [σ]).length ≤ c := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq : (0 : ℝ) < (p : ℝ) ^ u.length := by positivity
  rw [wordVec_append_singleton, map_add, map_zsmul, zsmul_eq_mul, List.length_append,
    List.length_singleton]
  push_cast
  rw [div_le_iff₀ hq] at hχ
  refine le_trans ?_ hc
  rw [div_le_div_iff₀ (by positivity) hp']
  have e : (p : ℝ) ^ (s + (u.length + 1)) = (p : ℝ) ^ (s + 1 + u.length) := by ring_nf
  rw [e, pow_succ]
  have h1 := mul_le_mul_of_nonneg_right hχ hp'.le
  linarith

end Frobenius

/-! ### The bookkeeping of Theorem 11.55.5 -/

section Steps

/-- An antitone sequence of natural numbers is constant from some index on. -/
theorem eventually_const_of_antitone {h : ℕ → ℕ} (hanti : Antitone h) :
    ∃ J c, ∀ j ≥ J, h j = c := by
  classical
  obtain ⟨J, hJ⟩ := Nat.find_spec (⟨h 0, 0, rfl⟩ : ∃ n, ∃ j, h j = n)
  exact ⟨J, Nat.find (⟨h 0, 0, rfl⟩ : ∃ n, ∃ j, h j = n), fun j hj =>
    le_antisymm ((hanti hj).trans hJ.le) (Nat.find_min' _ ⟨j, rfl⟩)⟩

/-- **Theorem 11.55.5, the two statements** (Volume 9 of the handbook). For heights
`1 ≤ h_{j+1} ≤ h_j` (Lemma 11.42.5, part 2, a hypothesis here), the heights are `1` from some pair
on if and only if they do not keep a constant value `h ≥ 2` from some pair on. -/
theorem heights_eventually_one_iff {h : ℕ → ℕ} (hanti : Antitone h) (hpos : ∀ j, 1 ≤ h j) :
    (∃ J, ∀ j ≥ J, h j = 1) ↔ ∀ c, 2 ≤ c → ¬ ∃ J, ∀ j ≥ J, h j = c := by
  constructor
  · rintro ⟨J, hJ⟩ c hc ⟨J', hJ'⟩
    have h1 := hJ (max J J') (le_max_left _ _)
    have h2 := hJ' (max J J') (le_max_right _ _)
    omega
  · intro H
    obtain ⟨J, c, hc⟩ := eventually_const_of_antitone hanti
    refine ⟨J, fun j hj => ?_⟩
    have h1 := hc j hj
    by_contra hne
    have h2 : 2 ≤ c := by
      have := hpos j
      omega
    exact H c h2 ⟨J, hc⟩

/-- **Step 2 of the proof of Theorem 11.55.5** (Volume 9 of the handbook). If
`w(X_h) + h γ_j = g_j` and `w(X_{l'}) + l' γ_j > g_j` (Step 1, from the leading line, a hypothesis
here), then the term `l'` of Taylor's formula has a value `w(X_{l'}) + (l' - h) γ_j > w(X_h)`. -/
theorem step_two {g vh vl γ : ℝ} {h l' : ℕ} (hg : vh + h * γ = g) (hl : g < vl + l' * γ) :
    vh < vl + ((l' : ℝ) - h) * γ := by
  linarith

/-- **Step 3 of the proof of Theorem 11.55.5** (Volume 9 of the handbook). If
`w(V_{l''}) > β - (l'' - h) γ_J`, then the term `l''` of Taylor's formula for the row `l'`, with
`w(η) = γ_J`, has a value larger than `β - (l' - h) γ_J`. -/
theorem step_three {β γJ v : ℝ} {h l' l'' : ℕ} (hV : β - ((l'' : ℝ) - h) * γJ < v) :
    β - ((l' : ℝ) - h) * γJ < v + ((l'' : ℝ) - l') * γJ := by
  linarith

/-- **Step 4 of the proof of Theorem 11.55.5, the rows up to `h`** (Volume 9 of the handbook). If
`w(X_{l'}) ≥ β + (h - l') γ_j`, then the term `l'` of Taylor's formula for the row `l` has a value
at least `β + (h - l) γ_j`. -/
theorem step_four_low {β γ v : ℝ} {h l l' : ℕ} (hX : β + ((h : ℝ) - l') * γ ≤ v) :
    β + ((h : ℝ) - l) * γ ≤ v + ((l' : ℝ) - l) * γ := by
  linarith

/-- **Step 4 of the proof of Theorem 11.55.5, the rows above `h`** (Volume 9 of the handbook). If
`γ_J ≤ γ_j`, `l' ≥ h` and `w(X_{l'}) > β - (l' - h) γ_J` (Step 3), then
`w(X_{l'}) + (l' - l) γ_j > β + (h - l) γ_j`. -/
theorem step_four_high {β γ γJ v : ℝ} {h l l' : ℕ} (hγ : γJ ≤ γ) (hl : h ≤ l')
    (hV : β - ((l' : ℝ) - h) * γJ < v) : β + ((h : ℝ) - l) * γ < v + ((l' : ℝ) - l) * γ := by
  have hl' : (h : ℝ) ≤ l' := by exact_mod_cast hl
  have := mul_nonneg (sub_nonneg.2 hl') (sub_nonneg.2 hγ)
  linarith

/-- **The statement (M) of Step 5 of the proof of Theorem 11.55.5** (Volume 9 of the handbook).
Let `γ_j ≤ Λ`, `γ_J ≤ Λ` and `d (Λ - γ_j) ≤ Λ - γ_J`. Then `a γ_j ≥ b Λ + c γ_J` for all natural
numbers `a = b + c` with `c ≥ 1` and `a ≤ d`. For `d = 8` this is
`T7RigidDegreeEight.deep_bound`. -/
theorem deep_bound_le {Λ γ γJ : ℝ} {a b c d : ℕ} (hγ : γ ≤ Λ) (hJ : γJ ≤ Λ)
    (hdeep : d * (Λ - γ) ≤ Λ - γJ) (habc : a = b + c) (hc : 1 ≤ c) (ha : a ≤ d) :
    b * Λ + c * γJ ≤ a * γ := by
  have hab : (a : ℝ) = b + c := by exact_mod_cast habc
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have ha' : (a : ℝ) ≤ d := by exact_mod_cast ha
  have h1 : (a : ℝ) * (Λ - γ) ≤ d * (Λ - γ) := mul_le_mul_of_nonneg_right ha' (by linarith)
  have h2 : (1 : ℝ) * (Λ - γJ) ≤ c * (Λ - γJ) := mul_le_mul_of_nonneg_right hc' (by linarith)
  rw [hab] at h1 ⊢
  linarith

/-- **The deep index of Step 5 of the proof of Theorem 11.55.5** (Volume 9 of the handbook). If
`γ_j ≤ Λ` for each `j`, `γ_j → Λ`, `γ_J < Λ` and `δ > 0`, then there is `j ≥ J` with
`d (Λ - γ_j) ≤ Λ - γ_J` and `d (Λ - γ_j) < δ`. -/
theorem exists_deep_index_le {γ : ℕ → ℝ} {Λ δ : ℝ} (d J : ℕ) (hγ : Tendsto γ atTop (𝓝 Λ))
    (hle : ∀ j, γ j ≤ Λ) (hJ : γ J < Λ) (hδ : 0 < δ) :
    ∃ j ≥ J, d * (Λ - γ j) ≤ Λ - γ J ∧ d * (Λ - γ j) < δ := by
  have hd : (0 : ℝ) < d + 1 := by positivity
  have hm : max (Λ - (Λ - γ J) / (d + 1)) (Λ - δ / (d + 1)) < Λ :=
    max_lt_iff.2 ⟨by linarith [div_pos (sub_pos.2 hJ) hd], by linarith [div_pos hδ hd]⟩
  obtain ⟨j, h1, h2⟩ := ((hγ.eventually (lt_mem_nhds hm)).and (eventually_ge_atTop J)).exists
  rw [max_lt_iff] at h1
  have e1 : (Λ - γ j) * (d + 1) < Λ - γ J := (lt_div_iff₀ hd).1 (by linarith [h1.1])
  have e2 : (Λ - γ j) * (d + 1) < δ := (lt_div_iff₀ hd).1 (by linarith [h1.2])
  have h0 : 0 ≤ Λ - γ j := sub_nonneg.2 (hle j)
  exact ⟨j, h2, by linarith, by linarith⟩

/-- **Step 7 of the proof of Theorem 11.55.5, the terms above `h`** (Volume 9 of the handbook).
Let `l < h < l'' ≤ d`, `γ_j ≤ Λ`, `γ_J ≤ Λ` and `d (Λ - γ_j) ≤ Λ - γ_J`. If
`w(V_{l''}) > β - (l'' - h) γ_J` (Step 3), then `w(V_{l''}) + (l'' - l) γ_j > β + (h - l) Λ`. The
proof is (M) with `(a, b, c) = (l'' - l, h - l, l'' - h)`. With `l` in the place of `z` this is
also the case `l'' > h` of Step 7 (ii). -/
theorem step_seven_high {Λ γ γJ β v : ℝ} {l h l'' d : ℕ} (hγ : γ ≤ Λ) (hJ : γJ ≤ Λ)
    (hdeep : d * (Λ - γ) ≤ Λ - γJ) (hlh : l < h) (hh : h < l'') (hd : l'' ≤ d)
    (hV : β - ((l'' : ℝ) - h) * γJ < v) : β + ((h : ℝ) - l) * Λ < v + ((l'' : ℝ) - l) * γ := by
  have hM := deep_bound_le (a := l'' - l) (b := h - l) (c := l'' - h) hγ hJ hdeep (by omega)
    (by omega) (by omega)
  have e1 : ((l'' - l : ℕ) : ℝ) = l'' - l := by rw [Nat.cast_sub (by omega : l ≤ l'')]
  have e2 : ((h - l : ℕ) : ℝ) = h - l := by rw [Nat.cast_sub (by omega : l ≤ h)]
  have e3 : ((l'' - h : ℕ) : ℝ) = l'' - h := by rw [Nat.cast_sub (by omega : h ≤ l'')]
  rw [e1, e2, e3] at hM
  linarith

/-- **Step 7 of the proof of Theorem 11.55.5, the rows that are not critical** (Volume 9 of the
handbook). If `w(V_{l''}) ≥ β + (h - l'') Λ + δ` and `(l'' - l)(Λ - γ_j) < δ` (from the choice of
the deep index), then `w(V_{l''}) + (l'' - l) γ_j > β + (h - l) Λ`. -/
theorem step_seven_low {Λ γ β v δ : ℝ} {l h l'' : ℕ} (hV : β + ((h : ℝ) - l'') * Λ + δ ≤ v)
    (hδ : ((l'' : ℝ) - l) * (Λ - γ) < δ) : β + ((h : ℝ) - l) * Λ < v + ((l'' : ℝ) - l) * γ := by
  linarith

variable {p : ℕ}

/-- **Step 7 (i) of the proof of Theorem 11.55.5, the critical rows** (Volume 9 of the handbook).
Let `l` have the property (C1). If `l ≺ l' ≼ l''` and `l'' ∈ Z`, then `l'' ∈ U(l)` and
`l' = l''`. So a term `l''` of Step 7 (i) with `l'' ∈ Z` gives `l' ∈ U`, and this case does not
occur. -/
theorem step_seven_eq (hp : 2 ≤ p) {Z : Finset ℕ} {l l' l'' : ℕ} (hC1 : CondOne p Z l)
    (hl' : DigitLT p l l') (hl'l'' : DigitLE p l' l'') (hZ : l'' ∈ Z) :
    l'' ∈ upSet p Z l ∧ l' = l'' := by
  have hll'' : DigitLE p l l'' := hl'.1.trans hp hl'l''
  have hne : l ≠ l'' := by
    intro e
    subst e
    exact hl'.2 (DigitLE.antisymm hp hl'.1 hl'l'')
  have hU : l'' ∈ upSet p Z l := mem_upSet.2 ⟨hZ, hll'', hne⟩
  obtain ⟨a, -, ha, hda⟩ := hC1 l'' hU
  refine ⟨hU, ?_⟩
  rcases eq_or_eq_of_digitLE_add_pow hp hda hl'.1 (by rw [← ha]; exact hl'l'') with h | h
  · exact absurd h.symm hl'.2
  · rw [h, ha]

/-- **Step 7 (ii) of the proof of Theorem 11.55.5, no chain in `U`** (Volume 9 of the handbook).
Let `l` have the property (C1). Then there are no `z` and `l'' ∈ Z` with `l ≺ z ≺ l''`. -/
theorem step_seven_not_lt (hp : 2 ≤ p) {Z : Finset ℕ} {l z l'' : ℕ} (hC1 : CondOne p Z l)
    (hz : DigitLT p l z) (hzl : DigitLT p z l'') (hZ : l'' ∈ Z) : False :=
  hzl.2 (step_seven_eq hp hC1 hz hzl.1 hZ).2

/-- **Step 6 of the proof of Theorem 11.55.5** (Volume 9 of the handbook). Distinct elements
`z = l + p ^ a(z)` of `U` have distinct `a(z)`, and `z ≤ z'` if and only if `a(z) ≤ a(z')`. So the
largest element `L` of `U` has the largest `a(z)`, `a*`. -/
theorem step_six_inj (hp : 2 ≤ p) {l a b : ℕ} :
    (l + p ^ a = l + p ^ b ↔ a = b) ∧ (l + p ^ a ≤ l + p ^ b ↔ a ≤ b) := by
  constructor
  · constructor
    · intro h
      exact Nat.pow_right_injective hp (show p ^ a = p ^ b by omega)
    · rintro rfl
      rfl
  · rw [Nat.add_le_add_iff_left]
    exact Nat.pow_le_pow_iff_right (by omega)

/-- **Step 9 of the proof of Theorem 11.55.5, the values** (Volume 9 of the handbook). Let
`z = l + p ^ a`, `L = l + p ^ {a*}`, `w(X_z) = β + (h - z) Λ` and `w(X_L) = β + (h - L) Λ`
(Step 7 (ii), a hypothesis here). Then `w(X_z) - w(X_L) = (p ^ {a*} - p ^ a) Λ`, the value of
`A_{a(z)}`, and `β + (h - l) Λ - w(X_L) = p ^ {a*} Λ`, the bound for the left side. -/
theorem step_nine_values {β Λ wz wL : ℝ} {h l z L a a' : ℕ} (hz : z = l + p ^ a)
    (hL : L = l + p ^ a') (hwz : wz = β + ((h : ℝ) - z) * Λ) (hwL : wL = β + ((h : ℝ) - L) * Λ) :
    wz - wL = ((p : ℝ) ^ a' - (p : ℝ) ^ a) * Λ ∧ β + ((h : ℝ) - l) * Λ - wL = (p : ℝ) ^ a' * Λ := by
  subst hz hL hwz hwL
  push_cast
  constructor <;> ring

/-- **Step 10 of the proof of Theorem 11.55.5, the divisibility** (Volume 9 of the handbook). If
`p ∣ l` and `a ≥ 1`, then `p ∣ l + p ^ a`. With (C2), `a* ≥ 1`, so `p ∣ L`. -/
theorem step_ten_dvd {l a : ℕ} (hl : p ∣ l) (ha : 1 ≤ a) : p ∣ l + p ^ a :=
  dvd_add hl (dvd_pow_self p (by omega))

/-- **Step 10 of the proof of Theorem 11.55.5, the coefficient of `l + 1`** (Volume 9 of the
handbook). If `p ∣ l`, then `C(l + 1, l) = l + 1 = 1` in a ring of characteristic `p`. -/
theorem step_ten_choose (R : Type*) [AddMonoidWithOne R] [CharP R p] {l : ℕ} (hl : p ∣ l) :
    (((l + 1).choose l : ℕ) : R) = 1 := by
  rw [Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one, (CharP.cast_eq_zero_iff R p l).2 hl,
    zero_add]

/-- **Step 10 of the proof of Theorem 11.55.5, the values of the `A`** (Volume 9 of the handbook).
If `w(X_{z, ρ}) ≥ (β + (h - z) Λ - w(ρ)) / p` and `w(X_{L, ρ}) = β' + (h - L) Λ / p` with
`β' = (β - w(ρ)) / p` (facts of the Hahn field, hypotheses here), then
`w(X_{z, ρ}) - w(X_{L, ρ}) ≥ (L - z) Λ / p`. -/
theorem step_ten_values (hp : 0 < p) {β Λ wρ x xL : ℝ} {h z L : ℕ}
    (hx : (β + ((h : ℝ) - z) * Λ - wρ) / p ≤ x) (hxL : xL = (β - wρ) / p + ((h : ℝ) - L) * Λ / p) :
    ((L : ℝ) - z) * Λ / p ≤ x - xL := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have e : ((L : ℝ) - z) * Λ / p = (β + ((h : ℝ) - z) * Λ - wρ) / p - xL := by
    rw [hxL]
    field_simp
    ring
  linarith

/-- **Step 10 of the proof of Theorem 11.55.5, the powers** (Volume 9 of the handbook). For
`z = l + p ^ (t + 1)` and `L = l + p ^ (s + 1)`, `(L - z) Λ / p = (p ^ s - p ^ t) Λ`, the bound for
`A_{a(z) - 1}` in Lemma 11.55.2 with `s = a* - 1`. For `z = l`, `(L - l) Λ / p = p ^ s Λ`. -/
theorem step_ten_pow (hp : 0 < p) {Λ : ℝ} (l s t : ℕ) :
    ((((l + p ^ (s + 1) : ℕ) : ℝ) - ((l + p ^ (t + 1) : ℕ) : ℝ)) * Λ / p =
      ((p : ℝ) ^ s - (p : ℝ) ^ t) * Λ) ∧
    ((((l + p ^ (s + 1) : ℕ) : ℝ) - l) * Λ / p = (p : ℝ) ^ s * Λ) := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- **Step 10 of the proof of Theorem 11.55.5, the words** (Volume 9 of the handbook). For
`L = l + p ^ a`,
`(β + (h - l - 1) Λ + w(σ) - w(ρ)) / p - β' - (h - L) Λ / p = ((p ^ a - 1) Λ + w(σ)) / p`, with
`β' = (β - w(ρ)) / p`. This is the bound for the word `σ` in Lemma 11.55.2 with `s = a* - 1`. -/
theorem step_ten_word {β Λ wσ wρ : ℝ} {h l L a : ℕ} (hL : L = l + p ^ a) :
    (β + ((h : ℝ) - l - 1) * Λ + wσ - wρ) / p - ((β - wρ) / p + ((h : ℝ) - L) * Λ / p) =
      (((p : ℝ) ^ a - 1) * Λ + wσ) / p := by
  subst hL
  push_cast
  ring

end Steps

/-! ### Example 11.55.8 and the exercises -/

section Examples

/-- **Example 11.55.8, the count** (Volume 9 of the handbook). The `128` sets `Z = Z' ∪ {8}` with
`Z' ⊆ {1, …, 7}` fall into five groups of `64`, `32`, `16`, `8` and `8` sets. -/
theorem example8_card :
    (Finset.Icc 1 7).powerset.card = 128 ∧
    ((Finset.Icc 1 7).powerset.filter fun Z => 7 ∈ Z).card = 64 ∧
    ((Finset.Icc 1 7).powerset.filter fun Z => 7 ∉ Z ∧ 5 ∈ Z).card = 32 ∧
    ((Finset.Icc 1 7).powerset.filter fun Z => 7 ∉ Z ∧ 5 ∉ Z ∧ 3 ∈ Z).card = 16 ∧
    ((Finset.Icc 1 7).powerset.filter fun Z => 7 ∉ Z ∧ 5 ∉ Z ∧ 3 ∉ Z ∧ 6 ∈ Z).card = 8 ∧
    ((Finset.Icc 1 7).powerset.filter fun Z => Z ⊆ {1, 2, 4}).card = 8 := by
  decide +kernel

/-- **Example 11.55.8, the group `7 ∈ Z`** (Volume 9 of the handbook). For `p = 2` and `h = 8`,
the level is `l = 5` with `U = {7}`, and `chosenLevel` picks it. -/
theorem example8_group_seven : ∀ Z ∈ (Finset.Icc 1 7).powerset, 7 ∈ Z →
    IsLevel 2 8 (insert 8 Z) 5 ∧ upSet 2 (insert 8 Z) 5 = {7} ∧
      chosenLevel 2 8 (insert 8 Z) = 5 := by
  decide +kernel

/-- **Example 11.55.8, the group `7 ∉ Z`, `5 ∈ Z`** (Volume 9 of the handbook). The level is
`l = 1`, with `5 ∈ U ⊆ {3, 5}`. -/
theorem example8_group_five : ∀ Z ∈ (Finset.Icc 1 7).powerset, 7 ∉ Z → 5 ∈ Z →
    IsLevel 2 8 (insert 8 Z) 1 ∧ 5 ∈ upSet 2 (insert 8 Z) 1 ∧ upSet 2 (insert 8 Z) 1 ⊆ {3, 5} ∧
      chosenLevel 2 8 (insert 8 Z) = 1 := by
  decide +kernel

/-- **Example 11.55.8, the group `3 ∈ Z`, `5, 7 ∉ Z`** (Volume 9 of the handbook). The level is
`l = 1`, with `U = {3}`. -/
theorem example8_group_three : ∀ Z ∈ (Finset.Icc 1 7).powerset, 7 ∉ Z → 5 ∉ Z → 3 ∈ Z →
    IsLevel 2 8 (insert 8 Z) 1 ∧ upSet 2 (insert 8 Z) 1 = {3} ∧
      chosenLevel 2 8 (insert 8 Z) = 1 := by
  decide +kernel

/-- **Example 11.55.8, the group `3, 5, 7 ∉ Z`, `6 ∈ Z`** (Volume 9 of the handbook). The levels
`l = 4` and `l = 2` both work, with `U = {6}`, and `chosenLevel` picks `4`. -/
theorem example8_group_six : ∀ Z ∈ (Finset.Icc 1 7).powerset, 7 ∉ Z → 5 ∉ Z → 3 ∉ Z → 6 ∈ Z →
    IsLevel 2 8 (insert 8 Z) 4 ∧ upSet 2 (insert 8 Z) 4 = {6} ∧
      IsLevel 2 8 (insert 8 Z) 2 ∧ upSet 2 (insert 8 Z) 2 = {6} ∧
      chosenLevel 2 8 (insert 8 Z) = 4 := by
  decide +kernel

/-- **Example 11.55.8, the group `Z ⊆ {1, 2, 4, 8}`** (Volume 9 of the handbook). The level is
`l = 0` with `U = Z`, and `L = 8 = 0 + 2 ^ 3`, so `a* = 3`. -/
theorem example8_group_powers : ∀ Z ∈ (Finset.Icc 1 7).powerset, Z ⊆ {1, 2, 4} →
    IsLevel 2 8 (insert 8 Z) 0 ∧ upSet 2 (insert 8 Z) 0 = insert 8 Z ∧
      chosenLevel 2 8 (insert 8 Z) = 0 ∧ (8 : ℕ) = 0 + 2 ^ 3 := by
  decide +kernel

/-- **Exercise 1, the first list** (Volume 9, Section 11.55, of the handbook). For `p = 3` the
`l' ≤ 20` with `2 ≼ l'` are `2, 5, 8, 11, 14, 17, 20`, and `3 ∤ l'` for each of them. -/
theorem exercise1_two :
    (range 21).filter (DigitLE 3 2) = {2, 5, 8, 11, 14, 17, 20} ∧
      ∀ l' ∈ (range 21).filter (DigitLE 3 2), ¬ 3 ∣ l' := by
  decide

/-- **Exercise 1, the second list** (Volume 9, Section 11.55, of the handbook). For `p = 3` the
`l' ≤ 20` with `3 ≼ l'` are `3, …, 8` and `12, …, 17`. For `deg F_0 ≤ 8` the formula of
Lemma 11.55.4 for `H_2` has the terms `l' = 2, 5, 8`, and for `H_3` the terms `l' = 3, …, 8`. -/
theorem exercise1_three :
    (range 21).filter (DigitLE 3 3) = {3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17} ∧
      (range 9).filter (DigitLE 3 2) = {2, 5, 8} ∧
      (range 9).filter (DigitLE 3 3) = {3, 4, 5, 6, 7, 8} := by
  decide

/-- **Exercise 2, the levels** (Volume 9, Section 11.55, of the handbook). For `p = 2` and
`h = 8` the levels of Lemma 11.55.3 are `{0}` for `Z = {8}`, `{2, 4}` for `Z = {6, 8}`, `{1}` for
`Z = {1, 3, 5, 8}` and `{3, 5}` for `Z = {6, 7, 8}`. -/
theorem exercise2_levels :
    (range 8).filter (IsLevel 2 8 {8}) = {0} ∧
      (range 8).filter (IsLevel 2 8 {6, 8}) = {2, 4} ∧
      (range 8).filter (IsLevel 2 8 {1, 3, 5, 8}) = {1} ∧
      (range 8).filter (IsLevel 2 8 {6, 7, 8}) = {3, 5} := by
  decide

/-- **Exercise 2, the level `6`** (Volume 9, Section 11.55, of the handbook). For `p = 2` and
`Z = {6, 7, 8}`, `l = 6` has `U(6) = {7}` and satisfies (C1) but not (C2). -/
theorem exercise2_six :
    upSet 2 {6, 7, 8} 6 = {7} ∧ CondOne 2 {6, 7, 8} 6 ∧ ¬ CondTwo 2 {6, 7, 8} 6 := by
  decide

/-- **Exercise 3, the levels** (Volume 9, Section 11.55, of the handbook). For `p = 2` and
`Z = {h}` the levels are `{2, 4}` for `h = 6`, `{3, 5}` for `h = 7` and `{0}` for `h = 8`. -/
theorem exercise3_levels :
    (range 6).filter (IsLevel 2 6 {6}) = {2, 4} ∧
      (range 7).filter (IsLevel 2 7 {7}) = {3, 5} ∧
      (range 8).filter (IsLevel 2 8 {8}) = {0} := by
  decide

/-- **Exercise 5, the polynomial** (Volume 9, Section 11.55, of the handbook). In characteristic
`3`, `(ζ - c) ^ 3 = ζ ^ 3 - c ^ 3`. So `x_1 (t - ψ_{<J}) ^ 3` has no term of the degrees `1` and
`2` in `t`. -/
theorem exercise5_cube {R : Type*} [CommRing R] [CharP R 3] (ζ c : R) :
    (ζ - c) ^ 3 = ζ ^ 3 - c ^ 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact sub_pow_char ζ c

end Examples

end T7ConstantHeight

end Singularity
