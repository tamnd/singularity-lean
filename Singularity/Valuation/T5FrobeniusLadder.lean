/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ConditionC
import Singularity.Valuation.StepByPthRoot
import Singularity.Valuation.T1Henselization
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# The Frobenius ladder and the loop of Question 9.72.12

This file is a step to Target T5 of the milestone S13 (issue #678). It formalizes the parts of Volume 9, Section 9.78 of the handbook that fit the Lean frame of Target T5: the conditions of Definition 9.78.1, the logic of Theorem 9.78.6 and Corollary 9.78.7, the algebra of Propositions 9.78.2 to 9.78.5, and Proposition 9.78.11.

## The ladder

Let `F = K_0(t_1, t_2)` with `K_0 = k(x)`. For `n ≥ 0` the ladder field `P_{1, n}` is `K_0(t_1^{p^n}, t_2)`. In Lean it is `ladderField k p S t n = k(t^{p^n}, S)`, where `S` holds the other generators. The step `S_{i, j}` has the base `P_{i, j+1}`, the element `t_i^{p^j}` and the top `P_{i, j}`.

## The logic of the ladder

The properties M, (T) and the class (O) are not formalized for the rungs. So Part A works with a `Ladder`: three families of statements `M n`, `InO n` and `T j`, indexed by the rung and by the step. The handbook proves two facts about them in Section 9.72, and Lean takes them as the hypotheses `Ladder.TaylorCriterion` (Theorem 9.72.10: (T) at a step gives M of its top) and `Ladder.ExitGivesM` (Proposition 9.72.13, part 1: a rung outside (O) has M). At the level of all fields, `LadderFamily.Section972` is the named statement that these two facts hold on each ladder of a field of (O1-bi, disc). With these, Theorem 9.78.6 (parts 0 to 3) and Corollary 9.78.7 are proved in full.

## What is proved

* Definition 9.78.1: `Ladder.TM`, `Ladder.Y`, `Ladder.Exit`, `Ladder.Stay`, `LadderFamily.T0`, `LadderFamily.TMLad`, `LadderFamily.YLad`, `LadderFamily.ExitAll`, `LadderFamily.N2Disc`, `ladderField` and `deficit`.
* The order of the conditions: `Ladder.tm_of_t`, `Ladder.y_of_tm`.
* Theorem 9.78.6: part 0 is `Ladder.m_zero_of_t_zero` and `LadderFamily.n2Disc_of_t0`. Part 1 is `Ladder.exit_iff_not_stay`, `Ladder.m_zero_of_least_exit`, `Ladder.m_zero_of_exit` and `Ladder.m_zero_of_stay`. Part 2 is `LadderFamily.n2Disc_of_exitAll_of_tmLad` and `LadderFamily.n2Disc_of_exitAll_of_yLad`. Part 3 is `LadderFamily.n2Disc_iff_of_tmLad` and `LadderFamily.n2Disc_iff_of_yLad`.
* Corollary 9.78.7: `Ladder.m_zero_of_krasner`.
* Proposition 9.78.2, part 1 (the range of the deficit): `deficit_mem`. Part 3 (Frobenius keeps the `p`-degree): `pthPowers_eq_fieldRange`, `frobeniusEquiv` and `finrank_pthPowers_pthPowers`.
* Proposition 9.78.3, part 3 (the algebraic core): `adjoin_simple_eq_top_of_finrank_prime` and `mem_adjoin_and_mem_adjoin_iff`.
* Proposition 9.78.4, parts 1 to 3: `isKrasnerApproximant_pow`, `isSeparable_pow_of_isSeparable`, `isKrasnerApproximable_pow`, `isKrasnerApproximable_pow_pow`, `isKrasnerClass_pow_pow` and `eq_empty_or_eq_setOf_le`.
* Proposition 9.78.5, part 1: `iInf_adjoin_pow_eq_bot` and `iInf_ladderField`. Part 2: `not_le_henselization_of_datum`.
* The ladder steps: `ladderField_succ_le`, `ladderField_antitone`, `restrictScalars_adjoin_ladderField_succ` (the top of a step is the base with `t^{p^j}` adjoined).
* Proposition 9.78.11: `not_exists_dense_base`, under the named statements of Section 9.65 and the named statement `RungIsDense`.

## Named statements

* `Ladder.TaylorCriterion` and `Ladder.ExitGivesM`, collected in `LadderFamily.Section972`: Theorem 9.72.10 and Proposition 9.72.13, part 1. They are not in Lean.
* `RungIsDense`: each rung `P_{i, j}` is dense in `F` when `∂_i` is not continuous (Proposition 9.72.13, part 2(a)). It uses completions and Lemma 9.11.11, which are not in Lean.
* `SmallDenseFieldGivesCoordinates` and `CoordinatesGiveConditionC` of `Singularity.T5ConditionC`, through Corollary 9.65.7, part 1.

The step from the Lean form of Krasner approximability (with automorphisms of `Ω` over `L`) to the form with conjugates is the usual one for an algebraically closed `Ω`. It is not proved here.

## What is not in Lean

The completions of Propositions 9.78.2 and 9.78.3, the link between the derivations and the closure (Lemma 9.11.11), Proposition 9.78.8, Theorem 9.78.9 and Corollary 9.78.10 (states, Taylor centers and the Newton iteration). Proposition 9.78.11 asks the base field `E_1` to be finitely generated over `k`. The handbook gets this from the fact that a subfield of a function field is finitely generated, which Mathlib does not have.
-/

namespace Singularity

namespace T5FrobeniusLadder

open T5ConditionC

/-! ### Part A: the logic of one ladder -/

/-- **One ladder** (Volume 9, Definition 9.78.1, of the handbook). For a field `F` and a direction `i`, `M n` says that the rung `P_{i, n}` has property M, `InO n` says that it lies in the class (O) for its data, and `T j` says that (T) holds at the step `S_{i, j} = (P_{i, j+1}, t_i^{p^j}, P_{i, j})`. The rung `P_{i, 0}` is `F`. -/
structure Ladder where
  /-- The rung `P_{i, n}` has property M. -/
  M : ℕ → Prop
  /-- The rung `P_{i, n}` lies in the class (O) for its data. -/
  InO : ℕ → Prop
  /-- Condition (T) holds at the step `S_{i, j}`. -/
  T : ℕ → Prop

namespace Ladder

variable (L : Ladder)

/-- **(T|M) at a step** (Definition 9.78.1, part 3). If the base `P_{i, j+1}` has M, then (T) holds at `S_{i, j}`. -/
def TM (j : ℕ) : Prop :=
  L.M (j + 1) → L.T j

/-- **(Y) at a step** (Definition 9.78.1, part 3). If the base `P_{i, j+1}` has M, then the top `P_{i, j}` has M. -/
def Y (j : ℕ) : Prop :=
  L.M (j + 1) → L.M j

/-- **EXIT** (Definition 9.78.1, part 6). Some rung `P_{i, n}` with `n ≥ 1` does not lie in (O). -/
def Exit : Prop :=
  ∃ n, 1 ≤ n ∧ ¬ L.InO n

/-- **STAY** (Definition 9.78.1, part 6). Every rung `P_{i, n}` with `n ≥ 1` lies in (O). -/
def Stay : Prop :=
  ∀ n, 1 ≤ n → L.InO n

/-- **Theorem 9.72.10 on the ladder.** (T) at the step `S_{i, j}` gives M of its top `P_{i, j}`. This is a named statement: Theorem 9.72.10 and the fact that `S_{i, j}` is a dense step (Proposition 9.72.13, part 2(c)) are not in Lean. -/
def TaylorCriterion : Prop :=
  ∀ j, L.T j → L.M j

/-- **Proposition 9.72.13, part 1, on the ladder.** A rung `P_{i, n}` with `n ≥ 1` that does not lie in (O) has M. This is a named statement that is not in Lean. -/
def ExitGivesM : Prop :=
  ∀ n, 1 ≤ n → ¬ L.InO n → L.M n

variable {L}

/-- **(T) implies (T|M)** (remark after Definition 9.78.1). -/
theorem tm_of_t {j : ℕ} (h : L.T j) : L.TM j :=
  fun _ => h

/-- **(T|M) implies (Y)** (remark after Definition 9.78.1), by Theorem 9.72.10. -/
theorem y_of_tm (hT : L.TaylorCriterion) {j : ℕ} (h : L.TM j) : L.Y j :=
  fun hM => hT j (h hM)

/-- **(T|M) or (Y) gives (Y).** -/
theorem y_of_tm_or_y (hT : L.TaylorCriterion) {j : ℕ} (h : L.TM j ∨ L.Y j) : L.Y j :=
  h.elim (y_of_tm hT) id

/-- **Theorem 9.78.6, part 0, on one ladder.** (T) at the top step `S_{i, 0}` gives M of `F`. No M at the base is used. -/
theorem m_zero_of_t_zero (hT : L.TaylorCriterion) (h : L.T 0) : L.M 0 :=
  hT 0 h

/-- **EXIT and STAY** (Theorem 9.78.6, part 1). EXIT holds if and only if STAY fails. -/
theorem exit_iff_not_stay : L.Exit ↔ ¬ L.Stay := by
  constructor
  · rintro ⟨n, hn, hO⟩ hS
    exact hO (hS n hn)
  · intro h
    by_contra h'
    apply h
    intro n hn
    by_contra hO
    exact h' ⟨n, hn, hO⟩

/-- **The descending induction** (proof of Theorem 9.78.6, part 1). If the rung `P_{i, n}` has M and (Y) holds at each step `S_{i, j}` with `j < n`, then each rung `P_{i, j}` with `j ≤ n` has M. -/
theorem m_of_le_of_steps {n : ℕ} (hn : L.M n) (hY : ∀ j, j < n → L.Y j) :
    ∀ j, j ≤ n → L.M j := by
  have key : ∀ d j, j + d = n → L.M j := by
    intro d
    induction d with
    | zero =>
      intro j hj
      rw [Nat.add_zero] at hj
      rw [hj]
      exact hn
    | succ d ih =>
      intro j hj
      exact hY j (by omega) (ih (j + 1) (by omega))
  intro j hj
  exact key (n - j) j (by omega)

/-- **M of `F` from the rung `P_{i, n}`.** If `P_{i, n}` has M and (T|M) or (Y) holds at each step `S_{i, j}` with `j < n`, then `F` has M. -/
theorem m_zero_of_steps (hT : L.TaylorCriterion) {n : ℕ} (hn : L.M n)
    (hS : ∀ j, j < n → L.TM j ∨ L.Y j) : L.M 0 :=
  m_of_le_of_steps hn (fun j hj => y_of_tm_or_y hT (hS j hj)) 0 (Nat.zero_le n)

/-- **The least exit.** If EXIT holds, there is a least `n ≥ 1` with `P_{i, n}` not in (O). -/
theorem exists_least_exit (h : L.Exit) :
    ∃ n, 1 ≤ n ∧ ¬ L.InO n ∧ ∀ m, 1 ≤ m → m < n → L.InO m := by
  classical
  have hex : ∃ n, 1 ≤ n ∧ ¬ L.InO n := h
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun m hm hmn => ?_⟩
  by_contra hO
  exact Nat.find_min hex hmn ⟨hm, hO⟩

/-- **Theorem 9.78.6, part 1(a).** Let `n ≥ 1` be an index with `P_{i, n}` not in (O), for example the least one. If (T|M) or (Y) holds at each step `S_{i, j}` with `j < n`, then `F` has M. -/
theorem m_zero_of_least_exit (hT : L.TaylorCriterion) (hE : L.ExitGivesM) {n : ℕ} (hn : 1 ≤ n)
    (hO : ¬ L.InO n) (hS : ∀ j, j < n → L.TM j ∨ L.Y j) : L.M 0 :=
  m_zero_of_steps hT (hE n hn hO) hS

/-- **Theorem 9.78.6, part 1(a), with (T|M) or (Y) at every step.** If EXIT holds and (T|M) or (Y) holds at every step, then `F` has M. -/
theorem m_zero_of_exit (hT : L.TaylorCriterion) (hE : L.ExitGivesM) (h : L.Exit)
    (hS : ∀ j, L.TM j ∨ L.Y j) : L.M 0 := by
  obtain ⟨n, hn, hO, -⟩ := exists_least_exit h
  exact m_zero_of_least_exit hT hE hn hO fun j _ => hS j

/-- **Theorem 9.78.6, part 1(b), the induction.** Under STAY, if `P_{i, n}` with `n ≥ 1` has M and (T|M) or (Y) holds at each step `S_{i, j}` with `j < n`, then `F` has M. The statement that the rungs lie in (O1-bi, disc) with the same completion and deficit is Proposition 9.72.13, part 2(d), and Proposition 9.78.2, part 2. They are not in Lean. -/
theorem m_zero_of_stay (hT : L.TaylorCriterion) (_hstay : L.Stay) {n : ℕ} (_hn : 1 ≤ n)
    (hM : L.M n) (hS : ∀ j, j < n → L.TM j ∨ L.Y j) : L.M 0 :=
  m_zero_of_steps hT hM hS

/-- **Corollary 9.78.7, the Krasner entry.** Let `K n` say that `t_i^{p^n}` is Krasner approximable over `L_{t_{3-i}}`. Let `F = P_{i, 0}` lie in (O), and let a rung in (O) with `K n` have M. This is (N2-K) together with Proposition 9.78.4, part 3, and Proposition 9.78.2, part 2. If `K n₀` holds and (T|M) or (Y) holds at each step `S_{i, j}` with `j < n₀`, then `F` has M. -/
theorem m_zero_of_krasner (hT : L.TaylorCriterion) (hE : L.ExitGivesM) (K : ℕ → Prop)
    (hN2K : ∀ n, K n → L.InO n → L.M n) (hF : L.InO 0) {n₀ : ℕ} (hK : K n₀)
    (hS : ∀ j, j < n₀ → L.TM j ∨ L.Y j) : L.M 0 := by
  have hM : L.M n₀ := by
    by_cases hO : L.InO n₀
    · exact hN2K n₀ hK hO
    · have hn : 1 ≤ n₀ := by
        rcases Nat.eq_zero_or_pos n₀ with h0 | h0
        · rw [h0] at hO
          exact absurd hF hO
        · exact h0
      exact hE n₀ hn hO
  exact m_zero_of_steps hT hM hS

end Ladder

/-- **Sets of indices closed under the successor** (Volume 9, Proposition 9.78.4, part 3, of the handbook). A set `N ⊆ ℕ` with `n ∈ N → n + 1 ∈ N` is empty or of the form `{n : n ≥ n₀}`. -/
theorem eq_empty_or_eq_setOf_le (N : Set ℕ) (h : ∀ n, n ∈ N → n + 1 ∈ N) :
    N = ∅ ∨ ∃ n₀, N = {n | n₀ ≤ n} := by
  classical
  by_cases hne : ∃ n, n ∈ N
  · right
    refine ⟨Nat.find hne, Set.ext fun n => ⟨fun hn => Nat.find_min' hne hn, fun hn => ?_⟩⟩
    induction n, hn using Nat.le_induction with
    | base => exact Nat.find_spec hne
    | succ n _ ih => exact h n ih
  · left
    exact Set.eq_empty_iff_forall_notMem.mpr fun n hn => hne ⟨n, hn⟩

/-! ### Part A': the ladders of all fields -/

/-- **The ladders of a class of fields** (Volume 9, Definition 9.78.1, parts 4 to 6, of the handbook). The type `ι` indexes fields. `Disc F` says that `F` lies in (O1-bi, disc), `NotCont F i` says that the derivation `∂_i` of `F` is not continuous, `M F` says that `F` has M, and `ladder F i` is the ladder of `F` in the direction `i`. Its rung `0` is `F`. -/
structure LadderFamily (ι : Type*) where
  /-- The field lies in (O1-bi, disc). -/
  Disc : ι → Prop
  /-- The derivation `∂_i` is not continuous. -/
  NotCont : ι → Fin 2 → Prop
  /-- The field has property M. -/
  M : ι → Prop
  /-- The ladder of the field in the direction `i`. -/
  ladder : ι → Fin 2 → Ladder
  /-- The rung `0` of each ladder is the field itself. -/
  m_zero : ∀ F i, (ladder F i).M 0 ↔ M F

namespace LadderFamily

variable {ι : Type*} (𝓛 : LadderFamily ι)

/-- **(T-0)** (Definition 9.78.1, part 4). Each field of (O1-bi, disc) has a direction `i` with `∂_i` not continuous such that (T) holds at `S_{i, 0}`. -/
def T0 : Prop :=
  ∀ F, 𝓛.Disc F → ∃ i, 𝓛.NotCont F i ∧ (𝓛.ladder F i).T 0

/-- **(T|M-lad)** (Definition 9.78.1, part 5). (T|M) holds at each step of each discontinuous ladder of each field of (O1-bi, disc). -/
def TMLad : Prop :=
  ∀ F, 𝓛.Disc F → ∀ i, 𝓛.NotCont F i → ∀ j, (𝓛.ladder F i).TM j

/-- **(Y) on the ladders.** (Y) holds at each step of each discontinuous ladder of each field of (O1-bi, disc). YES, the positive answer to Question 3.45.16, gives it, because the ladder steps are dense steps (Proposition 9.72.13, part 2(c)). -/
def YLad : Prop :=
  ∀ F, 𝓛.Disc F → ∀ i, 𝓛.NotCont F i → ∀ j, (𝓛.ladder F i).Y j

/-- **(EXIT-all)** (Definition 9.78.1, part 6). Each field of (O1-bi, disc) has a direction `i` with `∂_i` not continuous and EXIT in that direction. -/
def ExitAll : Prop :=
  ∀ F, 𝓛.Disc F → ∃ i, 𝓛.NotCont F i ∧ (𝓛.ladder F i).Exit

/-- **(N2-disc).** Each field of (O1-bi, disc) has M. -/
def N2Disc : Prop :=
  ∀ F, 𝓛.Disc F → 𝓛.M F

/-- **The facts of Section 9.72 on the ladders.** On each discontinuous ladder of a field of (O1-bi, disc), Theorem 9.72.10 and Proposition 9.72.13, part 1, hold. This is a named statement. These results are not in Lean. -/
def Section972 : Prop :=
  ∀ F, 𝓛.Disc F → ∀ i, 𝓛.NotCont F i →
    (𝓛.ladder F i).TaylorCriterion ∧ (𝓛.ladder F i).ExitGivesM

variable {𝓛}

/-- **Theorem 9.78.6, part 0.** (T-0) implies (N2-disc). -/
theorem n2Disc_of_t0 (h972 : 𝓛.Section972) (hT0 : 𝓛.T0) : 𝓛.N2Disc := by
  intro F hF
  obtain ⟨i, hi, hT⟩ := hT0 F hF
  exact (𝓛.m_zero F i).1 (Ladder.m_zero_of_t_zero (h972 F hF i hi).1 hT)

/-- **Theorem 9.78.6, part 1(a), for a field.** If EXIT holds in a discontinuous direction and (T|M) or (Y) holds at each step, then the field has M. -/
theorem m_of_exit (h972 : 𝓛.Section972) {F : ι} (hF : 𝓛.Disc F) {i : Fin 2}
    (hi : 𝓛.NotCont F i) (hE : (𝓛.ladder F i).Exit)
    (hS : ∀ j, (𝓛.ladder F i).TM j ∨ (𝓛.ladder F i).Y j) : 𝓛.M F :=
  (𝓛.m_zero F i).1 (Ladder.m_zero_of_exit (h972 F hF i hi).1 (h972 F hF i hi).2 hE hS)

/-- **Theorem 9.78.6, part 2, with (T|M-lad).** (EXIT-all) and (T|M-lad) imply (N2-disc). -/
theorem n2Disc_of_exitAll_of_tmLad (h972 : 𝓛.Section972) (hE : 𝓛.ExitAll) (hTM : 𝓛.TMLad) :
    𝓛.N2Disc := by
  intro F hF
  obtain ⟨i, hi, hx⟩ := hE F hF
  exact m_of_exit h972 hF hi hx fun j => Or.inl (hTM F hF i hi j)

/-- **Theorem 9.78.6, part 2, with YES.** (EXIT-all) and (Y) on the ladders imply (N2-disc). -/
theorem n2Disc_of_exitAll_of_yLad (h972 : 𝓛.Section972) (hE : 𝓛.ExitAll) (hY : 𝓛.YLad) :
    𝓛.N2Disc := by
  intro F hF
  obtain ⟨i, hi, hx⟩ := hE F hF
  exact m_of_exit h972 hF hi hx fun j => Or.inr (hY F hF i hi j)

/-- **Theorem 9.78.6, part 3, in the form with (Y).** Let (Y) hold on the ladders. Then (N2-disc) holds if and only if M holds on each field of (O1-bi, disc) with STAY in each discontinuous direction. -/
theorem n2Disc_iff_of_yLad (h972 : 𝓛.Section972) (hY : 𝓛.YLad) :
    𝓛.N2Disc ↔ ∀ F, 𝓛.Disc F → (∀ i, 𝓛.NotCont F i → (𝓛.ladder F i).Stay) → 𝓛.M F := by
  constructor
  · intro h F hF _
    exact h F hF
  · intro h F hF
    by_cases hx : ∃ i, 𝓛.NotCont F i ∧ (𝓛.ladder F i).Exit
    · obtain ⟨i, hi, he⟩ := hx
      exact m_of_exit h972 hF hi he fun j => Or.inr (hY F hF i hi j)
    · refine h F hF fun i hi => ?_
      by_contra hs
      exact hx ⟨i, hi, Ladder.exit_iff_not_stay.2 hs⟩

/-- **(T|M-lad) gives (Y) on the ladders**, by Theorem 9.72.10. -/
theorem yLad_of_tmLad (h972 : 𝓛.Section972) (hTM : 𝓛.TMLad) : 𝓛.YLad :=
  fun F hF i hi j => Ladder.y_of_tm (h972 F hF i hi).1 (hTM F hF i hi j)

/-- **Theorem 9.78.6, part 3, in the form with (T|M-lad).** Let (T|M-lad) hold. Then (N2-disc) holds if and only if M holds on each field of (O1-bi, disc) with STAY in each discontinuous direction. -/
theorem n2Disc_iff_of_tmLad (h972 : 𝓛.Section972) (hTM : 𝓛.TMLad) :
    𝓛.N2Disc ↔ ∀ F, 𝓛.Disc F → (∀ i, 𝓛.NotCont F i → (𝓛.ladder F i).Stay) → 𝓛.M F :=
  n2Disc_iff_of_yLad h972 (yLad_of_tmLad h972 hTM)

end LadderFamily

/-! ### Part B: the ladder fields -/

section LadderField

variable (k : Type*) {F : Type*} [Field k] [Field F] [Algebra k F] (p : ℕ)

/-- **The ladder field** (Volume 9, Definition 9.78.1, part 2, of the handbook). The field `k(t^{p^n}, S)`. For `S = {x, t_2}` and `t = t_1` it is `P_{1, n} = K_0(t_1^{p^n}, t_2)`. -/
def ladderField (S : Set F) (t : F) (n : ℕ) : IntermediateField k F :=
  IntermediateField.adjoin k (insert (t ^ p ^ n) S)

variable {k p} {S : Set F} {t : F}

/-- The rung `0` is `k(t, S)`, that is `F` itself. -/
theorem ladderField_zero : ladderField k p S t 0 = IntermediateField.adjoin k (insert t S) := by
  rw [ladderField, pow_zero, pow_one]

/-- The element `t^{p^n}` lies in the rung `n`. -/
theorem pow_mem_ladderField (n : ℕ) : t ^ p ^ n ∈ ladderField k p S t n :=
  IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)

/-- The set `S` lies in each rung. -/
theorem subset_ladderField (n : ℕ) : S ⊆ ladderField k p S t n :=
  fun _ hs => IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ hs)

/-- `t^{p^{n+1}} = (t^{p^n})^p`. -/
theorem pow_pow_succ (n : ℕ) : t ^ p ^ (n + 1) = (t ^ p ^ n) ^ p := by
  rw [pow_succ, pow_mul]

/-- **The rungs decrease.** `P_{i, n+1} ⊆ P_{i, n}`. -/
theorem ladderField_succ_le (n : ℕ) : ladderField k p S t (n + 1) ≤ ladderField k p S t n := by
  rw [ladderField, IntermediateField.adjoin_le_iff, Set.insert_subset_iff]
  refine ⟨?_, subset_ladderField n⟩
  rw [pow_pow_succ]
  exact pow_mem (pow_mem_ladderField n) p

/-- **The rungs decrease.** The ladder is antitone. -/
theorem ladderField_antitone : Antitone (ladderField k p S t) :=
  antitone_nat_of_succ_le ladderField_succ_le

/-- **The ladder step** (Definition 9.78.1, part 2). The step `S_{i, j}` has the base `P_{i, j+1}`, the element `z = t^{p^j}` with `z^p ∈ P_{i, j+1}`, and the top `P_{i, j} = P_{i, j+1}(z)`. -/
theorem restrictScalars_adjoin_ladderField_succ (n : ℕ) :
    (IntermediateField.adjoin (ladderField k p S t (n + 1)) {t ^ p ^ n}).restrictScalars k =
      ladderField k p S t n := by
  rw [ladderField, IntermediateField.adjoin_adjoin_left]
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff, Set.union_subset_iff, Set.insert_subset_iff,
      Set.singleton_subset_iff]
    refine ⟨⟨?_, subset_ladderField n⟩, pow_mem_ladderField n⟩
    rw [pow_pow_succ]
    exact pow_mem (pow_mem_ladderField n) p
  · rw [ladderField, IntermediateField.adjoin_le_iff, Set.insert_subset_iff]
    refine ⟨IntermediateField.subset_adjoin k _ (Or.inr rfl), fun s hs => ?_⟩
    exact IntermediateField.subset_adjoin k _ (Or.inl (Set.mem_insert_of_mem _ hs))

/-- The `p`-th power of the element of the step lies in the base: `(t^{p^n})^p ∈ P_{i, n+1}`. -/
theorem pow_mem_ladderField_succ (n : ℕ) : (t ^ p ^ n) ^ p ∈ ladderField k p S t (n + 1) := by
  rw [← pow_pow_succ]
  exact pow_mem_ladderField (n + 1)

end LadderField

/-! ### Part C: the rungs meet in `K_0(t_{3-i})` (Proposition 9.78.5, part 1) -/

section Intersection

variable {K : Type*} [Field K]

/-- The numerator of `X^n` is `X^n`. -/
theorem num_X_pow (n : ℕ) : (RatFunc.X ^ n : RatFunc K).num = Polynomial.X ^ n := by
  rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.num_algebraMap]

/-- The denominator of `X^n` is `1`. -/
theorem denom_X_pow (n : ℕ) : (RatFunc.X ^ n : RatFunc K).denom = 1 := by
  rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.denom_algebraMap]

/-- `[K(X) : K(X^n)] = n`. -/
theorem finrank_adjoin_X_pow (n : ℕ) :
    Module.finrank (IntermediateField.adjoin K {(RatFunc.X ^ n : RatFunc K)}) (RatFunc K) = n := by
  rw [RatFunc.finrank_eq_max_natDegree, num_X_pow, denom_X_pow]
  simp

/-- **The core of Proposition 9.78.5, part 1, in `K(X)`.** Let `p > 1`. A rational function that lies in `K(X^{p^n})` for each `n` is a constant. The proof is the degree argument: `[K(X) : K(f)]` is a multiple of each `p^n`. -/
theorem exists_eq_C_of_forall_mem_adjoin_X_pow {p : ℕ} (hp : 1 < p) (f : RatFunc K)
    (hf : ∀ n : ℕ, f ∈ IntermediateField.adjoin K {(RatFunc.X ^ p ^ n : RatFunc K)}) :
    ∃ c, f = RatFunc.C c := by
  by_contra hne
  have hd : 0 < max f.num.natDegree f.denom.natDegree := by
    by_contra h0
    apply hne
    rw [RatFunc.eq_C_iff]
    have h1 := le_max_left f.num.natDegree f.denom.natDegree
    have h2 := le_max_right f.num.natDegree f.denom.natDegree
    constructor <;> omega
  have hdvd : ∀ n : ℕ, p ^ n ∣ max f.num.natDegree f.denom.natDegree := by
    intro n
    have hle : IntermediateField.adjoin K {f} ≤
        IntermediateField.adjoin K {(RatFunc.X ^ p ^ n : RatFunc K)} :=
      IntermediateField.adjoin_simple_le_iff.mpr (hf n)
    have h := IntermediateField.finrank_dvd_of_le_left hle
    rwa [finrank_adjoin_X_pow, RatFunc.finrank_eq_max_natDegree] at h
  set d := max f.num.natDegree f.denom.natDegree
  have hle := Nat.le_of_dvd hd (hdvd d)
  have hlt : d < p ^ d := Nat.lt_pow_self hp
  omega

variable {L : Type*} [Field L] [Algebra K L]

/-- **Proposition 9.78.5, part 1, for one generator.** Let `t` be transcendental over `K`, and let `p > 1`. Then the fields `K(t^{p^n})` meet in `K`. -/
theorem iInf_adjoin_pow_eq_bot {p : ℕ} (hp : 1 < p) {t : L} (ht : Transcendental K t) :
    ⨅ n : ℕ, IntermediateField.adjoin K {t ^ p ^ n} = ⊥ := by
  classical
  let e := RatFunc.algEquivOfTranscendental t ht
  let ψ : RatFunc K →ₐ[K] L := (IntermediateField.adjoin K {t}).val.comp e.toAlgHom
  have hψX : ψ RatFunc.X = t := by
    simp [ψ, e, RatFunc.algEquivOfTranscendental_apply, RatFunc.num_X, RatFunc.denom_X]
  have hψinj : Function.Injective ψ := (ψ : RatFunc K →+* L).injective
  have hmap : ∀ n : ℕ, (IntermediateField.adjoin K {(RatFunc.X ^ p ^ n : RatFunc K)}).map ψ =
      IntermediateField.adjoin K {t ^ p ^ n} := by
    intro n
    rw [IntermediateField.adjoin_map, Set.image_singleton, map_pow, hψX]
  refine eq_bot_iff.mpr fun x hx => ?_
  have hxn : ∀ n : ℕ, x ∈ IntermediateField.adjoin K {t ^ p ^ n} := fun n =>
    (iInf_le (fun n : ℕ => IntermediateField.adjoin K {t ^ p ^ n}) n) hx
  have hx0 : x ∈ IntermediateField.adjoin K {t} := by
    have := hxn 0
    rwa [pow_zero, pow_one] at this
  set f : RatFunc K := e.symm ⟨x, hx0⟩ with hf
  have hxf : ψ f = x := by
    simp [ψ, f]
  have hfmem : ∀ n : ℕ, f ∈ IntermediateField.adjoin K {(RatFunc.X ^ p ^ n : RatFunc K)} := by
    intro n
    have h := hxn n
    rw [← hmap n, IntermediateField.mem_map] at h
    obtain ⟨g, hg, hgx⟩ := h
    rwa [hψinj (hgx.trans hxf.symm)] at hg
  obtain ⟨c, hc⟩ := exists_eq_C_of_forall_mem_adjoin_X_pow hp f hfmem
  rw [← hxf, hc, ← RatFunc.algebraMap_eq_C, AlgHom.commutes]
  exact IntermediateField.algebraMap_mem _ c

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **Proposition 9.78.5, part 1** (Volume 9 of the handbook). Let `t` be transcendental over `k(S)`, and let `p > 1`. Then the rungs `k(t^{p^n}, S)` meet in `k(S)`. For `S = {x, t_{3-i}}` this is `⋂_n P_{i, n} = K_0(t_{3-i})`. -/
theorem iInf_ladderField {p : ℕ} (hp : 1 < p) {S : Set F} {t : F}
    (ht : Transcendental (IntermediateField.adjoin k S) t) :
    ⨅ n : ℕ, ladderField k p S t n = IntermediateField.adjoin k S := by
  set B := IntermediateField.adjoin k S
  have hrw : ∀ n : ℕ, ladderField k p S t n =
      (IntermediateField.adjoin B {t ^ p ^ n}).restrictScalars k := by
    intro n
    rw [IntermediateField.adjoin_adjoin_left, ladderField, Set.union_singleton]
  apply le_antisymm
  · intro x hx
    have hxn : ∀ n : ℕ, x ∈ IntermediateField.adjoin B {t ^ p ^ n} := by
      intro n
      have h := (iInf_le (fun n : ℕ => ladderField k p S t n) n) hx
      rw [hrw n, IntermediateField.mem_restrictScalars] at h
      exact h
    have hxi : x ∈ ⨅ n : ℕ, IntermediateField.adjoin B {t ^ p ^ n} :=
      IntermediateField.adjoin_simple_le_iff.mp
        (le_iInf fun n => IntermediateField.adjoin_simple_le_iff.mpr (hxn n))
    rw [iInf_adjoin_pow_eq_bot hp ht, IntermediateField.mem_bot] at hxi
    obtain ⟨b, rfl⟩ := hxi
    exact b.2
  · exact le_iInf fun n =>
      IntermediateField.adjoin.mono k _ _ (Set.subset_insert _ _)

end Intersection

/-! ### Part D: the deficit and Frobenius (Proposition 9.78.2) -/

section Deficit

/-- **The deficit** (Volume 9, Definition 9.78.1, part 1, of the handbook). For `[Ĝ : Ĝ^p] = p^e` and `trdeg_k G = m + 2`, the deficit is `δ(G) = m + 2 - e`. -/
def deficit (m e : ℕ) : ℕ :=
  m + 2 - e

/-- **Proposition 9.78.2, part 1, the arithmetic.** If `p^m ≤ [F̂ : F̂^p] < p^{m+2}`, that is `m ≤ e < m + 2`, then `δ(F) ∈ {1, 2}`. -/
theorem deficit_mem {m e : ℕ} (h1 : m ≤ e) (h2 : e < m + 2) :
    deficit m e = 1 ∨ deficit m e = 2 := by
  unfold deficit
  omega

/-- **Equal degrees give equal deficits.** If `[Ĝ : Ĝ^p] = p^e = p^{e'} = [Ĝ' : Ĝ'^p]` with `p > 1`, then `δ(G) = δ(G')` for the same `m`. -/
theorem deficit_eq_of_pow_eq {p m e e' : ℕ} (hp : 1 < p) (h : p ^ e = p ^ e') :
    deficit m e = deficit m e' := by
  rw [Nat.pow_right_injective hp h]

variable (R : Type*) [Field R] (p : ℕ) [ExpChar R p]

/-- **The field `R^p` is the image of Frobenius.** -/
theorem pthPowers_eq_fieldRange : pthPowers R p = (frobenius R p).fieldRange := by
  apply le_antisymm
  · rw [pthPowers, Subfield.closure_le]
    rintro _ ⟨x, rfl⟩
    exact RingHom.mem_fieldRange.mpr ⟨x, frobenius_def p x⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := RingHom.mem_fieldRange.mp hy
    rw [frobenius_def]
    exact pow_mem_pthPowers p x

/-- **Proposition 9.78.2, part 3: Frobenius.** The map `y ↦ y^p` is an isomorphism of fields from `R` onto `R^p`. -/
noncomputable def frobeniusEquiv : R ≃+* pthPowers R p :=
  (frobenius R p).rangeRestrictFieldEquiv.trans
    (RingEquiv.subfieldCongr (pthPowers_eq_fieldRange R p).symm)

@[simp]
theorem coe_frobeniusEquiv (x : R) : (frobeniusEquiv R p x : R) = x ^ p := by
  change frobenius R p x = x ^ p
  exact frobenius_def p x

/-- **Proposition 9.78.2, part 3: Frobenius keeps the `p`-degree.** `[R^p : R^{p^2}] = [R : R^p]`, with `R^{p^2} = (R^p)^p`. For `R = F̂` this gives `δ(F^p) = δ(F)`. -/
theorem finrank_pthPowers_pthPowers :
    Module.finrank (pthPowers (pthPowers R p) p) (pthPowers R p) =
      Module.finrank (pthPowers R p) R := by
  symm
  refine Algebra.finrank_eq_of_equiv_equiv (frobeniusEquiv (pthPowers R p) p)
    (frobeniusEquiv R p) ?_
  refine RingHom.ext fun x => Subtype.ext ?_
  change (((frobeniusEquiv (pthPowers R p) p x : pthPowers R p)) : R) =
    ((frobeniusEquiv R p (x : R) : pthPowers R p) : R)
  rw [coe_frobeniusEquiv, coe_frobeniusEquiv]
  rfl

end Deficit

/-! ### Part E: the Krasner tail (Proposition 9.78.4) -/

section Krasner

variable {Ω Γ₀ : Type*} [Field Ω] [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation Ω Γ₀)
  (L : Type*) [Field L] [Algebra L Ω]

/-- **A Krasner approximant** (Volume 9, Definition 9.69.1, of the handbook). The element `a` is closer to `t` than to each of its other conjugates over `L`: `w(t - a) < w(σ a - a)` for each automorphism `σ` of `Ω` over `L` with `σ a ≠ a`, in multiplicative notation. This is `ν(t - a) > κ_L(a)`. -/
def IsKrasnerApproximant (t a : Ω) : Prop :=
  ∀ σ : Ω ≃ₐ[L] Ω, σ a ≠ a → w (t - a) < w (σ a - a)

/-- **Krasner approximable** (Volume 9, Definition 9.69.1, of the handbook). For each `γ ≠ 0` there is a separable `a` over `L` with `w(t - a) < γ` that is a Krasner approximant of `t`. -/
def IsKrasnerApproximable (t : Ω) : Prop :=
  ∀ γ : Γ₀, γ ≠ 0 → ∃ a : Ω, IsSeparable L a ∧ w (t - a) < γ ∧ IsKrasnerApproximant w L t a

/-- **The Krasner class in one direction** (Volume 9, Definition 9.78.1, part 7). The element `t` is Krasner approximable and transcendental over `L`. -/
def IsKrasnerClass (t : Ω) : Prop :=
  IsKrasnerApproximable w L t ∧ Transcendental L t

variable {w L} (p : ℕ) [ExpChar Ω p]

/-- **Proposition 9.78.4, part 1: separability.** If `a` is separable over `L`, then so is `a^p`. -/
theorem isSeparable_pow_of_isSeparable {a : Ω} (ha : IsSeparable L a) (n : ℕ) :
    IsSeparable L (a ^ n) := by
  have : Algebra.IsSeparable L (IntermediateField.adjoin L {a}) :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable L Ω).mpr ha
  exact IntermediateField.isSeparable_of_mem_isSeparable L Ω
    (pow_mem (IntermediateField.mem_adjoin_simple_self L a) n)

/-- **Proposition 9.78.4, part 1: conjugates.** `σ(a^p) ≠ a^p` if and only if `σ a ≠ a`. -/
theorem map_pow_ne_iff (σ : Ω ≃ₐ[L] Ω) (a : Ω) : σ (a ^ p) ≠ a ^ p ↔ σ a ≠ a := by
  rw [map_pow, Ne, Ne, ← frobenius_def, ← frobenius_def, (frobenius_inj Ω p).eq_iff]

/-- **Proposition 9.78.4, part 1: values.** `w(b^p - a^p) = w(b - a)^p`, that is `ν(b^p - a^p) = p ν(b - a)`. -/
theorem valuation_pow_sub_pow (a b : Ω) : w (b ^ p - a ^ p) = w (b - a) ^ p := by
  rw [← sub_pow_expChar, map_pow]

variable {p}

/-- **Proposition 9.78.4, part 1: `κ_L(a^p) = p κ_L(a)`, in the form of approximants.** If `a` is a Krasner approximant of `t`, then `a^p` is a Krasner approximant of `t^p`. -/
theorem isKrasnerApproximant_pow (hp : p ≠ 0) {t a : Ω} (h : IsKrasnerApproximant w L t a) :
    IsKrasnerApproximant w L (t ^ p) (a ^ p) := by
  intro σ hσ
  rw [map_pow] at hσ ⊢
  have hσ' : σ a ≠ a := by
    intro h'
    exact hσ (by rw [h'])
  rw [valuation_pow_sub_pow, valuation_pow_sub_pow]
  exact pow_lt_pow_left₀ (h σ hσ') zero_le hp

/-- **Proposition 9.78.4, part 2.** If `t` is Krasner approximable over `L`, then so is `t^p`. -/
theorem isKrasnerApproximable_pow (hp : p ≠ 0) {t : Ω} (h : IsKrasnerApproximable w L t) :
    IsKrasnerApproximable w L (t ^ p) := by
  intro γ hγ
  have hγ' : min γ 1 ≠ 0 := by
    rcases min_choice γ 1 with h1 | h1 <;> rw [h1]
    · exact hγ
    · exact one_ne_zero
  obtain ⟨a, ha, hta, hk⟩ := h (min γ 1) hγ'
  refine ⟨a ^ p, isSeparable_pow_of_isSeparable ha p, ?_, isKrasnerApproximant_pow hp hk⟩
  rw [valuation_pow_sub_pow]
  have h1 : w (t - a) ≤ 1 := (hta.trans_le (min_le_right _ _)).le
  exact (pow_le_of_le_one zero_le h1 hp).trans_lt (hta.trans_le (min_le_left _ _))

/-- **Proposition 9.78.4, part 2, iterated.** If `t` is Krasner approximable over `L`, then so is `t^{p^n}`. -/
theorem isKrasnerApproximable_pow_pow (hp : p ≠ 0) {t : Ω} (h : IsKrasnerApproximable w L t)
    (n : ℕ) : IsKrasnerApproximable w L (t ^ p ^ n) := by
  induction n with
  | zero => rwa [pow_zero, pow_one]
  | succ n ih =>
    rw [pow_succ, pow_mul]
    exact isKrasnerApproximable_pow hp ih

/-- **Proposition 9.78.4, part 3: the tail is a final segment.** The set `N` of the `n ≥ 0` such that `t^{p^n}` is Krasner approximable over `L` is empty or of the form `{n : n ≥ n₀}`. -/
theorem krasnerTail_eq (hp : p ≠ 0) (t : Ω) :
    {n : ℕ | IsKrasnerApproximable w L (t ^ p ^ n)} = ∅ ∨
      ∃ n₀, {n : ℕ | IsKrasnerApproximable w L (t ^ p ^ n)} = {n | n₀ ≤ n} := by
  refine eq_empty_or_eq_setOf_le _ fun n hn => ?_
  change IsKrasnerApproximable w L (t ^ p ^ (n + 1))
  rw [pow_succ, pow_mul]
  exact isKrasnerApproximable_pow hp hn

omit [ExpChar Ω p] in
/-- **Proposition 9.78.4, part 3: the rungs in the Krasner class.** If `t` is transcendental over `L` and `t^{p^n}` is Krasner approximable over `L`, then `t^{p^n}` lies in the Krasner class over `L`. So the rung `P_{i, n}` lies in `𝒦_i` for its data, because its base field `L = L_{t_{3-i}}` is the same. -/
theorem isKrasnerClass_pow_pow {t : Ω} (ht : Transcendental L t) (n : ℕ) (hp : 0 < p)
    (h : IsKrasnerApproximable w L (t ^ p ^ n)) : IsKrasnerClass w L (t ^ p ^ n) :=
  ⟨h, ht.pow (pow_pos hp n)⟩

/-- **Proposition 9.78.4, part 3, for `F` in the Krasner class.** If `t` lies in the Krasner class over `L`, then so does `t^{p^n}` for each `n`. -/
theorem IsKrasnerClass.pow_pow (hp : p ≠ 0) {t : Ω} (h : IsKrasnerClass w L t) (n : ℕ) :
    IsKrasnerClass w L (t ^ p ^ n) :=
  isKrasnerClass_pow_pow h.2 n (Nat.pos_of_ne_zero hp) (isKrasnerApproximable_pow_pow hp h.1 n)

end Krasner

/-! ### Part F: the derivations of a rung (Proposition 9.78.3, part 3) -/

section DegreeP

variable {A C : Type*} [Field A] [Field C] [Algebra A C]

/-- **A degree `p` extension is simple.** If `[C : A]` is a prime `p` and `t ∉ A`, then `A(t) = C`. -/
theorem adjoin_simple_eq_top_of_finrank_prime (hC : (Module.finrank A C).Prime) {t : C}
    (ht : t ∉ (⊥ : IntermediateField A C)) : IntermediateField.adjoin A {t} = ⊤ := by
  have : FiniteDimensional A C := Module.finite_of_finrank_pos hC.pos
  have hdvd : Module.finrank A (IntermediateField.adjoin A {t}) ∣ Module.finrank A C :=
    ⟨_, (Module.finrank_mul_finrank A (IntermediateField.adjoin A {t}) C).symm⟩
  rcases (Nat.dvd_prime hC).1 hdvd with h1 | hp
  · exact absurd (IntermediateField.adjoin_simple_eq_bot_iff.mp
      (IntermediateField.finrank_eq_one_iff.mp h1)) ht
  · refine IntermediateField.eq_of_le_of_finrank_eq le_top ?_
    rw [hp, IntermediateField.finrank_top']

/-- **Proposition 9.78.3, part 3, the algebraic core.** Let `[C : A]` be a prime and let `C = A(t_1, t_2)`. Then `t_1 ∈ A(t_2)` and `t_2 ∈ A(t_1)` if and only if `t_1 ∉ A` and `t_2 ∉ A`. With `A = F̂^p(x)` and `C = F̂` for `δ(F) = 1`, Lemma 9.11.11, part 1, turns the left side into "both derivations are not continuous". That lemma is not in Lean. -/
theorem mem_adjoin_and_mem_adjoin_iff (hC : (Module.finrank A C).Prime) {t₁ t₂ : C}
    (htop : IntermediateField.adjoin A {t₁, t₂} = ⊤) :
    (t₁ ∈ IntermediateField.adjoin A {t₂} ∧ t₂ ∈ IntermediateField.adjoin A {t₁}) ↔
      (t₁ ∉ (⊥ : IntermediateField A C) ∧ t₂ ∉ (⊥ : IntermediateField A C)) := by
  have hne : (⊥ : IntermediateField A C) ≠ ⊤ := by
    intro h
    have h1 : Module.finrank A C = 1 := by
      rw [← IntermediateField.finrank_top', ← h, IntermediateField.finrank_bot]
    exact hC.one_lt.ne' h1
  have key : ∀ {a b : C}, IntermediateField.adjoin A {a, b} = ⊤ → b ∈ IntermediateField.adjoin A {a} →
      a ∉ (⊥ : IntermediateField A C) := by
    intro a b hab hb ha
    apply hne
    rw [← hab, eq_comm, eq_bot_iff, IntermediateField.adjoin_le_iff, Set.insert_subset_iff,
      Set.singleton_subset_iff]
    refine ⟨ha, ?_⟩
    rw [IntermediateField.adjoin_simple_eq_bot_iff.mpr ha] at hb
    exact hb
  have htop' : IntermediateField.adjoin A {t₂, t₁} = ⊤ := by
    rw [Set.pair_comm]
    exact htop
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨key htop h2, key htop' h1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [adjoin_simple_eq_top_of_finrank_prime hC h2]
      exact IntermediateField.mem_top
    · rw [adjoin_simple_eq_top_of_finrank_prime hC h1]
      exact IntermediateField.mem_top

end DegreeP

/-! ### Part G: data do not move up the ladder (Proposition 9.78.5, part 2) -/

section Datum

variable {K Ω Γ₀ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ₀]
  {w : Valuation Ω Γ₀}

/-- **Proposition 9.78.5, part 2, the henselian step.** Let `B' ⊆ P`, let `η` lie in the henselization `P^h` of `P`, and let `H` be the henselization of `B'(η)`. Then `H ⊆ P^h`. So a field `F` with `F ⊄ P^h` has `F ⊄ H`. -/
theorem not_le_of_isHenselizationIn {B' P H Ph F : IntermediateField K Ω} {η : Ω}
    (hB' : B' ≤ P) (hP : IsHenselizationIn w P Ph) (hη : η ∈ Ph)
    (hH : IsHenselizationIn w (B' ⊔ IntermediateField.adjoin K {η}) H) (hF : ¬ F ≤ Ph) :
    ¬ F ≤ H := by
  have hle : H ≤ Ph := hH.le_of_isHenselianIn Ph hP.isHenselianIn
    (sup_le (hB'.trans hP.le) (IntermediateField.adjoin_simple_le_iff.mpr hη))
  exact fun h => hF (h.trans hle)

variable [IsAlgClosed Ω]

/-- **Proposition 9.78.5, part 2** (Volume 9 of the handbook). Let `B' ⊆ P` and `η ∈ P^h`. If `F ⊄ P^h`, then `F ⊄ h(B'(η))`. So a datum `(B', η)` of Theorem 9.4.6 for the rung `P` is not a datum for `F`. The fact `F ⊄ P^h` for the rungs is Proposition 9.72.13, part 2(b), which is not in Lean. -/
theorem not_le_henselization_of_datum {B' P F : IntermediateField K Ω} {η : Ω} (hB' : B' ≤ P)
    (hη : η ∈ henselization w P) (hF : ¬ F ≤ henselization w P) :
    ¬ F ≤ henselization w (B' ⊔ IntermediateField.adjoin K {η}) :=
  not_le_of_isHenselizationIn hB' (isHenselizationIn_henselization w P) hη
    (isHenselizationIn_henselization w _) hF

end Datum

/-! ### Part H: no dense transcendental base when (C) fails (Proposition 9.78.11) -/

section NoBase

/-- **A transcendental element raises the transcendence degree.** If `a ∈ F` is transcendental over `E`, then `trdeg_k E + 1 ≤ trdeg_k F`. -/
theorem trdeg_add_one_le {k F : Type*} [Field k] [Field F] [Algebra k F]
    {E : IntermediateField k F} {a : F} (ha : Transcendental E a) :
    Algebra.trdeg k E + 1 ≤ Algebra.trdeg k F := by
  have : Algebra.Transcendental E F := ⟨⟨a, ha⟩⟩
  rw [← trdeg_add_eq k E (A := F)]
  gcongr
  exact Cardinal.one_le_iff_pos.mpr (trdeg_pos E F)

universe u

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- **The rungs are dense.** On a field with `∂_i` not continuous, each ladder field `P_{i, j}` is dense in `F` (Volume 9, Proposition 9.72.13, part 2(a), of the handbook). This is a named statement: its proof uses completions and Lemma 9.11.11, which are not in Lean. Here `S` holds the other generators and `t` is `t_i`. -/
def RungIsDense (V : ValuationSubring F) (S : Set F) (t : F) : Prop :=
  ∀ j : ℕ, DenseSubfield V.valuation (ladderField k p S t j).toSubfield

/-- **Proposition 9.78.11** (Volume 9 of the handbook). Let `F` be a field of the data of Part T5-R with `m ≥ 2` on which (C) fails, and let the rungs of a ladder be dense in `F` (`RungIsDense`). Then no step `S_{i, j} = (P_{i, j+1}, z, P_{i, j})` with `z = t^{p^j}` has a field `E_1` with the hypotheses of Theorem 9.78.9: `E_1` finitely generated over `k`, `z^p` transcendental over `E_1`, `P_{i, j+1} = E_1(z^p)`, and `z` in the closure of `E_1`. The proof uses Corollary 9.65.7, part 1, and so the named statements of Section 9.65. Finite generation of `E_1` is a hypothesis here. In the handbook it holds because a subfield of a function field is finitely generated. -/
theorem not_exists_dense_base (hsmall : SmallDenseFieldGivesCoordinates.{u} p)
    (hcoord : CoordinatesGiveConditionC.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hm : 2 ≤ m) (h : IsRationalSecondLevel k V x t₁ t₂)
    (hC : ¬ ConditionC k V W x) {S : Set F} {t : F} (hdense : RungIsDense (k := k) (p := p) V S t)
    (j : ℕ) :
    ¬ ∃ E₁ : IntermediateField k F, E₁.FG ∧ Transcendental E₁ ((t ^ p ^ j) ^ p) ∧
      (IntermediateField.adjoin E₁ {(t ^ p ^ j) ^ p}).restrictScalars k =
        ladderField k p S t (j + 1) ∧
      t ^ p ^ j ∈ T1CompleteCase.limits V.valuation E₁ := by
  rintro ⟨E₁, hfg, htr, hE, hz⟩
  have hnot := (not_forms_of_not_conditionC hsmall hcoord hp hW hk hV hm h hC).1
  apply hnot
  refine ⟨E₁, hfg, ?_, ?_⟩
  · have h1 := trdeg_add_one_le htr
    rw [T5Bridge.trdeg_eq hk h] at h1
    have h2 : Algebra.trdeg k E₁ < Cardinal.aleph0 :=
      (le_self_add.trans h1).trans_lt (Cardinal.natCast_lt_aleph0)
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 h2
    rw [hn] at h1 ⊢
    norm_cast at h1 ⊢
    omega
  · have hsub : ladderField k p S t (j + 1) ≤ T1CompleteCase.limits V.valuation E₁ := by
      rw [← hE]
      intro y hy
      rw [IntermediateField.mem_restrictScalars] at hy
      have h1 : IntermediateField.adjoin E₁ {(t ^ p ^ j) ^ p} ≤
          IntermediateField.extendScalars (T1CompleteCase.le_limits V.valuation E₁) :=
        IntermediateField.adjoin_simple_le_iff.mpr
          ((IntermediateField.mem_extendScalars _).mpr (pow_mem hz p))
      exact (IntermediateField.mem_extendScalars _).mp (h1 hy)
    have htop : ladderField k p S t j ≤ T1CompleteCase.limits V.valuation E₁ := by
      rw [ladderField, IntermediateField.adjoin_le_iff, Set.insert_subset_iff]
      exact ⟨hz, (subset_ladderField (j + 1)).trans (SetLike.coe_subset_coe.mpr hsub)⟩
    exact T4PBasis.denseSubfield_of_le_limits (hdense j) htop

end NoBase

end T5FrobeniusLadder

end Singularity
