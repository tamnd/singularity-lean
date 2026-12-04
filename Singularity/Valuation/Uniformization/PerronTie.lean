/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Singularity.Valuation.Uniformization.PerronStep

/-!
# The toric step in at most three variables

Target T8, milestone S16, issue #686. This file proves the combinatorial part of Lemma 3.3 (the toric step in at most 3 variables) of the research note "(MON): monomialization of the rank 1 coarsening by monoidal transforms" (`plans/research-mon.md`). The result goes into Section 12.18 of the handbook (Volume 9). The numbers here are the numbers of the note.

## The setting

Let `(A, m)` be a regular local ring of dimension `e ≤ 3` with a regular system of parameters `t_1, ..., t_e`, and let `d` be a valuation that dominates `A`. Put `β_k = d(t_k) > 0`. Let `γ ∈ ℤ^e` with `d(t^γ) = 0`, and with a residue of `t^γ` that is transcendental over the residue field of `A`. Lemma 3.3 gives a finite sequence of monoidal transforms along `d` with centers `(t_i, t_j)` that ends in a regular local ring of dimension `e - 1`.

Here the index set is a finite type `ι` with `Fintype.card ι ≤ 3`, the weight is `w : ι → ℝ` (the values `β_k`), and the exponent is `D : ι → ℤ` (the vector `γ`). The relation `d(t^γ) = 0` is `∑ i, D i * w i = 0`. The measure of the note is `‖γ‖ = ∑ i, |D i|` (`absSum`). A monoidal transform with center `(t_i, t_j)` is one of three cases.

* Case (S), `w i < w j`: the chart `t_j = t_i t'_j`. This is the step `(i, j)` of the Perron algorithm: `Singularity.Perron.stepWeight` and `Singularity.Perron.stepExp`.
* Case (E), `w i = w j` and the residue `λ` of `t_j / t_i` is algebraic: the new parameter `f(t_j / t_i)` replaces `t_j`. Its value is not known, and its exponent is `0`. This is `tieExp (i, j)`: the entry `i` of `D` becomes `D i + D j`, and the entry `j` becomes `0`.
* Case (T), `w i = w j` and `λ` is transcendental: the dimension drops, and the lemma ends.

A tie is a pair `i, j` with `D i * D j < 0` and `w i = w j`. Only the algebra decides between the cases (E) and (T) at a tie. This file proves the part that does not need algebra.

## Main definitions

* `Singularity.PerronTie.absSum D`: the measure `‖γ‖ = ∑ i, |D i|`.
* `Singularity.PerronTie.tieExp s D`: the exponent after case (E).
* `Singularity.PerronTie.EndsWithin n w D`: the descent ends after at most `n` monoidal transforms, for each result of the algebra at the ties.

## Main results

* `Singularity.PerronTie.absSum_tieExp`: item 1 of the proof of Lemma 3.3. Case (E) lowers `‖γ‖` by `2 min(a, b_j)`.
* `Singularity.PerronTie.absSum_stepExp_of_lt`: item 2. If `w s < w j` for a negative entry `j`, then the step `(s, j)` lowers `‖γ‖` by `b_j`.
* `Singularity.PerronTie.absSum_stepExp_lt_of_gt`: item 3. If `w j < w s` for all negative entries `j`, then the step `(j, s)` for the most negative entry `j` lowers `‖γ‖`. This is the only place where `Fintype.card ι ≤ 3` is used.
* `Singularity.PerronTie.exists_step_or_tie`: the three items cover all cases. There is a tie, or a valid step that lowers `‖γ‖`.
* `Singularity.PerronTie.exists_validRun_tie`: a valid run of at most `‖γ‖` steps of case (S) ends at a tie.
* `Singularity.PerronTie.endsWithin_absSum`: the end of the proof of Lemma 3.3. The descent ends after at most `‖γ‖` monoidal transforms.

## The check of the note

The three items of the proof of Lemma 3.3 are correct as the note states them, and the measure `‖γ‖` drops at each step. No hypothesis is added. One point is implicit in the note: in case (E) the new exponent can be `0`, for example for `γ = (a, -a)` in two variables. Then `t^γ = (t_2 / t_1)^{-a}` has an algebraic residue, so this does not occur for admissible data (the residue `θ λ^{b_j}` of the note is then `1`). In the combinatorics, `EndsWithin` asks for the next step only when the new exponent is not `0`.

## References

* The research note `plans/research-mon.md`, Lemma 3.3 and Section 5.2.
* The handbook, Volume 9, Section 12.18, and Volume 5, Section 2.3 for the Perron steps.
-/

namespace Singularity.PerronTie

open Finset Singularity.Perron

variable {ι : Type*} [DecidableEq ι]

/-! ### The measure and the tie step -/

/-- **The measure of Lemma 3.3 of the note**: `‖γ‖ = ∑ i, |D i|`. -/
def absSum [Fintype ι] (D : ι → ℤ) : ℤ := ∑ i, |D i|

/-- **The exponent after case (E) of Lemma 3.3 of the note.** For `s = (i, j)` with `w i = w j`, the entry `i` of `D` becomes `D i + D j`, and the entry `j` becomes `0`. The entry `j` is the exponent of the new parameter `f(t_j / t_i)`. -/
def tieExp (s : ι × ι) (D : ι → ℤ) : ι → ℤ := Function.update (stepExp s D) s.2 0

omit [DecidableEq ι] in
theorem absSum_nonneg [Fintype ι] (D : ι → ℤ) : 0 ≤ absSum D :=
  sum_nonneg fun i _ => abs_nonneg (D i)

/-- **A change of one entry.** -/
theorem absSum_update [Fintype ι] (D : ι → ℤ) (i : ι) (x : ℤ) :
    absSum (Function.update D i x) = absSum D + (|x| - |D i|) := by
  have h : ∀ l, |Function.update D i x l| = |D l| + (if l = i then |x| - |D i| else 0) := by
    intro l
    by_cases hl : l = i
    · subst hl
      simp
    · simp [hl]
  simp only [absSum, h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

/-- **The measure after a step.** -/
theorem absSum_stepExp [Fintype ι] (s : ι × ι) (D : ι → ℤ) :
    absSum (stepExp s D) = absSum D + (|D s.1 + D s.2| - |D s.1|) :=
  absSum_update D s.1 _

/-- **The measure after case (E).** -/
theorem absSum_tieExp_eq [Fintype ι] {s : ι × ι} (hs : s.1 ≠ s.2) (D : ι → ℤ) :
    absSum (tieExp s D) = absSum D + |D s.1 + D s.2| - |D s.1| - |D s.2| := by
  rw [tieExp, absSum_update, absSum_stepExp, stepExp_apply, ite_eq_right hs.symm]
  simp only [abs_zero]
  ring

/-- **Item 1 of the proof of Lemma 3.3 of the note.** Let `a = D i > 0` and `b_j = -D j > 0`. Then case (E) lowers `‖γ‖` by `2 min(a, b_j)`. -/
theorem absSum_tieExp [Fintype ι] {i j : ι} (hij : i ≠ j) {D : ι → ℤ} (hi : 0 < D i)
    (hj : D j < 0) : absSum (tieExp (i, j) D) = absSum D - 2 * min (D i) (-D j) := by
  rw [absSum_tieExp_eq (s := (i, j)) hij]
  simp only [abs_eq_max_neg, max_def, min_def]
  split_ifs <;> omega

/-- **Case (E) lowers the measure** for a pair of entries of opposite signs. -/
theorem absSum_tieExp_lt [Fintype ι] {s : ι × ι} (hs : s.1 ≠ s.2) {D : ι → ℤ}
    (h : D s.1 * D s.2 < 0) : absSum (tieExp s D) < absSum D := by
  rw [absSum_tieExp_eq hs]
  rcases mul_neg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  all_goals
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> omega

/-- **Case (E) keeps the value `0`.** Let `w i = w j`. The new weight `w'` agrees with `w` off `j`, and its entry `j` is the value of the new parameter. It is arbitrary, because the new exponent has the entry `0` at `j`. -/
theorem sum_tieExp_mul [Fintype ι] {s : ι × ι} (hs : s.1 ≠ s.2) {w w' : ι → ℝ}
    (hw : w s.1 = w s.2) (hw' : ∀ l, l ≠ s.2 → w' l = w l) (D : ι → ℤ) :
    ∑ l, (tieExp s D l : ℝ) * w' l = ∑ l, (D l : ℝ) * w l := by
  have h : ∀ l, (tieExp s D l : ℝ) * w' l = (D l : ℝ) * w l +
      ((if l = s.1 then (D s.2 : ℝ) * w s.1 else 0) +
        (if l = s.2 then -((D s.2 : ℝ) * w s.2) else 0)) := by
    intro l
    by_cases h2 : l = s.2
    · subst h2
      simp [tieExp, hs.symm]
    · rw [tieExp, Function.update_of_ne h2, stepExp_apply, hw' l h2]
      by_cases h1 : l = s.1
      · subst h1
        simp [h2]
        ring
      · simp [h1, h2]
  simp only [h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, hw]
  ring

/-! ### Signs and negation -/

theorem stepExp_neg (s : ι × ι) (D : ι → ℤ) : stepExp s (-D) = -stepExp s D := by
  have h := stepExp_sub s 0 D
  rwa [zero_sub, stepExp_zero, zero_sub] at h

omit [DecidableEq ι] in
theorem absSum_neg [Fintype ι] (D : ι → ℤ) : absSum (-D) = absSum D := by
  simp [absSum]

/-- **A step with distinct indices keeps the exponent not zero.** -/
theorem stepExp_ne_zero {s : ι × ι} (hs : s.1 ≠ s.2) {D : ι → ℤ} (hD : D ≠ 0) :
    stepExp s D ≠ 0 := by
  intro h
  apply hD
  have h2 : D s.2 = 0 := by
    have := congrFun h s.2
    rwa [stepExp_apply, ite_eq_right hs.symm] at this
  funext l
  have := congrFun h l
  rw [stepExp_apply] at this
  split_ifs at this with hl
  · subst hl
    simp only [Pi.zero_apply] at this ⊢
    omega
  · exact this

omit [DecidableEq ι] in
/-- **An exponent of value `0` has a positive entry.** The weight is positive and the exponent is not `0`. -/
theorem exists_pos_of_sum_eq_zero [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) {D : ι → ℤ}
    (hD : D ≠ 0) (hval : ∑ i, (D i : ℝ) * w i = 0) : ∃ i, 0 < D i := by
  by_contra hne
  push Not at hne
  apply hD
  have hnp : ∀ i ∈ (univ : Finset ι), (D i : ℝ) * w i ≤ 0 := fun i _ =>
    mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hne i) (hw i).le
  have h0 := (sum_eq_zero_iff_of_nonpos hnp).mp hval
  funext i
  have := h0 i (mem_univ i)
  rcases mul_eq_zero.mp this with h | h
  · exact_mod_cast h
  · exact absurd h (hw i).ne'

omit [DecidableEq ι] in
/-- **An exponent of value `0` has a negative entry.** -/
theorem exists_neg_of_sum_eq_zero [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) {D : ι → ℤ}
    (hD : D ≠ 0) (hval : ∑ i, (D i : ℝ) * w i = 0) : ∃ i, D i < 0 := by
  obtain ⟨i, hi⟩ := exists_pos_of_sum_eq_zero hw (neg_ne_zero.mpr hD)
    (by simp only [Pi.neg_apply, Int.cast_neg, neg_mul, sum_neg_distrib, hval, neg_zero])
  exact ⟨i, by simpa using hi⟩

/-! ### Items 2 and 3 of the proof of Lemma 3.3 -/

/-- The value `0` and a positive entry `s` with no other positive entry: `0 ≤ D s * w s + D j * w j` for each `j ≠ s`. -/
theorem le_mul_add_mul [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) {D : ι → ℤ} {s j : ι}
    (hsj : s ≠ j) (hle : ∀ l, l ≠ s → D l ≤ 0) (hval : ∑ i, (D i : ℝ) * w i = 0) :
    0 ≤ (D s : ℝ) * w s + (D j : ℝ) * w j := by
  have h : ∀ l ∈ (univ : Finset ι), (D l : ℝ) * w l ≤
      (if l = s then (D s : ℝ) * w s else 0) + (if l = j then (D j : ℝ) * w j else 0) := by
    intro l _
    by_cases h1 : l = s
    · subst h1
      simp [hsj]
    · by_cases h2 : l = j
      · subst h2
        simp [h1]
      · simp only [h1, h2, ite_false, add_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle l h1) (hw l).le
  have := sum_le_sum h
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at this
  linarith

/-- **Item 2 of the proof of Lemma 3.3 of the note.** Let `s` be the only positive entry, with `a = D s`, and let `j` be a negative entry with `b_j = -D j` and `w s < w j`. Then `a > b_j`, and the step `(s, j)` of case (S) lowers `‖γ‖` by `b_j`. -/
theorem absSum_stepExp_of_lt [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) {D : ι → ℤ} {s j : ι}
    (hle : ∀ l, l ≠ s → D l ≤ 0) (hval : ∑ i, (D i : ℝ) * w i = 0) (hj : D j < 0)
    (hlt : w s < w j) : 0 < D s + D j ∧ absSum (stepExp (s, j) D) = absSum D + D j := by
  have hsj : s ≠ j := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  have h0 := le_mul_add_mul hw hsj hle hval
  have hjr : (D j : ℝ) < 0 := by exact_mod_cast hj
  have h1 : (D j : ℝ) * w j < (D j : ℝ) * w s := mul_lt_mul_of_neg_left hlt hjr
  have h2 : (0 : ℝ) < ((D s + D j : ℤ) : ℝ) * w s := by push_cast; linarith
  have h3 : 0 < D s + D j := by exact_mod_cast pos_of_mul_pos_left h2 (hw s).le
  refine ⟨h3, ?_⟩
  rw [absSum_stepExp]
  simp only
  rw [abs_of_pos h3, abs_of_pos (by omega : 0 < D s)]
  ring

/-- **Item 3 of the proof of Lemma 3.3 of the note.** Let `Fintype.card ι ≤ 3`, let `s` be the only positive entry, with `a = D s`, let `w l < w s` for each negative entry `l`, and let `j` be a negative entry with `b_j = -D j` maximal. Then `0 < a < 2 b_j`, and the step `(j, s)` of case (S) lowers `‖γ‖`. -/
theorem absSum_stepExp_lt_of_gt [Fintype ι] (hcard : Fintype.card ι ≤ 3) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) {D : ι → ℤ} {s j : ι} (hs : 0 < D s) (hle : ∀ l, l ≠ s → D l ≤ 0)
    (hval : ∑ i, (D i : ℝ) * w i = 0) (hj : D j < 0) (hgt : ∀ l, D l < 0 → w l < w s)
    (hmin : ∀ l, D l < 0 → D j ≤ D l) :
    D s + 2 * D j < 0 ∧ absSum (stepExp (j, s) D) < absSum D := by
  have hjs : j ≠ s := fun h => by rw [h] at hj; omega
  set E := (univ : Finset ι).erase s with hE
  have hjE : j ∈ E := mem_erase.mpr ⟨hjs, mem_univ j⟩
  have hsplit : (D s : ℝ) * w s + ∑ l ∈ E, (D l : ℝ) * w l = 0 := by
    rw [hE, add_sum_erase _ (fun l => (D l : ℝ) * w l) (mem_univ s)]
    exact hval
  -- the strict bound of the sum by the weight `w s`
  have hlt : ∑ l ∈ E, (D l : ℝ) * w s < ∑ l ∈ E, (D l : ℝ) * w l := by
    apply sum_lt_sum
    · intro l hl
      have hls : l ≠ s := (mem_erase.mp hl).1
      rcases (hle l hls).lt_or_eq with hneg | hzero
      · have : (D l : ℝ) < 0 := by exact_mod_cast hneg
        exact (mul_lt_mul_of_neg_left (hgt l hneg) this).le
      · simp [hzero]
    · refine ⟨j, hjE, ?_⟩
      have : (D j : ℝ) < 0 := by exact_mod_cast hj
      exact mul_lt_mul_of_neg_left (hgt j hj) this
  rw [← sum_mul] at hlt
  have hneg : ((D s + ∑ l ∈ E, D l : ℤ) : ℝ) * w s < 0 := by push_cast; linarith
  have hneg' : D s + ∑ l ∈ E, D l < 0 := by
    have := (mul_neg_iff.mp hneg).resolve_left (fun h => absurd h.2 (not_lt.mpr (hw s).le))
    exact_mod_cast this.1
  -- the count: `card E ≤ 2` and each entry of `E` is at least `D j`
  have hcount : (E.card : ℤ) * D j ≤ ∑ l ∈ E, D l := by
    have : ∑ _l ∈ E, D j ≤ ∑ l ∈ E, D l := by
      apply sum_le_sum
      intro l hl
      by_cases hl0 : D l < 0
      · exact hmin l hl0
      · omega
    simpa [sum_const, nsmul_eq_mul] using this
  have hcardE : E.card ≤ 2 := by
    rw [hE, card_erase_of_mem (mem_univ s), card_univ]
    omega
  have h2 : 2 * D j ≤ (E.card : ℤ) * D j := by
    have : (E.card : ℤ) ≤ 2 := by exact_mod_cast hcardE
    nlinarith
  have hkey : D s + 2 * D j < 0 := by linarith
  refine ⟨hkey, ?_⟩
  rw [absSum_stepExp]
  simp only
  rw [abs_of_neg hj]
  have : |D j + D s| < -D j := by
    rw [abs_lt]
    constructor <;> omega
  linarith

/-! ### The three items cover all cases -/

/-- The case of one positive entry `s`. -/
theorem exists_step_or_tie_of_unique [Fintype ι] (hcard : Fintype.card ι ≤ 3) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) {D : ι → ℤ} (hD : D ≠ 0) (hval : ∑ i, (D i : ℝ) * w i = 0) {s : ι}
    (hs : 0 < D s) (hle : ∀ l, l ≠ s → D l ≤ 0) :
    (∃ i j, 0 < D i ∧ D j < 0 ∧ w i = w j) ∨
      ∃ t : ι × ι, w t.1 < w t.2 ∧ absSum (stepExp t D) < absSum D := by
  by_cases htie : ∃ j, D j < 0 ∧ w s = w j
  · obtain ⟨j, hj, hwj⟩ := htie
    exact Or.inl ⟨s, j, hs, hj, hwj⟩
  push Not at htie
  by_cases hup : ∃ j, D j < 0 ∧ w s < w j
  · obtain ⟨j, hj, hlt⟩ := hup
    obtain ⟨-, h⟩ := absSum_stepExp_of_lt hw hle hval hj hlt
    exact Or.inr ⟨(s, j), hlt, by rw [h]; omega⟩
  push Not at hup
  have hgt : ∀ l, D l < 0 → w l < w s := fun l hl =>
    lt_of_le_of_ne (hup l hl) (fun h => htie l hl h.symm)
  obtain ⟨j₀, hj₀⟩ := exists_neg_of_sum_eq_zero hw hD hval
  obtain ⟨j, hjN, hjmin⟩ := exists_min_image (univ.filter fun l => D l < 0) D
    ⟨j₀, mem_filter.mpr ⟨mem_univ _, hj₀⟩⟩
  have hj : D j < 0 := (mem_filter.mp hjN).2
  have hmin : ∀ l, D l < 0 → D j ≤ D l := fun l hl =>
    hjmin l (mem_filter.mpr ⟨mem_univ _, hl⟩)
  obtain ⟨-, h⟩ := absSum_stepExp_lt_of_gt hcard hw hs hle hval hj hgt hmin
  exact Or.inr ⟨(j, s), hgt j hj, h⟩

/-- **The three items of the proof of Lemma 3.3 cover all cases** (`exists_step_or_tie` of Section 5.2 of the note). Let `Fintype.card ι ≤ 3`, let the weight be positive, and let the exponent `D ≠ 0` have the value `0`. Then there is a tie, or there is a valid step `t` (so `t.1 ≠ t.2`) that lowers `‖γ‖`. -/
theorem exists_step_or_tie [Fintype ι] (hcard : Fintype.card ι ≤ 3) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) {D : ι → ℤ} (hD : D ≠ 0) (hval : ∑ i, (D i : ℝ) * w i = 0) :
    (∃ i j, 0 < D i ∧ D j < 0 ∧ w i = w j) ∨
      ∃ t : ι × ι, w t.1 < w t.2 ∧ absSum (stepExp t D) < absSum D := by
  set P := univ.filter fun l => 0 < D l with hP
  set N := univ.filter fun l => D l < 0 with hN
  have hdisj : Disjoint P N := by
    rw [hP, hN, disjoint_filter]
    intro l _ h1 h2
    omega
  have hcardPN : P.card + N.card ≤ 3 := by
    rw [← card_union_of_disjoint hdisj]
    exact (card_le_univ _).trans hcard
  obtain ⟨i₀, hi₀⟩ := exists_pos_of_sum_eq_zero hw hD hval
  obtain ⟨j₀, hj₀⟩ := exists_neg_of_sum_eq_zero hw hD hval
  have hP1 : 1 ≤ P.card := card_pos.mpr ⟨i₀, mem_filter.mpr ⟨mem_univ _, hi₀⟩⟩
  have hN1 : 1 ≤ N.card := card_pos.mpr ⟨j₀, mem_filter.mpr ⟨mem_univ _, hj₀⟩⟩
  rcases (show P.card = 1 ∨ N.card = 1 by omega) with h | h
  · obtain ⟨s, hs⟩ := card_eq_one.mp h
    have hsP : s ∈ P := by rw [hs]; exact mem_singleton_self s
    have hle : ∀ l, l ≠ s → D l ≤ 0 := by
      intro l hl
      by_contra hpos
      have : l ∈ P := mem_filter.mpr ⟨mem_univ _, by omega⟩
      rw [hs, mem_singleton] at this
      exact hl this
    exact exists_step_or_tie_of_unique hcard hw hD hval (mem_filter.mp hsP).2 hle
  · obtain ⟨s, hs⟩ := card_eq_one.mp h
    have hsN : s ∈ N := by rw [hs]; exact mem_singleton_self s
    have hle : ∀ l, l ≠ s → (-D) l ≤ 0 := by
      intro l hl
      by_contra hpos
      have : l ∈ N := mem_filter.mpr ⟨mem_univ _, by simp only [Pi.neg_apply] at hpos; omega⟩
      rw [hs, mem_singleton] at this
      exact hl this
    have hval' : ∑ i, ((-D) i : ℝ) * w i = 0 := by
      simp only [Pi.neg_apply, Int.cast_neg, neg_mul, sum_neg_distrib, hval, neg_zero]
    rcases exists_step_or_tie_of_unique hcard hw (neg_ne_zero.mpr hD) hval'
        (by simpa using (mem_filter.mp hsN).2) hle with ⟨i, j, hi, hj, hwij⟩ | ⟨t, ht, hlt⟩
    · simp only [Pi.neg_apply] at hi hj
      exact Or.inl ⟨j, i, by omega, by omega, hwij.symm⟩
    · rw [stepExp_neg, absSum_neg, absSum_neg] at hlt
      exact Or.inr ⟨t, ht, hlt⟩

/-! ### Runs and the end of the descent -/

/-- **A valid run of case (S) steps ends at a tie** (`exists_validRun_tie` of Section 5.2 of the note). Under the hypotheses of `exists_step_or_tie`, there is a valid run `l` such that `runExp l D` has a tie for `runWeight w l`. The run has at most `‖γ‖` steps; more exactly, the length of `l` plus the final measure is at most `‖γ‖`. -/
theorem exists_validRun_tie [Fintype ι] (hcard : Fintype.card ι ≤ 3) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) {D : ι → ℤ} (hD : D ≠ 0) (hval : ∑ i, (D i : ℝ) * w i = 0) :
    ∃ l : List (ι × ι), IsValidRun w l ∧ (l.length : ℤ) + absSum (runExp l D) ≤ absSum D ∧
      ∃ i j, 0 < runExp l D i ∧ runExp l D j < 0 ∧ runWeight w l i = runWeight w l j := by
  induction hn : (absSum D).toNat using Nat.strong_induction_on generalizing w D with
  | _ n ih =>
    rcases exists_step_or_tie hcard hw hD hval with ⟨i, j, hi, hj, hwij⟩ | ⟨t, ht, hlt⟩
    · exact ⟨[], trivial, by simp [runExp], i, j, hi, hj, hwij⟩
    · have hne := fst_ne_snd_of_lt ht
      have h0 := absSum_nonneg (stepExp t D)
      obtain ⟨l, hl, hlen, i, j, hi, hj, hwij⟩ := ih (absSum (stepExp t D)).toNat
        (by rw [← hn]; omega) (stepWeight_pos hw ht) (stepExp_ne_zero hne hD)
        (by rw [sum_stepExp_mul_stepWeight w hne]; exact hval) rfl
      refine ⟨t :: l, ⟨ht, hl⟩, ?_, i, j, hi, hj, hwij⟩
      simp only [List.length_cons, runExp]
      push_cast
      linarith

/-- **The descent of Lemma 3.3 ends within `n` monoidal transforms.** The two rules are the two kinds of monoidal transforms along the valuation.

* A valid step `t` of case (S): `w t.1 < w t.2`.
* A tie `(i, j)` with `D i * D j < 0` and `w i = w j`. Then the algebra decides. In case (T) the descent ends. In case (E) the new weight `w'` agrees with `w` off `j`, it is positive, and the new exponent is `tieExp (i, j) D`. The descent must end within `n` more transforms for each such `w'`. If the new exponent is `0`, then case (E) does not occur (see the module docstring), so nothing is asked. -/
inductive EndsWithin [Fintype ι] : ℕ → (ι → ℝ) → (ι → ℤ) → Prop
  | step {n : ℕ} {w : ι → ℝ} {D : ι → ℤ} (t : ι × ι) (ht : w t.1 < w t.2)
      (h : EndsWithin n (stepWeight w t) (stepExp t D)) : EndsWithin (n + 1) w D
  | tie {n : ℕ} {w : ι → ℝ} {D : ι → ℤ} (i j : ι) (hij : i ≠ j) (hD : D i * D j < 0)
      (hw : w i = w j)
      (h : ∀ w' : ι → ℝ, (∀ l, 0 < w' l) → (∀ l, l ≠ j → w' l = w l) → tieExp (i, j) D ≠ 0 →
        EndsWithin n w' (tieExp (i, j) D)) : EndsWithin (n + 1) w D

/-- **More transforms are allowed.** -/
theorem EndsWithin.mono [Fintype ι] {n m : ℕ} {w : ι → ℝ} {D : ι → ℤ} (h : EndsWithin n w D)
    (hnm : n ≤ m) : EndsWithin m w D := by
  induction h generalizing m with
  | step t ht _ ih =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact EndsWithin.step t ht (ih (by omega))
  | tie i j hij hD hw _ ih =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact EndsWithin.tie i j hij hD hw fun w' h1 h2 h3 => ih w' h1 h2 h3 (by omega)

/-- **The end of the proof of Lemma 3.3 of the note.** Let `Fintype.card ι ≤ 3`, let the weight be positive, and let the exponent `D ≠ 0` have the value `0` (admissible data). Then the descent ends after at most `‖γ‖` monoidal transforms, for each result of the algebra at the ties. Each transform lowers `‖γ‖` by at least `1`: by `exists_step_or_tie` for case (S), and by `absSum_tieExp_lt` for case (E). -/
theorem endsWithin_absSum [Fintype ι] (hcard : Fintype.card ι ≤ 3) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) {D : ι → ℤ} (hD : D ≠ 0) (hval : ∑ i, (D i : ℝ) * w i = 0) :
    EndsWithin (absSum D).toNat w D := by
  induction hn : (absSum D).toNat using Nat.strong_induction_on generalizing w D with
  | _ n ih =>
    rcases exists_step_or_tie hcard hw hD hval with ⟨i, j, hi, hj, hwij⟩ | ⟨t, ht, hlt⟩
    · have hij : i ≠ j := fun h => by rw [h] at hi; omega
      have hmul : D i * D j < 0 := mul_neg_of_pos_of_neg hi hj
      have hlt := absSum_tieExp_lt (s := (i, j)) hij hmul
      have h0 := absSum_nonneg (tieExp (i, j) D)
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      refine EndsWithin.tie i j hij hmul hwij fun w' hw' hagree hne => ?_
      have hval' : ∑ l, (tieExp (i, j) D l : ℝ) * w' l = 0 := by
        rw [sum_tieExp_mul (s := (i, j)) hij hwij hagree]
        exact hval
      exact (ih _ (by omega) hw' hne hval' rfl).mono (by omega)
    · have hne := fst_ne_snd_of_lt ht
      have h0 := absSum_nonneg (stepExp t D)
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      refine EndsWithin.step t ht ?_
      exact (ih _ (by omega) (stepWeight_pos hw ht) (stepExp_ne_zero hne hD)
        (by rw [sum_stepExp_mul_stepWeight w hne]; exact hval) rfl).mono (by omega)

end Singularity.PerronTie
