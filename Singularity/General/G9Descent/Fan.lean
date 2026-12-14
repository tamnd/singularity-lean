/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The fan criterion for the order `p` core on surfaces

This file is issue G9-3 (#1353) of milestone "G9. Descent and alterations". It proves Theorem 2.6 of note 41 as a statement on fans. Let `q` be a fixed point in the state (E2') with eigenvalues `(l₁, l₂)` (the `λ₁, λ₂` of note 41) and ratio `ρ = l₂ / l₁`. By Lemma 2.5 of note 41, the fixed point ideal can be made invertible over `q` by equivariant blowups if and only if some smooth subdivision of the quadrant has a special ray in each 2-dimensional cone. A ray `w` is special if `ω(w) = w₂ l₁ - w₁ l₂ = 0`. This file proves the fan statement: for `p ≥ 5` and `ρ ≠ 1`, each smooth subdivision of the quadrant has a cone without a special ray. It also proves the two positive cases: `ρ = 1` (one blowup) and `p = 3`, `ρ = 2` (three blowups).

* Target: G9.5 on surfaces, note 41, Section 2.2. Part 2 of Theorem 9.2.9 of the handbook is the step that refutes the old G9.5(a) for surfaces and `p ≥ 5` (handbook Theorem 9.2.13). The corrected target is G9.5(a)' (handbook Conjecture 9.2.14).
* Handbook: the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Section 9.2 (the order p core), Theorem 9.2.9 (this is Theorem 2.6 of note 41) and Lemma 9.2.8 (this is Lemma 2.5 of note 41).
* Status: proved, as a statement on fans. Lemma 9.2.8 of the handbook (the reduction to fans) needs toric modifications and is not in this file. This file does not use Lemma 2.3 of note 41 ((E1) is stable under blowups). That lemma is false (handbook Example 9.2.6).
* Source: note 41 of the target tree, Theorem 2.6 and Section 6.4, item 3; tracking issue #1240.

## Main definitions

* `det2 a b`: the determinant `a₁ b₂ - a₂ b₁` of two vectors of `ℤ²`.
* `IsQuadrantFan m w`: the rays `w 0, ..., w m` are a smooth subdivision of the quadrant `ℝ²_{≥0}`. So `w 0 = e₁`, `w m = e₂`, the rays are in the quadrant, and `det (w i) (w (i + 1)) = 1` for `i < m`.
* `fanExt m w`: the rays after completion by `(-1, -1)`, with the index moved by one. This is the fan of a smooth complete toric surface.
* `fanC m w i`: the integer `c_i` of note 41, with `w_{i-1} + w_{i+1} = c_i w_i` and `w_{-1} = w_{m+1} = (-1, -1)`. The self-intersection of the divisor of `w_i` is `-c_i`.
* `omegaForm l₁ l₂ w`: the linear form `ω(w) = w₂ l₁ - w₁ l₂` with values in a field `K`. The ray `w` is special if `ω(w) = 0`.

## Main results

* `fanExt_add_fanExt`: the relation `w_{i-1} + w_{i+1} = c_i w_i`.
* `sum_fanC`: the sum of the `c_i` for `0 ≤ i ≤ m` is `3 m - 5`. This is `∑ D_i ^ 2 = 12 - 3 d` for the complete fan with `d = m + 2` rays, with `c_{m+1} = -1`. The proof is by induction on `m`: an interior ray `w_j` with `c_j = 1` exists, and its removal lowers the sum by `3`.
* `five_sub_mul_ge_two`: if each cone has a special ray and `ρ ≠ 1`, then `m = 2 k` and `(5 - p) (k - 1) ≥ 2`.
* `exists_cone_without_special`: Theorem 2.6 (ii) of note 41 on fans (handbook Theorem 9.2.9, part 2). For `p ≥ 5` and `ρ ≠ 1`, some cone has no special ray.
* `exists_fan_of_eq`: Theorem 2.6 (i) on fans (handbook Theorem 9.2.9, part 1). For `ρ = 1`, the fan `e₁, (1, 1), e₂` has a special ray in each cone.
* `exists_fan_of_three`: Theorem 2.6 (iii) on fans (handbook Theorem 9.2.9, part 3). For `p = 3` and `ρ = 2`, the fan `e₁, (2, 1), (1, 1), (1, 2), e₂` has a special ray in each cone.

## Comparison with note 41

Note 41 takes `ρ ∈ 𝔽_p^*`, by Theorem 2.2 (Totaro, handbook Theorem 9.2.5). Here `l₁` and `l₂` are nonzero elements of any field `K` of characteristic `p`, and `ρ ≠ 1` is `l₁ ≠ l₂`. Note 41 gets the sum of the `c_i` from `K² = 12 - d` (Noether's formula, Fulton, Section 2.5). This file proves it by the combinatorial induction above, so it uses no toric geometry. Note 41 gets `c_i ≥ 1` for the interior rays from the order of the rays. Here this is `det (w a) (w b) > 0` for `a < b` (`det2_pos_of_lt`).

## References

* W. Fulton, *Introduction to toric varieties*, Princeton University Press, 1993, Sections 2.5 and 2.6.
-/

namespace Singularity.General.G9Descent

/-- The determinant `a₁ b₂ - a₂ b₁` of two vectors of `ℤ²`. -/
def det2 (a b : ℤ × ℤ) : ℤ := a.1 * b.2 - a.2 * b.1

/-- **A smooth subdivision of the quadrant** (note 41, Section 2.2). The rays `w 0, ..., w m` are in the quadrant `ℝ²_{≥0}`, in order, with `w 0 = e₁ = (1, 0)` and `w m = e₂ = (0, 1)`, and two adjacent rays are a basis of `ℤ²` with `det (w i) (w (i + 1)) = 1`. The 2-dimensional cones are the cones on `w i` and `w (i + 1)` for `i < m`. -/
structure IsQuadrantFan (m : ℕ) (w : ℕ → ℤ × ℤ) : Prop where
  first : w 0 = (1, 0)
  last : w m = (0, 1)
  nonneg : ∀ i ≤ m, 0 ≤ (w i).1 ∧ 0 ≤ (w i).2
  det_succ : ∀ i < m, det2 (w i) (w (i + 1)) = 1

/-- **The completion by `(-1, -1)`** (note 41, proof of Theorem 2.6). The rays `(-1, -1), w 0, ..., w m, (-1, -1)`, so `fanExt m w (i + 1) = w i` for `i ≤ m`. The value is `(-1, -1)` at `0` and at each index from `m + 2` on. -/
def fanExt (m : ℕ) (w : ℕ → ℤ × ℤ) (j : ℕ) : ℤ × ℤ :=
  if j = 0 ∨ m + 2 ≤ j then (-1, -1) else w (j - 1)

/-- **The integer `c_i`** of note 41, proof of Theorem 2.6: `c_i = det (w_{i-1}, w_{i+1})`, with `w_{-1} = w_{m+1} = (-1, -1)`. Then `w_{i-1} + w_{i+1} = c_i w_i` (`fanExt_add_fanExt`), and the divisor of `w_i` on the complete toric surface has self-intersection `-c_i`. -/
def fanC (m : ℕ) (w : ℕ → ℤ × ℤ) (i : ℕ) : ℤ :=
  det2 (fanExt m w i) (fanExt m w (i + 2))

/-- The linear form `ω(w) = w₂ l₁ - w₁ l₂` of note 41, Section 2.2, with values in `K`. A ray `w` is special if `ω(w) = 0`. -/
def omegaForm {K : Type*} [Field K] (l₁ l₂ : K) (w : ℤ × ℤ) : K :=
  (w.2 : K) * l₁ - (w.1 : K) * l₂

section Det

/-- The identity `det (a, c) b = det (b, c) a + det (a, b) c` in `ℤ²`. -/
theorem det2_smul_eq (a b c : ℤ × ℤ) :
    det2 a c • b = det2 b c • a + det2 a b • c := by
  ext <;> simp [det2] <;> ring

theorem det2_add_right (a b c : ℤ × ℤ) : det2 a (b + c) = det2 a b + det2 a c := by
  simp [det2]; ring

theorem det2_add_left (a b c : ℤ × ℤ) : det2 (a + b) c = det2 a c + det2 b c := by
  simp [det2]; ring

/-- If `det (a, b) = 1` and `det (b, c) = 1`, then `a + c = det (a, c) b`. -/
theorem add_eq_det2_smul {a b c : ℤ × ℤ} (hab : det2 a b = 1) (hbc : det2 b c = 1) :
    a + c = det2 a c • b := by
  rw [det2_smul_eq, hab, hbc, one_smul, one_smul]

/-- Three vectors in the quadrant: if `det (a, b) > 0` and `det (b, c) > 0`, then `det (a, c) > 0`. -/
theorem det2_pos_trans {a b c : ℤ × ℤ} (ha : 0 ≤ a.1 ∧ 0 ≤ a.2) (hb : 0 ≤ b.1 ∧ 0 ≤ b.2)
    (hc : 0 ≤ c.1 ∧ 0 ≤ c.2) (hab : 0 < det2 a b) (hbc : 0 < det2 b c) : 0 < det2 a c := by
  have h := det2_smul_eq a b c
  have h1 : det2 a c * b.1 = det2 b c * a.1 + det2 a b * c.1 := by
    simpa using congrArg Prod.fst h
  have h2 : det2 a c * b.2 = det2 b c * a.2 + det2 a b * c.2 := by
    simpa using congrArg Prod.snd h
  by_contra hneg
  push_neg at hneg
  have e1 : det2 b c * a.1 ≤ 0 := by nlinarith
  have e2 : det2 b c * a.2 ≤ 0 := by nlinarith
  have a1 : a.1 = 0 := by nlinarith
  have a2 : a.2 = 0 := by nlinarith
  simp [det2, a1, a2] at hab

end Det

section Fan

variable {m : ℕ} {w : ℕ → ℤ × ℤ}

theorem IsQuadrantFan.ne_zero (hw : IsQuadrantFan m w) : m ≠ 0 := by
  rintro rfl
  have h := hw.first.symm.trans hw.last
  simp at h

/-- In a smooth subdivision of the quadrant, `det (w a, w b) > 0` for `a < b ≤ m`. -/
theorem IsQuadrantFan.det2_pos_of_lt (hw : IsQuadrantFan m w) {a b : ℕ} (hab : a < b)
    (hb : b ≤ m) : 0 < det2 (w a) (w b) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | h
    · exact det2_pos_trans (hw.nonneg a (by omega)) (hw.nonneg b (by omega))
        (hw.nonneg (b + 1) hb) (ih h (by omega)) (by rw [hw.det_succ b (by omega)]; norm_num)
    · subst h
      rw [hw.det_succ a (by omega)]
      norm_num

/-- An interior ray has both coordinates at least `1`. -/
theorem IsQuadrantFan.one_le_of_interior (hw : IsQuadrantFan m w) {i : ℕ} (h0 : 0 < i)
    (hm : i < m) : 1 ≤ (w i).1 ∧ 1 ≤ (w i).2 := by
  have h1 := hw.det2_pos_of_lt h0 hm.le
  have h2 := hw.det2_pos_of_lt hm le_rfl
  rw [hw.first] at h1
  rw [hw.last] at h2
  simp [det2] at h1 h2
  omega

theorem IsQuadrantFan.fanExt_succ (_hw : IsQuadrantFan m w) {i : ℕ} (hi : i ≤ m) :
    fanExt m w (i + 1) = w i := by
  simp [fanExt]
  omega

theorem fanExt_zero : fanExt m w 0 = (-1, -1) := by simp [fanExt]

theorem fanExt_of_le {j : ℕ} (hj : m + 2 ≤ j) : fanExt m w j = (-1, -1) := by
  simp [fanExt, hj]

/-- After the completion by `(-1, -1)`, two adjacent rays still have determinant `1`. -/
theorem IsQuadrantFan.det2_fanExt_succ (hw : IsQuadrantFan m w) {i : ℕ} (hi : i ≤ m + 1) :
    det2 (fanExt m w i) (fanExt m w (i + 1)) = 1 := by
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · rw [fanExt_zero, hw.fanExt_succ (Nat.zero_le _), hw.first]
    simp [det2]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt h0
    simp only [Nat.zero_add] at hi ⊢
    rw [hw.fanExt_succ (by omega)]
    rcases Nat.lt_or_ge i m with h | h
    · rw [show i + 1 + 1 = (i + 1) + 1 from rfl, hw.fanExt_succ (by omega), hw.det_succ i h]
    · have him : i = m := by omega
      subst him
      rw [fanExt_of_le (by omega), hw.last]
      simp [det2]

/-- **The relation `w_{i-1} + w_{i+1} = c_i w_i`** (note 41, proof of Theorem 2.6), after the completion by `(-1, -1)`. -/
theorem IsQuadrantFan.fanExt_add_fanExt (hw : IsQuadrantFan m w) {i : ℕ} (hi : i ≤ m) :
    fanExt m w i + fanExt m w (i + 2) = fanC m w i • fanExt m w (i + 1) :=
  add_eq_det2_smul (hw.det2_fanExt_succ (by omega)) (hw.det2_fanExt_succ (by omega))

/-- The removal of a ray: if `v (k + 2) = v (k + 1) + v (k + 3)` and the adjacent determinants near `k + 2` are `1`, then the sum of `det (v i, v (i + 2))` drops by `3` when `v (k + 2)` is removed. -/
theorem sum_det2_remove (v : ℕ → ℤ × ℤ) (k r : ℕ) (h0 : det2 (v k) (v (k + 1)) = 1)
    (h1 : det2 (v (k + 1)) (v (k + 2)) = 1) (h2 : v (k + 2) = v (k + 1) + v (k + 3))
    (h3 : det2 (v (k + 3)) (v (k + 4)) = 1) :
    ∑ i ∈ Finset.range (k + 3 + r), det2 (v i) (v (i + 2)) =
      ∑ i ∈ Finset.range (k + 2 + r),
        det2 (if i < k + 2 then v i else v (i + 1))
          (if i + 2 < k + 2 then v (i + 2) else v (i + 2 + 1)) + 3 := by
  have hhead : ∑ i ∈ Finset.range k, det2 (v i) (v (i + 2)) =
      ∑ i ∈ Finset.range k, det2 (if i < k + 2 then v i else v (i + 1))
        (if i + 2 < k + 2 then v (i + 2) else v (i + 2 + 1)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  have htail : ∑ x ∈ Finset.range r, det2 (v (k + 3 + x)) (v (k + 3 + x + 2)) =
      ∑ x ∈ Finset.range r, det2 (if k + 2 + x < k + 2 then v (k + 2 + x) else v (k + 2 + x + 1))
        (if k + 2 + x + 2 < k + 2 then v (k + 2 + x + 2) else v (k + 2 + x + 2 + 1)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 2 <;> omega
  rw [Finset.sum_range_add _ (k + 3) r, Finset.sum_range_add _ k 3,
    Finset.sum_range_add _ (k + 2) r, Finset.sum_range_add _ k 2, ← hhead, ← htail]
  have hk1 : det2 (v (k + 1)) (v (k + 3)) = 1 := by
    rw [← h1, h2, det2_add_right]
    simp only [det2]
    ring
  have hL : ∑ x ∈ Finset.range 3, det2 (v (k + x)) (v (k + x + 2)) =
      det2 (v k) (v (k + 2)) + det2 (v (k + 1)) (v (k + 3)) + det2 (v (k + 2)) (v (k + 4)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
  have a1 : k < k + 2 := by omega
  have a2 : ¬ (k + 2 < k + 2) := by omega
  have a3 : k + 1 < k + 2 := by omega
  have a4 : ¬ (k + 1 + 2 < k + 2) := by omega
  have hR : ∑ x ∈ Finset.range 2, det2 (if k + x < k + 2 then v (k + x) else v (k + x + 1))
        (if k + x + 2 < k + 2 then v (k + x + 2) else v (k + x + 2 + 1)) =
      det2 (v k) (v (k + 3)) + det2 (v (k + 1)) (v (k + 4)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, a1, a2, a3, a4,
      ↓reduceIte]
  rw [hL, hR, h2, det2_add_right, det2_add_left, h0, hk1, h3]
  ring

/-- In a smooth subdivision of the quadrant with `m ≥ 2`, some interior ray `w j` is the sum of its two neighbours, so `c_j = 1`. It is an interior ray with the largest `w₁ + w₂`. -/
theorem IsQuadrantFan.exists_removable (hw : IsQuadrantFan m w) (hm : 2 ≤ m) :
    ∃ j, 1 ≤ j ∧ j + 1 ≤ m ∧ w j = w (j - 1) + w (j + 1) := by
  set ℓ : ℤ × ℤ → ℤ := fun x => x.1 + x.2 with hℓ
  have hS : (Finset.Icc 1 (m - 1)).Nonempty := ⟨1, by simp; omega⟩
  obtain ⟨j, hjS, hmax⟩ := (Finset.Icc 1 (m - 1)).exists_max_image (fun i => ℓ (w i)) hS
  rw [Finset.mem_Icc] at hjS
  refine ⟨j, hjS.1, by omega, ?_⟩
  have hj := hw.one_le_of_interior (i := j) (by omega) (by omega)
  have hlj : 2 ≤ ℓ (w j) := by simp only [hℓ]; omega
  have hprev : ℓ (w (j - 1)) ≤ ℓ (w j) := by
    rcases Nat.eq_or_lt_of_le hjS.1 with h | h
    · subst h
      rw [Nat.sub_self, hw.first]
      simp only [hℓ] at hlj ⊢
      omega
    · exact hmax (j - 1) (by rw [Finset.mem_Icc]; omega)
  have hnext : ℓ (w (j + 1)) ≤ ℓ (w j) := by
    rcases Nat.lt_or_ge (j + 1) m with h | h
    · exact hmax (j + 1) (by rw [Finset.mem_Icc]; omega)
    · rw [show j + 1 = m by omega, hw.last]
      simp only [hℓ] at hlj ⊢
      omega
  have hd1 : det2 (w (j - 1)) (w j) = 1 := by
    have := hw.det_succ (j - 1) (by omega)
    rwa [show j - 1 + 1 = j by omega] at this
  have hd2 : det2 (w j) (w (j + 1)) = 1 := hw.det_succ j (by omega)
  have hrel := add_eq_det2_smul hd1 hd2
  set d := det2 (w (j - 1)) (w (j + 1)) with hd
  have hdpos : 0 < d := hw.det2_pos_of_lt (by omega) (by omega)
  have hsum : ℓ (w (j - 1)) + ℓ (w (j + 1)) = d * ℓ (w j) := by
    have e1 := congrArg Prod.fst hrel
    have e2 := congrArg Prod.snd hrel
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
    simp only [hℓ]
    rw [mul_add, ← e1, ← e2]
    ring
  have hd2' : d ≤ 2 := by
    by_contra h
    push_neg at h
    nlinarith
  have hd_ne : d ≠ 2 := by
    intro h2
    rw [h2] at hsum
    have heq : ℓ (w (j - 1)) = ℓ (w j) := by linarith
    -- Two lattice points on the line `x + y = L` with determinant `1` force `L = 1`.
    simp only [hℓ] at heq hlj
    simp only [det2] at hd1
    have key : ((w j).1 + (w j).2) * ((w (j - 1)).1 - (w j).1) = 1 := by
      have : (w (j - 1)).2 = (w j).1 + (w j).2 - (w (j - 1)).1 := by linarith
      rw [this] at hd1
      linarith [hd1]
    rcases le_or_gt ((w (j - 1)).1 - (w j).1) 0 with h | h
    · nlinarith
    · nlinarith
  have hd1' : d = 1 := by omega
  rw [hd1', one_smul] at hrel
  exact hrel.symm

/-- The removal of an interior ray `w j` with `w j = w (j - 1) + w (j + 1)` gives a smooth subdivision with one ray less. -/
theorem IsQuadrantFan.remove (hw : IsQuadrantFan m w) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j + 1 ≤ m)
    (hrel : w j = w (j - 1) + w (j + 1)) :
    IsQuadrantFan (m - 1) (fun i => if i < j then w i else w (i + 1)) where
  first := by simp [ite_eq_left (show 0 < j by omega), hw.first]
  last := by
    rw [ite_eq_right (by omega), show m - 1 + 1 = m by omega, hw.last]
  nonneg i hi := by
    split_ifs
    · exact hw.nonneg i (by omega)
    · exact hw.nonneg (i + 1) (by omega)
  det_succ i hi := by
    rcases Nat.lt_trichotomy (i + 1) j with h | h | h
    · rw [ite_eq_left (by omega), ite_eq_left h]
      exact hw.det_succ i (by omega)
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      subst h
      have hd1 := hw.det_succ i (by omega)
      have hself : det2 (w i) (w i) = 0 := by
        simp only [det2]
        ring
      rw [hrel, show i + 1 - 1 = i by omega, det2_add_right, hself, zero_add] at hd1
      exact hd1
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact hw.det_succ (i + 1) (by omega)

/-- **The sum of the `c_i`** (note 41, proof of Theorem 2.6). For a smooth subdivision of the quadrant with rays `w 0, ..., w m`, completed by `(-1, -1)`, the sum of the `c_i` for `0 ≤ i ≤ m` is `3 m - 5`. -/
theorem IsQuadrantFan.sum_fanC (hw : IsQuadrantFan m w) :
    ∑ i ∈ Finset.range (m + 1), fanC m w i = 3 * (m : ℤ) - 5 := by
  induction m using Nat.strong_induction_on generalizing w with
  | _ m ih =>
    have hm0 := hw.ne_zero
    rcases Nat.lt_or_ge m 2 with hm | hm
    · have hm1 : m = 1 := by omega
      subst hm1
      have e0 : fanExt 1 w 0 = (-1, -1) := fanExt_zero
      have e1 : fanExt 1 w 1 = w 0 := hw.fanExt_succ (by omega)
      have e2 : fanExt 1 w 2 = w 1 := hw.fanExt_succ (le_refl 1)
      have e3 : fanExt 1 w 3 = (-1, -1) := fanExt_of_le (by omega)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, fanC, Nat.reduceAdd, e0, e1, e2,
        e3, hw.first, hw.last]
      norm_num [det2]
    · obtain ⟨j, hj1, hjm, hrel⟩ := hw.exists_removable hm
      have hw' := hw.remove hj1 hjm hrel
      have ih' := ih (m - 1) (by omega) hw'
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      obtain ⟨r, rfl⟩ : ∃ r, m = k + 2 + r := ⟨m - k - 2, by omega⟩
      have hext : ∀ i, fanExt (k + 2 + r - 1) (fun i => if i < k + 1 then w i else w (i + 1)) i =
          if i < k + 2 then fanExt (k + 2 + r) w i else fanExt (k + 2 + r) w (i + 1) := by
        intro i
        rw [show k + 2 + r - 1 = k + 1 + r by omega]
        rcases i with _ | i
        · simp [fanExt]
        · simp only [fanExt, Nat.add_sub_cancel, Nat.add_one_ne_zero, false_or]
          split_ifs <;> first | rfl | (exfalso; omega)
      have hrem := sum_det2_remove (fanExt (k + 2 + r) w) k r
        (hw.det2_fanExt_succ (by omega)) (hw.det2_fanExt_succ (by omega))
        (by
          rw [hw.fanExt_succ (by omega), hw.fanExt_succ (by omega), hw.fanExt_succ (by omega)]
          simpa using hrel)
        (hw.det2_fanExt_succ (by omega))
      simp only [fanC] at ih' ⊢
      rw [show k + 2 + r + 1 = k + 3 + r by omega, hrem]
      rw [show k + 2 + r - 1 + 1 = k + 2 + r by omega] at ih'
      simp only [hext] at ih'
      rw [ih', show k + 2 + r - 1 = k + 1 + r by omega]
      push_cast
      ring

end Fan

section Special

variable {K : Type*} [Field K] {l₁ l₂ : K}

theorem omegaForm_add (a b : ℤ × ℤ) : omegaForm l₁ l₂ (a + b) = omegaForm l₁ l₂ a + omegaForm l₁ l₂ b := by
  simp [omegaForm]; ring

theorem omegaForm_smul (n : ℤ) (a : ℤ × ℤ) : omegaForm l₁ l₂ (n • a) = n * omegaForm l₁ l₂ a := by
  simp [omegaForm]; ring

/-- Two adjacent rays are not both special: they are a basis, and `ω(e₁) = -l₂ ≠ 0` (note 41, proof of Theorem 2.6). -/
theorem not_both_special (h₂ : l₂ ≠ 0) {a b : ℤ × ℤ} (hab : det2 a b = 1)
    (ha : omegaForm l₁ l₂ a = 0) (hb : omegaForm l₁ l₂ b = 0) : False := by
  apply h₂
  have h : ((a.1 : K) * b.2 - a.2 * b.1) = 1 := by
    have := congrArg (fun z : ℤ => (z : K)) hab
    simpa [det2] using this
  simp only [omegaForm] at ha hb
  linear_combination (-l₂) * h - (b.2 : K) * ha + (a.2 : K) * hb

variable {m : ℕ} {w : ℕ → ℤ × ℤ}

/-- If each cone has a special ray, the special rays are the `w i` with `i` odd. -/
theorem IsQuadrantFan.special_iff_odd (hw : IsQuadrantFan m w) (_h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0)
    (hcone : ∀ i < m, omegaForm l₁ l₂ (w i) = 0 ∨ omegaForm l₁ l₂ (w (i + 1)) = 0) :
    ∀ i ≤ m, (omegaForm l₁ l₂ (w i) = 0 ↔ Odd i) := by
  intro i hi
  induction i with
  | zero =>
    rw [hw.first]
    simp [omegaForm, h₂]
  | succ i ih =>
    have ih := ih (by omega)
    have hd := hw.det_succ i (by omega)
    rw [Nat.odd_add_one, ← ih]
    constructor
    · intro hs hs'
      exact not_both_special h₂ hd hs' hs
    · intro hs
      exact (hcone i (by omega)).resolve_left hs

/-- The sum over `0 ≤ i ≤ 2 k` as `g 0` plus the sums of the pairs `g (2 j + 1) + g (2 j + 2)`. -/
theorem sum_range_two_mul_add_one (g : ℕ → ℤ) (k : ℕ) :
    ∑ i ∈ Finset.range (2 * k + 1), g i =
      g 0 + ∑ j ∈ Finset.range k, (g (2 * j + 1) + g (2 * j + 2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring]
    ring

/-- **The inequality of Theorem 2.6 (ii) of note 41.** Let `K` be a field of characteristic `p`, let `l₁, l₂ ≠ 0` with `l₁ ≠ l₂` (so `ρ ≠ 1`), and let each cone of a smooth subdivision of the quadrant have a special ray. Then `m = 2 k` and `(5 - p) (k - 1) ≥ 2`. -/
theorem IsQuadrantFan.five_sub_mul_ge_two (hw : IsQuadrantFan m w) {p : ℕ} [CharP K p]
    (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) (hρ : l₁ ≠ l₂)
    (hcone : ∀ i < m, omegaForm l₁ l₂ (w i) = 0 ∨ omegaForm l₁ l₂ (w (i + 1)) = 0) :
    ∃ k : ℕ, m = 2 * k ∧ 2 ≤ (5 - (p : ℤ)) * ((k : ℤ) - 1) := by
  have hodd := hw.special_iff_odd h₁ h₂ hcone
  have hm0 := hw.ne_zero
  -- `w m = e₂` is not special, so `m` is even.
  have hmeven : ¬ Odd m := by
    rw [← hodd m le_rfl, hw.last]
    simp [omegaForm, h₁]
  obtain ⟨k, hk⟩ : ∃ k, m = 2 * k := by
    rcases Nat.even_or_odd m with h | h
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, by omega⟩
    · exact absurd h hmeven
  have hk1 : 1 ≤ k := by omega
  refine ⟨k, hk, ?_⟩
  -- The relation `ω(w_{i-1}) + ω(w_{i+1}) = c_i ω(w_i)`.
  have hrel : ∀ i ≤ m, omegaForm l₁ l₂ (fanExt m w i) + omegaForm l₁ l₂ (fanExt m w (i + 2)) =
      (fanC m w i : K) * omegaForm l₁ l₂ (fanExt m w (i + 1)) := by
    intro i hi
    rw [← omegaForm_add, hw.fanExt_add_fanExt hi, omegaForm_smul]
  have hspec : ∀ i ≤ m, Odd i → omegaForm l₁ l₂ (w i) = 0 := fun i hi ho => (hodd i hi).2 ho
  -- Interior rays: `c_i ≥ 1`.
  have hint : ∀ i, 1 ≤ i → i + 1 ≤ m → 1 ≤ fanC m w i := by
    intro i h1 h2
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    simp only [fanC]
    rw [show i + 1 = i + 1 from rfl, hw.fanExt_succ (by omega),
      show i + 1 + 2 = (i + 2) + 1 by ring, hw.fanExt_succ (by omega)]
    exact hw.det2_pos_of_lt (by omega) (by omega)
  -- Interior rays of even index: `c_i ≥ p`.
  have heven : ∀ j, 1 ≤ j → 2 * j + 2 ≤ m → (p : ℤ) ≤ fanC m w (2 * j) := by
    intro j hj1 hj2
    have h := hrel (2 * j) (by omega)
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [show 2 * (j' + 1) = (2 * j' + 1) + 1 by ring, hw.fanExt_succ (by omega),
      show 2 * j' + 1 + 1 + 2 = (2 * j' + 3) + 1 by ring, hw.fanExt_succ (by omega),
      show 2 * j' + 1 + 1 + 1 = (2 * j' + 2) + 1 by ring, hw.fanExt_succ (by omega),
      hspec _ (by omega) ⟨j', rfl⟩, hspec _ (by omega) ⟨j' + 1, by ring⟩] at h
    have hns : omegaForm l₁ l₂ (w (2 * j' + 2)) ≠ 0 := by
      rw [Ne, hodd _ (by omega)]
      exact Nat.not_odd_iff_even.2 ⟨j' + 1, by ring⟩
    have hc0 : (fanC m w (2 * (j' + 1)) : K) = 0 := by
      have : (fanC m w (2 * (j' + 1)) : K) * omegaForm l₁ l₂ (w (2 * j' + 2)) = 0 := by
        rw [show 2 * (j' + 1) = 2 * j' + 1 + 1 by ring]
        linear_combination (-1 : K) * h
      exact (mul_eq_zero.1 this).resolve_right hns
    rw [CharP.intCast_eq_zero_iff K p] at hc0
    have hpos := hint (2 * (j' + 1)) (by omega) (by omega)
    exact Int.le_of_dvd (by omega) hc0
  -- The first index: `c_0 ≥ 1`.
  have hfirst : 1 ≤ fanC m w 0 := by
    have h := hrel 0 (by omega)
    have hw1 : (w 1).2 = 1 := by
      have := hw.det_succ 0 (by omega)
      rw [hw.first] at this
      simpa [det2] using this
    have hc : fanC m w 0 = (w 1).1 - 1 := by
      simp only [fanC]
      rw [fanExt_zero, show (0 : ℕ) + 2 = 1 + 1 from rfl, hw.fanExt_succ (by omega)]
      simp [det2, hw1]; ring
    have hnn := (hw.nonneg 1 (by omega)).1
    rw [fanExt_zero, show (0 : ℕ) + 2 = 1 + 1 from rfl, hw.fanExt_succ (by omega),
      show (0 : ℕ) + 1 = 0 + 1 from rfl, hw.fanExt_succ (by omega), hw.first,
      hspec 1 (by omega) odd_one] at h
    simp only [omegaForm] at h
    push_cast at h
    by_contra hlt
    push_neg at hlt
    rcases (show fanC m w 0 = 0 ∨ fanC m w 0 = -1 by omega) with h0 | h0
    · rw [h0] at h
      apply hρ
      push_cast at h
      linear_combination -h
    · rw [h0] at h
      apply h₁
      push_cast at h
      linear_combination -h
  -- The last index: `c_m ≥ 1`.
  have hlast : 1 ≤ fanC m w m := by
    have h := hrel m le_rfl
    have hwm1 : (w (m - 1)).1 = 1 := by
      have := hw.det_succ (m - 1) (by omega)
      rw [show m - 1 + 1 = m by omega, hw.last] at this
      simpa [det2] using this
    have e1 : fanExt m w m = w (m - 1) := by
      have := hw.fanExt_succ (i := m - 1) (by omega)
      rwa [show m - 1 + 1 = m by omega] at this
    have e2 : fanExt m w (m + 2) = (-1, -1) := fanExt_of_le le_rfl
    have e3 : fanExt m w (m + 1) = w m := hw.fanExt_succ le_rfl
    have hc : fanC m w m = (w (m - 1)).2 - 1 := by
      simp only [fanC]
      rw [e1, e2]
      simp only [det2, hwm1]
      ring
    have hnn := (hw.nonneg (m - 1) (by omega)).2
    rw [e1, e2, e3, hw.last, hspec (m - 1) (by omega) ⟨k - 1, by omega⟩] at h
    simp only [omegaForm] at h
    push_cast at h
    by_contra hlt
    push_neg at hlt
    rcases (show fanC m w m = 0 ∨ fanC m w m = -1 by omega) with h0 | h0
    · rw [h0] at h
      apply hρ
      push_cast at h
      linear_combination (-1 : K) * h
    · rw [h0] at h
      apply h₂
      push_cast at h
      linear_combination h
  -- The sum.
  have hsum := hw.sum_fanC
  rw [hk, sum_range_two_mul_add_one] at hsum
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Finset.sum_range_succ] at hsum
  have hpairs : ∑ j ∈ Finset.range k', ((1 : ℤ) + p) ≤
      ∑ j ∈ Finset.range k', (fanC m w (2 * j + 1) + fanC m w (2 * j + 2)) := by
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    have e1 := hint (2 * j + 1) (by omega) (by omega)
    have e2 := heven (j + 1) (by omega) (by omega)
    rw [show 2 * (j + 1) = 2 * j + 2 by ring] at e2
    omega
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hpairs
  have hl1 := hint (2 * k' + 1) (by omega) (by omega)
  have hl2 : 1 ≤ fanC m w (2 * k' + 2) := by
    rw [show 2 * k' + 2 = m by omega]
    exact hlast
  rw [← hk] at hsum
  have : (k' : ℤ) * (1 + p) + 3 ≤ 3 * (m : ℤ) - 5 := by linarith
  rw [hk] at this
  push_cast at this ⊢
  nlinarith

/-- **Theorem 2.6 (ii) of note 41, on fans.** Let `K` be a field of characteristic `p ≥ 5`, and let `l₁, l₂ ≠ 0` with `l₁ ≠ l₂` (so `ρ ≠ 1`). Then each smooth subdivision of the quadrant has a cone on which neither ray is special. This is part 2 of Theorem 9.2.9 of the handbook, on fans. By Lemma 2.5 of note 41 (handbook Lemma 9.2.8), no equivariant proper birational map from a regular surface makes the fixed point ideal invertible over the point. -/
theorem IsQuadrantFan.exists_cone_without_special (hw : IsQuadrantFan m w) {p : ℕ} [CharP K p]
    (hp : 5 ≤ p) (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) (hρ : l₁ ≠ l₂) :
    ∃ i < m, omegaForm l₁ l₂ (w i) ≠ 0 ∧ omegaForm l₁ l₂ (w (i + 1)) ≠ 0 := by
  by_contra h
  push_neg at h
  have hcone : ∀ i < m, omegaForm l₁ l₂ (w i) = 0 ∨ omegaForm l₁ l₂ (w (i + 1)) = 0 := by
    intro i hi
    by_cases hs : omegaForm l₁ l₂ (w i) = 0
    · exact Or.inl hs
    · exact Or.inr (h i hi hs)
  obtain ⟨k, hk, hineq⟩ := hw.five_sub_mul_ge_two h₁ h₂ hρ hcone (p := p)
  have hk1 : 1 ≤ k := by
    have := hw.ne_zero
    omega
  have hp' : (5 : ℤ) ≤ p := by exact_mod_cast hp
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk1
  nlinarith

/-- **Theorem 2.6 (i) of note 41, on fans.** For `ρ = 1`, that is `l₁ = l₂`, the fan `e₁, (1, 1), e₂` of one blowup has a special ray in each cone. -/
theorem exists_fan_of_eq (l₁ : K) :
    ∃ (m : ℕ) (w : ℕ → ℤ × ℤ), IsQuadrantFan m w ∧
      ∀ i < m, omegaForm l₁ l₁ (w i) = 0 ∨ omegaForm l₁ l₁ (w (i + 1)) = 0 := by
  refine ⟨2, fun i => if i = 0 then (1, 0) else if i = 1 then (1, 1) else (0, 1), ?_, ?_⟩
  · refine ⟨by simp, by simp, fun i hi => ?_, fun i hi => ?_⟩
    · interval_cases i <;> simp
    · interval_cases i <;> simp [det2]
  · intro i hi
    interval_cases i <;> simp [omegaForm]

/-- **Theorem 2.6 (iii) of note 41, on fans.** For `p = 3` and `ρ = 2`, that is `l₂ = 2 l₁`, the fan `e₁, (2, 1), (1, 1), (1, 2), e₂` of three blowups has a special ray in each cone. -/
theorem exists_fan_of_three [CharP K 3] (l₁ : K) :
    ∃ (m : ℕ) (w : ℕ → ℤ × ℤ), IsQuadrantFan m w ∧
      ∀ i < m, omegaForm l₁ (2 * l₁) (w i) = 0 ∨ omegaForm l₁ (2 * l₁) (w (i + 1)) = 0 := by
  refine ⟨4, fun i => if i = 0 then (1, 0) else if i = 1 then (2, 1) else if i = 2 then (1, 1)
    else if i = 3 then (1, 2) else (0, 1), ?_, ?_⟩
  · refine ⟨by simp, by simp, fun i hi => ?_, fun i hi => ?_⟩
    · interval_cases i <;> simp
    · interval_cases i <;> simp [det2]
  · have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
    intro i hi
    interval_cases i
    · right
      simp [omegaForm]
      linear_combination (-l₁) * h3
    · left
      simp [omegaForm]
      linear_combination (-l₁) * h3
    · right
      simp [omegaForm]
    · left
      simp [omegaForm]

end Special

end Singularity.General.G9Descent
