/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G6Defect.BaseChange
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# The excluded case of the base change test, and two helpers for G6.1(c'')

This file adds the results of note 50 (after the fixes of the referee report 50a) on the base `E' = k(u, v, t)` of the test case of note 44 for all admissible data, with no condition on `g_1` and `g_2`. It reuses the definitions of `Singularity.General.G6Defect.BaseChange`.

For `l ≥ 1` the block `l` cancels if `p g_{l+1} = p g_1 + g_l`. The block `1` cancels if and only if `(p + 1) g_1 = p g_2`, so the case `J = 1` of the first block `J` that does not cancel is the case of note 44, Theorem 3.1, and the excluded case is `J ≥ 2`. With `A_J = p g_{J+1} + √3 / p^J` and `B_J = p g_1 + g_J + √3 / p^J`, note 50 puts `a_J = min(A_J, B_J)`, `N_J = min(max(A_J, B_J), A_{J+1}, B_{J+1})` and `V_J = a_J + (ν(τ) - √3) / p^J` with `ν(τ) = g_1 + γ_1 / p`.

The statements.

* `BaseChangeTestCaseAllData p`: note 50, Theorem 4.1, in the form of Section 7.1. The distances are `λ'_0 = ... = λ'_{J-1} = a_J < λ'_J`, with `λ'_J ≥ min(V_J, N_J)`, the perfection word of `(E', w)` begins with `H^{J-1} D`, and `(E', w)` is not a witness of `D_3`.
* `BaseChangeTestCaseAllDataGenerators p`: note 50, Corollary 5.1, in the corrected form of Section 7.2, for every generator `w'` of `F` over `E'`.
* `CDoublePrimeZeroSameField p m`: the form (0) of G6.1(c'') with `F' = F`.

The proved results.

* `baseChangeTestCase_of_allData` and `baseChangeTestCaseGenerators_of_allData`: the case `J = 1` of the two statements gives `BaseChangeTestCase` and `BaseChangeTestCaseGenerators` of note 44 (note 50, Section 7.1, fix F3 of 50a).
* `exists_firstOpenBlock`: fact (R1) of note 50 (note 44b, Lemma 1.0). For admissible data the first block `J ≥ 1` that does not cancel exists.
* `exists_admissibleGap_firstOpenBlock`: note 50, Proposition 5.3, the part on `g`. For `p ≥ 2` and `J ≥ 1` some admissible `g` has `J` as its first block that does not cancel (`cancelling_blocks` gives the blocks `1` to `J - 1`, and `exists_pow_mul_mem_Gamma2_mem_Ioo` is the density of `p^e Γ`). The other data are not built in Lean.
* `testAJ_not_mem_ratGamma`, `testAJ_ne_gamma_add_int_mul_alpha_div`: `a_J ∉ ℚ Γ`, and `a_J ∉ G_i = p^{-i} Γ + ℤ √3 / p^i` for `i < J` (note 50, Section 1, (R4), and the first step of the proof of Theorem 4.1(1)).
* `testAJ_lt_testVJ`, `testAJ_lt_testNJ`: `a_J < V_J` and `a_J < N_J` (note 50, (R3) and the proof of Theorem 4.1(2)), with the monotonicity `blockA_lt_succ`, `blockB_lt_succ` of fact (R2).
* `testA1_lt_testAJ`: in the excluded case `a_1 < a_J` (note 50, Section 5.2).
* `exists_lt_addVal_of_allData_excluded`: with `BaseChangeTestCaseAllData`, in the excluded case some `c ∈ E'` has `ν(w - c) > a_1`, so the bound of note 44, Theorem 3.1(1) fails for these data.
* `cDoublePrimeA_of_levelZero`, `cDoublePrimeA_of_zeroSameField`, `cDoublePrimeZero_of_zeroSameField`: the form (0) with `F' = F` gives the forms (A) and (0) (note 50, Section 7.3).
* `cDoublePrimeA_of_not_prime`, `cDoublePrimeB_of_not_prime`, `cDoublePrimeZero_of_not_prime`: the three forms hold, vacuously, for `p` not prime (note 50, Section 7.3). For `p ≠ 0` no field of characteristic `p` exists, and for `p = 0` no step has degree `0` (`not_isStepOfDegree_zero`).
* `exists_isPerfectionLevel`: in a field of characteristic `p` each level `E^{1/p^j}` exists.

* Target: G6 (note 50, Theorem 4.1, Corollary 5.1 and Section 7).
* Handbook: Volume 10, Chapter 6 (Theorem 6.6.10, Corollary 6.6.12, Remark 6.6.14, Problem 6.6.17 and Definition 6.7.4).
* Status: `BaseChangeTestCaseAllData` and `BaseChangeTestCaseAllDataGenerators` are proved on paper (note 50, checked in 50a). They are not proved in Lean. The forms (A), (B) and (0) of G6.1(c'') stay open for a prime `p` and `m ≥ 3`. The lemma on steps of note 50 (Lemma 2.1 and Corollary 2.2) is not in Lean, because the degree theory of handbook Lemma 6.1.2 and Theorem 6.3.2 is not in Lean. The axioms are `propext`, `Classical.choice` and `Quot.sound`.
* Source: note 50 and the referee report 50a; tracking issue #1237; issue #1387.
-/

universe u

namespace Singularity.General.G6Defect

open Polynomial Filter Topology

section Numbers

/-- **The accumulation point `A_l = p g_{l+1} + √3 / p^l`** of the support of `η_{l+1}^p` (note 50, Section 1). -/
noncomputable def blockA (p : ℕ) (g : ℕ → ℝ) (l : ℕ) : ℝ :=
  p * g (l + 1) + Real.sqrt 3 / (p : ℝ) ^ l

/-- **The accumulation point `B_l = p g_1 + g_l + √3 / p^l`** of the support of `x^{p g_1} η_l` (note 50, Section 1). -/
noncomputable def blockB (p : ℕ) (g : ℕ → ℝ) (l : ℕ) : ℝ :=
  p * g 1 + g l + Real.sqrt 3 / (p : ℝ) ^ l

/-- **The number `a_J = min(A_J, B_J)`** of note 50, Section 1. For `J = 1` it is `testA1` (`testAJ_one`). -/
noncomputable def testAJ (p : ℕ) (g : ℕ → ℝ) (J : ℕ) : ℝ :=
  min (blockA p g J) (blockB p g J)

/-- **The number `N_J = min(max(A_J, B_J), A_{J+1}, B_{J+1})`** of note 50, Section 1. Every accumulation point of the support of `Y`, other than `a_J`, is at least `N_J`. -/
noncomputable def testNJ (p : ℕ) (g : ℕ → ℝ) (J : ℕ) : ℝ :=
  min (max (blockA p g J) (blockB p g J)) (min (blockA p g (J + 1)) (blockB p g (J + 1)))

/-- **The number `V_J = a_J + (ν(τ) - √3) / p^J`** of note 50, Section 1, with `ν(τ) = g_1 + γ_1 / p`. It is the value of the correction term of the element `c_J` of Theorem 4.1(2). -/
noncomputable def testVJ (p : ℕ) (γ g : ℕ → ℝ) (J : ℕ) : ℝ :=
  testAJ p g J + (g 1 + γ 1 / p - Real.sqrt 3) / (p : ℝ) ^ J

/-- **The first block that does not cancel** (note 50, Section 1). `1 ≤ J`, the blocks `1, ..., J - 1` cancel (`p g_{l+1} = p g_1 + g_l`), and the block `J` does not cancel. -/
def IsFirstOpenBlock (p : ℕ) (g : ℕ → ℝ) (J : ℕ) : Prop :=
  1 ≤ J ∧ (∀ l, 1 ≤ l → l < J → (p : ℝ) * g (l + 1) = p * g 1 + g l) ∧
    (p : ℝ) * g (J + 1) ≠ p * g 1 + g J

/-- **For `J = 1`, `a_J = a_1`.** The number `testAJ p g 1` is `testA1 p g`. -/
theorem testAJ_one (p : ℕ) (g : ℕ → ℝ) : testAJ p g 1 = testA1 p g := by
  simp only [testAJ, blockA, blockB, testA1, pow_one]
  rw [min_add_add_right, min_comm]
  congr 2
  ring

/-- **The block `1` does not cancel if and only if `(p + 1) g_1 ≠ p g_2`** (note 50, Section 1). -/
theorem block_one_iff (p : ℕ) (g : ℕ → ℝ) :
    (p : ℝ) * g (1 + 1) ≠ p * g 1 + g 1 ↔ ((p : ℝ) + 1) * g 1 ≠ p * g 2 := by
  constructor
  · intro h h'
    exact h (by norm_num; linarith)
  · intro h h'
    exact h (by norm_num at h'; linarith)

/-- **`J = 1` is the case of note 44, Theorem 3.1.** The first block that does not cancel is `1` if and only if `(p + 1) g_1 ≠ p g_2`. -/
theorem isFirstOpenBlock_one_iff (p : ℕ) (g : ℕ → ℝ) :
    IsFirstOpenBlock p g 1 ↔ ((p : ℝ) + 1) * g 1 ≠ p * g 2 := by
  rw [← block_one_iff]
  constructor
  · exact fun h => h.2.2
  · exact fun h => ⟨le_rfl, fun l h1 h2 => absurd h2 (by omega), h⟩

/-- **The excluded case has `J ≥ 2`** (note 50, Section 1). -/
theorem two_le_of_isFirstOpenBlock_excluded {p : ℕ} {g : ℕ → ℝ} {J : ℕ}
    (hJ : IsFirstOpenBlock p g J) (hex : ((p : ℝ) + 1) * g 1 = p * g 2) : 2 ≤ J := by
  by_contra h
  have h1 : J = 1 := by have := hJ.1; omega
  subst h1
  exact (isFirstOpenBlock_one_iff p g).1 hJ hex

/-- **`Γ` is contained in `ℚ Γ`.** -/
theorem mem_ratGamma_of_mem_Gamma2 {x : ℝ} (hx : x ∈ Gamma2) : x ∈ ratGamma := by
  obtain ⟨m, n, rfl⟩ := hx
  exact ⟨m, n, by push_cast; ring⟩

/-- **`ℚ Γ` is stable under addition.** -/
theorem add_mem_ratGamma {x y : ℝ} (hx : x ∈ ratGamma) (hy : y ∈ ratGamma) :
    x + y ∈ ratGamma := by
  obtain ⟨a, b, rfl⟩ := hx
  obtain ⟨c, d, rfl⟩ := hy
  exact ⟨a + c, b + d, by push_cast; ring⟩

/-- **`ℚ Γ` is stable under multiplication by natural numbers.** -/
theorem natCast_mul_mem_ratGamma (n : ℕ) {x : ℝ} (hx : x ∈ ratGamma) : (n : ℝ) * x ∈ ratGamma := by
  obtain ⟨a, b, rfl⟩ := hx
  exact ⟨n * a, n * b, by push_cast; ring⟩

end Numbers

section Arithmetic

variable {k : Type u} [Field k] {p : ℕ} {γ g b : ℕ → ℝ} {gInf β M : ℝ}
  {η s ζ ψ : HahnSeries ℝ k}

/-- **The increments of `g` are positive.** For admissible data, `g_j < g_{j+1}`. -/
theorem IsTestCaseData.g_lt_succ (hd : IsTestCaseData p γ g b gInf β M η s ζ ψ) (j : ℕ) :
    g j < g (j + 1) := by
  have h := (hd.2.2.2.2.2.2.1 j).1
  have : 0 ≤ Real.sqrt 3 / (p : ℝ) ^ j := div_nonneg (Real.sqrt_nonneg _) (by positivity)
  linarith

/-- **`g` is strictly increasing** for admissible data. -/
theorem IsTestCaseData.g_strictMono (hd : IsTestCaseData p γ g b gInf β M η s ζ ψ) :
    StrictMono g :=
  strictMono_nat_of_lt_succ hd.g_lt_succ

/-- **`g_1 > √3`** for admissible data (fact (F1) of note 44 at `j = 0`). -/
theorem IsTestCaseData.sqrt_three_lt_g_one (hd : IsTestCaseData p γ g b gInf β M η s ζ ψ) :
    Real.sqrt 3 < g 1 := by
  have h := (hd.2.2.2.2.2.2.1 0).1
  have h0 : g 0 = 0 := hd.2.2.2.2.1
  simp only [pow_zero, div_one, zero_add, h0, sub_zero] at h
  exact h

/-- **The lower bound on the increments**: `√3 / p^j < g_{j+1} - g_j`. -/
theorem IsTestCaseData.incr_gt (hd : IsTestCaseData p γ g b gInf β M η s ζ ψ) (j : ℕ) :
    Real.sqrt 3 / (p : ℝ) ^ j < g (j + 1) - g j :=
  (hd.2.2.2.2.2.2.1 j).1

/-- **Fact (R2) of note 50 for `A_l`.** `A_l < A_{l+1}`. -/
theorem blockA_lt_succ (hd : IsTestCaseData p γ g b gInf β M η s ζ ψ) (hp : 0 < p) (l : ℕ) :
    blockA p g l < blockA p g (l + 1) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hi := hd.incr_gt (l + 1)
  have hpow : (0 : ℝ) < (p : ℝ) ^ l := by positivity
  have e : (p : ℝ) * (Real.sqrt 3 / (p : ℝ) ^ (l + 1)) = Real.sqrt 3 / (p : ℝ) ^ l := by
    rw [pow_succ]; field_simp
  have h3 : 0 < Real.sqrt 3 / (p : ℝ) ^ (l + 1) := by positivity
  have h1 : Real.sqrt 3 / (p : ℝ) ^ l < p * g (l + 1 + 1) - p * g (l + 1) := by
    rw [← e, ← mul_sub]; exact mul_lt_mul_of_pos_left hi hp'
  simp only [blockA]
  linarith

/-- **Fact (R2) of note 50 for `B_l`.** `B_l < B_{l+1}`. -/
theorem blockB_lt_succ (hd : IsTestCaseData p γ g b gInf β M η s ζ ψ) (hp : 0 < p) (l : ℕ) :
    blockB p g l < blockB p g (l + 1) := by
  have hi := hd.incr_gt l
  have h3 : 0 < Real.sqrt 3 / (p : ℝ) ^ (l + 1) := by positivity
  simp only [blockB]
  linarith

/-- **`A_J ≠ B_J` exactly when the block `J` does not cancel.** -/
theorem blockA_ne_blockB {J : ℕ} (h : (p : ℝ) * g (J + 1) ≠ p * g 1 + g J) :
    blockA p g J ≠ blockB p g J := by
  intro h'
  simp only [blockA, blockB] at h'
  exact h (by linarith)

/-- **`a_J < N_J`** (note 50, (R3)), when the block `J` does not cancel. -/
theorem testAJ_lt_testNJ (hd : IsTestCaseData p γ g b gInf β M η s ζ ψ) (hp : 0 < p) {J : ℕ}
    (h : (p : ℝ) * g (J + 1) ≠ p * g 1 + g J) : testAJ p g J < testNJ p g J := by
  have hne := blockA_ne_blockB h
  have hA := blockA_lt_succ hd hp J
  have hB := blockB_lt_succ hd hp J
  simp only [testAJ, testNJ]
  refine lt_min ?_ (lt_min ?_ ?_)
  · rcases lt_or_gt_of_ne hne with h1 | h1
    · rw [min_eq_left h1.le, max_eq_right h1.le]; exact h1
    · rw [min_eq_right h1.le, max_eq_left h1.le]; exact h1
  · exact lt_of_le_of_lt (min_le_left _ _) hA
  · exact lt_of_le_of_lt (min_le_right _ _) hB

/-- **`a_J < V_J`** (note 50, proof of Theorem 4.1(2)): `ν(τ) = g_1 + γ_1 / p > √3`. -/
theorem testAJ_lt_testVJ (hd : IsTestCaseData p γ g b gInf β M η s ζ ψ) (hp : 0 < p) (J : ℕ) :
    testAJ p g J < testVJ p γ g J := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hg := hd.sqrt_three_lt_g_one
  have hγ : 0 < γ 1 := lt_trans hd.2.1 (hd.2.2.1 zero_lt_one)
  have : 0 < (g 1 + γ 1 / p - Real.sqrt 3) / (p : ℝ) ^ J := by
    apply div_pos _ (by positivity)
    have : 0 < γ 1 / p := by positivity
    linarith
  simp only [testVJ]
  linarith

/-- **The lower bound of Theorem 4.1(2) is above `a_J`**: `a_J < min(V_J, N_J)`. -/
theorem testAJ_lt_min (hd : IsTestCaseData p γ g b gInf β M η s ζ ψ) (hp : 0 < p) {J : ℕ}
    (h : (p : ℝ) * g (J + 1) ≠ p * g 1 + g J) :
    testAJ p g J < min (testVJ p γ g J) (testNJ p g J) :=
  lt_min (testAJ_lt_testVJ hd hp J) (testAJ_lt_testNJ hd hp h)

/-- **`a_J ∉ ℚ Γ`** (note 50, (R4)). -/
theorem testAJ_not_mem_ratGamma (hd : IsTestCaseData p γ g b gInf β M η s ζ ψ) (hp : 0 < p)
    (J : ℕ) : testAJ p g J ∉ ratGamma := by
  have hg : ∀ j, g j ∈ ratGamma := fun j => mem_ratGamma_of_mem_Gamma2 (hd.2.2.2.2.2.1 j)
  have hpJ : p ^ J ≠ 0 := pow_ne_zero _ hp.ne'
  have hcast : ((p ^ J : ℕ) : ℝ) = (p : ℝ) ^ J := by push_cast; ring
  simp only [testAJ]
  rcases min_choice (blockA p g J) (blockB p g J) with h | h <;> rw [h]
  · have := a1_not_mem_ratGamma (natCast_mul_mem_ratGamma p (hg (J + 1))) hpJ
    rwa [hcast] at this
  · have := a1_not_mem_ratGamma
      (add_mem_ratGamma (natCast_mul_mem_ratGamma p (hg 1)) (hg J)) hpJ
    rwa [hcast] at this

/-- **`c + √3 / p^J ∉ G_i` for `i < J`** (note 50, proof of Theorem 4.1(1)). For `c ∈ ℚ Γ`, `2 ≤ p` and `i < J`, the number `c + √3 / p^J` is not of the form `g + m √3 / p^i` with `g ∈ ℚ Γ` and `m ∈ ℤ`. This contains the group `G_i = p^{-i} Γ + ℤ √3 / p^i`. -/
theorem add_sqrt_three_div_pow_ne {c : ℝ} (hc : c ∈ ratGamma) (hp : 2 ≤ p) {i J : ℕ}
    (hiJ : i < J) : ∀ x ∈ ratGamma, ∀ m : ℤ,
      c + Real.sqrt 3 / (p : ℝ) ^ J ≠ x + m * Real.sqrt 3 / (p : ℝ) ^ i := by
  rintro x ⟨a, b, rfl⟩ m h
  obtain ⟨a', b', rfl⟩ := hc
  obtain ⟨d, rfl⟩ : ∃ d, J = i + (d + 1) := ⟨J - i - 1, by omega⟩
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have hs : (1 - m * (p : ℚ) ^ (d + 1)) ≠ 0 := by
    intro h0
    have h1 : m * ((p : ℤ) ^ (d + 1)) = 1 := by exact_mod_cast (sub_eq_zero.mp h0).symm
    have h2 := Int.eq_one_of_mul_eq_one_left (by positivity) h1
    have h3 : (2 : ℤ) ≤ (p : ℤ) ^ (d + 1) := by
      calc (2 : ℤ) ≤ p := by exact_mod_cast hp
        _ = (p : ℤ) ^ 1 := (pow_one _).symm
        _ ≤ (p : ℤ) ^ (d + 1) := pow_le_pow_right₀ (by omega) (by omega)
    omega
  refine sqrt_three_ne_rat_add_rat_mul_sqrt_two ((p : ℚ) ^ (i + (d + 1)) * (a - a'))
    ((p : ℚ) ^ (i + (d + 1)) * (b - b')) _ hs ?_
  have hpi : (p : ℝ) ^ i ≠ 0 := pow_ne_zero _ hp'
  have hpd : (p : ℝ) ^ (d + 1) ≠ 0 := pow_ne_zero _ hp'
  rw [pow_add] at h
  push_cast
  rw [pow_add]
  field_simp at h
  linear_combination h

/-- **`a_J ∉ G_i` for `i < J`** (note 50, proof of Theorem 4.1(1)). -/
theorem testAJ_ne_gamma_add_int_mul_alpha_div (hd : IsTestCaseData p γ g b gInf β M η s ζ ψ)
    (hp : 2 ≤ p) {i J : ℕ} (hiJ : i < J) : ∀ x ∈ ratGamma, ∀ m : ℤ,
      testAJ p g J ≠ x + m * Real.sqrt 3 / (p : ℝ) ^ i := by
  have hg : ∀ j, g j ∈ ratGamma := fun j => mem_ratGamma_of_mem_Gamma2 (hd.2.2.2.2.2.1 j)
  simp only [testAJ]
  rcases min_choice (blockA p g J) (blockB p g J) with h | h <;> rw [h]
  · exact add_sqrt_three_div_pow_ne (natCast_mul_mem_ratGamma p (hg (J + 1))) hp hiJ
  · exact add_sqrt_three_div_pow_ne
      (add_mem_ratGamma (natCast_mul_mem_ratGamma p (hg 1)) (hg J)) hp hiJ

/-- **`a_1 < a_J` in the excluded case** (note 50, Section 5.2). If `(p + 1) g_1 = p g_2` and `J ≥ 2`, then `a_1 < A_J` and `a_1 < B_J`. -/
theorem testA1_lt_testAJ (hd : IsTestCaseData p γ g b gInf β M η s ζ ψ) (hp : 0 < p)
    (hex : ((p : ℝ) + 1) * g 1 = p * g 2) {J : ℕ} (hJ : 2 ≤ J) : testA1 p g < testAJ p g J := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hmono := hd.g_strictMono.monotone
  have h12 := hd.incr_gt 1
  have h23 := hd.incr_gt 2
  have hJ1 : g 2 ≤ g J := hmono hJ
  have hJ2 : g 3 ≤ g (J + 1) := hmono (by omega)
  have hpos : 0 < Real.sqrt 3 / (p : ℝ) ^ J := by positivity
  have hA1 : testA1 p g = ((p : ℝ) + 1) * g 1 + Real.sqrt 3 / p := by
    simp only [testA1, hex, min_self]
  have e : (p : ℝ) * (Real.sqrt 3 / (p : ℝ) ^ 2) = Real.sqrt 3 / p := by
    field_simp
  have h3 : Real.sqrt 3 / p < p * g 3 - p * g 2 := by
    rw [← e, ← mul_sub]; exact mul_lt_mul_of_pos_left h23 hp'
  have h4 : (p : ℝ) * g 3 ≤ p * g (J + 1) := mul_le_mul_of_nonneg_left hJ2 hp'.le
  simp only [pow_one] at h12
  rw [hA1]
  simp only [testAJ, blockA, blockB]
  refine lt_min ?_ ?_
  · linarith
  · linarith

/-- **Fact (R1) of note 50** (note 44b, Lemma 1.0). For admissible data with `2 ≤ p`, the first block `J ≥ 1` that does not cancel exists. If all blocks cancel, then `g_1 / p^n ∈ Γ` for each `n`, so `g_1 = 0`, which contradicts `g_1 > √3`. -/
theorem exists_firstOpenBlock (hd : IsTestCaseData p γ g b gInf β M η s ζ ψ) (hp : 2 ≤ p) :
    ∃ J, IsFirstOpenBlock p g J := by
  classical
  have hex : ∃ l, 1 ≤ l ∧ (p : ℝ) * g (l + 1) ≠ p * g 1 + g l := by
    by_contra hall
    simp only [not_exists, not_and, ne_eq, not_not] at hall
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
    -- `p^n (p g_1 - (p - 1) g_{n+1}) = g_1` for each `n`
    have key : ∀ n : ℕ, (p : ℝ) ^ n * (p * g 1 - (p - 1) * g (n + 1)) = g 1 := by
      intro n
      induction n with
      | zero => simp; ring
      | succ n ih =>
        have hc := hall (n + 1) (by omega)
        rw [pow_succ]
        linear_combination ih - (p - 1) * (p : ℝ) ^ n * hc
    obtain ⟨m₁, n₁, h1⟩ := hd.2.2.2.2.2.1 1
    have hcoord : ∀ N : ℕ, ((p : ℤ) ^ N ∣ m₁) ∧ ((p : ℤ) ^ N ∣ n₁) := by
      intro N
      obtain ⟨m', n', h'⟩ := hd.2.2.2.2.2.1 (N + 1)
      -- the element `p g_1 - (p - 1) g_{N+1}` of `Γ`
      set a : ℤ := p * m₁ - (p - 1) * m'
      set c : ℤ := p * n₁ - (p - 1) * n'
      have hx : (p : ℝ) * g 1 - (p - 1) * g (N + 1) = a + c * Real.sqrt 2 := by
        simp only [a, c, h1, h']; push_cast; ring
      have hk := key N
      rw [hx, h1] at hk
      -- compare the coordinates
      have hirr : Irrational (Real.sqrt 2) := irrational_sqrt_two
      have hb : (p : ℤ) ^ N * c = n₁ := by
        by_contra hne
        apply hirr
        refine ⟨((m₁ - (p : ℤ) ^ N * a : ℤ) : ℚ) / (((p : ℤ) ^ N * c - n₁ : ℤ) : ℚ), ?_⟩
        have hne' : (((p : ℤ) ^ N * c - n₁ : ℤ) : ℝ) ≠ 0 := by
          exact_mod_cast sub_ne_zero.mpr hne
        push_cast at hne' ⊢
        field_simp
        linear_combination -hk
      have ha : (p : ℤ) ^ N * a = m₁ := by
        have hb' : ((p : ℤ) ^ N * c : ℝ) = n₁ := by exact_mod_cast hb
        have : (((p : ℤ) ^ N * a : ℤ) : ℝ) = m₁ := by
          push_cast at hb' ⊢
          linear_combination hk - Real.sqrt 2 * hb'
        exact_mod_cast this
      exact ⟨⟨a, ha.symm⟩, ⟨c, hb.symm⟩⟩
    have hzero : ∀ z : ℤ, (∀ N : ℕ, (p : ℤ) ^ N ∣ z) → z = 0 := by
      intro z hz
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hz z.natAbs)
      rw [Int.natAbs_pow]
      simp only [Int.natAbs_natCast]
      exact Nat.lt_pow_self (by omega)
    have hm := hzero m₁ (fun N => (hcoord N).1)
    have hn := hzero n₁ (fun N => (hcoord N).2)
    have hg1 := hd.sqrt_three_lt_g_one
    rw [h1, hm, hn] at hg1
    have : 0 < Real.sqrt 3 := by positivity
    simp at hg1
    linarith
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, fun l hl hlt => ?_, (Nat.find_spec hex).2⟩
  by_contra hne
  exact Nat.find_min hex hlt ⟨hl, hne⟩

end Arithmetic

section Levels

/-- **The level `0` of the perfection tower is the field itself.** -/
theorem isPerfectionLevel_zero {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (p : ℕ)
    (E : IntermediateField k Ω) : IsPerfectionLevel p E 0 E := fun x => by simp

/-- **The levels of the perfection tower exist** in a field of characteristic `p`. The level `E^{1/p^j}` is the preimage of `E` under `x ↦ x^{p^j}`, which is a ring map. -/
theorem exists_isPerfectionLevel {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (p : ℕ)
    [ExpChar Ω p] (E : IntermediateField k Ω) (j : ℕ) : ∃ Ej, IsPerfectionLevel p E j Ej := by
  refine ⟨(E.toSubfield.comap (iterateFrobenius Ω p j)).toIntermediateField ?_, fun x => ?_⟩
  · intro x
    change iterateFrobenius Ω p j (algebraMap k Ω x) ∈ E
    rw [iterateFrobenius_def, ← map_pow]
    exact E.algebraMap_mem _
  · change iterateFrobenius Ω p j x ∈ E ↔ _
    rw [iterateFrobenius_def]

/-- **The levels of the perfection tower of a subfield of `k((x^ℝ))` exist** when `k` has the prime characteristic `p`. -/
theorem exists_isPerfectionLevel_hahn {k : Type u} [Field k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (E : IntermediateField k (HahnSeries ℝ k)) (j : ℕ) : ∃ Ej, IsPerfectionLevel p E j Ej := by
  have : CharP (HahnSeries ℝ k) p :=
    charP_of_injective_algebraMap (algebraMap k (HahnSeries ℝ k)).injective p
  have : ExpChar (HahnSeries ℝ k) p := ExpChar.prime hp
  exact exists_isPerfectionLevel p E j

end Levels

section EveryJ

/-- **The conditions on `g` in the admissible data** (note 44, Section 1; the conjuncts on `g` of `IsTestCaseData`). `g 0 = 0`, `g j ∈ Γ`, `g (j + 1) - g j ∈ (√3 / p ^ j, 2 √3 / p ^ j)`, and `g` has the limit `gInf`. -/
def IsAdmissibleGap (p : ℕ) (g : ℕ → ℝ) (gInf : ℝ) : Prop :=
  g 0 = 0 ∧ (∀ j, g j ∈ Gamma2) ∧
    (∀ j, Real.sqrt 3 / (p : ℝ) ^ j < g (j + 1) - g j ∧
      g (j + 1) - g j < 2 * Real.sqrt 3 / (p : ℝ) ^ j) ∧
    Tendsto g atTop (𝓝 gInf)

/-- **Admissible data have an admissible `g`.** -/
theorem IsTestCaseData.isAdmissibleGap {k : Type u} [Field k] {p : ℕ} {γ g b : ℕ → ℝ}
    {gInf β M : ℝ} {η s ζ ψ : HahnSeries ℝ k} (hd : IsTestCaseData p γ g b gInf β M η s ζ ψ) :
    IsAdmissibleGap p g gInf :=
  ⟨hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1⟩

/-- **`p^e Γ` is dense in `ℝ`.** Each open interval contains an element of `p^e Γ` other than a given point. -/
theorem exists_pow_mul_mem_Gamma2_mem_Ioo (p e : ℕ) (hp : 0 < p) {a b : ℝ} (hab : a < b)
    (x : ℝ) : ∃ y, a < y ∧ y < b ∧ y ≠ x ∧ ∃ z ∈ Gamma2, y = (p : ℝ) ^ e * z := by
  have hpe : (0 : ℝ) < (p : ℝ) ^ e := by positivity
  have hdense : Dense (AddSubgroup.closure {(p : ℝ) ^ e, (p : ℝ) ^ e * Real.sqrt 2} : Set ℝ) := by
    rw [dense_addSubgroupClosure_pair_iff]
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have : (p : ℝ) ^ e / ((p : ℝ) ^ e * Real.sqrt 2) = (Real.sqrt 2)⁻¹ := by
      field_simp
    rw [this]
    exact irrational_sqrt_two.inv
  have hmem : ∀ y ∈ (AddSubgroup.closure {(p : ℝ) ^ e, (p : ℝ) ^ e * Real.sqrt 2} : Set ℝ),
      ∃ z ∈ Gamma2, y = (p : ℝ) ^ e * z := by
    intro y hy
    obtain ⟨m, n, rfl⟩ := AddSubgroup.mem_closure_pair.1 hy
    exact ⟨m + n * Real.sqrt 2, ⟨m, n, rfl⟩, by simp only [zsmul_eq_mul]; ring⟩
  obtain ⟨y1, hy1, hy1i⟩ := hdense.exists_between hab
  by_cases h : y1 = x
  · obtain ⟨y2, hy2, hy2i⟩ := hdense.exists_between hy1i.1
    exact ⟨y2, hy2i.1, hy2i.2.trans hy1i.2, by rw [← h]; exact hy2i.2.ne, hmem y2 hy2⟩
  · exact ⟨y1, hy1i.1, hy1i.2, h, hmem y1 hy1⟩

/-- **`Γ` is stable under multiplication by natural numbers.** -/
theorem natCast_mul_mem_Gamma2 (n : ℕ) {x : ℝ} (hx : x ∈ Gamma2) : (n : ℝ) * x ∈ Gamma2 := by
  obtain ⟨a, b, rfl⟩ := hx
  exact ⟨n * a, n * b, by push_cast; ring⟩

/-- **The cancelling blocks** (note 50, proof of Proposition 5.3). For `p ≥ 2` put `g_l = c (1 - p^{-l})` with `c = p g_1 / (p - 1)`. Then `g_0 = 0`, `g_{l+1} - g_l = g_1 / p^l`, `p g_{l+1} = p g_1 + g_l`, and if `g_1 = p^{J-1} z` with `z ∈ Γ`, then `g_l ∈ Γ` for `l ≤ J`. -/
theorem cancelling_blocks {p : ℕ} (hp : 2 ≤ p) {J : ℕ} (hJ : 1 ≤ J) {z : ℝ} (hz : z ∈ Gamma2) :
    let g1 : ℝ := (p : ℝ) ^ (J - 1) * z
    let gc : ℕ → ℝ := fun l => p * g1 / (p - 1) * (1 - 1 / (p : ℝ) ^ l)
    gc 0 = 0 ∧ gc 1 = g1 ∧ (∀ l, gc (l + 1) - gc l = g1 / (p : ℝ) ^ l) ∧
      (∀ l, (p : ℝ) * gc (l + 1) = p * g1 + gc l) ∧ (∀ l, l ≤ J → gc l ∈ Gamma2) := by
  intro g1 gc
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp1 : (p : ℝ) - 1 ≠ 0 := by intro h; linarith
  refine ⟨by simp [gc], ?_, fun l => ?_, fun l => ?_, fun l hl => ?_⟩
  · simp only [gc, pow_one]
    field_simp
  · simp only [gc]
    rw [pow_succ]
    field_simp
    ring
  · simp only [gc]
    rw [pow_succ]
    field_simp
    ring
  · have hS : (∑ i ∈ Finset.range l, (p : ℝ) ^ i) * ((p : ℝ) - 1) = (p : ℝ) ^ l - 1 :=
      geom_sum_mul _ _
    have hJl : (p : ℝ) * (p : ℝ) ^ (J - 1) = (p : ℝ) ^ (J - l) * (p : ℝ) ^ l := by
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
    have hpl : (p : ℝ) ^ l ≠ 0 := pow_ne_zero _ hp0
    have heq : gc l = ((p ^ (J - l) * ∑ i ∈ Finset.range l, p ^ i : ℕ) : ℝ) * z := by
      push_cast
      simp only [gc, g1]
      calc (p : ℝ) * ((p : ℝ) ^ (J - 1) * z) / ((p : ℝ) - 1) * (1 - 1 / (p : ℝ) ^ l)
          = ((p : ℝ) * (p : ℝ) ^ (J - 1)) * z * ((p : ℝ) ^ l - 1) / (((p : ℝ) - 1) * (p : ℝ) ^ l) := by
            field_simp
        _ = (p : ℝ) ^ (J - l) * (p : ℝ) ^ l * z * ((∑ i ∈ Finset.range l, (p : ℝ) ^ i) *
              ((p : ℝ) - 1)) / (((p : ℝ) - 1) * (p : ℝ) ^ l) := by rw [hJl, hS]
        _ = (p : ℝ) ^ (J - l) * (∑ i ∈ Finset.range l, (p : ℝ) ^ i) * z := by
            field_simp
    rw [heq]
    exact natCast_mul_mem_Gamma2 _ hz

/-- **Proposition 5.3 of note 50, the part on `g`: every `J` occurs.** For `p ≥ 2` and `J ≥ 1` there is an admissible `g` (`IsAdmissibleGap`) whose first block that does not cancel is `J`. Choose `g_1 ∈ p^{J-1} Γ ∩ (√3, 2 √3)`, put `g_{l+1} = g_1 + g_l / p` for `l < J`, and choose the later `g_j` in `Γ` with `p g_{J+1} ≠ p g_1 + g_J`. The other data `γ`, `b`, `β`, `M` and `ψ` exist for each such `g` on paper (handbook Definition 6.6.1); that part is not in Lean. -/
theorem exists_admissibleGap_firstOpenBlock {p : ℕ} (hp : 2 ≤ p) {J : ℕ} (hJ : 1 ≤ J) :
    ∃ g gInf, IsAdmissibleGap p g gInf ∧ IsFirstOpenBlock p g J := by
  classical
  have hp0 : 0 < p := by omega
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpR : (0 : ℝ) < p := by positivity
  have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  -- the first value `g_1 ∈ p^{J-1} Γ ∩ (√3, 2 √3)`
  obtain ⟨g1, hg1a, hg1b, -, z, hz, hg1⟩ :=
    exists_pow_mul_mem_Gamma2_mem_Ioo p (J - 1) hp0 (a := Real.sqrt 3) (b := 2 * Real.sqrt 3)
      (by linarith) 0
  obtain ⟨hc0, hc1, hcinc, hccan, hcmem⟩ := cancelling_blocks hp hJ hz
  set gc : ℕ → ℝ := fun l => p * ((p : ℝ) ^ (J - 1) * z) / (p - 1) * (1 - 1 / (p : ℝ) ^ l)
    with hgc
  rw [← hg1] at hc1 hcinc hccan
  -- the later values, one at a time
  have hnext : ∀ (j : ℕ) (x avoid : ℝ), ∃ y, x + Real.sqrt 3 / (p : ℝ) ^ j < y ∧
      y < x + 2 * Real.sqrt 3 / (p : ℝ) ^ j ∧ y ≠ avoid ∧ y ∈ Gamma2 := by
    intro j x avoid
    have hpj : (0 : ℝ) < (p : ℝ) ^ j := by positivity
    have hlt : x + Real.sqrt 3 / (p : ℝ) ^ j < x + 2 * Real.sqrt 3 / (p : ℝ) ^ j := by
      have : Real.sqrt 3 / (p : ℝ) ^ j < 2 * Real.sqrt 3 / (p : ℝ) ^ j :=
        div_lt_div_of_pos_right (by linarith) hpj
      linarith
    obtain ⟨y, h1, h2, h3, z', hz', rfl⟩ := exists_pow_mul_mem_Gamma2_mem_Ioo p 0 hp0 hlt avoid
    exact ⟨_, h1, h2, h3, by simpa using hz'⟩
  choose nxt hnxt using hnext
  let h : ℕ → ℝ := fun n => Nat.rec (gc J)
    (fun n x => nxt (J + n) x (if n = 0 then g1 + gc J / p else 0)) n
  have hh0 : h 0 = gc J := rfl
  have hhs : ∀ n, h (n + 1) = nxt (J + n) (h n) (if n = 0 then g1 + gc J / p else 0) :=
    fun n => rfl
  let g : ℕ → ℝ := fun j => if j ≤ J then gc j else h (j - J)
  have hgle : ∀ j, j ≤ J → g j = gc j := fun j hj => by simp [g, hj]
  have hgge : ∀ n, g (J + n) = h n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [g, hh0]
    · have : ¬ J + n ≤ J := by omega
      simp only [g, this, ↓reduceIte]
      congr 1
      omega
  -- the increments
  have hinc : ∀ j, Real.sqrt 3 / (p : ℝ) ^ j < g (j + 1) - g j ∧
      g (j + 1) - g j < 2 * Real.sqrt 3 / (p : ℝ) ^ j := by
    intro j
    have hpj : (0 : ℝ) < (p : ℝ) ^ j := by positivity
    rcases lt_or_ge j J with hj | hj
    · rw [hgle j hj.le, hgle (j + 1) hj, hcinc j]
      exact ⟨div_lt_div_of_pos_right hg1a hpj, div_lt_div_of_pos_right hg1b hpj⟩
    · obtain ⟨n, rfl⟩ : ∃ n, j = J + n := ⟨j - J, by omega⟩
      rw [show J + n + 1 = J + (n + 1) by ring, hgge, hgge, hhs]
      obtain ⟨h1, h2, -, -⟩ := hnxt (J + n) (h n) (if n = 0 then g1 + gc J / p else 0)
      constructor <;> linarith
  have hmem : ∀ j, g j ∈ Gamma2 := by
    intro j
    rcases le_or_gt j J with hj | hj
    · rw [hgle j hj]; exact hcmem j hj
    · obtain ⟨n, rfl⟩ : ∃ n, j = J + (n + 1) := ⟨j - J - 1, by omega⟩
      rw [hgge, hhs]
      exact (hnxt _ _ _).2.2.2
  -- the limit
  have hmono : Monotone g := by
    refine monotone_nat_of_le_succ fun j => ?_
    have := (hinc j).1
    have : 0 ≤ Real.sqrt 3 / (p : ℝ) ^ j := by positivity
    linarith
  have hbdd : ∀ j, g j ≤ 4 * Real.sqrt 3 * (1 - 1 / 2 ^ j) := by
    intro j
    induction j with
    | zero => simp [hgle 0 (Nat.zero_le _), hc0]
    | succ j ih =>
      have h1 := (hinc j).2
      have h2 : 2 * Real.sqrt 3 / (p : ℝ) ^ j ≤ 2 * Real.sqrt 3 / 2 ^ j :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by norm_num) hp2 j)
      have e : 4 * Real.sqrt 3 * (1 - 1 / 2 ^ (j + 1)) =
          4 * Real.sqrt 3 * (1 - 1 / 2 ^ j) + 2 * Real.sqrt 3 / 2 ^ j := by
        rw [pow_succ]; field_simp; ring
      rw [e]
      linarith
  have hbdd' : BddAbove (Set.range g) := by
    refine ⟨4 * Real.sqrt 3, ?_⟩
    rintro _ ⟨j, rfl⟩
    have := hbdd j
    have : 0 ≤ 4 * Real.sqrt 3 * (1 / 2 ^ j) := by positivity
    nlinarith
  refine ⟨g, ⨆ j, g j, ⟨by rw [hgle 0 (Nat.zero_le _)]; exact hc0, hmem, hinc,
    tendsto_atTop_ciSup hmono hbdd'⟩, hJ, fun l hl hlJ => ?_, ?_⟩
  · rw [hgle (l + 1) hlJ, hgle l hlJ.le, hgle 1 hJ, hc1]
    exact hccan l
  · have hJ1 : g (J + 1) = nxt J (gc J) (g1 + gc J / p) := by
      rw [hgge 1]
      change h (0 + 1) = _
      rw [hhs 0]
      simp [hh0]
    rw [hJ1, hgle J le_rfl, hgle 1 hJ, hc1]
    intro heq
    apply (hnxt J (gc J) (g1 + gc J / p)).2.2.1
    apply mul_left_cancel₀ hpR.ne'
    rw [heq, mul_add, mul_div_assoc', mul_div_cancel_left₀ _ hpR.ne']

end EveryJ

/-- **Theorem 4.1 of note 50, the base `k(u, v, t)` for all admissible data.** Let the data be as in note 44, Section 1 (`IsTestCaseData`), with no condition on `g_1` and `g_2`. Let `J ≥ 1` be the first block with `p g_{J+1} ≠ p g_1 + g_J` (it exists by `exists_firstOpenBlock`), and let `a_J`, `V_J` and `N_J` be as in note 50, Section 1 (`testAJ`, `testVJ`, `testNJ`). Let `E' = k(u, v, t)`, `F = k(u, v, w, t)` and `E'_i = E'^{1/p^i}`. Then:

1. For `i < J`, `ν(w - c) < a_J` for each `c ∈ E'_i`, and the supremum of `ν(w - c)` over `c ∈ E'` is `a_J`. So `λ'_0 = ... = λ'_{J-1} = a_J`, not attained. Also `a_J ∉ ℚ Γ` (proved in `testAJ_not_mem_ratGamma`).
2. Some `c ∈ E'_J` has `ν(w - c) > a_J`, and `λ'_J ≥ min(V_J, N_J)` (fix F3 of 50a). On paper `c = c_J` is explicit (note 50, Theorem 4.1(2)).
3. `(E', w)` is a step of `F`, the level `J - 1` is dependent of degree `p` (letter `D`), and for `i ≤ J - 2` the level `i` has degree `p^e` with `2 ≤ e ≤ J - i` (letter `H`). So the perfection word begins with `H^{J-1} D`.
4. `w` is not in the completion of `E'`, and `w` is not a limit of a pseudo Cauchy sequence in `E'` of transcendental type. So `(E', w)` is not a witness of `D_3`.

For `J = 1` it gives `BaseChangeTestCase` (`baseChangeTestCase_of_allData`); the two are equivalent there, not literally the same (note 50, Section 7.1). It is weaker than Theorem 4.1: it has no explicit `c_J` and no monotonicity of the degrees. The conjuncts (3) use the identification of the Lean degree with the degree of handbook Lemma 6.1.2, as `BaseChangeTestCase` does. It is proved on paper (note 50, Theorem 4.1, checked in 50a; handbook Volume 10, Chapter 6). It is not proved in Lean. -/
def BaseChangeTestCaseAllData (p : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (γ g b : ℕ → ℝ) (gInf β M : ℝ)
    (η s ζ ψ : HahnSeries ℝ k) (J : ℕ),
    p.Prime → IsTestCaseData p γ g b gInf β M η s ζ ψ → 1 ≤ J →
    (∀ l, 1 ≤ l → l < J → (p : ℝ) * g (l + 1) = p * g 1 + g l) →
    (p : ℝ) * g (J + 1) ≠ p * g 1 + g J →
      -- (1) the constant distance `a_J` at the levels `0, ..., J - 1`, not attained
      (∀ i < J, ∀ Ei, IsPerfectionLevel p (testBase s ζ ψ) i Ei →
          ∀ c ∈ Ei, HahnSeries.addVal ℝ k (η ^ p - c) < (testAJ p g J : WithTop ℝ)) ∧
      (∀ r : ℝ, r < testAJ p g J →
          ∃ c ∈ testBase s ζ ψ, (r : WithTop ℝ) < HahnSeries.addVal ℝ k (η ^ p - c)) ∧
      testAJ p g J ∉ ratGamma ∧
      -- (2) the jump at the level `J`
      (∀ EJ, IsPerfectionLevel p (testBase s ζ ψ) J EJ →
          ∃ c ∈ EJ, (testAJ p g J : WithTop ℝ) < HahnSeries.addVal ℝ k (η ^ p - c)) ∧
      (∀ EJ, IsPerfectionLevel p (testBase s ζ ψ) J EJ →
          ∀ r : ℝ, r < min (testVJ p γ g J) (testNJ p g J) →
            ∃ c ∈ EJ, (r : WithTop ℝ) < HahnSeries.addVal ℝ k (η ^ p - c)) ∧
      -- (3) the perfection word begins with `H^(J-1) D`
      IsStep (hahnValuationSubring k) (testField p η s ζ ψ) (testBase s ζ ψ) (η ^ p) ∧
      (∀ EJ1, IsPerfectionLevel p (testBase s ζ ψ) (J - 1) EJ1 →
          IsDependentStep (hahnValuationSubring k) EJ1 (η ^ p) p) ∧
      (∀ i, i + 2 ≤ J → ∀ Ei, IsPerfectionLevel p (testBase s ζ ψ) i Ei →
          ∃ e, 2 ≤ e ∧ e ≤ J - i ∧ IsStepOfDegree (hahnValuationSubring k) Ei (η ^ p) (p ^ e)) ∧
      -- (4) not a witness of `D_3`
      (¬ IsInCompletion (hahnValuationSubring k) (testBase s ζ ψ) (η ^ p) ∧
        ∀ c : ℕ → HahnSeries ℝ k, IsPseudoCauchyIn (hahnValuationSubring k) (testBase s ζ ψ) c →
          IsPseudoLimit (hahnValuationSubring k) c (η ^ p) →
            ¬ IsOfTranscendentalType (hahnValuationSubring k) (testBase s ζ ψ) c)

/-- **Corollary 5.1 of note 50, all generators over `k(u, v, t)` for all admissible data.** In the setting of `BaseChangeTestCaseAllData`, let `w' ∈ F` with `F = E'(w')`. Then `(E', w')` is a step of `F`; for `J = 1` it has the letter `D` at level `0`, and for `J ≥ 2` the level `0` has degree `p^e` with `2 ≤ e ≤ J` (letter `H`); `w'` is not in the completion of `E'`, and `w'` is not a limit of a pseudo Cauchy sequence in `E'` of transcendental type. This is the corrected form of `BaseChangeTestCaseGenerators` of note 50, Section 7.2. It covers only generators (44a, Section 4, Fix 5). For `J = 1` it gives `BaseChangeTestCaseGenerators` (`baseChangeTestCaseGenerators_of_allData`). It is proved on paper (note 50, Corollary 5.1, checked in 50a; handbook Volume 10, Chapter 6). It is not proved in Lean. -/
def BaseChangeTestCaseAllDataGenerators (p : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (γ g b : ℕ → ℝ) (gInf β M : ℝ)
    (η s ζ ψ : HahnSeries ℝ k) (J : ℕ),
    p.Prime → IsTestCaseData p γ g b gInf β M η s ζ ψ → 1 ≤ J →
    (∀ l, 1 ≤ l → l < J → (p : ℝ) * g (l + 1) = p * g 1 + g l) →
    (p : ℝ) * g (J + 1) ≠ p * g 1 + g J →
      ∀ w' ∈ testField p η s ζ ψ,
        testField p η s ζ ψ = testBase s ζ ψ ⊔ IntermediateField.adjoin k {w'} →
        IsStep (hahnValuationSubring k) (testField p η s ζ ψ) (testBase s ζ ψ) w' ∧
          (J = 1 → IsDependentStep (hahnValuationSubring k) (testBase s ζ ψ) w' p) ∧
          (2 ≤ J → ∃ e, 2 ≤ e ∧ e ≤ J ∧
            IsStepOfDegree (hahnValuationSubring k) (testBase s ζ ψ) w' (p ^ e)) ∧
          ¬ IsInCompletion (hahnValuationSubring k) (testBase s ζ ψ) w' ∧
          ∀ c : ℕ → HahnSeries ℝ k, IsPseudoCauchyIn (hahnValuationSubring k) (testBase s ζ ψ) c →
            IsPseudoLimit (hahnValuationSubring k) c w' →
              ¬ IsOfTranscendentalType (hahnValuationSubring k) (testBase s ζ ψ) c

/-- **The case `J = 1` of note 50, Theorem 4.1, is note 44, Theorem 3.1** (note 50, Section 7.1, fix F3 of 50a). `BaseChangeTestCaseAllData` gives `BaseChangeTestCase`: under `(p + 1) g_1 ≠ p g_2` the first block that does not cancel is `J = 1`, `a_1 = testA1`, the level `0` is `E'`, and a level `E'_1` exists in `k((x^ℝ))`. -/
theorem baseChangeTestCase_of_allData {p : ℕ} (h : BaseChangeTestCaseAllData.{u} p) :
    BaseChangeTestCase.{u} p := by
  intro k _ _ _ γ g b gInf β M η s ζ ψ hp hd hg
  have hJ := (isFirstOpenBlock_one_iff p g).2 hg
  obtain ⟨h1, h1', h1r, h2, -, h3, h3D, -, h4⟩ :=
    h k γ g b gInf β M η s ζ ψ 1 hp hd hJ.1 hJ.2.1 hJ.2.2
  rw [testAJ_one] at h1 h1' h1r h2
  have hl0 := isPerfectionLevel_zero p (testBase s ζ ψ)
  obtain ⟨E1, hE1⟩ := exists_isPerfectionLevel_hahn hp (testBase s ζ ψ) 1
  refine ⟨⟨h1 0 one_pos _ hl0, h1', h1r⟩, ⟨h3, h3D _ hl0, ?_⟩, h4⟩
  obtain ⟨c, hc, hv⟩ := h2 E1 hE1
  exact ⟨c, by simpa using (hE1 c).1 hc, hv⟩

/-- **The case `J = 1` of note 50, Corollary 5.1, is note 44, Corollary 3.2** (note 50, Section 7.2). `BaseChangeTestCaseAllDataGenerators` gives `BaseChangeTestCaseGenerators`. -/
theorem baseChangeTestCaseGenerators_of_allData {p : ℕ}
    (h : BaseChangeTestCaseAllDataGenerators.{u} p) : BaseChangeTestCaseGenerators.{u} p := by
  intro k _ _ _ γ g b gInf β M η s ζ ψ hp hd hg w' hw' hF
  have hJ := (isFirstOpenBlock_one_iff p g).2 hg
  obtain ⟨h1, h2, -, h3, h4⟩ :=
    h k γ g b gInf β M η s ζ ψ 1 hp hd hJ.1 hJ.2.1 hJ.2.2 w' hw' hF
  exact ⟨h1, h2 rfl, h3, h4⟩

/-- **The extension of note 44, Theorem 3.1(1) to the excluded case is false** (note 50, Section 5.2), given `BaseChangeTestCaseAllData`. If `(p + 1) g_1 = p g_2` and `J` is the first block that does not cancel, then some `c ∈ E'` has `ν(w - c) > a_1`, because `λ'_0 = a_J > a_1`. -/
theorem exists_lt_addVal_of_allData_excluded {p : ℕ} (h : BaseChangeTestCaseAllData.{u} p)
    {k : Type u} [Field k] [IsAlgClosed k] [CharP k p] {γ g b : ℕ → ℝ} {gInf β M : ℝ}
    {η s ζ ψ : HahnSeries ℝ k} (hp : p.Prime) (hd : IsTestCaseData p γ g b gInf β M η s ζ ψ)
    (hex : ((p : ℝ) + 1) * g 1 = p * g 2) :
    ∃ c ∈ testBase s ζ ψ, (testA1 p g : WithTop ℝ) < HahnSeries.addVal ℝ k (η ^ p - c) := by
  obtain ⟨J, hJ⟩ := exists_firstOpenBlock hd hp.two_le
  have h2J := two_le_of_isFirstOpenBlock_excluded hJ hex
  obtain ⟨-, h1', -⟩ := h k γ g b gInf β M η s ζ ψ J hp hd hJ.1 hJ.2.1 hJ.2.2
  exact h1' _ (testA1_lt_testAJ hd hp.pos hex h2J)

section Forms

/-- **G6.1(c''), form (0) with `F' = F`** (note 50, Section 7.3; handbook Volume 10, Proposition 6.7.5(2)). Let `3 ≤ m`, and let `(E, t)` be a step of degree `p` of a pair `F` of `K3_m`. Then `F` itself has a step `(E', t')` with the letter `X` or `C` at level `0`. For `m = 4` this says that `F` is in `D_3` (`DThreeIffStepLetterXC`). It gives the forms (A), (B) and (0). It is open. -/
def CDoublePrimeZeroSameField (p m : ℕ) : Prop :=
  ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω]
    (W : ValuationSubring Ω) (F E : IntermediateField k Ω) (t : Ω),
    3 ≤ m → IsDegreePStep k p m W F E t →
      ∃ (E' : IntermediateField k Ω) (t' : Ω), IsStep W F E' t' ∧
        (IsTranscendentalStep W E' t' ∨ IsInCompletion W E' t')

/-- **A letter `X` or `C` at level `0` gives the conclusion of the form (A)** (note 50, Section 7.3). Take the level `j = 0`, where `E'_0 = E'`. -/
theorem cDoublePrimeA_of_levelZero {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {p : ℕ}
    {W : ValuationSubring Ω} {F E' : IntermediateField k Ω} {t' : Ω}
    (hs : IsStep W F E' t') (hl : IsTranscendentalStep W E' t' ∨ IsInCompletion W E' t') :
    ∃ (E'' : IntermediateField k Ω) (t'' : Ω), IsStep W F E'' t'' ∧
      ∃ (j : ℕ) (Ej : IntermediateField k Ω), IsPerfectionLevel p E'' j Ej ∧
        (IsIndependentStep W Ej t'' p ∨ IsTranscendentalStep W Ej t'' ∨ IsInCompletion W Ej t'') :=
  ⟨E', t', hs, 0, E', isPerfectionLevel_zero p E', Or.inr hl⟩

/-- **The form (0) with `F' = F` implies the form (A)** (note 50, Section 7.3). -/
theorem cDoublePrimeA_of_zeroSameField {p m : ℕ} (h : CDoublePrimeZeroSameField.{u} p m) :
    CDoublePrimeA.{u} p m := by
  intro k Ω _ _ _ _ _ _ W F E t hm hstep
  obtain ⟨E', t', hs, hl⟩ := h k Ω W F E t hm hstep
  exact cDoublePrimeA_of_levelZero hs hl

/-- **The form (0) with `F' = F` implies the form (0)** (note 50, Section 7.3). Take `F' = F`. -/
theorem cDoublePrimeZero_of_zeroSameField {p m : ℕ} (h : CDoublePrimeZeroSameField.{u} p m) :
    CDoublePrimeZero.{u} p m := by
  intro k Ω _ _ _ _ _ _ W F Fh E t hm hstep hFh
  obtain ⟨E', t', hs, hl⟩ := h k Ω W F E t hm hstep
  exact ⟨F, E', t', le_rfl, hFh.1, ⟨∅, by simp⟩, hs, hl⟩

/-- **No step has degree `0`.** A polynomial of degree `0` is constant, so it is not a witness. -/
theorem not_isStepOfDegree_zero {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
    {W : ValuationSubring Ω} {E : IntermediateField k Ω} {t : Ω} : ¬ IsStepOfDegree W E t 0 := by
  rintro ⟨c, Eh, -, -, -, ⟨P, hP, hw⟩, -⟩
  apply hw
  refine ⟨0, fun n _ => ?_⟩
  rw [Polynomial.eq_C_of_natDegree_eq_zero hP]
  simp only [Polynomial.aeval_C]

/-- **For `p` not prime there is no step of degree `p` over a field of characteristic `p`.** For `p ≠ 0` such a field does not exist, and for `p = 0` no step has degree `0`. -/
theorem not_isDegreePStep_of_not_prime {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {p m : ℕ}
    [CharP k p] (hp : ¬ p.Prime) {W : ValuationSubring Ω} {F E : IntermediateField k Ω} {t : Ω} :
    ¬ IsDegreePStep k p m W F E t := by
  intro hstep
  rcases CharP.char_is_prime_or_zero k p with h | h
  · exact hp h
  · subst h
    exact not_isStepOfDegree_zero hstep.2.2

/-- **The form (A) holds, vacuously, for `p` not prime** (note 50, Section 7.3). -/
theorem cDoublePrimeA_of_not_prime {p m : ℕ} (hp : ¬ p.Prime) : CDoublePrimeA.{u} p m := by
  intro k Ω _ _ _ _ _ _ W F E t _ hstep
  exact absurd hstep (not_isDegreePStep_of_not_prime hp)

/-- **The form (B) holds, vacuously, for `p` not prime** (note 50, Section 7.3). -/
theorem cDoublePrimeB_of_not_prime {p m : ℕ} (hp : ¬ p.Prime) : CDoublePrimeB.{u} p m :=
  cDoublePrimeB_of_A (cDoublePrimeA_of_not_prime hp)

/-- **The form (0) holds, vacuously, for `p` not prime** (note 50, Section 7.3). -/
theorem cDoublePrimeZero_of_not_prime {p m : ℕ} (hp : ¬ p.Prime) : CDoublePrimeZero.{u} p m := by
  intro k Ω _ _ _ _ _ _ W F Fh E t _ hstep _
  exact absurd hstep (not_isDegreePStep_of_not_prime hp)

end Forms

end Singularity.General.G6Defect
