/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7PairCriterion
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.Valuation.Basic

/-!
# Split fields and balanced pairs (Target T7)

This module is part of the work on Target T7 (issue #685), Level 7, box B7, case D. It formalizes the algebraic core of Section 11.41, "The root of each base element and split fields", and of Section 11.43, "Balanced pairs and all base steps", of Volume 9 of the handbook.

The field `N` has characteristic `p` and an additive valuation `v : AddValuation N (WithTop ℝ)`. The ring `ℤ[1/p]` is the subring `zInvP p` of `ℝ`. The distance `d_N(g) = dist(g, N^p)` is the supremum of the values `v (g - h ^ p)` for `h ∈ N`, and `IsDist v p g d` says that this supremum is `d`. A split field (Definition 11.41.3) is given by a `p`-basis `{z₁, z₂}` of `N` over `k`, the dual `k`-derivations `D₁` and `D₂`, and two numbers `r₁` and `r₂` with `d_N(g) = min (v (D₁ g) + r₁) (v (D₂ g) + r₂)` for each `g` that is not a `p`-th power.

## Main results

* `IsSplit.swap`, `IsWellSplit.swap` (Lemma 11.43.1, part 1): the order of the `p`-basis does not matter.
* `IsSplit.exists_pow_of_apply_eq_zero` (condition (K3)): over a perfect field `k`, an element with `D₁ g = D₂ g = 0` is a `p`-th power.
* `IsSplit.isDist_left`, `IsSplit.val_le_add_left`, `IsSplit.exists_apply_left_eq_one` (Exercise 3 of Section 11.41): `d_N(z₁) = r₁`, `v h ≤ v (D₁ h) + r₁`, and the bound is sharp, so `|D₁| = -r₁`.
* `IsWellSplit.normalForm_left`, `IsWellSplit.normalForm_right`, `IsWellSplit.normalForm_tie` (Theorem 11.41.6, the normal form): there are `g ≠ 0` and `h` such that `s' = g ^ p s - h ^ p` is `z₁ + b''`, `z₂ + b''` or `z₁ + κ q + b''` with `v b''` larger than the number of the kept element. They also give `d_N(s')`.
* `adjoin_pSubring_eq`, `root_pow_eq`, `adjoin_root_eq` (Theorem 11.41.6, last claim): `N^p(s) = N^p(s')`, `θ' = g θ - h` is a `p`-th root of `s'`, and `N(θ) = N(θ')`.
* `IsWellSplit.distSet_eq` (Theorem 11.41.6 and Theorem 11.43.3, part 3): if `N` is well split with numbers in `ℤ[1/p]`, then `D(N) = ℤ[1/p]`.
* `IsSplit.isCorrector_inv_iff`, `IsBalanced.isCorrector_inv` (Lemma 11.43.1, part 2, and Exercise 6 of Section 11.41): `z₂⁻¹` is a corrector if and only if `r₁ - r₂ = -2 v z₂`.
* `IsWellSplit.normalForm_tie_swap` (Lemma 11.43.1, part 3): the normal form with a tie for the order `(z₂, z₁)`.
* `IsBalanced` (Definition 11.43.2).
* `IsBalanced.normalForm_first`, `IsBalanced.normalForm_second`, `IsBalanced.val_root_second` (Theorem 11.43.3, parts 1 and 2): the normal form over a balanced field, and the value `r / (2p)` of the new root with the new number `r / p ∈ ℤ[1/p]`.
* `IsBalanced.distSet_eq` (Theorem 11.43.3, part 3): `D(N) = ℤ[1/p]` for a balanced field.
* `IsBalanced.of_isWellSplit_first`, `IsBalanced.of_isWellSplit_second` (Theorem 11.43.3, the balance of `N'`): if `N'` is well split by the new pair, as Theorem 11.41.6 says, then `N'` is balanced.
* `two_div_pow_mem_zInvP`, `two_div_pow_div` (Corollary 11.43.4, part 1): the numbers `2 / p ^ j`.
* `IsBaseChain`, `exists_isBaseChain`, `finrank_baseStep` (Corollary 11.43.4, part 4): each finite purely inseparable extension is reached by a chain of base steps of degree `p`.
* `IsSplit.mulRight`, `IsWellSplit.val_le_right`, `IsWellSplit.isBalanced_mulRight` (Proposition 11.43.7): `v z_b ≤ r`, and a balancing factor `y = c ^ p` gives the balanced pair `(z₀, y z_b)` with `(0, 2r - 2 v z_b)`.
* `IsBalanced.isDist_pow_mul`, `IsBalanced.isBalanced_pow_mul_iff` (Exercise 6 of Section 11.43).
* `val_add_of_le_of_lt`, `val_root_of_le_of_lt` (Exercise 3 of Section 11.43): `v (z_b + b'') = v z_b`, and the value of the new root is `v z_b / p`.

## What is not proved

The handbook works in the Hahn field `H = k((x^ℚ))` and with the complete field `𝔽_c`. This module does not use them. So:

* `IsWellSplit` has the conditions `Γ_N = ℤ[1/p]` and residue field `k` of Definition 11.41.3, part 2. It does not have the conditions `𝔽_c ⊆ N ⊆ H` and `π(z_i) ≥ r_i`, and `IsCorrector` does not have the condition `π(q) ≥ r₁`. The distance `π` to all powers of `𝔽_c` and Lemma 11.41.5 rest on Section 6.10.
* The claims that the new field `N'` is split or well split (Theorem 11.41.1, Corollary 11.41.2, Proposition 11.41.4, parts 2 and 3, and the end of Theorem 11.41.6) rest on Corollary 6.19.9 and on completions. They are not proved. The theorems `IsBalanced.of_isWellSplit_first` and `IsBalanced.of_isWellSplit_second` take the split of `N'` as a hypothesis, and they prove only the arithmetic of the balance.
* Corollaries 11.41.7, 11.41.8 and 11.41.11, Propositions 11.41.9 and 11.41.10, Corollaries 11.43.5 and 11.43.6, the Examples, Problem 11.43.11 and the exercises about `𝔽_c`, `L₀` and Hahn series (Exercises 1, 2, 4 and 5 of Section 11.41 and Exercises 1, 2, 4 and 5 of Section 11.43) are not formalized. Exercise 2 of Section 11.43 is covered only in the general form `IsSplit.isCorrector_inv_iff`.

## References

* Volume 9 of the handbook, Sections 11.41 and 11.43.
* [Mat] H. Matsumura, Commutative ring theory, Section 26, for `p`-bases.
-/

open Module

namespace Singularity

namespace T7SplitFields

open Singularity.Algebra

/-! ### The ring `ℤ[1/p]` -/

/-- The ring `ℤ[1/p]` as a subring of `ℝ`. It has the reals `x` with `x p ^ n ∈ ℤ` for some `n`. -/
def zInvP (p : ℕ) : Subring ℝ where
  carrier := {x | ∃ n : ℕ, ∃ m : ℤ, x * (p : ℝ) ^ n = m}
  mul_mem' := by
    rintro x y ⟨a, m, hm⟩ ⟨b, n, hn⟩
    exact ⟨a + b, m * n, by rw [pow_add, Int.cast_mul, ← hm, ← hn]; ring⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := by
    rintro x y ⟨a, m, hm⟩ ⟨b, n, hn⟩
    refine ⟨a + b, m * (p : ℤ) ^ b + n * (p : ℤ) ^ a, ?_⟩
    push_cast
    rw [← hm, ← hn, pow_add]
    ring
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro x ⟨a, m, hm⟩
    exact ⟨a, -m, by rw [Int.cast_neg, ← hm]; ring⟩

theorem mem_zInvP {p : ℕ} {x : ℝ} : x ∈ zInvP p ↔ ∃ n : ℕ, ∃ m : ℤ, x * (p : ℝ) ^ n = m :=
  Iff.rfl

/-- If `x ∈ ℤ[1/p]`, then `x / p ∈ ℤ[1/p]`. -/
theorem div_mem_zInvP {p : ℕ} (hp : p ≠ 0) {x : ℝ} (hx : x ∈ zInvP p) : x / p ∈ zInvP p := by
  obtain ⟨n, m, hm⟩ := hx
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  refine ⟨n + 1, m, ?_⟩
  rw [← hm]
  field_simp
  ring

/-- **Corollary 11.43.4, part 1, the numbers** (Volume 9 of the handbook). The number `2 / p ^ j` is in `ℤ[1/p]` and is not negative. -/
theorem two_div_pow_mem_zInvP {p : ℕ} (hp : p ≠ 0) (j : ℕ) :
    2 / (p : ℝ) ^ j ∈ zInvP p ∧ 0 ≤ 2 / (p : ℝ) ^ j := by
  have hp' : (p : ℝ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp)
  refine ⟨⟨j, 2, by rw [div_mul_cancel₀ _ hp']; norm_num⟩, by positivity⟩

/-- **Corollary 11.43.4, part 1, the steps** (Volume 9 of the handbook). A step of the second kind divides the number `2 / p ^ j` by `p`, and the value of the second element of the pair is half the number. -/
theorem two_div_pow_div {p : ℕ} (hp : p ≠ 0) (j : ℕ) :
    2 / (p : ℝ) ^ j / p = 2 / (p : ℝ) ^ (j + 1) ∧ 2 / (p : ℝ) ^ j / 2 = 1 / (p : ℝ) ^ j := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  constructor
  · rw [pow_succ, div_div]
  · field_simp

/-! ### Values in `WithTop ℝ` -/

section Values

variable {K : Type*} [Field K]

theorem exists_val_eq_coe (v : AddValuation K (WithTop ℝ)) {x : K} (hx : x ≠ 0) :
    ∃ a : ℝ, v x = a := by
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff v).mpr hx)
  exact ⟨a, ha.symm⟩

theorem val_pow_coe (v : AddValuation K (WithTop ℝ)) {x : K} {a : ℝ} (hx : v x = a) (n : ℕ) :
    v (x ^ n) = ((n * a : ℝ) : WithTop ℝ) := by
  rw [AddValuation.map_pow, hx, ← WithTop.coe_nsmul, nsmul_eq_mul]

theorem ne_zero_of_val_eq_coe (v : AddValuation K (WithTop ℝ)) {x : K} {a : ℝ} (hx : v x = a) :
    x ≠ 0 := by
  rintro rfl
  rw [AddValuation.map_zero] at hx
  exact WithTop.top_ne_coe hx

theorem val_inv_coe (v : AddValuation K (WithTop ℝ)) {x : K} {a : ℝ} (hx : v x = a) :
    v x⁻¹ = ((-a : ℝ) : WithTop ℝ) := by
  have hx0 := ne_zero_of_val_eq_coe v hx
  obtain ⟨b, hb⟩ := exists_val_eq_coe v (inv_ne_zero hx0)
  have h := v.map_mul x⁻¹ x
  rw [inv_mul_cancel₀ hx0, AddValuation.map_one, hb, hx, ← WithTop.coe_add] at h
  have : b + a = 0 := by exact_mod_cast h.symm
  rw [hb]
  norm_cast
  linarith

theorem coe_lt_add_coe {x : WithTop ℝ} (hx : 0 < x) (r : ℝ) : (r : WithTop ℝ) < x + r := by
  induction x with
  | top => simp
  | coe a =>
    have : (0 : ℝ) < a := by exact_mod_cast hx
    rw [← WithTop.coe_add, WithTop.coe_lt_coe]
    linarith

theorem eq_coe_sub_of_add_coe_eq {x : WithTop ℝ} {a b : ℝ} (h : x + a = b) :
    x = ((b - a : ℝ) : WithTop ℝ) := by
  induction x with
  | top => simp at h
  | coe c =>
    have : c + a = b := by exact_mod_cast h
    rw [← this, add_sub_cancel_right]

/-- If `v (x - 1) > 0`, then `v x = 0`. -/
theorem val_eq_zero_of_pos_sub_one (v : AddValuation K (WithTop ℝ)) {x : K} (hx : 0 < v (x - 1)) :
    v x = 0 := by
  have h : v (1 + (x - 1)) = v 1 := v.map_add_eq_of_lt_left (by rwa [AddValuation.map_one])
  rwa [add_sub_cancel, AddValuation.map_one] at h

/-- The value of a `p`-th root. If `w (θ ^ p) = β`, then `w θ = β / p`. -/
theorem val_root_eq {p : ℕ} (hp : p ≠ 0) (w : AddValuation K (WithTop ℝ)) {θ : K} {β : ℝ}
    (h : w (θ ^ p) = β) : w θ = ((β / p : ℝ) : WithTop ℝ) := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hθ : θ ≠ 0 := by
    rintro rfl
    rw [zero_pow hp] at h
    exact ne_zero_of_val_eq_coe w h rfl
  obtain ⟨a, ha⟩ := exists_val_eq_coe w hθ
  rw [val_pow_coe w ha] at h
  have : (p : ℝ) * a = β := by exact_mod_cast h
  rw [ha, ← this]
  congr 1
  field_simp

end Values

/-! ### Distances -/

section Distance

variable {N : Type*} [Field N]

/-- The distance `d_N(g) = dist(g, N^p)` is `d`: the number `d` is the supremum of the values `v (g - h ^ p)` for `h ∈ N` (Volume 9 of the handbook, Section 11.41). -/
def IsDist (v : AddValuation N (WithTop ℝ)) (p : ℕ) (g : N) (d : WithTop ℝ) : Prop :=
  IsLUB (Set.range fun h : N => v (g - h ^ p)) d

/-- The set `D(N)` of the distances `d_N(g)` for the elements `g` that are not `p`-th powers. -/
def distSet (v : AddValuation N (WithTop ℝ)) (p : ℕ) : Set (WithTop ℝ) :=
  {d | ∃ g : N, (∀ h : N, h ^ p ≠ g) ∧ IsDist v p g d}

variable {v : AddValuation N (WithTop ℝ)} {p : ℕ}

theorem IsDist.unique {g : N} {d d' : WithTop ℝ} (h : IsDist v p g d) (h' : IsDist v p g d') :
    d = d' :=
  IsLUB.unique h h'

/-- The distance of `g` is at least `v g`. Take `h = 0`. -/
theorem IsDist.val_le {g : N} {d : WithTop ℝ} (h : IsDist v p g d) (hp : p ≠ 0) : v g ≤ d :=
  h.1 ⟨0, by simp [zero_pow hp]⟩

end Distance

/-! ### Derivations in characteristic `p` -/

section Derivations

variable {k N : Type*} [Field k] [Field N] [Algebra k N] {p : ℕ} [CharP N p]

theorem apply_pow_eq_zero (D : Derivation k N N) (g : N) : D (g ^ p) = 0 :=
  derivation_map_pSubring D (pow_mem_pSubring g)

theorem apply_pow_mul (D : Derivation k N N) (g x : N) : D (g ^ p * x) = g ^ p * D x := by
  rw [D.leibniz, apply_pow_eq_zero, smul_zero, add_zero, smul_eq_mul]

theorem apply_algebraMap_mul (D : Derivation k N N) (c : k) (x : N) :
    D (algebraMap k N c * x) = algebraMap k N c * D x := by
  rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def]

/-- An element with a derivative other than `0` is not a `p`-th power. -/
theorem ne_pow_of_apply_ne_zero (D : Derivation k N N) {g : N} (hg : D g ≠ 0) (h : N) :
    h ^ p ≠ g := by
  rintro rfl
  exact hg (apply_pow_eq_zero D h)

end Derivations

/-! ### Split fields -/

section Split

variable {k N : Type*} [Field k] [Field N] [Algebra k N] [DecidableEq N] {p : ℕ}

/-- **Definition 11.41.3, part 1** (Volume 9 of the handbook). The field `N` is *split* by `(z₁, z₂)` with `(r₁, r₂)`: the set `{z₁, z₂}` is a `p`-basis of `N` over `k`, the `k`-derivations `D₁` and `D₂` are dual to it, and `d_N(g) = min (v (D₁ g) + r₁) (v (D₂ g) + r₂)` for each `g` that is not a `p`-th power. -/
structure IsSplit (k : Type*) [Field k] [Algebra k N] (p : ℕ) (v : AddValuation N (WithTop ℝ))
    (z₁ z₂ : N) (D₁ D₂ : Derivation k N N) (r₁ r₂ : ℝ) : Prop where
  isPBasis : IsPBasis k p {z₁, z₂}
  apply_left_left : D₁ z₁ = 1
  apply_left_right : D₁ z₂ = 0
  apply_right_left : D₂ z₁ = 0
  apply_right_right : D₂ z₂ = 1
  isDist : ∀ g : N, (∀ h : N, h ^ p ≠ g) →
    IsDist v p g (min (v (D₁ g) + (r₁ : WithTop ℝ)) (v (D₂ g) + (r₂ : WithTop ℝ)))

variable {v : AddValuation N (WithTop ℝ)} {z₁ z₂ : N} {D₁ D₂ : Derivation k N N} {r₁ r₂ : ℝ}

/-- **Lemma 11.43.1, part 1** (Volume 9 of the handbook). If `N` is split by `(z₁, z₂)` with `(r₁, r₂)`, then `N` is split by `(z₂, z₁)` with `(r₂, r₁)`. -/
theorem IsSplit.swap (hs : IsSplit k p v z₁ z₂ D₁ D₂ r₁ r₂) : IsSplit k p v z₂ z₁ D₂ D₁ r₂ r₁ where
  isPBasis := by rw [Finset.pair_comm]; exact hs.isPBasis
  apply_left_left := hs.apply_right_right
  apply_left_right := hs.apply_right_left
  apply_right_left := hs.apply_left_right
  apply_right_right := hs.apply_left_left
  isDist g hg := by rw [min_comm]; exact hs.isDist g hg

theorem isSplit_comm :
    IsSplit k p v z₁ z₂ D₁ D₂ r₁ r₂ ↔ IsSplit k p v z₂ z₁ D₂ D₁ r₂ r₁ :=
  ⟨IsSplit.swap, IsSplit.swap⟩

theorem IsSplit.ne (hs : IsSplit k p v z₁ z₂ D₁ D₂ r₁ r₂) : z₁ ≠ z₂ := by
  intro h
  have := hs.apply_left_right
  rw [← h, hs.apply_left_left] at this
  exact one_ne_zero this

theorem IsSplit.right_ne_zero (hs : IsSplit k p v z₁ z₂ D₁ D₂ r₁ r₂) : z₂ ≠ 0 := by
  intro h
  have := hs.apply_right_right
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- If `σ` has `c < v (D₁ σ) + r₁` and `c < v (D₂ σ) + r₂`, then some `h` has `c < v (σ - h ^ p)`. This is the choice of `h` in the proof of Theorem 11.41.6. The element `h` comes from a supremum. -/
theorem IsSplit.exists_lt_val_sub_pow (hs : IsSplit k p v z₁ z₂ D₁ D₂ r₁ r₂) {σ : N}
    {c : WithTop ℝ} (h₁ : c < v (D₁ σ) + r₁) (h₂ : c < v (D₂ σ) + r₂) :
    ∃ h : N, c < v (σ - h ^ p) := by
  by_cases hσ : ∃ h : N, h ^ p = σ
  · obtain ⟨h, rfl⟩ := hσ
    exact ⟨h, by rw [sub_self, AddValuation.map_zero]; exact lt_of_lt_of_le h₁ le_top⟩
  · push Not at hσ
    obtain ⟨_, ⟨h, rfl⟩, hlt⟩ := (lt_isLUB_iff (hs.isDist σ hσ)).mp (lt_min h₁ h₂)
    exact ⟨h, hlt⟩

section CharP

variable [CharP N p]

/-- If `v (D₁ x) = 0` and `r₁ ≤ v (D₂ x) + r₂`, then `d_N(x) = r₁`. -/
theorem IsSplit.isDist_of_val_eq_zero (hs : IsSplit k p v z₁ z₂ D₁ D₂ r₁ r₂) {x : N}
    (h₁ : v (D₁ x) = 0) (h₂ : (r₁ : WithTop ℝ) ≤ v (D₂ x) + r₂) : IsDist v p x r₁ := by
  have hD : D₁ x ≠ 0 := by
    intro h
    rw [h, AddValuation.map_zero] at h₁
    simp at h₁
  have := hs.isDist x (ne_pow_of_apply_ne_zero D₁ hD)
  rwa [h₁, zero_add, min_eq_left h₂] at this

/-- **Exercise 3 of Section 11.41, first claim** (Volume 9 of the handbook). If `N` is split by `(z₁, z₂)` with `(r₁, r₂)`, then `d_N(z₁) = r₁`. -/
theorem IsSplit.isDist_left (hs : IsSplit k p v z₁ z₂ D₁ D₂ r₁ r₂) : IsDist v p z₁ r₁ :=
  hs.isDist_of_val_eq_zero (by rw [hs.apply_left_left, AddValuation.map_one])
    (by rw [hs.apply_right_left, AddValuation.map_zero, WithTop.top_add]; exact le_top)

/-- **Exercise 3 of Section 11.41, first claim** (Volume 9 of the handbook), for `z₂`: `d_N(z₂) = r₂`. -/
theorem IsSplit.isDist_right (hs : IsSplit k p v z₁ z₂ D₁ D₂ r₁ r₂) : IsDist v p z₂ r₂ :=
  hs.swap.isDist_left

/-- **Exercise 3 of Section 11.41, second claim** (Volume 9 of the handbook). If `N` is split by `(z₁, z₂)` with `(r₁, r₂)`, then `v h ≤ v (D₁ h) + r₁` for each `h ∈ N`. -/
theorem IsSplit.val_le_add_left (hs : IsSplit k p v z₁ z₂ D₁ D₂ r₁ r₂) (hp : p ≠ 0) (g : N) :
    v g ≤ v (D₁ g) + r₁ := by
  by_cases hg : ∃ h : N, h ^ p = g
  · obtain ⟨h, rfl⟩ := hg
    rw [apply_pow_eq_zero, AddValuation.map_zero, WithTop.top_add]
    exact le_top
  · push Not at hg
    exact ((hs.isDist g hg).val_le hp).trans (min_le_left _ _)

/-- **Exercise 3 of Section 11.41, second claim** (Volume 9 of the handbook), for `D₂`. -/
theorem IsSplit.val_le_add_right (hs : IsSplit k p v z₁ z₂ D₁ D₂ r₁ r₂) (hp : p ≠ 0) (g : N) :
    v g ≤ v (D₂ g) + r₂ :=
  hs.swap.val_le_add_left hp g

/-- **Exercise 3 of Section 11.41, third claim** (Volume 9 of the handbook). The bound `v h ≤ v (D₁ h) + r₁` is sharp: for each `c < r₁` there is `h` with `D₁ h = 1` and `v h > c`. With `IsSplit.val_le_add_left` this says `|D₁| = -r₁`. -/
theorem IsSplit.exists_apply_left_eq_one (hs : IsSplit k p v z₁ z₂ D₁ D₂ r₁ r₂) {c : ℝ}
    (hc : c < r₁) : ∃ h : N, D₁ h = 1 ∧ (c : WithTop ℝ) < v h := by
  obtain ⟨_, ⟨h, rfl⟩, hlt⟩ := (lt_isLUB_iff hs.isDist_left).mp (WithTop.coe_lt_coe.mpr hc)
  exact ⟨z₁ - h ^ p, by rw [map_sub, apply_pow_eq_zero, sub_zero, hs.apply_left_left], hlt⟩

/-- The value of `z₁` is at most `r₁`. -/
theorem IsSplit.val_le_left (hs : IsSplit k p v z₁ z₂ D₁ D₂ r₁ r₂) (hp : p ≠ 0) :
    v z₁ ≤ r₁ :=
  hs.isDist_left.val_le hp

/-- **Exercise 6 of Section 11.43, first claim** (Volume 9 of the handbook), for a split field. For `e ≠ 0` the distance of `e ^ p z₂` is `v (e ^ p) + r₂`. -/
theorem IsSplit.isDist_pow_mul_right (hs : IsSplit k p v z₁ z₂ D₁ D₂ r₁ r₂) {e : N} (he : e ≠ 0) :
    IsDist v p (e ^ p * z₂) (v (e ^ p) + r₂) := by
  have h₂ : D₂ (e ^ p * z₂) = e ^ p := by rw [apply_pow_mul, hs.apply_right_right, mul_one]
  have h₁ : D₁ (e ^ p * z₂) = 0 := by rw [apply_pow_mul, hs.apply_left_right, mul_zero]
  have := hs.isDist _ (ne_pow_of_apply_ne_zero D₂ (by rw [h₂]; exact pow_ne_zero _ he))
  rwa [h₁, h₂, AddValuation.map_zero, WithTop.top_add, min_eq_right le_top] at this

variable [hp : Fact p.Prime]

/-- The coordinate of `dg` at `b₀` in the basis `(db)_{b ∈ B}` is `D g`, for the derivation `D` dual to `b₀`. -/
theorem coord_D_eq {B : Finset N} (hB : IsPBasis k p B) (b₀ : B) (D : Derivation k N N)
    (h₀ : D b₀ = 1) (h₁ : ∀ b ∈ B, b ≠ (b₀ : N) → D b = 0) (g : N) :
    (T7PairCriterion.dBasis hB).coord b₀ (KaehlerDifferential.D k N g) = D g := by
  have h : ((T7PairCriterion.dBasis hB).coord b₀).compDer (KaehlerDifferential.D k N) = D := by
    refine derivation_ext_pBasis hB fun b hb => ?_
    change (T7PairCriterion.dBasis hB).coord b₀ (KaehlerDifferential.D k N b) = D b
    rw [← T7PairCriterion.dBasis_apply hB ⟨b, hb⟩, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs with h
    · have hb₀ : b = (b₀ : N) := congrArg Subtype.val h
      rw [hb₀, h₀]
    · rw [h₁ b hb fun e => h (Subtype.ext e)]
  rw [← h]
  rfl

/-- **Condition (K3)** (Volume 9 of the handbook, Section 11.41). If `D₁ g = D₂ g = 0`, then `g ∈ k N^p`. -/
theorem IsSplit.mem_pSubring_of_apply_eq_zero (hs : IsSplit k p v z₁ z₂ D₁ D₂ r₁ r₂) {g : N}
    (h₁ : D₁ g = 0) (h₂ : D₂ g = 0) : g ∈ pSubring (K := N) k p := by
  rw [← T7PairCriterion.D_eq_zero_iff hs.isPBasis, ← (T7PairCriterion.dBasis hs.isPBasis).forall_coord_eq_zero_iff]
  rintro ⟨b, hb⟩
  rcases Finset.mem_insert.mp hb with h | h
  · have e : (⟨b, hb⟩ : ({z₁, z₂} : Finset N)) = ⟨z₁, by simp⟩ := Subtype.ext h
    rw [e, coord_D_eq hs.isPBasis _ D₁ hs.apply_left_left ?_, h₁]
    intro c hc hc₁
    rcases Finset.mem_insert.mp hc with h' | h'
    · exact absurd h' hc₁
    · rw [Finset.mem_singleton.mp h', hs.apply_left_right]
  · have e : (⟨b, hb⟩ : ({z₁, z₂} : Finset N)) = ⟨z₂, by simp⟩ :=
      Subtype.ext (Finset.mem_singleton.mp h)
    rw [e, coord_D_eq hs.isPBasis _ D₂ hs.apply_right_right ?_, h₂]
    intro c hc hc₂
    rcases Finset.mem_insert.mp hc with h' | h'
    · rw [h', hs.apply_right_left]
    · exact absurd (Finset.mem_singleton.mp h') hc₂

/-- **Condition (K3)** (Volume 9 of the handbook, Section 11.41), over a perfect field `k`. If `D₁ g = D₂ g = 0`, then `g` is a `p`-th power. -/
theorem IsSplit.exists_pow_of_apply_eq_zero [CharP k p] [PerfectRing k p]
    (hs : IsSplit k p v z₁ z₂ D₁ D₂ r₁ r₂) {g : N} (h₁ : D₁ g = 0) (h₂ : D₂ g = 0) :
    ∃ c : N, c ^ p = g :=
  (T7PairCriterion.mem_pSubring_iff_exists_pow (k := k) g).mp
    (hs.mem_pSubring_of_apply_eq_zero h₁ h₂)

/-- A factor `y = c ^ p` in the second element. If `N` is split by `(z₁, z₂)` with `(r₁, r₂)` and `c ≠ 0` with `v (c ^ p) = t`, then `N` is split by `(z₁, c ^ p z₂)` with `(r₁, r₂ + t)`, with the derivations `D₁` and `(c ^ p)⁻¹ D₂`. This is the first step of the proof of Proposition 11.43.7, part 2. -/
theorem IsSplit.mulRight (hs : IsSplit k p v z₁ z₂ D₁ D₂ r₁ r₂) {c : N} (hc : c ≠ 0) {t : ℝ}
    (ht : v (c ^ p) = t) :
    IsSplit k p v z₁ (c ^ p * z₂) D₁ ((c ^ p)⁻¹ • D₂) r₁ (r₂ + t) where
  isPBasis := by
    have hne : z₁ ≠ c ^ p * z₂ := by
      intro h
      have := hs.apply_left_left
      rw [h, apply_pow_mul, hs.apply_left_right, mul_zero] at this
      exact zero_ne_one this
    refine isPBasis_of_adjoin_eq_top ?_ ?_
    · rw [eq_top_iff]
      intro x _
      have hx : x ∈ Algebra.adjoin (pSubring (K := N) k p) (({z₁, z₂} : Finset N) : Set N) := by
        have := hs.isPBasis.2 (Submodule.mem_top (x := x))
        rwa [span_pMonomial_eq] at this
      rw [← adjoin_toSubalgebra_pSubring] at hx
      refine (IntermediateField.adjoin_le_iff.mpr ?_) hx
      intro y hy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hy
      rcases hy with h | h
      · rw [h]
        exact IntermediateField.subset_adjoin _ _ (by simp)
      · rw [h]
        have hmem : (c⁻¹) ^ p * (c ^ p * z₂) ∈ IntermediateField.adjoin (pSubring (K := N) k p)
            (({z₁, c ^ p * z₂} : Finset N) : Set N) :=
          mul_mem (IntermediateField.algebraMap_mem _
            (⟨c⁻¹ ^ p, pow_mem_pSubring _⟩ : pSubring (K := N) k p))
            (IntermediateField.subset_adjoin _ _ (by simp))
        rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc, one_pow, one_mul] at hmem
    · have : NeZero p := ⟨hp.out.ne_zero⟩
      rw [finrank_kaehler_eq_card hs.isPBasis, Finset.card_pair hs.ne, Finset.card_pair hne]
  apply_left_left := hs.apply_left_left
  apply_left_right := by rw [apply_pow_mul, hs.apply_left_right, mul_zero]
  apply_right_left := by rw [Derivation.smul_apply, hs.apply_right_left, smul_zero]
  apply_right_right := by
    rw [Derivation.smul_apply, apply_pow_mul, hs.apply_right_right, mul_one, smul_eq_mul,
      inv_mul_cancel₀ (pow_ne_zero _ hc)]
  isDist g hg := by
    have e : v (((c ^ p)⁻¹ • D₂) g) + ((r₂ + t : ℝ) : WithTop ℝ) = v (D₂ g) + r₂ := by
      rw [Derivation.smul_apply, smul_eq_mul, v.map_mul, val_inv_coe v ht]
      generalize v (D₂ g) = x
      induction x with
      | top => simp
      | coe a =>
        norm_cast
        ring
    rw [e]
    exact hs.isDist g hg

end CharP

end Split

/-! ### Well split fields and the normal form -/

section WellSplit

variable {k N : Type*} [Field k] [Field N] [Algebra k N] [DecidableEq N] {p : ℕ}

/-- **Definition 11.41.3, part 2** (Volume 9 of the handbook), at the level of this module. The field `N` is *well split* by `(z₁, z₂)` with `(r₁, r₂)` if it is split by them, its value group is `ℤ[1/p]`, the valuation is trivial on `k`, and the residue field is `k`. The conditions `𝔽_c ⊆ N ⊆ H` and `π(z_i) ≥ r_i` of the handbook are not part of this definition. -/
structure IsWellSplit (k : Type*) [Field k] [Algebra k N] (p : ℕ) (v : AddValuation N (WithTop ℝ))
    (z₁ z₂ : N) (D₁ D₂ : Derivation k N N) (r₁ r₂ : ℝ) : Prop
    extends IsSplit k p v z₁ z₂ D₁ D₂ r₁ r₂ where
  mem_zInvP_iff : ∀ x : ℝ, x ∈ zInvP p ↔ ∃ a : N, a ≠ 0 ∧ v a = x
  val_algebraMap : ∀ c : k, c ≠ 0 → v (algebraMap k N c) = 0
  exists_residue : ∀ a : N, v a = 0 → ∃ c : k, 0 < v (a - algebraMap k N c)

/-- **Definition 11.41.3, part 3** (Volume 9 of the handbook), at the level of this module. The element `q` is a *corrector* for `(D₁, D₂)` with `(r₁, r₂)` if `D₁ q = 0` and `v (D₂ q) = r₁ - r₂`. The condition `π(q) ≥ r₁` of the handbook is not part of this definition. -/
def IsCorrector (v : AddValuation N (WithTop ℝ)) (D₁ D₂ : Derivation k N N) (r₁ r₂ : ℝ) (q : N) :
    Prop :=
  D₁ q = 0 ∧ v (D₂ q) = ((r₁ - r₂ : ℝ) : WithTop ℝ)

variable {v : AddValuation N (WithTop ℝ)} {z₁ z₂ : N} {D₁ D₂ : Derivation k N N} {r₁ r₂ : ℝ}

/-- **Lemma 11.43.1, part 1** (Volume 9 of the handbook), for well split fields. -/
theorem IsWellSplit.swap (hs : IsWellSplit k p v z₁ z₂ D₁ D₂ r₁ r₂) :
    IsWellSplit k p v z₂ z₁ D₂ D₁ r₂ r₁ :=
  { hs.toIsSplit.swap with
    mem_zInvP_iff := hs.mem_zInvP_iff
    val_algebraMap := hs.val_algebraMap
    exists_residue := hs.exists_residue }

theorem isWellSplit_comm :
    IsWellSplit k p v z₁ z₂ D₁ D₂ r₁ r₂ ↔ IsWellSplit k p v z₂ z₁ D₂ D₁ r₂ r₁ :=
  ⟨IsWellSplit.swap, IsWellSplit.swap⟩

variable [hp : Fact p.Prime] [CharP N p]

/-- **Proposition 11.43.7, part 1** (Volume 9 of the handbook). If `N` is split by `(z₁, z₂)` with `(r₁, r₂)`, then `v z₂ ≤ r₂`. The handbook uses `π`; here `d_N(z₂) = r₂` and `v z₂ ≤ d_N(z₂)` suffice. -/
theorem IsWellSplit.val_le_right (hs : IsWellSplit k p v z₁ z₂ D₁ D₂ r₁ r₂) : v z₂ ≤ r₂ :=
  hs.toIsSplit.isDist_right.val_le hp.out.ne_zero

variable [CharP k p] [PerfectRing k p]

omit [CharP N p] in
/-- The choice of `g` in the proof of Theorem 11.41.6, part 1. For `A ≠ 0` there is `g ≠ 0` such that `g ^ p A` has the value `0` and the residue `1`. It uses the value group `ℤ[1/p]`, the residue field `k` and the perfect field `k`. -/
theorem IsWellSplit.exists_val_mul_sub_one_pos (hs : IsWellSplit k p v z₁ z₂ D₁ D₂ r₁ r₂) {A : N}
    (hA : A ≠ 0) : ∃ g : N, g ≠ 0 ∧ 0 < v (g ^ p * A - 1) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  obtain ⟨a, ha⟩ := exists_val_eq_coe v hA
  have haZ : a ∈ zInvP p := (hs.mem_zInvP_iff a).mpr ⟨A, hA, ha⟩
  obtain ⟨g₀, hg₀, hvg₀⟩ :=
    (hs.mem_zInvP_iff (-a / p)).mp (div_mem_zInvP hp.out.ne_zero (neg_mem haZ))
  have h0 : v (g₀ ^ p * A) = 0 := by
    rw [v.map_mul, val_pow_coe v hvg₀, ha, ← WithTop.coe_add, ← WithTop.coe_zero]
    congr 1
    field_simp
    ring
  obtain ⟨l, hl⟩ := hs.exists_residue _ h0
  have hl0 : l ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, h0] at hl
    exact lt_irrefl _ hl
  obtain ⟨μ, hμ⟩ := surjective_frobenius k p l⁻¹
  rw [frobenius_def] at hμ
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.out.ne_zero] at hμ
    exact inv_ne_zero hl0 hμ.symm
  refine ⟨algebraMap k N μ * g₀, mul_ne_zero ((map_ne_zero _).mpr hμ0) hg₀, ?_⟩
  have hL : algebraMap k N l ≠ 0 := (map_ne_zero _).mpr hl0
  have key : (algebraMap k N μ * g₀) ^ p * A - 1 =
      algebraMap k N l⁻¹ * (g₀ ^ p * A - algebraMap k N l) := by
    rw [mul_pow, ← map_pow (algebraMap k N) μ p, hμ, map_inv₀, mul_sub, inv_mul_cancel₀ hL,
      mul_assoc]
  rw [key, v.map_mul, hs.val_algebraMap _ (inv_ne_zero hl0), zero_add]
  exact hl

/-- **Theorem 11.41.6, part 1, the normal form** (Volume 9 of the handbook). Let `N` be well split by `(z₁, z₂)` with `(r₁, r₂)`, and let `v (D₁ s) + r₁ < v (D₂ s) + r₂` (no tie, first kind). Then there are `g ≠ 0` and `h` such that `s' = g ^ p s - h ^ p = z₁ + b''` with `v b'' > r₁`. Also `v (D₁ s') = 0`, `r₁ < v (D₂ s') + r₂`, and `d_N(s') = r₁`. -/
theorem IsWellSplit.normalForm_left (hs : IsWellSplit k p v z₁ z₂ D₁ D₂ r₁ r₂) {s : N}
    (hlt : v (D₁ s) + r₁ < v (D₂ s) + r₂) :
    ∃ g h : N, g ≠ 0 ∧ (r₁ : WithTop ℝ) < v (g ^ p * s - h ^ p - z₁) ∧
      v (D₁ (g ^ p * s - h ^ p)) = 0 ∧ (r₁ : WithTop ℝ) < v (D₂ (g ^ p * s - h ^ p)) + r₂ ∧
      IsDist v p (g ^ p * s - h ^ p) r₁ := by
  have hA : D₁ s ≠ 0 := by
    intro h
    rw [h, AddValuation.map_zero, WithTop.top_add] at hlt
    exact not_top_lt hlt
  obtain ⟨g, hg0, hg⟩ := hs.exists_val_mul_sub_one_pos hA
  have hg1 : v (g ^ p * D₁ s) = 0 := val_eq_zero_of_pos_sub_one v hg
  have hgp : v (g ^ p) ≠ ⊤ := (AddValuation.ne_top_iff v).mpr (pow_ne_zero _ hg0)
  have hB : (r₁ : WithTop ℝ) < v (g ^ p * D₂ s) + r₂ := by
    calc (r₁ : WithTop ℝ) = v (g ^ p * D₁ s) + r₁ := by rw [hg1, zero_add]
      _ = v (g ^ p) + (v (D₁ s) + r₁) := by rw [v.map_mul, add_assoc]
      _ < v (g ^ p) + (v (D₂ s) + r₂) := WithTop.add_lt_add_left hgp hlt
      _ = v (g ^ p * D₂ s) + r₂ := by rw [v.map_mul, add_assoc]
  obtain ⟨h, hh⟩ := hs.toIsSplit.exists_lt_val_sub_pow (σ := g ^ p * s - z₁)
    (c := (r₁ : WithTop ℝ))
    (by rw [map_sub, apply_pow_mul, hs.apply_left_left]; exact coe_lt_add_coe hg r₁)
    (by rw [map_sub, apply_pow_mul, hs.apply_right_left, sub_zero]; exact hB)
  have e₁ : D₁ (g ^ p * s - h ^ p) = g ^ p * D₁ s := by
    rw [map_sub, apply_pow_mul, apply_pow_eq_zero, sub_zero]
  have e₂ : D₂ (g ^ p * s - h ^ p) = g ^ p * D₂ s := by
    rw [map_sub, apply_pow_mul, apply_pow_eq_zero, sub_zero]
  refine ⟨g, h, hg0, by rwa [sub_right_comm], by rw [e₁, hg1], by rw [e₂]; exact hB, ?_⟩
  exact hs.toIsSplit.isDist_of_val_eq_zero (by rw [e₁, hg1]) (by rw [e₂]; exact hB.le)

/-- **Theorem 11.41.6, part 2, the normal form** (Volume 9 of the handbook). If `v (D₂ s) + r₂ < v (D₁ s) + r₁` (no tie, second kind), then there are `g ≠ 0` and `h` such that `s' = g ^ p s - h ^ p = z₂ + b''` with `v b'' > r₂`, and `d_N(s') = r₂`. -/
theorem IsWellSplit.normalForm_right (hs : IsWellSplit k p v z₁ z₂ D₁ D₂ r₁ r₂) {s : N}
    (hlt : v (D₂ s) + r₂ < v (D₁ s) + r₁) :
    ∃ g h : N, g ≠ 0 ∧ (r₂ : WithTop ℝ) < v (g ^ p * s - h ^ p - z₂) ∧
      v (D₂ (g ^ p * s - h ^ p)) = 0 ∧ (r₂ : WithTop ℝ) < v (D₁ (g ^ p * s - h ^ p)) + r₁ ∧
      IsDist v p (g ^ p * s - h ^ p) r₂ :=
  hs.swap.normalForm_left hlt

/-- **Theorem 11.41.6, part 3, the normal form** (Volume 9 of the handbook). Let `N` be well split by `(z₁, z₂)` with `(r₁, r₂)`, let `s` not be a `p`-th power, let `v (D₁ s) + r₁ = v (D₂ s) + r₂` (a tie), and let `q` be a corrector. Then there are `g ≠ 0`, `h` and `κ ∈ k`, `κ ≠ 0`, such that `s' = g ^ p s - h ^ p = z₁ + κ q + b''` with `v b'' > r₁`. Also `v (D₁ s') = 0`, `v (D₂ s') = r₁ - r₂`, and `d_N(s') = r₁`. -/
theorem IsWellSplit.normalForm_tie (hs : IsWellSplit k p v z₁ z₂ D₁ D₂ r₁ r₂) {s q : N}
    (hs0 : ∀ h : N, h ^ p ≠ s) (hq : IsCorrector v D₁ D₂ r₁ r₂ q)
    (htie : v (D₁ s) + r₁ = v (D₂ s) + r₂) :
    ∃ g h : N, ∃ κ : k, g ≠ 0 ∧ κ ≠ 0 ∧
      (r₁ : WithTop ℝ) < v (g ^ p * s - h ^ p - z₁ - algebraMap k N κ * q) ∧
      v (D₁ (g ^ p * s - h ^ p)) = 0 ∧
      v (D₂ (g ^ p * s - h ^ p)) = ((r₁ - r₂ : ℝ) : WithTop ℝ) ∧
      IsDist v p (g ^ p * s - h ^ p) r₁ := by
  have hA : D₁ s ≠ 0 := by
    intro hA
    have hB : D₂ s = 0 := by
      rw [hA, AddValuation.map_zero, WithTop.top_add, eq_comm, WithTop.add_eq_top] at htie
      rcases htie with h | h
      · exact (AddValuation.top_iff v).mp h
      · exact absurd h WithTop.coe_ne_top
    obtain ⟨c, hc⟩ := hs.toIsSplit.exists_pow_of_apply_eq_zero hA hB
    exact hs0 c hc
  obtain ⟨g, hg0, hg⟩ := hs.exists_val_mul_sub_one_pos hA
  have hg1 : v (g ^ p * D₁ s) = 0 := val_eq_zero_of_pos_sub_one v hg
  have hgB' : v (g ^ p * D₂ s) + r₂ = r₁ := by
    rw [v.map_mul, add_assoc, ← htie, ← add_assoc, ← v.map_mul, hg1, zero_add]
  have hgB : v (g ^ p * D₂ s) = ((r₁ - r₂ : ℝ) : WithTop ℝ) := eq_coe_sub_of_add_coe_eq hgB'
  obtain ⟨hq₁, hq₂⟩ := hq
  have hDq : D₂ q ≠ 0 := ne_zero_of_val_eq_coe v hq₂
  set u := g ^ p * D₂ s / D₂ q with hu
  have hu0 : v u = 0 := by
    have h1 : v (u * D₂ q) = v (g ^ p * D₂ s) := by rw [hu, div_mul_cancel₀ _ hDq]
    rw [v.map_mul, hq₂, hgB] at h1
    rw [eq_coe_sub_of_add_coe_eq h1, sub_self, WithTop.coe_zero]
  obtain ⟨κ, hκ⟩ := hs.exists_residue u hu0
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, hu0] at hκ
    exact lt_irrefl _ hκ
  have hc₁ : (r₁ : WithTop ℝ) < v (D₁ (g ^ p * s - z₁ - algebraMap k N κ * q)) + r₁ := by
    rw [D₁.map_sub, D₁.map_sub, apply_pow_mul, apply_algebraMap_mul, hq₁, mul_zero, sub_zero,
      hs.apply_left_left]
    exact coe_lt_add_coe hg r₁
  have hc₂ : (r₁ : WithTop ℝ) < v (D₂ (g ^ p * s - z₁ - algebraMap k N κ * q)) + r₂ := by
    have e : D₂ (g ^ p * s - z₁ - algebraMap k N κ * q) = (u - algebraMap k N κ) * D₂ q := by
      rw [D₂.map_sub, D₂.map_sub, apply_pow_mul, apply_algebraMap_mul, hs.apply_right_left, sub_zero,
        sub_mul, hu, div_mul_cancel₀ _ hDq]
    rw [e, v.map_mul, hq₂, add_assoc, ← WithTop.coe_add, sub_add_cancel]
    exact coe_lt_add_coe hκ r₁
  obtain ⟨h, hh⟩ := hs.toIsSplit.exists_lt_val_sub_pow hc₁ hc₂
  have e₁ : D₁ (g ^ p * s - h ^ p) = g ^ p * D₁ s := by
    rw [map_sub, apply_pow_mul, apply_pow_eq_zero, sub_zero]
  have e₂ : D₂ (g ^ p * s - h ^ p) = g ^ p * D₂ s := by
    rw [map_sub, apply_pow_mul, apply_pow_eq_zero, sub_zero]
  have e : g ^ p * s - h ^ p - z₁ - algebraMap k N κ * q =
      g ^ p * s - z₁ - algebraMap k N κ * q - h ^ p := by ring
  refine ⟨g, h, κ, hg0, hκ0, by rwa [e], by rw [e₁, hg1], by rw [e₂, hgB], ?_⟩
  refine hs.toIsSplit.isDist_of_val_eq_zero (by rw [e₁, hg1]) ?_
  rw [e₂, hgB, ← WithTop.coe_add, sub_add_cancel]

/-- **Lemma 11.43.1, part 3** (Volume 9 of the handbook). The normal form with a tie for the order `(z₂, z₁)`. If `q` is a corrector for `(D₂, D₁)` with `(r₂, r₁)`, then there are `g ≠ 0`, `h` and `κ ≠ 0` with `s' = g ^ p s - h ^ p = z₂ + κ q + b''` and `v b'' > r₂`. -/
theorem IsWellSplit.normalForm_tie_swap (hs : IsWellSplit k p v z₁ z₂ D₁ D₂ r₁ r₂) {s q : N}
    (hs0 : ∀ h : N, h ^ p ≠ s) (hq : IsCorrector v D₂ D₁ r₂ r₁ q)
    (htie : v (D₁ s) + r₁ = v (D₂ s) + r₂) :
    ∃ g h : N, ∃ κ : k, g ≠ 0 ∧ κ ≠ 0 ∧
      (r₂ : WithTop ℝ) < v (g ^ p * s - h ^ p - z₂ - algebraMap k N κ * q) ∧
      v (D₂ (g ^ p * s - h ^ p)) = 0 ∧
      v (D₁ (g ^ p * s - h ^ p)) = ((r₂ - r₁ : ℝ) : WithTop ℝ) ∧
      IsDist v p (g ^ p * s - h ^ p) r₂ :=
  hs.swap.normalForm_tie hs0 hq htie.symm

/-- **The distances of a well split field** (Volume 9 of the handbook, Theorem 11.41.6, last claim, and Theorem 11.43.3, part 3). If `N` is well split with numbers `r₁, r₂ ∈ ℤ[1/p]`, then `D(N) = ℤ[1/p]`. -/
theorem IsWellSplit.distSet_eq (hs : IsWellSplit k p v z₁ z₂ D₁ D₂ r₁ r₂) (hr₁ : r₁ ∈ zInvP p)
    (hr₂ : r₂ ∈ zInvP p) :
    distSet v p = (fun x : ℝ => (x : WithTop ℝ)) '' (zInvP p : Set ℝ) := by
  ext d
  constructor
  · rintro ⟨g, hg, hd⟩
    rw [hd.unique (hs.isDist g hg)]
    have term : ∀ (D : Derivation k N N) (r : ℝ), r ∈ zInvP p → D g ≠ 0 →
        ∃ a ∈ zInvP p, v (D g) + r = (a : WithTop ℝ) := by
      intro D r hr hD
      obtain ⟨b, hb⟩ := exists_val_eq_coe v hD
      exact ⟨b + r, add_mem ((hs.mem_zInvP_iff b).mpr ⟨_, hD, hb⟩) hr, by rw [hb, WithTop.coe_add]⟩
    by_cases h₁ : D₁ g = 0
    · have h₂ : D₂ g ≠ 0 := fun h₂ => by
        obtain ⟨c, hc⟩ := hs.toIsSplit.exists_pow_of_apply_eq_zero h₁ h₂
        exact hg c hc
      obtain ⟨a, ha, he⟩ := term D₂ r₂ hr₂ h₂
      refine ⟨a, ha, ?_⟩
      dsimp only
      rw [h₁, AddValuation.map_zero, WithTop.top_add, he, min_eq_right le_top]
    · obtain ⟨a, ha, he⟩ := term D₁ r₁ hr₁ h₁
      by_cases h₂ : D₂ g = 0
      · refine ⟨a, ha, ?_⟩
        dsimp only
        rw [h₂, AddValuation.map_zero, WithTop.top_add, he, min_eq_left le_top]
      · obtain ⟨b, hb, hf⟩ := term D₂ r₂ hr₂ h₂
        refine ⟨min a b, ?_, ?_⟩
        · rcases min_choice a b with h | h <;> rw [h] <;> assumption
        · dsimp only
          rw [he, hf, WithTop.coe_min]
  · rintro ⟨x, hx, rfl⟩
    have hp0 := hp.out.ne_zero
    have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
    obtain ⟨e, he, hve⟩ :=
      (hs.mem_zInvP_iff ((x - r₂) / p)).mp (div_mem_zInvP hp0 (sub_mem hx hr₂))
    refine ⟨e ^ p * z₂, ne_pow_of_apply_ne_zero D₂ ?_, ?_⟩
    · rw [apply_pow_mul, hs.apply_right_right, mul_one]
      exact pow_ne_zero _ he
    · convert hs.toIsSplit.isDist_pow_mul_right he using 1
      rw [val_pow_coe v hve, ← WithTop.coe_add]
      congr 1
      rw [mul_comm, div_mul_cancel₀ _ hp', sub_add_cancel]

end WellSplit

/-! ### Correctors -/

section Corrector

variable {k N : Type*} [Field k] [Field N] [Algebra k N] [DecidableEq N] {p : ℕ}
  {v : AddValuation N (WithTop ℝ)} {z₁ z₂ : N} {D₁ D₂ : Derivation k N N} {r₁ r₂ : ℝ}

/-- **Lemma 11.43.1, part 2, and Exercise 6 of Section 11.41** (Volume 9 of the handbook). If `N` is split by `(z₁, z₂)` with `(r₁, r₂)` and `v z₂ = β`, then `z₂⁻¹` is a corrector if and only if `r₁ - r₂ = -2 β`. The condition `π(z₂⁻¹) ≥ r₁` is not part of `IsCorrector`. -/
theorem IsSplit.isCorrector_inv_iff (hs : IsSplit k p v z₁ z₂ D₁ D₂ r₁ r₂) {β : ℝ}
    (hz : v z₂ = β) : IsCorrector v D₁ D₂ r₁ r₂ z₂⁻¹ ↔ r₁ - r₂ = -2 * β := by
  have e₁ : D₁ z₂⁻¹ = 0 := by rw [Derivation.leibniz_inv, hs.apply_left_right, smul_zero]
  have e₂ : v (D₂ z₂⁻¹) = ((-2 * β : ℝ) : WithTop ℝ) := by
    rw [Derivation.leibniz_inv, hs.apply_right_right, smul_eq_mul, mul_one, AddValuation.map_neg,
      val_pow_coe v (val_inv_coe v hz)]
    congr 1
    push_cast
    ring
  unfold IsCorrector
  rw [e₂]
  constructor
  · rintro ⟨-, h⟩
    exact_mod_cast h.symm
  · intro h
    exact ⟨e₁, by rw [h]⟩

end Corrector

/-! ### Balanced pairs -/

section Balanced

variable {k N : Type*} [Field k] [Field N] [Algebra k N] [DecidableEq N] {p : ℕ}

/-- **Definition 11.43.2** (Volume 9 of the handbook). The field `N` is *balanced* by `(z₀, z_b)` with `(0, r)` if it is well split by them, `r ∈ ℤ[1/p]`, `r ≥ 0`, and `v z_b = r / 2`. -/
structure IsBalanced (k : Type*) [Field k] [Algebra k N] (p : ℕ) (v : AddValuation N (WithTop ℝ))
    (z₀ zb : N) (D₀ Db : Derivation k N N) (r : ℝ) : Prop
    extends IsWellSplit k p v z₀ zb D₀ Db 0 r where
  mem_zInvP : r ∈ zInvP p
  nonneg : 0 ≤ r
  val_eq : v zb = ((r / 2 : ℝ) : WithTop ℝ)

variable {v : AddValuation N (WithTop ℝ)} {z₀ zb : N} {D₀ Db : Derivation k N N} {r : ℝ}

/-- **Definition 11.43.2, the corrector** (Volume 9 of the handbook). If `N` is balanced by `(z₀, z_b)` with `(0, r)`, then `z_b⁻¹` is a corrector: `D₀ z_b⁻¹ = 0` and `v (D_b z_b⁻¹) = -r`. -/
theorem IsBalanced.isCorrector_inv (hb : IsBalanced k p v z₀ zb D₀ Db r) :
    IsCorrector v D₀ Db 0 r zb⁻¹ :=
  (hb.toIsWellSplit.toIsSplit.isCorrector_inv_iff hb.val_eq).mpr (by ring)

/-- **Exercise 3 of Section 11.43** (Volume 9 of the handbook). If `v z = β ≤ r < v b`, then `v (z + b) = β`. In the proof of Theorem 11.43.3, part 2, this is used with `β = r / 2`, and `r / 2 ≤ r` needs `r ≥ 0`. -/
theorem val_add_of_le_of_lt {K : Type*} [Field K] (w : AddValuation K (WithTop ℝ)) {z b : K}
    {β r : ℝ} (hz : w z = β) (hβ : β ≤ r) (hb : (r : WithTop ℝ) < w b) : w (z + b) = β := by
  rw [← hz]
  refine w.map_add_eq_of_lt_left ?_
  rw [hz]
  exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr hβ) hb

/-- **Exercise 3 of Section 11.43** (Volume 9 of the handbook), the value of the root. If `v z_b = β ≤ r`, `v b'' > r` and `θ' ^ p = z_b + b''`, then `v θ' = β / p`. -/
theorem val_root_of_le_of_lt {K : Type*} [Field K] (w : AddValuation K (WithTop ℝ)) (hp : p ≠ 0)
    {z b θ : K} {β r : ℝ} (hz : w z = β) (hβ : β ≤ r) (hb : (r : WithTop ℝ) < w b)
    (hθ : θ ^ p = z + b) : w θ = ((β / p : ℝ) : WithTop ℝ) :=
  val_root_eq hp w (by rw [hθ]; exact val_add_of_le_of_lt w hz hβ hb)

/-- **Theorem 11.43.3, part 1, the balance of `N'`** (Volume 9 of the handbook). In part 1 the second element `z_b` and the number `r` do not change. So if `N' ⊇ N` is well split by `(θ', z_b)` with `(0, r)`, as Theorem 11.41.6 says, and the valuation `w` of `N'` extends `v`, then `N'` is balanced by `(θ', z_b)` with `(0, r)`. The split of `N'` rests on Section 6.19, so it is a hypothesis here. -/
theorem IsBalanced.of_isWellSplit_first (hb : IsBalanced k p v z₀ zb D₀ Db r) {N' : Type*}
    [Field N'] [DecidableEq N'] [Algebra N N'] [Algebra k N'] (w : AddValuation N' (WithTop ℝ))
    (hw : ∀ a : N, w (algebraMap N N' a) = v a) {θ' : N'} {D₀' Db' : Derivation k N' N'}
    (hs' : IsWellSplit k p w θ' (algebraMap N N' zb) D₀' Db' 0 r) :
    IsBalanced k p w θ' (algebraMap N N' zb) D₀' Db' r :=
  { hs' with
    mem_zInvP := hb.mem_zInvP
    nonneg := hb.nonneg
    val_eq := by rw [hw, hb.val_eq] }

variable [hp : Fact p.Prime]

/-- **Theorem 11.43.3, part 2, the new root** (Volume 9 of the handbook). Let `N` be balanced with `(0, r)`, let `v s' = r / 2` as in `IsBalanced.normalForm_second`, and let `θ'` be a `p`-th root of `s'` in an extension `E` with a valuation `w` that extends `v`. Then `w θ' = (r / p) / 2`, `r / p ∈ ℤ[1/p]` and `r / p ≥ 0`. So the new pair `(z₀, θ')` with `(0, r / p)` has the balance condition. -/
theorem IsBalanced.val_root_second (hb : IsBalanced k p v z₀ zb D₀ Db r) {E : Type*} [Field E]
    [Algebra N E] (w : AddValuation E (WithTop ℝ)) (hw : ∀ a : N, w (algebraMap N E a) = v a)
    {s' : N} (hs' : v s' = ((r / 2 : ℝ) : WithTop ℝ)) {θ : E} (hθ : θ ^ p = algebraMap N E s') :
    w θ = ((r / p / 2 : ℝ) : WithTop ℝ) ∧ r / p ∈ zInvP p ∧ 0 ≤ r / p := by
  refine ⟨?_, div_mem_zInvP hp.out.ne_zero hb.mem_zInvP, div_nonneg hb.nonneg (Nat.cast_nonneg p)⟩
  rw [val_root_eq hp.out.ne_zero w (by rw [hθ, hw, hs'])]
  congr 1
  ring

/-- **Theorem 11.43.3, part 2, the balance of `N'`** (Volume 9 of the handbook). If `N' ⊇ N` is well split by `(z₀, θ')` with `(0, r / p)`, as Theorem 11.41.6 and Lemma 11.43.1 say, the valuation `w` of `N'` extends `v`, and `θ' ^ p = s'` with `v s' = r / 2`, then `N'` is balanced by `(z₀, θ')` with `(0, r / p)`. The split of `N'` rests on Section 6.19, so it is a hypothesis here. -/
theorem IsBalanced.of_isWellSplit_second (hb : IsBalanced k p v z₀ zb D₀ Db r) {N' : Type*}
    [Field N'] [DecidableEq N'] [Algebra N N'] [Algebra k N'] (w : AddValuation N' (WithTop ℝ))
    (hw : ∀ a : N, w (algebraMap N N' a) = v a) {s' : N}
    (hv : v s' = ((r / 2 : ℝ) : WithTop ℝ)) {θ' : N'} (hθ : θ' ^ p = algebraMap N N' s')
    {D₀' Db' : Derivation k N' N'}
    (hs' : IsWellSplit k p w (algebraMap N N' z₀) θ' D₀' Db' 0 (r / p)) :
    IsBalanced k p w (algebraMap N N' z₀) θ' D₀' Db' (r / p) :=
  have h := hb.val_root_second w hw hv hθ
  { hs' with
    mem_zInvP := h.2.1
    nonneg := h.2.2
    val_eq := h.1 }

variable [CharP N p] [CharP k p] [PerfectRing k p]

/-- **Theorem 11.43.3, part 1** (Volume 9 of the handbook). Let `N` be balanced by `(z₀, z_b)` with `(0, r)`, let `s` not be a `p`-th power, and let `v (D₀ s) ≤ v (D_b s) + r` (first kind or a tie). Then there are `g ≠ 0`, `h` and `κ ∈ k` such that `s' = g ^ p s - h ^ p = z₀ + κ z_b⁻¹ + b''` with `v b'' > 0`. Here `κ = 0` if and only if there is no tie. Also `v (D₀ s') = 0` and `d_N(s') = 0`. -/
theorem IsBalanced.normalForm_first (hb : IsBalanced k p v z₀ zb D₀ Db r) {s : N}
    (hs0 : ∀ h : N, h ^ p ≠ s) (hle : v (D₀ s) ≤ v (Db s) + r) :
    ∃ g h : N, ∃ κ : k, g ≠ 0 ∧ (κ = 0 ↔ v (D₀ s) < v (Db s) + r) ∧
      0 < v (g ^ p * s - h ^ p - z₀ - algebraMap k N κ * zb⁻¹) ∧
      v (D₀ (g ^ p * s - h ^ p)) = 0 ∧ IsDist v p (g ^ p * s - h ^ p) 0 := by
  have h0 : ∀ x : WithTop ℝ, x + ((0 : ℝ) : WithTop ℝ) = x := fun x => by
    rw [WithTop.coe_zero, add_zero]
  rcases hle.lt_or_eq with hlt | heq
  · obtain ⟨g, h, hg, h1, h2, -, h4⟩ := hb.toIsWellSplit.normalForm_left (s := s) (by rwa [h0])
    refine ⟨g, h, 0, hg, iff_of_true rfl hlt, ?_, h2, ?_⟩
    · rwa [map_zero, zero_mul, sub_zero, ← WithTop.coe_zero]
    · rwa [WithTop.coe_zero] at h4
  · obtain ⟨g, h, κ, hg, hκ, h1, h2, -, h4⟩ :=
      hb.toIsWellSplit.normalForm_tie hs0 hb.isCorrector_inv (by rw [h0, heq])
    refine ⟨g, h, κ, hg, iff_of_false hκ (by rw [heq]; exact lt_irrefl _), ?_, h2, ?_⟩
    · rwa [WithTop.coe_zero] at h1
    · rwa [WithTop.coe_zero] at h4

/-- **Theorem 11.43.3, part 2** (Volume 9 of the handbook). Let `N` be balanced by `(z₀, z_b)` with `(0, r)` and let `v (D_b s) + r < v (D₀ s)` (second kind). Then there are `g ≠ 0` and `h` such that `s' = g ^ p s - h ^ p = z_b + b''` with `v b'' > r`. Also `v s' = r / 2`, `v (D_b s') = 0`, and `d_N(s') = r`. -/
theorem IsBalanced.normalForm_second (hb : IsBalanced k p v z₀ zb D₀ Db r) {s : N}
    (hlt : v (Db s) + r < v (D₀ s)) :
    ∃ g h : N, g ≠ 0 ∧ (r : WithTop ℝ) < v (g ^ p * s - h ^ p - zb) ∧
      v (g ^ p * s - h ^ p) = ((r / 2 : ℝ) : WithTop ℝ) ∧ v (Db (g ^ p * s - h ^ p)) = 0 ∧
      IsDist v p (g ^ p * s - h ^ p) r := by
  obtain ⟨g, h, hg, h1, h2, -, h4⟩ := hb.toIsWellSplit.normalForm_right (s := s)
    (by rwa [WithTop.coe_zero, add_zero])
  refine ⟨g, h, hg, h1, ?_, h2, h4⟩
  have e : zb + (g ^ p * s - h ^ p - zb) = g ^ p * s - h ^ p := by ring
  rw [← e]
  exact val_add_of_le_of_lt v hb.val_eq (by linarith [hb.nonneg]) h1

/-- **Theorem 11.43.3, part 3** (Volume 9 of the handbook). If `N` is balanced, then `D(N) = ℤ[1/p]`. -/
theorem IsBalanced.distSet_eq (hb : IsBalanced k p v z₀ zb D₀ Db r) :
    distSet v p = (fun x : ℝ => (x : WithTop ℝ)) '' (zInvP p : Set ℝ) :=
  hb.toIsWellSplit.distSet_eq (zero_mem _) hb.mem_zInvP

end Balanced

/-! ### The step `N^p(s) = N^p(s')` and the new root -/

section Root

variable {k N : Type*} [Field k] [Field N] [Algebra k N] {p : ℕ} [hp : Fact p.Prime]

/-- **Theorem 11.41.6, last claim, first part** (Volume 9 of the handbook). For `g ≠ 0` the element `s' = g ^ p s - h ^ p` has `k N^p(s') = k N^p(s)`. -/
theorem adjoin_pSubring_eq {s g : N} (hg : g ≠ 0) (h : N) :
    IntermediateField.adjoin (pSubring (K := N) k p) {g ^ p * s - h ^ p} =
      IntermediateField.adjoin (pSubring (K := N) k p) {s} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact sub_mem (mul_mem (IntermediateField.algebraMap_mem _
      (⟨g ^ p, pow_mem_pSubring g⟩ : pSubring (K := N) k p))
      (IntermediateField.mem_adjoin_simple_self _ s))
      (IntermediateField.algebraMap_mem _
      (⟨h ^ p, pow_mem_pSubring h⟩ : pSubring (K := N) k p))
  · rw [IntermediateField.adjoin_simple_le_iff]
    have hmem : g⁻¹ ^ p * ((g ^ p * s - h ^ p) + h ^ p) ∈
        IntermediateField.adjoin (pSubring (K := N) k p) {g ^ p * s - h ^ p} :=
      mul_mem (IntermediateField.algebraMap_mem _
        (⟨g⁻¹ ^ p, pow_mem_pSubring _⟩ : pSubring (K := N) k p))
        (add_mem (IntermediateField.mem_adjoin_simple_self _ _)
          (IntermediateField.algebraMap_mem _
      (⟨h ^ p, pow_mem_pSubring h⟩ : pSubring (K := N) k p)))
    rwa [sub_add_cancel, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hg, one_pow, one_mul] at hmem

variable {E : Type*} [Field E] [Algebra N E]

/-- **Theorem 11.41.6, the new root** (Volume 9 of the handbook). If `θ ^ p = s`, then `θ' = g θ - h` has `θ' ^ p = g ^ p s - h ^ p = s'`. -/
theorem root_pow_eq [CharP E p] {θ : E} {s : N} (hθ : θ ^ p = algebraMap N E s) (g h : N) :
    (algebraMap N E g * θ - algebraMap N E h) ^ p = algebraMap N E (g ^ p * s - h ^ p) := by
  rw [sub_pow_char, mul_pow, hθ, map_sub, map_mul, map_pow, map_pow]

omit hp in
/-- **Theorem 11.41.6, last claim, second part** (Volume 9 of the handbook). For `g ≠ 0` we have `N(θ) = N(θ')` with `θ' = g θ - h`. -/
theorem adjoin_root_eq {θ : E} {g : N} (hg : g ≠ 0) (h : N) :
    IntermediateField.adjoin N {algebraMap N E g * θ - algebraMap N E h} =
      IntermediateField.adjoin N {θ} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact sub_mem (mul_mem (IntermediateField.algebraMap_mem _ g)
      (IntermediateField.mem_adjoin_simple_self N θ)) (IntermediateField.algebraMap_mem _ h)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have hg' : algebraMap N E g ≠ 0 := (map_ne_zero _).mpr hg
    have hmem : algebraMap N E g⁻¹ * ((algebraMap N E g * θ - algebraMap N E h) +
        algebraMap N E h) ∈ IntermediateField.adjoin N {algebraMap N E g * θ - algebraMap N E h} :=
      mul_mem (IntermediateField.algebraMap_mem _ _)
        (add_mem (IntermediateField.mem_adjoin_simple_self _ _)
          (IntermediateField.algebraMap_mem _ _))
    rwa [sub_add_cancel, ← mul_assoc, map_inv₀, inv_mul_cancel₀ hg', one_mul] at hmem

end Root

/-! ### Balancing factors -/

section BalancingFactor

variable {k N : Type*} [Field k] [Field N] [Algebra k N] [DecidableEq N] {p : ℕ}
  [hp : Fact p.Prime] [CharP N p]
  {v : AddValuation N (WithTop ℝ)} {z₀ zb : N} {D₀ Db : Derivation k N N} {r : ℝ}

/-- **Proposition 11.43.7, part 2** (Volume 9 of the handbook). Let `N` be well split by `(z₀, z_b)` with `(0, r)`, `r ∈ ℤ[1/p]`, and `v z_b = β`. Let `y = c ^ p ≠ 0` with `v y = r - 2 β`. Then `N` is balanced by `(z₀, y z_b)` with `(0, 2 r - 2 β)`, with the derivations `D₀` and `y⁻¹ D_b`. The condition on `ε(y)` in the handbook is only needed for `π`, which is not part of `IsWellSplit`. -/
theorem IsWellSplit.isBalanced_mulRight (hs : IsWellSplit k p v z₀ zb D₀ Db 0 r)
    (hr : r ∈ zInvP p) {c : N} (hc : c ≠ 0) {β : ℝ} (hβ : v zb = β)
    (hy : v (c ^ p) = ((r - 2 * β : ℝ) : WithTop ℝ)) :
    IsBalanced k p v z₀ (c ^ p * zb) D₀ ((c ^ p)⁻¹ • Db) (2 * r - 2 * β) := by
  have hsplit := hs.toIsSplit.mulRight hc hy
  rw [show r + (r - 2 * β) = 2 * r - 2 * β by ring] at hsplit
  have hβZ : β ∈ zInvP p := (hs.mem_zInvP_iff β).mpr ⟨zb, hs.toIsSplit.right_ne_zero, hβ⟩
  have hβr : β ≤ r := by
    have := hs.val_le_right
    rw [hβ] at this
    exact_mod_cast this
  exact
    { hsplit with
      mem_zInvP_iff := hs.mem_zInvP_iff
      val_algebraMap := hs.val_algebraMap
      exists_residue := hs.exists_residue
      mem_zInvP := by
        have h2 : (2 : ℝ) ∈ zInvP p := by exact_mod_cast intCast_mem (zInvP p) 2
        exact sub_mem (mul_mem h2 hr) (mul_mem h2 hβZ)
      nonneg := by linarith
      val_eq := by
        rw [v.map_mul, hy, hβ, ← WithTop.coe_add]
        congr 1
        ring }

omit hp in
/-- **Exercise 6 of Section 11.43, first claim** (Volume 9 of the handbook). If `N` is balanced by `(z₀, z_b)` with `(0, r)` and `e ≠ 0` has `v e = ε`, then `d_N(e ^ p z_b) = r + p ε`. -/
theorem IsBalanced.isDist_pow_mul (hb : IsBalanced k p v z₀ zb D₀ Db r) {e : N} (he : e ≠ 0)
    {ε : ℝ} (hε : v e = ε) : IsDist v p (e ^ p * zb) ((r + p * ε : ℝ) : WithTop ℝ) := by
  convert hb.toIsWellSplit.toIsSplit.isDist_pow_mul_right he using 1
  rw [val_pow_coe v hε, ← WithTop.coe_add, add_comm]

/-- **Exercise 6 of Section 11.43, second claim** (Volume 9 of the handbook). If `N` is balanced by `(z₀, z_b)` with `(0, r)` and `e ≠ 0` has `v e = ε`, then `N` is balanced by `(z₀, e ^ p z_b)` with `(0, r + p ε)` if and only if `ε = 0`. The condition on `π(e ^ p z_b)` is not part of `IsBalanced`. -/
theorem IsBalanced.isBalanced_pow_mul_iff (hb : IsBalanced k p v z₀ zb D₀ Db r) {e : N}
    (he : e ≠ 0) {ε : ℝ} (hε : v e = ε) :
    IsBalanced k p v z₀ (e ^ p * zb) D₀ ((e ^ p)⁻¹ • Db) (r + p * ε) ↔ ε = 0 := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hval : v (e ^ p * zb) = ((p * ε + r / 2 : ℝ) : WithTop ℝ) := by
    rw [v.map_mul, val_pow_coe v hε, hb.val_eq, ← WithTop.coe_add]
  constructor
  · intro h
    have h1 := h.val_eq
    rw [hval] at h1
    have h2 : (p : ℝ) * ε + r / 2 = (r + p * ε) / 2 := by exact_mod_cast h1
    have h3 : (p : ℝ) * ε = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left hp'
  · rintro rfl
    have hsplit := hb.toIsWellSplit.toIsSplit.mulRight he (val_pow_coe v hε p)
    exact
      { hsplit with
        mem_zInvP_iff := hb.mem_zInvP_iff
        val_algebraMap := hb.val_algebraMap
        exists_residue := hb.exists_residue
        mem_zInvP := by rw [mul_zero, add_zero]; exact hb.mem_zInvP
        nonneg := by rw [mul_zero, add_zero]; exact hb.nonneg
        val_eq := by rw [hval]; congr 1; ring }

end BalancingFactor

/-! ### Chains of base steps -/

section Chain

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- A chain of `n` base steps from `K` inside `E` (Volume 9 of the handbook, Section 11.43). A base step goes from `M` to `M(α)`, where `α ∉ M` and `α ^ p ∈ M`. So `s = α ^ p ∈ M` and `α` is the root of `s` in `E`. -/
inductive IsBaseChain (p : ℕ) : IntermediateField K E → ℕ → Prop
  | bot : IsBaseChain p ⊥ 0
  | step {M : IntermediateField K E} {n : ℕ} (α : E) : IsBaseChain p M n → α ∉ M → α ^ p ∈ M →
      IsBaseChain p ((IntermediateField.adjoin M {α}).restrictScalars K) (n + 1)

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Corollary 11.43.4, the degree of a base step** (Volume 9 of the handbook). If `α ∉ M` and `α ^ p ∈ M`, then `[M(α) : M] = p`. -/
theorem finrank_baseStep [CharP E p] {M : IntermediateField K E} {α : E} (hα : α ∉ M)
    (hαp : α ^ p ∈ M) : finrank M (IntermediateField.adjoin M {α}) = p := by
  refine T7UnobstructedStep.finrank_adjoin_simple_eq hp.out (g := (⟨α ^ p, hαp⟩ : M)) ?_ rfl
  intro b hb
  apply hα
  have h1 : (b : E) ^ p = α ^ p := congrArg Subtype.val hb
  have h2 : ((b : E) - α) ^ p = 0 := by rw [sub_pow_char, h1, sub_self]
  rw [← sub_eq_zero.mp (pow_eq_zero_iff hp.out.ne_zero |>.mp h2)]
  exact b.2

/-- One more base step. If `M` is reached by a chain of `n` base steps and `M ≠ E`, then a base step gives a larger field `M'`. The element `α` is `β ^ (p ^ (e - 1))` for some `β ∉ M`, where `e` is the least number with `β ^ (p ^ e) ∈ M`. -/
theorem IsBaseChain.exists_step [CharP K p] [IsPurelyInseparable K E] {M : IntermediateField K E}
    {n : ℕ} (hM : IsBaseChain p M n) (hne : M ≠ ⊤) :
    ∃ M' : IntermediateField K E, IsBaseChain p M' (n + 1) ∧ M < M' := by
  classical
  have : ExpChar K p := ExpChar.prime hp.out
  obtain ⟨β, hβ⟩ : ∃ β : E, β ∉ M := by
    by_contra h
    push Not at h
    exact hne (eq_top_iff.mpr fun x _ => h x)
  have hex : ∃ e : ℕ, β ^ p ^ e ∈ M := by
    obtain ⟨m, c, hc⟩ := IsPurelyInseparable.pow_mem K p β
    exact ⟨m, hc ▸ M.algebraMap_mem c⟩
  obtain ⟨e, he, hmin⟩ : ∃ e : ℕ, β ^ p ^ e ∈ M ∧ ∀ e' < e, β ^ p ^ e' ∉ M :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ h => Nat.find_min hex h⟩
  cases e with
  | zero => rw [pow_zero, pow_one] at he; exact absurd he hβ
  | succ e =>
    have hα : β ^ p ^ e ∉ M := hmin e (Nat.lt_succ_self e)
    have hαp : (β ^ p ^ e) ^ p ∈ M := by rwa [← pow_mul, ← pow_succ]
    refine ⟨_, hM.step _ hα hαp, lt_of_le_of_ne ?_ ?_⟩
    · intro x hx
      rw [IntermediateField.mem_restrictScalars]
      exact IntermediateField.algebraMap_mem _ (⟨x, hx⟩ : M)
    · intro h
      apply hα
      rw [h, IntermediateField.mem_restrictScalars]
      exact IntermediateField.mem_adjoin_simple_self M _

/-- **Corollary 11.43.4, part 4, the chain** (Volume 9 of the handbook). Each finite purely inseparable extension `E` of `K` is reached by a chain of base steps from `K`. Each step has degree `p` by `finrank_baseStep`. -/
theorem exists_isBaseChain [CharP K p] [IsPurelyInseparable K E] [FiniteDimensional K E] :
    ∃ n : ℕ, IsBaseChain p (⊤ : IntermediateField K E) n := by
  suffices h : ∀ m : ℕ, ∀ (M : IntermediateField K E) (n : ℕ), IsBaseChain p M n →
      finrank K E - finrank K M = m → ∃ n' : ℕ, IsBaseChain p ⊤ n' from
    h _ ⊥ 0 IsBaseChain.bot rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro M n hM hm
    by_cases hne : M = ⊤
    · exact ⟨n, hne ▸ hM⟩
    obtain ⟨M', hM', hlt⟩ := hM.exists_step hne
    have h1 : finrank K M < finrank K M' := by
      by_contra h
      exact hlt.ne (IntermediateField.eq_of_le_of_finrank_le hlt.le (not_lt.mp h))
    have h2 : finrank K M' ≤ finrank K E := by
      have h := IntermediateField.finrank_le_of_le_right (le_top : M' ≤ ⊤)
      rwa [IntermediateField.finrank_top'] at h
    exact ih _ (by omega) M' (n + 1) hM' rfl

end Chain

end T7SplitFields

end Singularity
