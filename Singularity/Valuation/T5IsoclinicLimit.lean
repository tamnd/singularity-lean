/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5Data

/-!
# Infinite towers of isoclinic additive moves

This file is part of the Lean work on Target T5 (milestone S13, issue #678), block (a) of box G8. It proves Theorem 9.5.32, part 4, of Volume 9 of the handbook, and the side-wise form of Corollary 9.5.33, parts 1 and 2. These results concern towers of isoclinic additive moves only.

All fields are intermediate fields of an algebraically closed field `Ω` of characteristic `p` with a valuation subring `W`, as in `Singularity/Valuation/T5Data.lean`. The values are in multiplicative notation. So the additive statement `ν(z) ≥ β` with `β > 0` is `W.valuation z ≤ b` with `b < 1`, and the additive value `q ν(z)` is `W.valuation z ^ q`. We write `K₀ = k(x)` (`T5Data.baseField`), `E = k(x, t₁)` (`T5Data.firstField`) and `F^h` for the henselization of `F = k(x, t₁, t₂)` (`T5Data.secondField`) in `Ω`.

1. **Infinite towers** (`IsInfiniteIsoclinicTower`). For each `n` the step from `s n` to `s (n + 1)` is an isoclinic additive move (`T5Isoclinic.IsIsoclinicMove`) with the polynomial `A_n = additivePoly p (e n) (a n)`, so `A_n(s (n + 1)) = s n`. Each initial part of length `r` is a tower `T5Isoclinic.IsIsoclinicTower` (`IsInfiniteIsoclinicTower.isIsoclinicTower`), and each shifted sequence is an infinite tower again (`IsInfiniteIsoclinicTower.shift`). The handbook writes `A_(n + 1)` for the polynomial of the step from `s (n + 1)` to `s n`. The file writes `A_n`.
2. **The value `0`** (`IsInfiniteIsoclinicTower.valuation_zero_eq_one`, Theorem 9.5.32, part 4, first claim). In the data of Target T5, let all `s n` lie in `F^h`. If `w (s 0) ≠ 1`, then `T5Data.exists_length_bound` gives `N` such that each tower from `s 0` that ends in `F^h` has less than `N` moves. The initial part of length `N` is such a tower. So `w (s 0) = 1`, that is `ν(s 0) = 0`. The same holds for each `s n` (`IsInfiniteIsoclinicTower.valuation_eq_one`).
3. **The residues** (`IsInfiniteIsoclinicTower.exists_residue`, Theorem 9.13.1, part 2, in valuation form). Let the coefficients have `w (a n i) ≤ b` with `b < 1`. The field `F^h` is immediate over `K₀`, so its residue field is `k`. Let `α n ∈ k` have the residue of `s n`. Then `α n = α (n + 1) ^ q_n`, because a nonzero element of `k` has the value `1` (`eq_of_valuation_sub_lt_one`). So `d n = s n - α n` has `w (d n - d (n + 1) ^ q_n) ≤ b`. If `w (d n) > b`, then `w (d n) = w (d (n + 1)) ^ q_n` and `w (d (n + 1)) > b`. So `w (d n)` is a `p ^ j`-th power of a value of `F^h` for each `j` (`exists_pow_of_descent`), and condition (V1) (`T5Data.HasMonomialValues.valuation_eq_one_of_forall_pow`) gives `w (d n) = 1`. This is not possible, so `w (s n - α n) ≤ b`.
4. **The approximation** (`IsInfiniteIsoclinicTower.exists_approx`, Theorem 9.13.1, proof of part 3, in valuation form). Let the coefficients also lie in `K₀`. For each `j` there are `y n ∈ K₀` with `w (s n - y n) ≤ b ^ (j + 1)`, that is `ν(s n - y n) ≥ (j + 1)β`. The step puts `y' n = A_n(y (n + 1))`. Then `s n - y' n = A_n(s (n + 1) - y (n + 1))`, because `A_n` is additive, and `A_n` contracts by the factor `b` on the elements of value at most `b` (`valuation_eval_le`).
5. **The closure** (`IsInfiniteIsoclinicTower.not_hasFiniteDistance`, Theorem 9.5.32, part 4, second claim). The values are real, so for each `y ≠ 0` there is `N` with `b ^ N < w y`. So `s 0` lies in the closure of `K₀`: the distance of `s 0` from `K₀` is not finite (`¬ HasFiniteDistance W K₀ (s 0)`). The form with the slopes `κ n ≤ b` is `IsInfiniteIsoclinicTower.not_hasFiniteDistance_of_slope_le`. It uses Lemma 9.5.31, part 1, through `valuation_coeff_le_of_slope_le`.
6. **Corollary 9.5.33, side-wise form.** Part 2: let `t` have a finite distance from a field `M` with `K₀ ≤ M`, and let `c ∈ K₀`. Then no infinite tower as in part 4 starts at `t - c` (`IsInfiniteIsoclinicTower.ne_sub_of_hasFiniteDistance`). For side 1 this is `IsInfiniteIsoclinicTower.ne_sub_one` with `M = K₀` and `t = t₁` (`λ₁ < ∞`). For side 2 this is `IsInfiniteIsoclinicTower.ne_sub_two` with `M = E` and `t = t₂` (`λ₂ < ∞`). Part 1: if `ν(t₁ - c₁) ≠ 0`, then the number of moves of a tower from `t₁ - c₁` that ends in `F^h` is bounded (`exists_length_bound_one`), and the same holds for `t₂ - c₂` (`exists_length_bound_two`).

## Main results

* `IsInfiniteIsoclinicTower`: an infinite tower of isoclinic additive moves.
* `IsInfiniteIsoclinicTower.valuation_zero_eq_one` and `IsInfiniteIsoclinicTower.not_hasFiniteDistance`: Theorem 9.5.32, part 4.
* `IsInfiniteIsoclinicTower.not_hasFiniteDistance_of_slope_le`: Theorem 9.5.32, part 4, with the bound on the slopes of the remark after the theorem.
* `IsInfiniteIsoclinicTower.ne_sub_one` and `IsInfiniteIsoclinicTower.ne_sub_two`: Corollary 9.5.33, part 2, side-wise form.
* `exists_length_bound_one` and `exists_length_bound_two`: Corollary 9.5.33, part 1, side-wise form.

## The choices

* The handbook asks `ν(a n i) ≥ β` for a real `β > 0`. The file asks `w (a n i) ≤ b` for a value `b < 1` of `W`. With a real weight `ev` of `T5Data.IsRealValued` this is `ev (w (a n i)) ≥ ev b` with `ev b > 0`.
* The handbook states the closure of `K₀` as `dist(s 0, K₀) = ∞`. The file states it as `¬ HasFiniteDistance W K₀ (s 0)`. This is the negation of `Singularity.HasFiniteDistance`, the form of a finite distance `λ < ∞` in the project. It says that for each `y ≠ 0` there is `c ∈ K₀` with `w (s 0 - c) < w y`.
* The handbook proves part 4 with Theorem 9.13.1, parts 1 to 3. That theorem is in Lean for a normed field (`Archive/Singularity/Valuation/T5AdditiveTower.lean`). The file does not build the norm. It repeats the short proof of parts 2 and 3 in valuation form, with the value `1` of all `s n` from part 4, first claim, in place of part 1. The lemma `exists_pow_of_descent` is the valuation form of `T5AdditiveTower.exists_pow_of_descent`.
* The field `N(U)` of the handbook is the henselian field `L n` of the move, and `F^h` is the field that contains all `s n`.

## What is not proved

* Corollary 9.5.33 is stated on the moves of one side. The states of Lemma 9.7.3 of the handbook are not in Lean. So the reduction from an alternating tower of states to the moves of the two sides (Lemma 9.7.3, part 2) is not in Lean, and the bound on the total number of moves of an alternating tower is not stated.
* These results concern towers of isoclinic additive moves only. The file does not show that the moves of the alternating exchange of Section 3.59 are isoclinic additive moves (Remark 9.5.34). Block (a) of box G8 is proved only for these towers. Box G8 (the second level exchange), Target T5 and resolution in dimension 4 (`Res(p, 4)`) stay open.

## References

* The handbook, Volume 9, Theorem 9.5.32, Corollary 9.5.33 and Remark 9.5.34.
* The handbook, Volume 9, Theorem 9.13.1.
* The plan of Target T5 (issue #678): block (a) of box G8.
-/

open IntermediateField

namespace Singularity

namespace T5IsoclinicLimit

open T5Isoclinic T5Data

/-! ### Infinite towers -/

section Defs

variable {K Ω Γ₀ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ₀]

/-- **An infinite tower of isoclinic additive moves** (Volume 9, Theorem 9.5.32, part 4). For each `n` the step from `s n` to `s (n + 1)` is an isoclinic additive move over the henselian field `L n`, with the polynomial of the coefficients `a n`, of degree `p ^ (e n)` and with the slope `κ n`. So `A_n(s (n + 1)) = s n`. -/
def IsInfiniteIsoclinicTower (w : Valuation Ω Γ₀) (p : ℕ) (L : ℕ → IntermediateField K Ω)
    (e : ℕ → ℕ) (a : ℕ → ℕ → Ω) (κ : ℕ → Γ₀) (s : ℕ → Ω) : Prop :=
  ∀ n, IsIsoclinicMove w p (L n) (e n) (a n) (κ n) (s n) (s (n + 1))

variable {w : Valuation Ω Γ₀} {p : ℕ} {L : ℕ → IntermediateField K Ω} {e : ℕ → ℕ}
  {a : ℕ → ℕ → Ω} {κ : ℕ → Γ₀} {s : ℕ → Ω}

/-- **Each initial part is a tower** (Volume 9, Theorem 9.5.32, part 4). The first `r` moves of an infinite tower form a tower `IsIsoclinicTower` of length `r`. -/
theorem IsInfiniteIsoclinicTower.isIsoclinicTower (h : IsInfiniteIsoclinicTower w p L e a κ s)
    (r : ℕ) : IsIsoclinicTower w p r L e a κ s :=
  fun n _ => h n

/-- **A shifted tower.** The sequence `n ↦ s (n + m)` is an infinite tower again. -/
theorem IsInfiniteIsoclinicTower.shift (h : IsInfiniteIsoclinicTower w p L e a κ s) (m : ℕ) :
    IsInfiniteIsoclinicTower w p (fun n => L (n + m)) (fun n => e (n + m)) (fun n => a (n + m))
      (fun n => κ (n + m)) (fun n => s (n + m)) := fun n => by
  show IsIsoclinicMove w p (L (n + m)) (e (n + m)) (a (n + m)) (κ (n + m)) (s (n + m))
    (s (n + 1 + m))
  rw [Nat.add_right_comm n 1 m]
  exact h (n + m)

/-- **Repeated division by `p`** (Volume 9, Theorem 9.13.1, proof of parts 1 and 2). Let `P` be a property of the indices, and let `P n` give `P (n + 1)` and `w (t n) = w (t (n + 1)) ^ (p ^ e n)` with `e n ≥ 1`. Let all `t n` lie in `M`. If `P n` holds, then `w (t n)` is a `p ^ j`-th power of a value of `M` for each `j`. This is the valuation form of `Singularity.T5AdditiveTower.exists_pow_of_descent`. -/
theorem exists_pow_of_descent {M : IntermediateField K Ω} (he : ∀ n, 1 ≤ e n) {P : ℕ → Prop}
    {t : ℕ → Ω} (htM : ∀ n, t n ∈ M)
    (h : ∀ n, P n → P (n + 1) ∧ w (t n) = w (t (n + 1)) ^ (p ^ e n)) :
    ∀ j n, P n → ∃ z ∈ M, w (t n) = w z ^ (p ^ j) := by
  intro j
  induction j with
  | zero => exact fun n _ => ⟨t n, htM n, by rw [pow_zero, pow_one]⟩
  | succ j ih =>
    intro n hn
    obtain ⟨hn1, heq⟩ := h n hn
    obtain ⟨z, hzM, hz⟩ := ih (n + 1) hn1
    refine ⟨z ^ (p ^ (e n - 1)), pow_mem hzM _, ?_⟩
    have := he n
    have hexp : p ^ (e n - 1) * p ^ (j + 1) = p ^ j * p ^ e n := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [heq, hz, Valuation.map_pow, ← pow_mul, ← pow_mul, hexp]

/-- An element of `k` with a value less than `1` is `0`, if all elements of `k` lie in `W`. So two elements of `k` with the same residue are equal. -/
theorem eq_of_valuation_sub_lt_one {W : ValuationSubring Ω}
    (hK : ∀ c : K, algebraMap K Ω c ∈ W) {c d : K}
    (h : W.valuation (algebraMap K Ω c - algebraMap K Ω d) < 1) : c = d := by
  by_contra hne
  have h0 : c - d ≠ 0 := sub_ne_zero.2 hne
  rw [← map_sub] at h
  have h2 : W.valuation (algebraMap K Ω (c - d)⁻¹) ≤ 1 := (W.valuation_le_one_iff _).2 (hK _)
  have h3 : W.valuation (algebraMap K Ω (c - d)) * W.valuation (algebraMap K Ω (c - d)⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ h0, map_one, map_one]
  have h4 : W.valuation (algebraMap K Ω (c - d)) * W.valuation (algebraMap K Ω (c - d)⁻¹) < 1 :=
    calc W.valuation (algebraMap K Ω (c - d)) * W.valuation (algebraMap K Ω (c - d)⁻¹)
        ≤ W.valuation (algebraMap K Ω (c - d)) * 1 := mul_le_mul' le_rfl h2
      _ = W.valuation (algebraMap K Ω (c - d)) := mul_one _
      _ < 1 := h
  exact absurd h3 (ne_of_lt h4)

/-- The additive polynomial with coefficients in `M` maps `M` to `M`. -/
theorem eval_additivePoly_mem {M : IntermediateField K Ω} {e : ℕ} {a : ℕ → Ω}
    (ha : ∀ i < e, a i ∈ M) {z : Ω} (hz : z ∈ M) : (additivePoly p e a).eval z ∈ M := by
  rw [eval_additivePoly]
  exact add_mem (pow_mem hz _)
    (sum_mem fun i hi => mul_mem (ha i (Finset.mem_range.1 hi)) (pow_mem hz _))

end Defs

/-! ### Bounds for the additive polynomial -/

section Bounds

variable {Ω Γ₀ : Type*} [Field Ω] [LinearOrderedCommGroupWithZero Γ₀] {w : Valuation Ω Γ₀}
  {p : ℕ} [Fact p.Prime]

/-- **The lower terms** (Volume 9, Theorem 9.13.1, proof). If `w (a i) ≤ b` for `i < e` and `w z ≤ 1`, then the sum of the lower terms of `A(z)` has a value at most `b * w z`. -/
theorem valuation_lower_le {e : ℕ} {a : ℕ → Ω} {b : Γ₀} (ha : ∀ i < e, w (a i) ≤ b) {z : Ω}
    (hz : w z ≤ 1) : w (∑ i ∈ Finset.range e, a i * z ^ (p ^ i)) ≤ b * w z := by
  have hp : p.Prime := Fact.out
  refine w.map_sum_le fun i hi => ?_
  rw [map_mul, Valuation.map_pow]
  refine mul_le_mul' (ha i (Finset.mem_range.1 hi)) ?_
  calc w z ^ (p ^ i) ≤ w z ^ 1 := pow_le_pow_right_of_le_one' hz (Nat.one_le_pow _ _ hp.pos)
    _ = w z := pow_one _

/-- **The leading term** (Volume 9, Theorem 9.13.1, proof of part 2). If `w (a i) ≤ b` for `i < e` and `w z ≤ 1`, then `w (A(z) - z ^ q) ≤ b` with `q = p ^ e`. -/
theorem valuation_eval_sub_pow_le {e : ℕ} {a : ℕ → Ω} {b : Γ₀} (ha : ∀ i < e, w (a i) ≤ b)
    {z : Ω} (hz : w z ≤ 1) : w ((additivePoly p e a).eval z - z ^ (p ^ e)) ≤ b := by
  rw [eval_additivePoly, add_sub_cancel_left]
  calc w (∑ i ∈ Finset.range e, a i * z ^ (p ^ i)) ≤ b * w z := valuation_lower_le ha hz
    _ ≤ b * 1 := mul_le_mul' le_rfl hz
    _ = b := mul_one b

/-- **The additive polynomial contracts** (Volume 9, Theorem 9.13.1, proof of part 3). If `e ≥ 1`, `w (a i) ≤ b ≤ 1` for `i < e` and `w z ≤ b`, then `w (A(z)) ≤ b * w z`. In additive notation, `ν(z) ≥ jβ` with `j ≥ 1` gives `ν(A(z)) ≥ (j + 1)β`. -/
theorem valuation_eval_le {e : ℕ} (he : 1 ≤ e) {a : ℕ → Ω} {b : Γ₀} (hb : b ≤ 1)
    (ha : ∀ i < e, w (a i) ≤ b) {z : Ω} (hz : w z ≤ b) :
    w ((additivePoly p e a).eval z) ≤ b * w z := by
  have hp : p.Prime := Fact.out
  have hz1 : w z ≤ 1 := hz.trans hb
  have h2 : 2 ≤ p ^ e :=
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  rw [eval_additivePoly]
  refine w.map_add_le ?_ (valuation_lower_le ha hz1)
  rw [Valuation.map_pow]
  calc w z ^ (p ^ e) ≤ w z ^ 2 := pow_le_pow_right_of_le_one' hz1 h2
    _ = w z * w z := sq _
    _ ≤ b * w z := mul_le_mul' hz le_rfl

/-- **The coefficients from the slope** (Volume 9, the remark after Theorem 9.5.32). Let `A` be isoclinic additive with the slope `κ ≤ b ≤ 1`. Then `w (a i) ≤ b` for `i < e`, by Lemma 9.5.31, part 1, because `q - p ^ i ≥ 1`. -/
theorem valuation_coeff_le_of_slope_le [IsAlgClosed Ω] {K : Type*} [Field K] [Algebra K Ω]
    {L : IntermediateField K Ω} {e : ℕ} {a : ℕ → Ω} {κ b : Γ₀}
    (hA : IsIsoclinicAdditive w L p e a κ) (hκ : κ ≤ b) (hb : b ≤ 1) {i : ℕ} (hi : i < e) :
    w (a i) ≤ b := by
  have hp : p.Prime := Fact.out
  have hlt : p ^ i < p ^ e := Nat.pow_lt_pow_right hp.one_lt hi
  calc w (a i) ≤ κ ^ (p ^ e - p ^ i) := hA.valuation_coeff_le hi
    _ ≤ κ ^ 1 := pow_le_pow_right_of_le_one' (hκ.trans hb) (by omega)
    _ = κ := pow_one κ
    _ ≤ b := hκ

end Bounds

/-! ### The generators lie in `F^h` -/

section Mem

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {W : ValuationSubring Ω}
  {m : ℕ} {x : Fin m → Ω} {t₁ t₂ : Ω}

/-- `t₁ ∈ F^h`. -/
theorem t₁_mem_henselization :
    t₁ ∈ henselization W.valuation (secondField k x t₁ t₂) :=
  (isHenselizationIn_henselization W.valuation _).le
    (subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))

/-- `t₂ ∈ F^h`. -/
theorem t₂_mem_henselization :
    t₂ ∈ henselization W.valuation (secondField k x t₁ t₂) :=
  (isHenselizationIn_henselization W.valuation _).le (subset_adjoin k _ (Set.mem_insert _ _))

end Mem

/-! ### Theorem 9.5.32, part 4 -/

section Data

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {W : ValuationSubring Ω}
  {m : ℕ} {x : Fin m → Ω} {t₁ t₂ : Ω} {p : ℕ} [Fact p.Prime] [CharP Ω p]
  {L : ℕ → IntermediateField k Ω} {e : ℕ → ℕ} {a : ℕ → ℕ → Ω} {κ : ℕ → W.ValueGroup}
  {s : ℕ → Ω}

namespace IsInfiniteIsoclinicTower

/-- **The first generator has the value `1`** (Volume 9, Theorem 9.5.32, part 4). In the data of Target T5, let `s` be an infinite tower of isoclinic additive moves in `F^h`. Then `w (s 0) = 1`, that is `ν(s 0) = 0`. Otherwise `T5Data.exists_length_bound` bounds the length of each initial part. -/
theorem valuation_zero_eq_one (h : IsInfiniteIsoclinicTower W.valuation p L e a κ s)
    (hD : T5Data k W x t₁ t₂) (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂)) :
    W.valuation (s 0) = 1 := by
  by_contra h1
  obtain ⟨N, hN⟩ := hD.exists_length_bound (p := p) (hs 0) h1
  exact lt_irrefl N (hN N L e a κ s (h.isIsoclinicTower N) rfl (hs N))

/-- **Each generator has the value `1`** (Volume 9, Theorem 9.5.32, parts 3 and 4). In the data of Target T5, let `s` be an infinite tower of isoclinic additive moves in `F^h`. Then `w (s n) = 1` for each `n`. -/
theorem valuation_eq_one (h : IsInfiniteIsoclinicTower W.valuation p L e a κ s)
    (hD : T5Data k W x t₁ t₂) (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (n : ℕ) : W.valuation (s n) = 1 := by
  simpa using (h.shift n).valuation_zero_eq_one hD fun j => hs (j + n)

/-- **The residues** (Volume 9, Theorem 9.13.1, part 2, in valuation form). In the data of Target T5, let `s` be an infinite tower of isoclinic additive moves in `F^h`, and let the coefficients have `w (a n i) ≤ b` with `b < 1`. Then there are `α n ∈ k` with `w (s n - α n) ≤ b`, that is `ν(s n - α n) ≥ β`. -/
theorem exists_residue (h : IsInfiniteIsoclinicTower W.valuation p L e a κ s)
    (hD : T5Data k W x t₁ t₂) (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    {b : W.ValueGroup} (hb : b < 1) (hab : ∀ n, ∀ i < e n, W.valuation (a n i) ≤ b) :
    ∃ α : ℕ → k, ∀ n, W.valuation (s n - algebraMap k Ω (α n)) ≤ b := by
  have hp : p.Prime := Fact.out
  have hv : ∀ n, W.valuation (s n) = 1 := h.valuation_eq_one hD hs
  choose α hα using fun n =>
    hD.exists_valuation_sub_lt_of_isImmediateOver hD.isImmediateOver_henselization (hs n) (hv n)
  refine ⟨α, ?_⟩
  -- The residues form a tower of powers.
  have hpow : ∀ n, algebraMap k Ω (α n) = algebraMap k Ω (α (n + 1)) ^ (p ^ e n) := by
    intro n
    have h1 : W.valuation (s n - algebraMap k Ω (α (n + 1)) ^ (p ^ e n)) < 1 := by
      have hid : s n - algebraMap k Ω (α (n + 1)) ^ (p ^ e n) =
          (s (n + 1) - algebraMap k Ω (α (n + 1))) ^ (p ^ e n) +
            ((additivePoly p (e n) (a n)).eval (s (n + 1)) - s (n + 1) ^ (p ^ e n)) := by
        rw [sub_pow_char_pow, (h n).eval_eq]
        ring
      rw [hid]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [Valuation.map_pow]
        calc W.valuation (s (n + 1) - algebraMap k Ω (α (n + 1))) ^ (p ^ e n)
            ≤ W.valuation (s (n + 1) - algebraMap k Ω (α (n + 1))) ^ 1 :=
              pow_le_pow_right_of_le_one' (hα (n + 1)).le (Nat.one_le_pow _ _ hp.pos)
          _ = W.valuation (s (n + 1) - algebraMap k Ω (α (n + 1))) := pow_one _
          _ < 1 := hα (n + 1)
      · exact (valuation_eval_sub_pow_le (hab n) (hv (n + 1)).le).trans_lt hb
    have h2 : W.valuation (algebraMap k Ω (α n) - algebraMap k Ω (α (n + 1) ^ (p ^ e n))) < 1 := by
      have hid : algebraMap k Ω (α n) - algebraMap k Ω (α (n + 1) ^ (p ^ e n)) =
          (s n - algebraMap k Ω (α (n + 1)) ^ (p ^ e n)) + -(s n - algebraMap k Ω (α n)) := by
        rw [map_pow]
        ring
      rw [hid]
      exact Valuation.map_add_lt _ h1 (by rw [Valuation.map_neg]; exact hα n)
    rw [eq_of_valuation_sub_lt_one hD.mem h2, map_pow]
  -- The difference of two steps.
  have hR : ∀ n, W.valuation ((s n - algebraMap k Ω (α n)) -
      (s (n + 1) - algebraMap k Ω (α (n + 1))) ^ (p ^ e n)) ≤ b := by
    intro n
    have hid : (s n - algebraMap k Ω (α n)) -
        (s (n + 1) - algebraMap k Ω (α (n + 1))) ^ (p ^ e n) =
          (additivePoly p (e n) (a n)).eval (s (n + 1)) - s (n + 1) ^ (p ^ e n) := by
      rw [sub_pow_char_pow, hpow n, (h n).eval_eq]
      ring
    rw [hid]
    exact valuation_eval_sub_pow_le (hab n) (hv (n + 1)).le
  have step : ∀ n, b < W.valuation (s n - algebraMap k Ω (α n)) →
      b < W.valuation (s (n + 1) - algebraMap k Ω (α (n + 1))) ∧
        W.valuation (s n - algebraMap k Ω (α n)) =
          W.valuation (s (n + 1) - algebraMap k Ω (α (n + 1))) ^ (p ^ e n) := by
    intro n hn
    have heq : W.valuation (s n - algebraMap k Ω (α n)) =
        W.valuation (s (n + 1) - algebraMap k Ω (α (n + 1))) ^ (p ^ e n) := by
      rw [← Valuation.map_pow]
      refine (Valuation.map_eq_of_sub_lt _ ?_).symm
      rw [Valuation.map_sub_swap]
      exact (hR n).trans_lt hn
    refine ⟨?_, heq⟩
    calc b < W.valuation (s n - algebraMap k Ω (α n)) := hn
      _ = W.valuation (s (n + 1) - algebraMap k Ω (α (n + 1))) ^ (p ^ e n) := heq
      _ ≤ W.valuation (s (n + 1) - algebraMap k Ω (α (n + 1))) ^ 1 :=
          pow_le_pow_right_of_le_one' (hα (n + 1)).le (Nat.one_le_pow _ _ hp.pos)
      _ = W.valuation (s (n + 1) - algebraMap k Ω (α (n + 1))) := pow_one _
  -- The descent and condition (V1).
  intro n
  by_contra hgt
  rw [not_le] at hgt
  have hne : s n - algebraMap k Ω (α n) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hgt
    exact absurd hgt (not_lt.2 zero_le)
  have hmem : ∀ j, s j - algebraMap k Ω (α j) ∈
      henselization W.valuation (secondField k x t₁ t₂) :=
    fun j => sub_mem (hs j) (IntermediateField.algebraMap_mem _ (α j))
  have h1 := hD.hasMonomialValues_henselization.valuation_eq_one_of_forall_pow (p := p)
    hD.isValueIndependent (hmem n) hne fun j =>
      exists_pow_of_descent (P := fun j => b < W.valuation (s j - algebraMap k Ω (α j)))
        (t := fun j => s j - algebraMap k Ω (α j)) (fun i => (h i).isIsoclinicAdditive.one_le)
        hmem step j n hgt
  exact absurd h1 (hα n).ne

/-- **The approximation** (Volume 9, Theorem 9.13.1, proof of part 3, in valuation form). In the data of Target T5, let `s` be an infinite tower of isoclinic additive moves in `F^h`, and let the coefficients lie in `K₀` and have `w (a n i) ≤ b` with `b < 1`. Then for each `j` there are `y n ∈ K₀` with `w (s n - y n) ≤ b ^ (j + 1)`, that is `ν(s n - y n) ≥ (j + 1)β`. -/
theorem exists_approx (h : IsInfiniteIsoclinicTower W.valuation p L e a κ s)
    (hD : T5Data k W x t₁ t₂) (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (hK : ∀ n, ∀ i < e n, a n i ∈ baseField k x) {b : W.ValueGroup} (hb : b < 1)
    (hab : ∀ n, ∀ i < e n, W.valuation (a n i) ≤ b) (j : ℕ) :
    ∃ y : ℕ → Ω, (∀ n, y n ∈ baseField k x) ∧ ∀ n, W.valuation (s n - y n) ≤ b ^ (j + 1) := by
  induction j with
  | zero =>
    obtain ⟨α, hα⟩ := h.exists_residue hD hs hb hab
    exact ⟨fun n => algebraMap k Ω (α n), fun n => IntermediateField.algebraMap_mem _ _, fun n => by
      simpa using hα n⟩
  | succ j ih =>
    obtain ⟨y, hyK, hy⟩ := ih
    refine ⟨fun n => (additivePoly p (e n) (a n)).eval (y (n + 1)),
      fun n => eval_additivePoly_mem (hK n) (hyK (n + 1)), fun n => ?_⟩
    have hw : W.valuation (s (n + 1) - y (n + 1)) ≤ b :=
      calc W.valuation (s (n + 1) - y (n + 1)) ≤ b ^ (j + 1) := hy (n + 1)
        _ ≤ b ^ 1 := pow_le_pow_right_of_le_one' hb.le (Nat.le_add_left 1 j)
        _ = b := pow_one b
    calc W.valuation (s n - (additivePoly p (e n) (a n)).eval (y (n + 1)))
        = W.valuation ((additivePoly p (e n) (a n)).eval (s (n + 1) - y (n + 1))) := by
          rw [eval_sub_additivePoly, (h n).eval_eq]
      _ ≤ b * W.valuation (s (n + 1) - y (n + 1)) :=
          valuation_eval_le (h n).isIsoclinicAdditive.one_le hb.le (hab n) hw
      _ ≤ b * b ^ (j + 1) := mul_le_mul' le_rfl (hy (n + 1))
      _ = b ^ (j + 1 + 1) := (pow_succ' b (j + 1)).symm

/-- **The first generator lies in the closure of `K₀`** (Volume 9, Theorem 9.5.32, part 4). In the data of Target T5, let `s` be an infinite tower of isoclinic additive moves in `F^h`, and let the coefficients lie in `K₀` and have `w (a n i) ≤ b` with `b < 1`, that is `ν(a n i) ≥ β > 0`. Then the distance of `s 0` from `K₀` is not finite: for each `y ≠ 0` there is `c ∈ K₀` with `w (s 0 - c) < w y`. -/
theorem not_hasFiniteDistance (h : IsInfiniteIsoclinicTower W.valuation p L e a κ s)
    (hD : T5Data k W x t₁ t₂) (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (hK : ∀ n, ∀ i < e n, a n i ∈ baseField k x) {b : W.ValueGroup} (hb : b < 1)
    (hab : ∀ n, ∀ i < e n, W.valuation (a n i) ≤ b) :
    ¬ HasFiniteDistance W (baseField k x) (s 0) := by
  rintro ⟨y, hy0, hy⟩
  obtain ⟨π, hπ⟩ := W.valuation_surjective b
  obtain ⟨N, hN⟩ := hD.isRealValued.exists_pow_lt π y (by rw [hπ]; exact hb) hy0
  rw [hπ] at hN
  obtain ⟨c, hcK, hc⟩ := h.exists_approx hD hs hK hb hab N
  have h1 : W.valuation y ≤ b ^ N :=
    (hy (c 0) (hcK 0)).trans
      ((hc 0).trans (pow_le_pow_right_of_le_one' hb.le (Nat.le_succ N)))
  exact lt_irrefl _ (lt_of_le_of_lt h1 hN)

/-- **The first generator lies in the closure of `K₀`, slope form** (Volume 9, Theorem 9.5.32, part 4, and the remark after it). The same as `not_hasFiniteDistance`, with the bound `κ n ≤ b < 1` on the slopes, that is `κ n ≥ β > 0`, in place of the bound on the coefficients. -/
theorem not_hasFiniteDistance_of_slope_le (h : IsInfiniteIsoclinicTower W.valuation p L e a κ s)
    (hD : T5Data k W x t₁ t₂) (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (hK : ∀ n, ∀ i < e n, a n i ∈ baseField k x) {b : W.ValueGroup} (hb : b < 1)
    (hκ : ∀ n, κ n ≤ b) : ¬ HasFiniteDistance W (baseField k x) (s 0) :=
  h.not_hasFiniteDistance hD hs hK hb fun n _ hi =>
    valuation_coeff_le_of_slope_le (h n).isIsoclinicAdditive (hκ n) hb.le hi

/-! ### Corollary 9.5.33, part 2, side-wise form -/

/-- **No infinite tower from a point at a finite distance** (Volume 9, Corollary 9.5.33, part 2, side-wise form). In the data of Target T5, let `t` have a finite distance from a field `M` with `K₀ ≤ M`, and let `c ∈ K₀`. Let `s` be an infinite tower of isoclinic additive moves in `F^h`, with coefficients in `K₀` and `w (a n i) ≤ b < 1`. Then `s 0 ≠ t - c`. -/
theorem ne_sub_of_hasFiniteDistance (h : IsInfiniteIsoclinicTower W.valuation p L e a κ s)
    (hD : T5Data k W x t₁ t₂) (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (hK : ∀ n, ∀ i < e n, a n i ∈ baseField k x) {b : W.ValueGroup} (hb : b < 1)
    (hab : ∀ n, ∀ i < e n, W.valuation (a n i) ≤ b) {M : IntermediateField k Ω}
    (hM : baseField k x ≤ M) {t c : Ω} (ht : HasFiniteDistance W M t) (hc : c ∈ baseField k x) :
    s 0 ≠ t - c := by
  intro h0
  refine h.not_hasFiniteDistance hD hs hK hb hab ?_
  obtain ⟨y, hy0, hy⟩ := ht
  refine ⟨y, hy0, fun d hd => ?_⟩
  rw [h0, sub_sub]
  exact hy (c + d) (hM (add_mem hc hd))

/-- **Side 1** (Volume 9, Corollary 9.5.33, part 2, side-wise form). In the data of Target T5 with `λ₁ < ∞`, that is a finite distance of `t₁` from `K₀`, let `c₁ ∈ K₀`. Then there is no infinite tower of isoclinic additive moves in `F^h` from `t₁ - c₁` with coefficients in `K₀` and slopes `κ n ≤ b < 1`, that is `κ n ≥ β > 0`. -/
theorem ne_sub_one (h : IsInfiniteIsoclinicTower W.valuation p L e a κ s)
    (hD : T5Data k W x t₁ t₂) (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (hK : ∀ n, ∀ i < e n, a n i ∈ baseField k x) {b : W.ValueGroup} (hb : b < 1)
    (hκ : ∀ n, κ n ≤ b) (hfin₁ : HasFiniteDistance W (baseField k x) t₁) {c₁ : Ω}
    (hc₁ : c₁ ∈ baseField k x) : s 0 ≠ t₁ - c₁ :=
  h.ne_sub_of_hasFiniteDistance hD hs hK hb
    (fun n _ hi => valuation_coeff_le_of_slope_le (h n).isIsoclinicAdditive (hκ n) hb.le hi)
    le_rfl hfin₁ hc₁

/-- **Side 2** (Volume 9, Corollary 9.5.33, part 2, side-wise form). In the data of Target T5 with `λ₂ < ∞`, that is a finite distance of `t₂` from `E`, let `c₂ ∈ K₀`. Then there is no infinite tower of isoclinic additive moves in `F^h` from `t₂ - c₂` with coefficients in `K₀` and slopes `κ n ≤ b < 1`. The proof uses `K₀ ⊆ E`. -/
theorem ne_sub_two (h : IsInfiniteIsoclinicTower W.valuation p L e a κ s)
    (hD : T5Data k W x t₁ t₂) (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (hK : ∀ n, ∀ i < e n, a n i ∈ baseField k x) {b : W.ValueGroup} (hb : b < 1)
    (hκ : ∀ n, κ n ≤ b) (hfin₂ : HasFiniteDistance W (firstField k x t₁) t₂) {c₂ : Ω}
    (hc₂ : c₂ ∈ baseField k x) : s 0 ≠ t₂ - c₂ :=
  h.ne_sub_of_hasFiniteDistance hD hs hK hb
    (fun n _ hi => valuation_coeff_le_of_slope_le (h n).isIsoclinicAdditive (hκ n) hb.le hi)
    baseField_le_firstField hfin₂ hc₂

end IsInfiniteIsoclinicTower

/-! ### Corollary 9.5.33, part 1, side-wise form -/

/-- **Side 1, a value `≠ 0`** (Volume 9, Corollary 9.5.33, part 1, side-wise form). In the data of Target T5, let `c₁ ∈ K₀` and `w (t₁ - c₁) ≠ 1`, that is `ν(u₀) ≠ 0` for `u₀ = t₁ - c₁`. Then there is `N` such that each tower of isoclinic additive moves from `t₁ - c₁` that ends in `F^h` has less than `N` moves. -/
theorem exists_length_bound_one (hD : T5Data k W x t₁ t₂) {c₁ : Ω} (hc₁ : c₁ ∈ baseField k x)
    (h1 : W.valuation (t₁ - c₁) ≠ 1) :
    ∃ N : ℕ, ∀ (r : ℕ) (L : ℕ → IntermediateField k Ω) (e : ℕ → ℕ) (a : ℕ → ℕ → Ω)
      (κ : ℕ → W.ValueGroup) (s : ℕ → Ω), IsIsoclinicTower W.valuation p r L e a κ s →
        s 0 = t₁ - c₁ → s r ∈ henselization W.valuation (secondField k x t₁ t₂) → r < N :=
  hD.exists_length_bound
    (sub_mem t₁_mem_henselization (baseField_le_henselization hc₁)) h1

/-- **Side 2, a value `≠ 0`** (Volume 9, Corollary 9.5.33, part 1, side-wise form). In the data of Target T5, let `c₂ ∈ K₀` and `w (t₂ - c₂) ≠ 1`, that is `ν(v₀) ≠ 0` for `v₀ = t₂ - c₂`. Then there is `N` such that each tower of isoclinic additive moves from `t₂ - c₂` that ends in `F^h` has less than `N` moves. -/
theorem exists_length_bound_two (hD : T5Data k W x t₁ t₂) {c₂ : Ω} (hc₂ : c₂ ∈ baseField k x)
    (h1 : W.valuation (t₂ - c₂) ≠ 1) :
    ∃ N : ℕ, ∀ (r : ℕ) (L : ℕ → IntermediateField k Ω) (e : ℕ → ℕ) (a : ℕ → ℕ → Ω)
      (κ : ℕ → W.ValueGroup) (s : ℕ → Ω), IsIsoclinicTower W.valuation p r L e a κ s →
        s 0 = t₂ - c₂ → s r ∈ henselization W.valuation (secondField k x t₁ t₂) → r < N :=
  hD.exists_length_bound
    (sub_mem t₂_mem_henselization (baseField_le_henselization hc₂)) h1

end Data

end T5IsoclinicLimit

end Singularity
