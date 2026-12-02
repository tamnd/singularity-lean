/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1TameComponent
import Singularity.Valuation.T1PerturbationSeparable
import Singularity.Valuation.T1MonomialAlgMax
import Singularity.Valuation.T1HenselizationDense
import Singularity.Valuation.TaylorDominantIndex
import Mathlib.GroupTheory.ArchimedeanDensely

/-!
# The conjugate approximation and the swap for Target T1

This file is part of the Lean proof of Target T1 (milestone S10). Target T1 is a case of local uniformization in characteristic `p`: a function field `K` of transcendence degree `r + 1` over an algebraically closed field `k` with a valuation of rank 1, residue field `k` and value group `ℤ ^ r`. The statement is `Singularity.LocalUniformizationDefectOneFinitelyGenerated`.

The file `Singularity/Valuation/T1TameComponent.lean` reduces the hypothesis `TameComponent` (Volume 9, Proposition 4.6.2 of the handbook) to `Perturbation` and to two named hypotheses, `ConjugateApproximation` (Lemmas 4.5.8 and 4.5.11) and `SwapCoordinate` (Lemma 4.5.10). This file proves the two hypotheses for each prime `p`. `ConjugateApproximation` follows from `HenselizationDense` (Lemma 4.5.1) and `MonomialBaseMaximal` (Volume 5, Corollary 4.5.6), and `SwapCoordinate` follows from `MonomialBaseMaximal`. Both inputs are results of this project, so `TameComponent` and `TameDescent` also hold for each prime `p`.

## The setting

Let `B = k(z)^h` be a henselian monomial base in an algebraically closed field `Ω` with the valuation `w`, in multiplicative notation. Let `θ` be a coordinate of `L = k(z, θ)^h` over `B`. We write `γ_c = w(θ - c)` for `c ∈ B`, and `P_i` for the Hasse derivative of index `i` of a polynomial `P`.

## Main results

* `Singularity.T1ConjugateSwap.conjugateApproximation_holds` (Lemmas 4.5.8 and 4.5.11): for a prime `p`, `ConjugateApproximation p r` holds.
* `Singularity.T1ConjugateSwap.swapCoordinate_holds` (Lemma 4.5.10, for `β_1 = 0`): for a prime `p`, `SwapCoordinate p r` holds.
* `Singularity.T1ConjugateSwap.conjugateApproximation_of_two`: `HenselizationDense` and `MonomialBaseMaximal` give `ConjugateApproximation`.
* `Singularity.T1ConjugateSwap.swapCoordinate_of_monomialBaseMaximal`: `MonomialBaseMaximal` gives `SwapCoordinate`.
* `Singularity.T1ConjugateSwap.tameComponent_of_prime` (Proposition 4.6.2): `TameComponent p r` holds for each prime `p`.
* `Singularity.T1ConjugateSwap.tameDescent_of_prime` (Proposition 4.6.2, with Proposition 4.6.4): `TameDescent p r` holds for each prime `p`.
* `Singularity.T1ConjugateSwap.exists_approx` (Lemma 4.5.8): each element of `L` has approximations `P(θ)` with `P ∈ B[X]`.
* `Singularity.T1ConjugateSwap.exists_dominant` (Lemma 4.5.7): near `θ`, one index of the Taylor expansion of `P` is dominant.
* `Singularity.T1ConjugateSwap.isCoordinate_eval` (Lemma 4.5.10): the swap `θ ↦ P(θ)`.

## The proof

The swap. Let `u = P(θ)` with `w(P_1(θ)) = 1` and `w(P_i(θ)) γ_b ^ (i - 1) < 1` for `i ≥ 2`. The bound of Lemma 4.5.7 for `P - b'` gives `a ∈ B` with `γ_a ≤ w(u - b')`. So each bound of the distance of `θ` is a bound of the distance of `u`. The element `u` is transcendental over `B`, since `B` is algebraically maximal and `L / B` is immediate. Let `D = k(z, u)^h`. The polynomial `P - u` over `D` has the root `θ`, and its derivative at `θ` is not zero. So `θ` is separable over `D`. Let `θ* ≠ θ` be a conjugate of `θ` over `D`. Then `P(θ*) = P(θ)` and `w(θ* - θ) ≤ γ_b`, because `D` is henselian. In the Taylor expansion of `P(θ*) - P(θ)` the term of index `1` is strictly dominant, so `P(θ*) ≠ P(θ)`. This is a contradiction, so `θ ∈ D` and `D = L`.

The conjugate approximation. Let `θ'` be a second coordinate of `L` with the same distance, and let `y₀` give a bound of the distance. By the density of `k(z, θ)` in `L` and a geometric series, there are `f, g ∈ B[X]` with `w(θ' - f(θ))` and `w(θ - g(θ'))` small. Near `θ`, the index `J` is dominant for `f`, and near `θ'`, the index `J'` is dominant for `g`. For `c ∈ B` near `θ` we get `γ_c = w(θ - g(f(c))) = A γ_c ^ (J J')` with a constant `A`. Two different values of `γ_c` give `J J' = 1`, so `J = 1`. Then `w(θ' - f(c)) = w(f_1(θ)) γ_c` for `c` near `θ`. The distances of `θ` and `θ'` have the same bounds, and the value group is archimedean. So `w(f_1(θ)) < 1` and `w(f_1(θ)) > 1` both give a contradiction. Last, the dominance of the index `1` gives `w(f_i(θ)) γ_c ^ (i - 1) < 1` for `i ≥ 2`.

## What is not proved

* Target T1 is not proved here.

## References

* The handbook, Volume 9, Section 4.5 (Lemmas 4.5.1, 4.5.7, 4.5.8, 4.5.10 and 4.5.11) and Section 4.6 (Proposition 4.6.2).
* The handbook, Volume 5, Corollary 4.5.6.
-/

open Polynomial IntermediateField

namespace Singularity

namespace T1ConjugateSwap

universe u

open T1DescentAssembly T1RationalChart T1LocalUniformization T1ChainTameDescent T1TameComponent
  T1Perturbation

/-! ### Values -/

section Values

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- In an archimedean value group, `x a ^ n < t` for some `n`, if `a < 1` and `t ≠ 0`. -/
theorem exists_mul_pow_lt [MulArchimedean Γ₀] (x : Γ₀) {a t : Γ₀} (ha : a < 1) (ht : t ≠ 0) :
    ∃ n : ℕ, x * a ^ n < t := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by rw [zero_mul]; exact zero_lt_iff.2 ht⟩
  · obtain ⟨n, hn⟩ := exists_pow_lt₀ ha (Units.mk0 (t / x) (div_ne_zero ht hx))
    refine ⟨n, ?_⟩
    calc x * a ^ n < x * (t / x) := mul_lt_mul_of_pos_left hn (zero_lt_iff.2 hx)
      _ = t := by rw [← mul_div_assoc, mul_div_cancel_left₀ t hx]

/-- **The iteration.** Let `Γ` be a set of values with a lower bound `ℓ ≠ 0`, and let `a < 1`. Then some `γ₀ ∈ Γ` has `γ₀ a ≤ γ` for each `γ ∈ Γ`. -/
theorem exists_mul_le_of_lt_one [MulArchimedean Γ₀] {Γ : Set Γ₀} {ℓ : Γ₀} (hℓ : ℓ ≠ 0)
    (hlb : ∀ γ ∈ Γ, ℓ ≤ γ) {γs : Γ₀} (hγs : γs ∈ Γ) {a : Γ₀} (ha : a < 1) :
    ∃ γ₀ ∈ Γ, ∀ γ ∈ Γ, γ₀ * a ≤ γ := by
  by_contra hno
  push Not at hno
  have key : ∀ n : ℕ, ∃ γ ∈ Γ, γ ≤ γs * a ^ n := by
    intro n
    induction n with
    | zero => exact ⟨γs, hγs, by rw [pow_zero, mul_one]⟩
    | succ n ih =>
      obtain ⟨γ, hγ, hle⟩ := ih
      obtain ⟨γ', hγ', hlt⟩ := hno γ hγ
      refine ⟨γ', hγ', hlt.le.trans ?_⟩
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul' hle le_rfl
  obtain ⟨n, hn⟩ := exists_mul_pow_lt γs ha hℓ
  obtain ⟨γ, hγ, hle⟩ := key n
  exact absurd ((hlb γ hγ).trans hle) (not_le.2 hn)

/-- Two different nonzero solutions of `γ = K γ ^ N` give `N = 1`. -/
theorem eq_one_of_eq_mul_pow {γ₁ γ₂ K : Γ₀} {N : ℕ} (h0₁ : γ₁ ≠ 0) (h0₂ : γ₂ ≠ 0)
    (hne : γ₁ ≠ γ₂) (h₁ : γ₁ = K * γ₁ ^ N) (h₂ : γ₂ = K * γ₂ ^ N) : N = 1 := by
  rcases N with _ | _ | m
  · rw [pow_zero, mul_one] at h₁ h₂
    exact absurd (h₁.trans h₂.symm) hne
  · rfl
  · exfalso
    have e₁ : K * γ₁ ^ (m + 1) = 1 := by
      refine mul_right_cancel₀ h0₁ ?_
      rw [one_mul, mul_assoc, ← pow_succ]
      exact h₁.symm
    have e₂ : K * γ₂ ^ (m + 1) = 1 := by
      refine mul_right_cancel₀ h0₂ ?_
      rw [one_mul, mul_assoc, ← pow_succ]
      exact h₂.symm
    have hK : K ≠ 0 := by
      rintro rfl
      rw [zero_mul] at e₁
      exact zero_ne_one e₁
    have hp : γ₁ ^ (m + 1) = γ₂ ^ (m + 1) := mul_left_cancel₀ hK (e₁.trans e₂.symm)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (pow_lt_pow_left₀ hlt zero_le (Nat.succ_ne_zero m)).ne hp
    · exact (pow_lt_pow_left₀ hlt zero_le (Nat.succ_ne_zero m)).ne' hp

/-- **Two terms.** Let `Γ` be a nonempty set of nonzero values without a least element, and let `b ≠ 0`. Then near the bottom of `Γ` one of the terms `a γ ^ i` and `b γ ^ (i + m + 1)` is strictly larger than the other. -/
theorem exists_pair_lt {Γ : Set Γ₀} (hne : Γ.Nonempty) (hmin : ∀ γ ∈ Γ, ∃ γ' ∈ Γ, γ' < γ)
    (h0 : ∀ γ ∈ Γ, γ ≠ 0) (a : Γ₀) {b : Γ₀} (hb : b ≠ 0) (i m : ℕ) :
    ∃ γ₁ ∈ Γ, (∀ γ ∈ Γ, γ ≤ γ₁ → b * γ ^ (i + (m + 1)) < a * γ ^ i) ∨
      (∀ γ ∈ Γ, γ ≤ γ₁ → a * γ ^ i < b * γ ^ (i + (m + 1))) := by
  have hsplit : ∀ γ : Γ₀, b * γ ^ (i + (m + 1)) = b * γ ^ (m + 1) * γ ^ i := by
    intro γ
    rw [pow_add]
    ac_rfl
  by_cases hex : ∃ γ₁ ∈ Γ, b * γ₁ ^ (m + 1) < a
  · obtain ⟨γ₁, hγ₁, hlt⟩ := hex
    refine ⟨γ₁, hγ₁, Or.inl fun γ hγ hle => ?_⟩
    rw [hsplit]
    have hpos : 0 < γ ^ i := pow_pos (zero_lt_iff.2 (h0 γ hγ)) i
    exact mul_lt_mul_of_pos_right
      ((mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hle _)).trans_lt hlt) hpos
  · push Not at hex
    obtain ⟨γ₁, hγ₁⟩ := hne
    refine ⟨γ₁, hγ₁, Or.inr fun γ hγ _ => ?_⟩
    obtain ⟨γ', hγ', hlt⟩ := hmin γ hγ
    rw [hsplit]
    have hpos : 0 < γ ^ i := pow_pos (zero_lt_iff.2 (h0 γ hγ)) i
    refine mul_lt_mul_of_pos_right ((hex γ' hγ').trans_lt ?_) hpos
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt zero_le (Nat.succ_ne_zero m))
      (zero_lt_iff.2 hb)

/-- The symmetric form of `exists_pair_lt`. -/
theorem exists_pair {Γ : Set Γ₀} (hne : Γ.Nonempty) (hmin : ∀ γ ∈ Γ, ∃ γ' ∈ Γ, γ' < γ)
    (h0 : ∀ γ ∈ Γ, γ ≠ 0) (A : ℕ → Γ₀) {i j : ℕ} (hij : i ≠ j) (hi : A i ≠ 0) (hj : A j ≠ 0) :
    ∃ γ₁ ∈ Γ, (∀ γ ∈ Γ, γ ≤ γ₁ → A i * γ ^ i < A j * γ ^ j) ∨
      (∀ γ ∈ Γ, γ ≤ γ₁ → A j * γ ^ j < A i * γ ^ i) := by
  rcases lt_or_gt_of_ne hij with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, j = i + (m + 1) := ⟨j - i - 1, by omega⟩
    obtain ⟨γ₁, hγ₁, hc⟩ := exists_pair_lt hne hmin h0 (A i) hj i m
    exact ⟨γ₁, hγ₁, hc.symm⟩
  · obtain ⟨m, rfl⟩ : ∃ m, i = j + (m + 1) := ⟨i - j - 1, by omega⟩
    exact exists_pair_lt hne hmin h0 (A j) hi j m

/-- **The dominant term.** Let `Γ` be a nonempty set of nonzero values without a least element, and let `S` be a nonempty finite set of indices with `A i ≠ 0`. Then one index `J ∈ S` has the strictly largest term `A J γ ^ J` for each `γ ∈ Γ` near the bottom. -/
theorem exists_dominant_of_finset {Γ : Set Γ₀} (hne : Γ.Nonempty)
    (hmin : ∀ γ ∈ Γ, ∃ γ' ∈ Γ, γ' < γ) (h0 : ∀ γ ∈ Γ, γ ≠ 0) (A : ℕ → Γ₀) (S : Finset ℕ)
    (hS : S.Nonempty) (hA : ∀ i ∈ S, A i ≠ 0) :
    ∃ J ∈ S, ∃ γ₀ ∈ Γ, ∀ γ ∈ Γ, γ ≤ γ₀ → ∀ i ∈ S, i ≠ J → A i * γ ^ i < A J * γ ^ J := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert m s hm ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · obtain ⟨γ₁, hγ₁⟩ := hne
      refine ⟨m, Finset.mem_insert_self m ∅, γ₁, hγ₁, fun γ _ _ i hi him => ?_⟩
      rcases Finset.mem_insert.1 hi with h | h
      · exact absurd h him
      · exact absurd h (Finset.notMem_empty i)
    · obtain ⟨J, hJ, γ₀, hγ₀, hdom⟩ := ih hs fun i hi => hA i (Finset.mem_insert_of_mem hi)
      have hmJ : m ≠ J := fun h => hm (h ▸ hJ)
      obtain ⟨γ₁, hγ₁, hc⟩ := exists_pair hne hmin h0 A hmJ (hA m (Finset.mem_insert_self m s))
        (hA J (Finset.mem_insert_of_mem hJ))
      have hmin2 : min γ₀ γ₁ ∈ Γ := by
        rcases min_choice γ₀ γ₁ with h | h <;> rw [h] <;> assumption
      rcases hc with hc | hc
      · refine ⟨J, Finset.mem_insert_of_mem hJ, min γ₀ γ₁, hmin2, fun γ hγ hle i hi hiJ => ?_⟩
        rcases Finset.mem_insert.1 hi with h | h
        · rw [h]
          exact hc γ hγ (hle.trans (min_le_right _ _))
        · exact hdom γ hγ (hle.trans (min_le_left _ _)) i h hiJ
      · refine ⟨m, Finset.mem_insert_self m s, min γ₀ γ₁, hmin2, fun γ hγ hle i hi him => ?_⟩
        rcases Finset.mem_insert.1 hi with h | h
        · exact absurd h him
        · have h2 := hc γ hγ (hle.trans (min_le_right _ _))
          rcases eq_or_ne i J with hiJ | hiJ
          · rw [hiJ]
            exact h2
          · exact (hdom γ hγ (hle.trans (min_le_left _ _)) i h hiJ).trans h2

end Values

/-! ### Polynomials with coefficients in a subfield -/

section Coeff

variable {Ω : Type*} [Field Ω] {k : Type*} [Field k] [Algebra k Ω]

/-- A polynomial with coefficients in `B` is the image of a polynomial over `B`. -/
theorem exists_map_eq {B : IntermediateField k Ω} {f : Polynomial Ω} (hf : ∀ n, f.coeff n ∈ B) :
    ∃ fB : B[X], fB.map (algebraMap B Ω) = f := by
  have : f ∈ Polynomial.lifts (algebraMap B Ω) :=
    (Polynomial.lifts_iff_coeff_lifts f).2 fun n => ⟨⟨_, hf n⟩, rfl⟩
  exact (Polynomial.mem_lifts _).1 this

/-- The image of a polynomial over `B` has coefficients in `B`. -/
theorem coeff_map_mem {B : IntermediateField k Ω} (fB : B[X]) (n : ℕ) :
    (fB.map (algebraMap B Ω)).coeff n ∈ B := by
  rw [coeff_map]
  exact (fB.coeff n).2

/-- A polynomial with coefficients in `B` maps `B` into `B`. -/
theorem eval_mem {B : IntermediateField k Ω} {f : Polynomial Ω} (hf : ∀ n, f.coeff n ∈ B)
    {c : Ω} (hc : c ∈ B) : f.eval c ∈ B := by
  rw [eval_eq_sum_range]
  exact sum_mem fun n _ => mul_mem (hf n) (pow_mem hc n)

theorem coeff_sub_mem {B : IntermediateField k Ω} {f g : Polynomial Ω} (hf : ∀ n, f.coeff n ∈ B)
    (hg : ∀ n, g.coeff n ∈ B) (n : ℕ) : (f - g).coeff n ∈ B := by
  rw [coeff_sub]
  exact sub_mem (hf n) (hg n)

theorem coeff_C_mem {B : IntermediateField k Ω} {d : Ω} (hd : d ∈ B) (n : ℕ) :
    (C d).coeff n ∈ B := by
  rw [coeff_C]
  split_ifs
  exacts [hd, B.zero_mem]

theorem coeff_X_mem {B : IntermediateField k Ω} (n : ℕ) : (X : Polynomial Ω).coeff n ∈ B := by
  rw [coeff_X]
  split_ifs
  exacts [B.one_mem, B.zero_mem]

theorem coeff_comp_mem {B : IntermediateField k Ω} {f g : Polynomial Ω}
    (hf : ∀ n, f.coeff n ∈ B) (hg : ∀ n, g.coeff n ∈ B) (n : ℕ) : (g.comp f).coeff n ∈ B := by
  obtain ⟨fB, rfl⟩ := exists_map_eq hf
  obtain ⟨gB, rfl⟩ := exists_map_eq hg
  rw [← Polynomial.map_comp]
  exact coeff_map_mem _ n

/-- One of two elements of `B` is at least as near to `θ` as both. -/
theorem exists_le_le {W : ValuationSubring Ω} {B : IntermediateField k Ω} {θ a a' : Ω}
    (ha : a ∈ B) (ha' : a' ∈ B) : ∃ c ∈ B, W.valuation (θ - c) ≤ W.valuation (θ - a) ∧
      W.valuation (θ - c) ≤ W.valuation (θ - a') := by
  rcases le_total (W.valuation (θ - a)) (W.valuation (θ - a')) with hle | hle
  · exact ⟨a, ha, le_rfl, hle⟩
  · exact ⟨a', ha', hle, le_rfl⟩

/-- **Continuity.** For `y₀ ≠ 0` there is `y₁ ≠ 0` with `w(g(u') - g(u)) < w(y₀)` when `w(u' - u) < w(y₁)`. -/
theorem exists_continuity {W : ValuationSubring Ω} (g : Polynomial Ω) (u : Ω) {y₀ : Ω}
    (hy₀ : y₀ ≠ 0) : ∃ y₁ : Ω, y₁ ≠ 0 ∧ ∀ u' : Ω, W.valuation (u' - u) < W.valuation y₁ →
      W.valuation (g.eval u' - g.eval u) < W.valuation y₀ := by
  classical
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image (Finset.range (g.natDegree + 1))
    (fun i => W.valuation ((hasseDeriv i g).eval u)) ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
  set m : Ω := if W.valuation ((hasseDeriv k₀ g).eval u) ≤ 1 then 1 else
    (hasseDeriv k₀ g).eval u with hm
  set m₀ : Ω := if W.valuation y₀ ≤ 1 then y₀ else 1 with hm₀
  have hm1 : 1 ≤ W.valuation m := by
    rw [hm]
    split_ifs with h1
    · rw [map_one]
    · exact (not_le.1 h1).le
  have hmg : ∀ i ∈ Finset.range (g.natDegree + 1),
      W.valuation ((hasseDeriv i g).eval u) ≤ W.valuation m := by
    intro i hi
    rw [hm]
    split_ifs with h1
    · rw [map_one]
      exact (hk₀ i hi).trans h1
    · exact hk₀ i hi
  have hvm : 0 < W.valuation m := zero_lt_one.trans_le hm1
  have hm0 : m ≠ 0 := (Valuation.ne_zero_iff _).1 hvm.ne'
  have hm₀1 : W.valuation m₀ ≤ 1 := by
    rw [hm₀]
    split_ifs with h1
    · exact h1
    · rw [map_one]
  have hm₀y : W.valuation m₀ ≤ W.valuation y₀ := by
    rw [hm₀]
    split_ifs with h1
    · exact le_rfl
    · rw [map_one]
      exact (not_le.1 h1).le
  have hm₀0 : m₀ ≠ 0 := by
    rw [hm₀]
    split_ifs
    · exact hy₀
    · exact one_ne_zero
  have hy₁m : W.valuation m * W.valuation (m₀ * m⁻¹) = W.valuation m₀ := by
    rw [map_mul, map_inv₀, mul_comm (W.valuation m₀), mul_inv_cancel_left₀ hvm.ne']
  refine ⟨m₀ * m⁻¹, mul_ne_zero hm₀0 (inv_ne_zero hm0), fun u' hu' => ?_⟩
  have hu'1 : W.valuation (u' - u) ≤ 1 :=
    hu'.le.trans ((le_mul_of_one_le_left' hm1).trans (hy₁m.trans_le hm₀1))
  have hsum := eval_add_sub_eval g u (u' - u)
  rw [sub_add_cancel] at hsum
  rw [hsum]
  refine Valuation.map_sum_lt _ ((Valuation.ne_zero_iff _).2 hy₀) fun i hi => ?_
  have hi' : i + 1 ∈ Finset.range (g.natDegree + 1) := by
    have := Finset.mem_range.1 hi
    exact Finset.mem_range.2 (by omega)
  rw [map_mul, map_pow]
  calc W.valuation ((hasseDeriv (i + 1) g).eval u) * W.valuation (u' - u) ^ (i + 1)
      ≤ W.valuation m * W.valuation (u' - u) := by
        refine mul_le_mul' (hmg (i + 1) hi') ?_
        rw [pow_succ]
        exact (mul_le_mul' (pow_le_one' hu'1 i) le_rfl).trans (one_mul _).le
    _ < W.valuation m * W.valuation (m₀ * m⁻¹) := mul_lt_mul_of_pos_left hu' hvm
    _ = W.valuation m₀ := hy₁m
    _ ≤ W.valuation y₀ := hm₀y

end Coeff

/-! ### Polynomials near a coordinate -/

section Coordinate

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {k : Type*} [Field k] [Algebra k Ω]
  {W : ValuationSubring Ω} {n : ℕ} {z : Fin n → Ω} {L : IntermediateField k Ω} {θ : Ω}

/-- **The bound of Lemma 4.5.7 over `B`.** Let `B` be algebraically maximal, and let `R` have coefficients in `B`. Then some `a ∈ B` has `w(R_i(θ)) γ_a ^ i ≤ w(R(θ))` for each `i`. -/
theorem exists_hasseDeriv_le
    (hB : IsAlgebraicallyMaximalIn (henselization W.valuation (adjoin k (Set.range z)))
      W.valuation)
    (h : IsCoordinate k W z L θ) {R : Polynomial Ω}
    (hR : ∀ n, R.coeff n ∈ henselization W.valuation (adjoin k (Set.range z))) :
    ∃ a ∈ henselization W.valuation (adjoin k (Set.range z)), ∀ i,
      W.valuation ((hasseDeriv i R).eval θ) * W.valuation (θ - a) ^ i ≤
        W.valuation (R.eval θ) := by
  classical
  obtain ⟨RB, rfl⟩ := exists_map_eq hR
  obtain ⟨a, ha, har⟩ := exists_le_of_finset (fun α hα => IsCoordinate.exists_le hB h hα)
    (RB.map (algebraMap _ Ω)).roots.toFinset
    (fun α hα => isAlgebraic_of_mem_roots (Multiset.mem_toFinset.1 hα))
  exact ⟨a, ha, fun i => valuation_hasseDeriv_mul_pow_le _ θ
    (fun r hr => har r (Multiset.mem_toFinset.2 hr)) i⟩

/-- **The Taylor tail.** Let `B` be algebraically maximal, let `f` have coefficients in `B` and let `d ∈ B`. Then for `c` near `θ`, `w(f(c) - f(θ)) ≤ w(f(θ) - d)`. -/
theorem exists_eval_sub_le
    (hB : IsAlgebraicallyMaximalIn (henselization W.valuation (adjoin k (Set.range z)))
      W.valuation)
    (h : IsCoordinate k W z L θ) {f : Polynomial Ω}
    (hf : ∀ n, f.coeff n ∈ henselization W.valuation (adjoin k (Set.range z))) {d : Ω}
    (hd : d ∈ henselization W.valuation (adjoin k (Set.range z))) :
    ∃ a ∈ henselization W.valuation (adjoin k (Set.range z)), ∀ c : Ω,
      W.valuation (θ - c) ≤ W.valuation (θ - a) →
        W.valuation (f.eval c - f.eval θ) ≤ W.valuation (f.eval θ - d) := by
  obtain ⟨a, ha, hle⟩ := exists_hasseDeriv_le hB h (R := f - C d)
    (coeff_sub_mem hf (coeff_C_mem hd))
  refine ⟨a, ha, fun c hc => ?_⟩
  have e : f.eval c - f.eval θ = (f - C d).eval c - (f - C d).eval θ := by
    simp only [eval_sub, eval_C, sub_sub_sub_cancel_right]
  have e2 : f.eval θ - d = (f - C d).eval θ := by rw [eval_sub, eval_C]
  rw [e, e2]
  refine valuation_eval_sub_eval_le W.valuation (f - C d) θ c fun j _ => ?_
  calc W.valuation ((hasseDeriv j (f - C d)).eval θ) * W.valuation (c - θ) ^ j
      ≤ W.valuation ((hasseDeriv j (f - C d)).eval θ) * W.valuation (θ - a) ^ j := by
        rw [Valuation.map_sub_swap]
        exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hc j)
    _ ≤ _ := hle j

/-- **The roots are far, for an element of `L`.** Let `B` be algebraically maximal, let `t ∈ L` with `t ∉ B`, and let `α` be algebraic over `B`. Then some `a ∈ B` has `w(t - a) ≤ w(t - α)`. -/
theorem exists_le_of_mem
    (hB : IsAlgebraicallyMaximalIn (henselization W.valuation (adjoin k (Set.range z)))
      W.valuation)
    (h : IsCoordinate k W z L θ) {t : Ω} (ht : t ∈ L)
    (ht0 : ∀ a ∈ henselization W.valuation (adjoin k (Set.range z)), t - a ≠ 0) {α : Ω}
    (hα : IsAlgebraic (henselization W.valuation (adjoin k (Set.range z))) α) :
    ∃ a ∈ henselization W.valuation (adjoin k (Set.range z)),
      W.valuation (t - a) ≤ W.valuation (t - α) := by
  obtain ⟨b, hb⟩ := exists_bestApprox_of_isAlgebraicallyMaximalIn W.valuation hB hα
  refine ⟨b, b.2, ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨b', hb', hlt'⟩ := exists_sub_lt_of_immediate (IsCoordinate.base_le h) h.value
    h.residue (L.sub_mem ht (IsCoordinate.base_le h b.2)) (ht0 b b.2)
  have hlt'' : W.valuation (t - ((b : Ω) + b')) < W.valuation (t - b) := by
    rw [← sub_sub]
    exact hlt'
  have h1 : W.valuation (α - b) = W.valuation (t - b) := by
    have e : α - b = (t - b) - (t - α) := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ hlt]
  have h2 : W.valuation (α - ((b : Ω) + b')) < W.valuation (t - b) := by
    have e : α - ((b : Ω) + b') = (t - ((b : Ω) + b')) - (t - α) := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt hlt'' hlt)
  have h3 := hb ⟨(b : Ω) + b', add_mem b.2 hb'⟩
  simp only [IntermediateField.algebraMap_apply] at h3
  rw [h1] at h3
  exact absurd (h3.trans_lt h2) (lt_irrefl _)

/-- **The approximation** (Volume 9, Lemma 4.5.8 of the handbook). Let `k(z, θ)` be dense in `L`, and let the value group be archimedean. Then for each `t ∈ L` and `y ≠ 0` there is `f` with coefficients in `B` and `w(t - f(θ)) < w(y)`.

The density gives `c = P₀(θ) / R₀(θ)` near `t`, with `P₀, R₀ ∈ B[X]`. Take `b ∈ B` with `w(R₀(θ) - b) < w(R₀(θ))`, and put `e = 1 - R₀(θ) / b`. Then `w(e) < 1`, and `f = P₀ b⁻¹ (1 + e + ... + e ^ (m - 1))`, with `e` read as a polynomial, gives `c - f(θ) = c e ^ m`. -/
theorem exists_approx [MulArchimedean W.ValueGroup]
    (hdense : ∀ t y : Ω, t ∈ henselization W.valuation (adjoin k (insert θ (Set.range z))) →
      y ≠ 0 → ∃ c ∈ adjoin k (insert θ (Set.range z)), W.valuation (t - c) < W.valuation y)
    (h : IsCoordinate k W z L θ) {t : Ω} (ht : t ∈ L) {y : Ω} (hy : y ≠ 0) :
    ∃ f : Polynomial Ω, (∀ n, f.coeff n ∈ henselization W.valuation (adjoin k (Set.range z))) ∧
      W.valuation (t - f.eval θ) < W.valuation y := by
  classical
  set B := henselization W.valuation (adjoin k (Set.range z)) with hBdef
  have hBL : B ≤ L := IsCoordinate.base_le h
  obtain ⟨c, hc, htc⟩ := hdense t y (by rw [h.henselization_eq]; exact ht) hy
  have hFle : adjoin k (insert θ (Set.range z)) ≤ (adjoin B {θ}).restrictScalars k := by
    rw [adjoin_le_iff]
    rintro x (rfl | ⟨i, rfl⟩)
    · exact mem_adjoin_simple_self B x
    · exact (adjoin B {θ}).algebraMap_mem ⟨z i, (isHenselizationIn_henselization W.valuation _).le
        (subset_adjoin k _ ⟨i, rfl⟩)⟩
  obtain ⟨P₀, R₀, hPR₀⟩ := (mem_adjoin_simple_iff B c).1 (hFle hc)
  by_cases hR0 : aeval θ R₀ = 0
  · refine ⟨0, fun n => by rw [coeff_zero]; exact B.zero_mem, ?_⟩
    rw [eval_zero]
    rw [hPR₀, hR0, div_zero] at htc
    exact htc
  set r := aeval θ R₀ with hr
  have hrL : r ∈ L := by
    rw [hr, ← eval_map_algebraMap]
    exact eval_mem (fun n => hBL (coeff_map_mem R₀ n)) h.mem
  obtain ⟨b, hb, hrb⟩ := exists_sub_lt_of_immediate hBL h.value h.residue hrL hR0
  have hvb : W.valuation b = W.valuation r := by
    have e : b = r - (r - b) := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ hrb]
  have hr0 : W.valuation r ≠ 0 := (Valuation.ne_zero_iff _).2 hR0
  have hb0 : b ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hvb
    exact hr0 hvb.symm
  set e := 1 - r * b⁻¹ with he
  have hev : W.valuation e < 1 := by
    have h1 : e = (b - r) * b⁻¹ := by
      rw [he]
      field_simp
    rw [h1, map_mul, map_inv₀, Valuation.map_sub_swap, hvb]
    calc W.valuation (r - b) * (W.valuation r)⁻¹ < W.valuation r * (W.valuation r)⁻¹ :=
          mul_lt_mul_of_pos_right hrb (inv_pos.2 (zero_lt_iff.2 hr0))
      _ = 1 := mul_inv_cancel₀ hr0
  obtain ⟨m, hm⟩ := exists_mul_pow_lt (W.valuation c) hev ((Valuation.ne_zero_iff _).2 hy)
  set b' : B := ⟨b, hb⟩ with hb'
  set F : Polynomial Ω := (P₀ * C b'⁻¹ * ∑ j ∈ Finset.range m, (1 - R₀ * C b'⁻¹) ^ j).map
    (algebraMap B Ω) with hF
  refine ⟨F, coeff_map_mem _, ?_⟩
  have hb'inv : ((b'⁻¹ : B) : Ω) = b⁻¹ := by
    rw [IntermediateField.coe_inv]
  have hFθ : F.eval θ = c * (1 - e ^ m) := by
    rw [hF, eval_map_algebraMap]
    simp only [map_mul, map_sum, map_pow, map_sub, map_one, aeval_C,
      IntermediateField.algebraMap_apply]
    rw [hb'inv, ← hr, ← he, hPR₀, ← mul_neg_geom_sum]
    have h1 : 1 - e = r * b⁻¹ := by
      rw [he]
      ring
    rw [h1]
    field_simp
  have e2 : t - F.eval θ = (t - c) + c * e ^ m := by
    rw [hFθ]
    ring
  rw [e2]
  refine (Valuation.map_add _ _ _).trans_lt (max_lt htc ?_)
  rw [map_mul, map_pow]
  exact hm

/-- **The dominant index** (Volume 9, Lemma 4.5.7 of the handbook). Let `f(c) ≠ f(θ)` for some `c ∈ B`. Then some index `J ≥ 1` with `f_J(θ) ≠ 0` and some `c₀ ∈ B` have this property: for each `c ∈ B` with `γ_c ≤ γ_{c₀}`, the term of index `J` of the Taylor expansion at `θ` is strictly larger than each other term of index `i ≥ 1`, and `w(f(c) - f(θ)) = w(f_J(θ)) γ_c ^ J`. -/
theorem exists_dominant (h : IsCoordinate k W z L θ) (f : Polynomial Ω)
    (hf : ∃ c ∈ henselization W.valuation (adjoin k (Set.range z)), f.eval c ≠ f.eval θ) :
    ∃ J, 1 ≤ J ∧ (hasseDeriv J f).eval θ ≠ 0 ∧
      ∃ c₀ ∈ henselization W.valuation (adjoin k (Set.range z)),
        ∀ c ∈ henselization W.valuation (adjoin k (Set.range z)),
          W.valuation (θ - c) ≤ W.valuation (θ - c₀) →
          (∀ i, 1 ≤ i → i ≠ J → W.valuation ((hasseDeriv i f).eval θ) * W.valuation (θ - c) ^ i <
            W.valuation ((hasseDeriv J f).eval θ) * W.valuation (θ - c) ^ J) ∧
          W.valuation (f.eval c - f.eval θ) =
            W.valuation ((hasseDeriv J f).eval θ) * W.valuation (θ - c) ^ J := by
  classical
  set B := henselization W.valuation (adjoin k (Set.range z)) with hBdef
  set Γ : Set W.ValueGroup := {γ | ∃ c ∈ B, γ = W.valuation (θ - c)} with hΓ
  have hne : Γ.Nonempty := ⟨_, 0, B.zero_mem, rfl⟩
  have hmin : ∀ γ ∈ Γ, ∃ γ' ∈ Γ, γ' < γ := by
    rintro γ ⟨c, hc, rfl⟩
    obtain ⟨c', hc', hlt⟩ := IsCoordinate.exists_lt h hc
    exact ⟨_, ⟨c', hc', rfl⟩, hlt⟩
  have h0 : ∀ γ ∈ Γ, γ ≠ 0 := by
    rintro γ ⟨c, hc, rfl⟩
    exact (Valuation.ne_zero_iff _).2 (IsCoordinate.sub_ne_zero h hc)
  let A : ℕ → W.ValueGroup := fun i => W.valuation ((hasseDeriv i f).eval θ)
  let S := (Finset.Icc 1 f.natDegree).filter (fun i => A i ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨c, hc, hfc⟩ := hf
    by_contra hS0
    rw [Finset.not_nonempty_iff_eq_empty] at hS0
    apply hfc
    rw [← sub_eq_zero, eval_sub_eval_eq_sum_hasseDeriv f le_rfl θ c]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hAi : A i = 0 := by
      by_contra hAi
      have hiS : i ∈ S := Finset.mem_filter.2 ⟨hi, hAi⟩
      rw [hS0] at hiS
      exact Finset.notMem_empty i hiS
    rw [(Valuation.zero_iff _).1 hAi, zero_mul]
  obtain ⟨J, hJS, γ₀, ⟨c₀, hc₀, rfl⟩, hdom⟩ := exists_dominant_of_finset hne hmin h0 A S hSne
    (fun i hi => (Finset.mem_filter.1 hi).2)
  have hJ := Finset.mem_filter.1 hJS
  have hJ1 : 1 ≤ J := (Finset.mem_Icc.1 hJ.1).1
  refine ⟨J, hJ1, fun h0' => hJ.2 (by show W.valuation _ = 0; rw [h0', map_zero]), c₀, hc₀,
    fun c hc hle => ?_⟩
  have hγ : W.valuation (θ - c) ∈ Γ := ⟨c, hc, rfl⟩
  have hpos : 0 < W.valuation (θ - c) := zero_lt_iff.2 (h0 _ hγ)
  have hAJ : 0 < A J * W.valuation (θ - c) ^ J := mul_pos (zero_lt_iff.2 hJ.2) (pow_pos hpos J)
  have hall : ∀ i, 1 ≤ i → i ≠ J →
      A i * W.valuation (θ - c) ^ i < A J * W.valuation (θ - c) ^ J := by
    intro i hi hiJ
    by_cases hiS : i ∈ S
    · exact hdom _ hγ hle i hiS hiJ
    · have hAi : A i = 0 := by
        by_contra hAi
        rcases le_or_gt i f.natDegree with hid | hid
        · exact hiS (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hi, hid⟩, hAi⟩)
        · apply hAi
          show W.valuation _ = 0
          rw [hasseDeriv_eq_zero_of_lt_natDegree f i hid, eval_zero, map_zero]
      rw [hAi, zero_mul]
      exact hAJ
  refine ⟨hall, ?_⟩
  have hval := valuation_eval_sub_eval_eq_of_dominant W.valuation f θ c hJ.1 (fun i hi hiJ => by
    rw [Valuation.map_sub_swap]
    exact hall i (Finset.mem_Icc.1 hi).1 hiJ)
  rw [hval, Valuation.map_sub_swap]

/-- **A simple root over a henselian field.** Let `D` be henselian, let `P` have coefficients in `D` with `P(θ) ∈ D`, `w(P_1(θ)) = 1` and `w(P_i(θ)) w(θ - b) ^ (i - 1) < 1` for each `i ≥ 2` and some `b ∈ D`. Then `θ ∈ D`.

The element `θ` is a simple root of `P - P(θ)`, so it is separable over `D`. A conjugate `θ* ≠ θ` over `D` has `P(θ*) = P(θ)` and `w(θ* - θ) ≤ w(θ - b)`, since `D` is henselian. In the Taylor expansion of `P(θ*) - P(θ)` at `θ` the term of index `1` is strictly the largest, so `P(θ*) ≠ P(θ)`. -/
theorem mem_of_eval_mem {D : IntermediateField k Ω} (hD : IsHenselianIn W.valuation D)
    {P : Polynomial Ω} (hP : ∀ n, P.coeff n ∈ D) (hu : P.eval θ ∈ D)
    (hP1 : W.valuation ((hasseDeriv 1 P).eval θ) = 1) {b : Ω} (hb : b ∈ D)
    (hPi : ∀ i, 2 ≤ i →
      W.valuation ((hasseDeriv i P).eval θ) * W.valuation (θ - b) ^ (i - 1) < 1) :
    θ ∈ D := by
  have : HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap D Ω)) := hD
  obtain ⟨PD, hPD⟩ := exists_map_eq hP
  have hPDeval : ∀ x : Ω, aeval x PD = P.eval x := fun x => by
    rw [← eval_map_algebraMap, hPD]
  have hc : aeval θ PD = algebraMap D Ω ⟨P.eval θ, hu⟩ := by
    rw [hPDeval]
    rfl
  have hder : aeval θ (derivative PD) = (hasseDeriv 1 P).eval θ := by
    rw [← eval_map_algebraMap, ← Polynomial.derivative_map, hPD, hasseDeriv_one']
  have hd0 : aeval θ (derivative PD) ≠ 0 := by
    rw [hder]
    intro h0
    rw [h0, map_zero] at hP1
    exact zero_ne_one hP1
  have hsep : IsSeparable D θ := isSeparable_of_aeval_eq_algebraMap PD hc hd0
  by_contra hθD
  have hbot : θ ∉ (⊥ : Subalgebra D Ω) := by
    intro hm
    obtain ⟨x, hx⟩ := Algebra.mem_bot.1 hm
    exact hθD (hx ▸ x.2)
  obtain ⟨θs, hne, hconj⟩ :=
    (notMem_iff_exists_ne_and_isConjRoot hsep (IsAlgClosed.splits _)).1 hbot
  have hinv : ∀ g : D[X], W.valuation (aeval θs g) = W.valuation (aeval θ g) :=
    valuation_aeval_eq_of_isConjRoot W.valuation hsep (IsAlgClosed.splits _) hconj
  have hPs : P.eval θs = P.eval θ := by
    have h1 := hinv (PD - C ⟨P.eval θ, hu⟩)
    simp only [map_sub, aeval_C, hPDeval, IntermediateField.algebraMap_apply] at h1
    have h2 : W.valuation (P.eval θs - P.eval θ) = W.valuation (P.eval θ - P.eval θ) := h1
    rw [sub_self, map_zero, Valuation.zero_iff, sub_eq_zero] at h2
    exact h2
  have hδ : W.valuation (θs - θ) ≤ W.valuation (θ - b) := by
    have h1 := hinv (X - C ⟨b, hb⟩)
    simp only [map_sub, aeval_X, aeval_C, IntermediateField.algebraMap_apply] at h1
    have e : θs - θ = (θs - b) - (θ - b) := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le h1.le le_rfl)
  have hδ0 : θs - θ ≠ 0 := sub_ne_zero.2 hne.symm
  have hpos : 0 < W.valuation (θs - θ) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hδ0)
  have hdeg : 0 < P.natDegree := by
    by_contra hd
    have h1 : hasseDeriv 1 P = 0 :=
      hasseDeriv_eq_zero_of_lt_natDegree P 1 (by omega)
    rw [h1, eval_zero, map_zero] at hP1
    exact zero_ne_one hP1
  have hT := eval_add_sub_eval P θ (θs - θ)
  rw [sub_add_cancel, hPs, sub_self] at hT
  have hv := Valuation.map_sum_eq_of_lt W.valuation (Finset.mem_range.2 hdeg)
    (f := fun i => (hasseDeriv (i + 1) P).eval θ * (θs - θ) ^ (i + 1)) ?_
  · simp only [zero_add, pow_one, map_mul, hP1, one_mul] at hv
    rw [← hT, map_zero] at hv
    exact hpos.ne hv
  · intro i hi
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
    have hi2 := hPi (i + 1) (by omega)
    rw [Nat.add_sub_cancel] at hi2
    simp only [zero_add, pow_one, map_mul, map_pow, hP1, one_mul]
    calc W.valuation ((hasseDeriv (i + 1) P).eval θ) * W.valuation (θs - θ) ^ (i + 1)
        = W.valuation ((hasseDeriv (i + 1) P).eval θ) * W.valuation (θs - θ) ^ i *
            W.valuation (θs - θ) := by rw [pow_succ, mul_assoc]
      _ ≤ W.valuation ((hasseDeriv (i + 1) P).eval θ) * W.valuation (θ - b) ^ i *
            W.valuation (θs - θ) :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hδ i)) le_rfl
      _ < 1 * W.valuation (θs - θ) := mul_lt_mul_of_pos_right hi2 hpos
      _ = W.valuation (θs - θ) := one_mul _

/-- **The swap** (Volume 9, Lemma 4.5.10 of the handbook, for `β_1 = 0`). Let `B` be algebraically maximal, let `θ` be a coordinate of `L`, and let `P` have coefficients in `B` with `w(P_1(θ)) = 1` and `w(P_i(θ)) γ_b ^ (i - 1) < 1` for each `i ≥ 2`. Then `P(θ)` is a coordinate of `L`, and each bound of the distance of `θ` is a bound of the distance of `P(θ)`. -/
theorem isCoordinate_eval
    (hB : IsAlgebraicallyMaximalIn (henselization W.valuation (adjoin k (Set.range z)))
      W.valuation)
    (h : IsCoordinate k W z L θ) {P : Polynomial Ω}
    (hP : ∀ n, P.coeff n ∈ henselization W.valuation (adjoin k (Set.range z)))
    (hP1 : W.valuation ((hasseDeriv 1 P).eval θ) = 1) {b : Ω}
    (hb : b ∈ henselization W.valuation (adjoin k (Set.range z)))
    (hPi : ∀ i, 2 ≤ i →
      W.valuation ((hasseDeriv i P).eval θ) * W.valuation (θ - b) ^ (i - 1) < 1) :
    IsCoordinate k W z L (P.eval θ) ∧
      ∀ c : Ω, (∀ b ∈ henselization W.valuation (adjoin k (Set.range z)),
        W.valuation c ≤ W.valuation (θ - b)) →
      ∀ b ∈ henselization W.valuation (adjoin k (Set.range z)),
        W.valuation c ≤ W.valuation (P.eval θ - b) := by
  classical
  set B := henselization W.valuation (adjoin k (Set.range z)) with hBdef
  have hBL : B ≤ L := IsCoordinate.base_le h
  have huL : P.eval θ ∈ L := eval_mem (fun n => hBL (hP n)) h.mem
  -- Each bound of the distance of `θ` is a bound of the distance of `P(θ)`.
  have hdist : ∀ b' ∈ B, ∃ a ∈ B, W.valuation (θ - a) ≤ W.valuation (P.eval θ - b') := by
    intro b' hb'
    obtain ⟨a, ha, hle⟩ := exists_hasseDeriv_le hB h (R := P - C b')
      (coeff_sub_mem hP (coeff_C_mem hb'))
    refine ⟨a, ha, ?_⟩
    have h1 := hle 1
    rw [map_sub, hasseDeriv_C 1 b' one_pos, sub_zero, hP1, one_mul, pow_one, eval_sub,
      eval_C] at h1
    exact h1
  have hlow : ∀ c : Ω, (∀ b ∈ B, W.valuation c ≤ W.valuation (θ - b)) →
      ∀ b ∈ B, W.valuation c ≤ W.valuation (P.eval θ - b) := by
    intro c hc b' hb'
    obtain ⟨a, ha, hle⟩ := hdist b' hb'
    exact (hc a ha).trans hle
  obtain ⟨y₀, hy₀, hy₀d⟩ := h.distance
  have hu0 : ∀ a ∈ B, P.eval θ - a ≠ 0 := by
    intro a ha h0
    have h1 := hlow y₀ hy₀d a ha
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h1
    exact hy₀ h1
  have hzind : AlgebraicIndependent k z :=
    (AlgebraicIndependent.option_iff.1 h.algebraicIndependent).1
  -- The transcendence of `P(θ)`.
  have htr : Transcendental (adjoin k (Set.range z)) (P.eval θ) := by
    intro halg
    obtain ⟨a, ha, hle⟩ := exists_le_of_mem hB h huL hu0
      (isAlgebraic_of_le (isHenselizationIn_henselization W.valuation _).le halg)
    rw [sub_self, map_zero, le_zero_iff, Valuation.zero_iff] at hle
    exact hu0 a ha hle
  -- The field `k(z, P(θ))^h` contains `θ`.
  have hH := isHenselizationIn_henselization W.valuation
    (adjoin k (insert (P.eval θ) (Set.range z)))
  have hBD : B ≤ henselization W.valuation (adjoin k (insert (P.eval θ) (Set.range z))) :=
    (isHenselizationIn_henselization W.valuation _).mono
      (adjoin.mono k _ _ (Set.subset_insert _ _)) hH
  have huD : P.eval θ ∈ henselization W.valuation (adjoin k (insert (P.eval θ) (Set.range z))) :=
    hH.le (subset_adjoin k _ (Set.mem_insert _ _))
  have hθD : θ ∈ henselization W.valuation (adjoin k (insert (P.eval θ) (Set.range z))) :=
    mem_of_eval_mem hH.isHenselianIn (fun n => hBD (hP n)) huD hP1 (hBD hb) hPi
  have hzL : ∀ i, z i ∈ L := fun i => hBL
    ((isHenselizationIn_henselization W.valuation _).le (subset_adjoin k _ ⟨i, rfl⟩))
  refine ⟨⟨AlgebraicIndependent.option_iff.2 ⟨hzind, transcendental_adjoin_iff.1 htr⟩, ?_,
    h.value, h.residue, ⟨y₀, hy₀, hlow y₀ hy₀d⟩⟩, hlow⟩
  have hLh : IsHenselianIn W.valuation L := by
    rw [← h.henselization_eq]
    exact (isHenselizationIn_henselization W.valuation _).isHenselianIn
  refine le_antisymm (hH.le_of_isHenselianIn L hLh ?_) ?_
  · rw [adjoin_le_iff]
    rintro x (rfl | ⟨i, rfl⟩)
    · exact huL
    · exact hzL i
  · rw [← h.henselization_eq]
    refine (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn _
      hH.isHenselianIn ?_
    rw [adjoin_le_iff]
    rintro x (rfl | ⟨i, rfl⟩)
    · exact hθD
    · exact hH.le (subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))

/-- **The approximation of a conjugate** (Volume 9, Lemmas 4.5.8 and 4.5.11 of the handbook). Let `B` be algebraically maximal, let the value group be archimedean, and let each henselization be dense. Let `θ` and `θ'` be coordinates of `L` with the same distance. Then there is `P` with coefficients in `B`, `w(θ' - P(θ)) < w(y₀)` for a bound `y₀` of the distance, `w(P_1(θ)) = 1` and `w(P_i(θ)) γ_b ^ (i - 1) < 1` for each `i ≥ 2` and one `b ∈ B`. -/
theorem exists_conjugate_approx [MulArchimedean W.ValueGroup]
    (hB : IsAlgebraicallyMaximalIn (henselization W.valuation (adjoin k (Set.range z)))
      W.valuation)
    (hdense : ∀ (F : IntermediateField k Ω) (t y : Ω), t ∈ henselization W.valuation F →
      y ≠ 0 → ∃ c ∈ F, W.valuation (t - c) < W.valuation y)
    {θ' : Ω} (h : IsCoordinate k W z L θ) (h' : IsCoordinate k W z L θ')
    (hiff : ∀ c : Ω, (∀ b ∈ henselization W.valuation (adjoin k (Set.range z)),
        W.valuation c ≤ W.valuation (θ - b)) ↔
      ∀ b ∈ henselization W.valuation (adjoin k (Set.range z)),
        W.valuation c ≤ W.valuation (θ' - b)) :
    ∃ (P : Polynomial Ω) (y₀ b : Ω),
      (∀ n, P.coeff n ∈ henselization W.valuation (adjoin k (Set.range z))) ∧ y₀ ≠ 0 ∧
      (∀ b ∈ henselization W.valuation (adjoin k (Set.range z)),
        W.valuation y₀ ≤ W.valuation (θ - b)) ∧
      W.valuation (θ' - P.eval θ) < W.valuation y₀ ∧
      W.valuation ((hasseDeriv 1 P).eval θ) = 1 ∧
      b ∈ henselization W.valuation (adjoin k (Set.range z)) ∧
      ∀ i, 2 ≤ i → W.valuation ((hasseDeriv i P).eval θ) * W.valuation (θ - b) ^ (i - 1) < 1 := by
  classical
  set B := henselization W.valuation (adjoin k (Set.range z)) with hBdef
  obtain ⟨y₀, hy₀, hy₀d⟩ := h.distance
  have hy₀d' : ∀ b ∈ B, W.valuation y₀ ≤ W.valuation (θ' - b) := (hiff y₀).1 hy₀d
  have hvy₀ : W.valuation y₀ ≠ 0 := (Valuation.ne_zero_iff _).2 hy₀
  have hγ0 : ∀ c ∈ B, W.valuation (θ - c) ≠ 0 := fun c hc =>
    (Valuation.ne_zero_iff _).2 (IsCoordinate.sub_ne_zero h hc)
  -- The polynomial `g` with `g(θ')` near `θ`.
  obtain ⟨g, hg, hgθ⟩ := exists_approx (fun t y => hdense _ t y) h' h.mem hy₀
  have hgB : ∀ e ∈ B, W.valuation (θ - g.eval θ') < W.valuation (θ - g.eval e) := fun e he =>
    hgθ.trans_le (hy₀d _ (eval_mem hg he))
  have hge : ∀ e ∈ B, W.valuation (g.eval e - g.eval θ') = W.valuation (θ - g.eval e) := by
    intro e he
    have e1 : g.eval e - g.eval θ' = (θ - g.eval θ') - (θ - g.eval e) := by ring
    rw [e1, Valuation.map_sub_eq_of_lt_right _ (hgB e he)]
  obtain ⟨J', -, -, e₀, he₀, hgdom⟩ := exists_dominant h' g ⟨0, B.zero_mem, fun h0 => by
    have h1 := hgB 0 B.zero_mem
    rw [h0] at h1
    exact lt_irrefl _ h1⟩
  obtain ⟨y₁, hy₁, hcont⟩ := exists_continuity (W := W) g θ' hy₀
  -- The polynomial `f` with `f(θ)` near `θ'`.
  obtain ⟨ym, hym0, hym₀, hym₁⟩ : ∃ ym : Ω, ym ≠ 0 ∧ W.valuation ym ≤ W.valuation y₀ ∧
      W.valuation ym ≤ W.valuation y₁ := by
    rcases le_total (W.valuation y₀) (W.valuation y₁) with hle | hle
    · exact ⟨y₀, hy₀, le_rfl, hle⟩
    · exact ⟨y₁, hy₁, hle, le_rfl⟩
  obtain ⟨f, hf, hfθ⟩ := exists_approx (fun t y => hdense _ t y) h h'.mem hym0
  have hfθ₀ : W.valuation (θ' - f.eval θ) < W.valuation y₀ := hfθ.trans_le hym₀
  have hfB : ∀ c ∈ B, W.valuation (θ' - f.eval θ) < W.valuation (θ' - f.eval c) := fun c hc =>
    hfθ₀.trans_le (hy₀d' _ (eval_mem hf hc))
  have hfc : ∀ c ∈ B, W.valuation (f.eval c - f.eval θ) = W.valuation (θ' - f.eval c) := by
    intro c hc
    have e1 : f.eval c - f.eval θ = (θ' - f.eval θ) - (θ' - f.eval c) := by ring
    rw [e1, Valuation.map_sub_eq_of_lt_right _ (hfB c hc)]
  have hfd : ∀ d ∈ B, W.valuation (f.eval θ - d) = W.valuation (θ' - d) := by
    intro d hd
    have e1 : f.eval θ - d = (θ' - d) - (θ' - f.eval θ) := by ring
    rw [e1, Valuation.map_sub_eq_of_lt_left _ (hfθ₀.trans_le (hy₀d' d hd))]
  -- The polynomial `R = g ∘ f - X` is small at `θ`.
  have hR : W.valuation ((g.comp f - X).eval θ) < W.valuation y₀ := by
    rw [eval_sub, eval_comp, eval_X]
    have e1 : g.eval (f.eval θ) - θ = (g.eval (f.eval θ) - g.eval θ') - (θ - g.eval θ') := by
      ring
    rw [e1]
    refine (Valuation.map_sub _ _ _).trans_lt (max_lt (hcont _ ?_) hgθ)
    rw [Valuation.map_sub_swap]
    exact hfθ.trans_le hym₁
  obtain ⟨aR, haR, hRtail⟩ := exists_eval_sub_le hB h (f := g.comp f - X)
    (coeff_sub_mem (coeff_comp_mem hf hg) coeff_X_mem) B.zero_mem
  have hiv : ∀ c ∈ B, W.valuation (θ - c) ≤ W.valuation (θ - aR) →
      W.valuation (θ - g.eval (f.eval c)) = W.valuation (θ - c) := by
    intro c hc hle
    have h1 := hRtail c hle
    rw [sub_zero] at h1
    have hRc : W.valuation ((g.comp f - X).eval c) < W.valuation (θ - c) := by
      have e1 : (g.comp f - X).eval c =
          ((g.comp f - X).eval c - (g.comp f - X).eval θ) + (g.comp f - X).eval θ := by ring
      rw [e1]
      exact ((Valuation.map_add _ _ _).trans_lt (max_lt (h1.trans_lt hR) hR)).trans_le
        (hy₀d c hc)
    rw [eval_sub, eval_comp, eval_X] at hRc
    have e1 : θ - g.eval (f.eval c) = (θ - c) - (g.eval (f.eval c) - c) := by ring
    rw [e1, Valuation.map_sub_eq_of_lt_left _ hRc]
  -- The dominant index of `f` at `θ`.
  obtain ⟨J, -, hJ0, c₀, hc₀, hfdom⟩ := exists_dominant h f ⟨0, B.zero_mem, fun h0 => by
    have h1 := hfB 0 B.zero_mem
    rw [h0] at h1
    exact lt_irrefl _ h1⟩
  obtain ⟨ae, hae, hetail⟩ := exists_eval_sub_le hB h hf he₀
  obtain ⟨c₁, hc₁, h1₀, h1R⟩ := exists_le_le (W := W) (θ := θ) hc₀ haR
  obtain ⟨cA, hcA, hA1, hAe⟩ := exists_le_le (W := W) (θ := θ) hc₁ hae
  have hcA₀ := hA1.trans h1₀
  have hcAR := hA1.trans h1R
  -- The values near `θ`.
  have htail : ∀ c ∈ B, W.valuation (θ - c) ≤ W.valuation (θ - cA) →
      W.valuation (θ' - f.eval c) =
        W.valuation ((hasseDeriv J f).eval θ) * W.valuation (θ - c) ^ J ∧
      W.valuation (θ - c) =
        W.valuation ((hasseDeriv J' g).eval θ') * W.valuation (θ' - f.eval c) ^ J' := by
    intro c hc hle
    have h1 : W.valuation (θ' - f.eval c) =
        W.valuation ((hasseDeriv J f).eval θ) * W.valuation (θ - c) ^ J := by
      rw [← hfc c hc]
      exact (hfdom c hc (hle.trans hcA₀)).2
    refine ⟨h1, ?_⟩
    have hfcB := eval_mem hf hc
    have h2 : W.valuation (θ' - f.eval c) ≤ W.valuation (θ' - e₀) := by
      rw [← hfc c hc, ← hfd e₀ he₀]
      exact hetail c (hle.trans hAe)
    have h3 := (hgdom _ hfcB h2).2
    rw [hge _ hfcB, hiv c hc (hle.trans hcAR)] at h3
    exact h3
  -- `J = 1`.
  obtain ⟨cB, hcB, hcBlt⟩ := IsCoordinate.exists_lt h hcA
  have hJJ : J * J' = 1 := by
    have key : ∀ c ∈ B, W.valuation (θ - c) ≤ W.valuation (θ - cA) →
        W.valuation (θ - c) = (W.valuation ((hasseDeriv J' g).eval θ') *
          W.valuation ((hasseDeriv J f).eval θ) ^ J') * W.valuation (θ - c) ^ (J * J') := by
      intro c hc hle
      obtain ⟨h1, h2⟩ := htail c hc hle
      calc W.valuation (θ - c)
          = W.valuation ((hasseDeriv J' g).eval θ') * W.valuation (θ' - f.eval c) ^ J' := h2
        _ = W.valuation ((hasseDeriv J' g).eval θ') *
              (W.valuation ((hasseDeriv J f).eval θ) * W.valuation (θ - c) ^ J) ^ J' := by
            rw [h1]
        _ = _ := by
            rw [mul_pow, ← pow_mul]
            ac_rfl
    exact eq_one_of_eq_mul_pow (hγ0 cA hcA) (hγ0 cB hcB) hcBlt.ne' (key cA hcA le_rfl)
      (key cB hcB hcBlt.le)
  have hJ : J = 1 := Nat.eq_one_of_mul_eq_one_right hJJ
  subst hJ
  have hA0 : W.valuation ((hasseDeriv 1 f).eval θ) ≠ 0 := (Valuation.ne_zero_iff _).2 hJ0
  have hlin : ∀ c ∈ B, W.valuation (θ - c) ≤ W.valuation (θ - cA) →
      W.valuation (θ' - f.eval c) = W.valuation ((hasseDeriv 1 f).eval θ) * W.valuation (θ - c) :=
    fun c hc hle => by rw [(htail c hc hle).1, pow_one]
  -- `w(f_1(θ)) = 1`.
  have hA1' : W.valuation ((hasseDeriv 1 f).eval θ) = 1 := by
    rcases lt_trichotomy (W.valuation ((hasseDeriv 1 f).eval θ)) 1 with hlt | heq | hgt
    · exfalso
      obtain ⟨γ₀, ⟨c₂, hc₂, rfl⟩, hγ₀⟩ := exists_mul_le_of_lt_one
        (Γ := {γ | ∃ c ∈ B, γ = W.valuation (θ - c)}) hvy₀
        (by rintro γ ⟨c, hc, rfl⟩; exact hy₀d c hc) ⟨cA, hcA, rfl⟩ hlt
      obtain ⟨c₃, hc₃, h32, h3A⟩ := exists_le_le (W := W) (θ := θ) hc₂ hcA
      have hlb : ∀ b ∈ B, W.valuation (θ' - f.eval c₃) ≤ W.valuation (θ - b) := by
        intro b hb
        rw [hlin c₃ hc₃ h3A, mul_comm]
        exact (mul_le_mul' h32 le_rfl).trans (hγ₀ _ ⟨b, hb, rfl⟩)
      obtain ⟨b', hb', hlt'⟩ := IsCoordinate.exists_lt h' (eval_mem hf hc₃)
      exact absurd ((hiff _).1 hlb b' hb') (not_le.2 hlt')
    · exact heq
    · exfalso
      obtain ⟨γ₀, ⟨d₀, hd₀, rfl⟩, hγ₀⟩ := exists_mul_le_of_lt_one
        (Γ := {γ | ∃ e ∈ B, γ = W.valuation (θ' - e)}) hvy₀
        (by rintro γ ⟨e, he, rfl⟩; exact hy₀d' e he) ⟨0, B.zero_mem, rfl⟩
        (inv_lt_one_of_one_lt₀ hgt)
      have hu₀ : ∀ b ∈ B,
          W.valuation ((θ' - d₀) / (hasseDeriv 1 f).eval θ) ≤ W.valuation (θ - b) := by
        refine (hiff _).2 fun b hb => ?_
        rw [map_div₀, div_eq_mul_inv]
        exact hγ₀ _ ⟨b, hb, rfl⟩
      obtain ⟨ad, had, hdtail⟩ := exists_eval_sub_le hB h hf hd₀
      obtain ⟨c₄, hc₄, h4d, h4A⟩ := exists_le_le (W := W) (θ := θ) had hcA
      obtain ⟨c₅, hc₅, h54⟩ := IsCoordinate.exists_lt h hc₄
      have hup : W.valuation ((hasseDeriv 1 f).eval θ) * W.valuation (θ - c₄) ≤
          W.valuation (θ' - d₀) := by
        rw [← hlin c₄ hc₄ h4A, ← hfc c₄ hc₄, ← hfd d₀ hd₀]
        exact hdtail c₄ h4d
      have hlow : W.valuation (θ' - d₀) ≤
          W.valuation ((hasseDeriv 1 f).eval θ) * W.valuation (θ - c₅) := by
        have h1 := hu₀ c₅ hc₅
        rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hA0)] at h1
        rw [mul_comm]
        exact h1
      exact lt_irrefl _ (hlow.trans_lt
        ((mul_lt_mul_of_pos_left h54 (zero_lt_iff.2 hA0)).trans_le hup))
  refine ⟨f, y₀, cA, hf, hy₀, hy₀d, hfθ₀, hA1', hcA, fun i hi => ?_⟩
  have hd := (hfdom cA hcA hcA₀).1 i (by omega) (by omega)
  rw [hA1', one_mul, pow_one] at hd
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 + 1 := ⟨i - 2, by omega⟩
  rw [show m + 1 + 1 - 1 = m + 1 by omega]
  rw [pow_succ, ← mul_assoc] at hd
  exact lt_of_mul_lt_mul_right (hd.trans_eq (one_mul _).symm) zero_le

end Coordinate

/-! ### The hypotheses -/

section Main

variable {p r : ℕ}

/-- The henselian monomial base is algebraically maximal for a prime `p` (Volume 5, Corollary 4.5.6 of the handbook). This is `Singularity.isAlgebraicallyMaximalIn_henselization_of_isT1Setting`, in the form of `MonomialBaseMaximal`. -/
private theorem monomialBaseMaximal_of_prime (p r : ℕ) [Fact p.Prime] :
    MonomialBaseMaximal.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z hz hfree
  exact isAlgebraicallyMaximalIn_henselization_of_isT1Setting p hS hz hfree

/-- **The swap** (Volume 9, Lemma 4.5.10 of the handbook, for `β_1 = 0`). `MonomialBaseMaximal` gives `SwapCoordinate`. -/
theorem swapCoordinate_of_monomialBaseMaximal (hM : MonomialBaseMaximal.{u} p r) :
    SwapCoordinate.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ P b hfree h hP hP1 hb hPi
  have hzind : AlgebraicIndependent k z :=
    (AlgebraicIndependent.option_iff.1 h.algebraicIndependent).1
  exact isCoordinate_eval (hM k K Ω V W hS z hzind hfree) h hP hP1 hb hPi

/-- **The approximation of a conjugate** (Volume 9, Lemmas 4.5.8 and 4.5.11 of the handbook). `HenselizationDense` and `MonomialBaseMaximal` give `ConjugateApproximation`. -/
theorem conjugateApproximation_of_two (hD : HenselizationDense.{u} p r)
    (hM : MonomialBaseMaximal.{u} p r) : ConjugateApproximation.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ θ' hfree h h' hiff
  have hzind : AlgebraicIndependent k z :=
    (AlgebraicIndependent.option_iff.1 h.algebraicIndependent).1
  have := mulArchimedean_of_isT1Setting hS
  have : MulArchimedean W.ValueGroup := Units.mulArchimedean_iff.1 this
  exact exists_conjugate_approx (hM k K Ω V W hS z hzind hfree)
    (fun F t y ht hy => hD k K Ω V W hS F t y ht hy) h h' hiff

/-- **The swap** (Volume 9, Lemma 4.5.10 of the handbook, for `β_1 = 0`). For a prime `p`, the hypothesis `SwapCoordinate p r` holds. This is the form that `Singularity.T1Assembly` uses. -/
theorem swapCoordinate_holds (p r : ℕ) [Fact p.Prime] : SwapCoordinate.{u} p r :=
  swapCoordinate_of_monomialBaseMaximal (monomialBaseMaximal_of_prime p r)

/-- **The approximation of a conjugate** (Volume 9, Lemmas 4.5.8 and 4.5.11 of the handbook). For a prime `p`, the hypothesis `ConjugateApproximation p r` holds. This is the form that `Singularity.T1Assembly` uses. -/
theorem conjugateApproximation_holds (p r : ℕ) [Fact p.Prime] :
    ConjugateApproximation.{u} p r :=
  conjugateApproximation_of_two (T1HenselizationDense.henselizationDense_holds p r)
    (monomialBaseMaximal_of_prime p r)

/-- **The graded component** (Volume 9, Proposition 4.6.2 of the handbook). For a prime `p`, the hypothesis `TameComponent p r` holds. -/
theorem tameComponent_of_prime (p r : ℕ) [Fact p.Prime] : TameComponent.{u} p r :=
  tameComponent_holds (conjugateApproximation_holds p r) (swapCoordinate_holds p r)
    (T1PerturbationSeparable.perturbation_of_two
      (T1HenselizationDense.henselizationDense_holds p r) (monomialBaseMaximal_of_prime p r))

/-- **The tame descent** (Volume 9, Proposition 4.6.2, with Proposition 4.6.4, parts 1 and 2 of the handbook). For a prime `p`, the hypothesis `TameDescent p r` holds. -/
theorem tameDescent_of_prime (p r : ℕ) [Fact p.Prime] : TameDescent.{u} p r :=
  tameDescent_holds (T1HenselizationDense.henselizationDense_holds p r)
    (conjugateApproximation_holds p r) (swapCoordinate_holds p r)
    (T1PerturbationSeparable.perturbation_of_two
      (T1HenselizationDense.henselizationDense_holds p r) (monomialBaseMaximal_of_prime p r))

end Main

end T1ConjugateSwap

end Singularity
