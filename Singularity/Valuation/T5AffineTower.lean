/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5IsoclinicLimit

/-!
# Towers of affine isoclinic additive moves

This file is part of the Lean work on Target T5 (milestone S13, issue #678), block (a) of box G8. It proves Volume 9, Proposition 9.5.35 and Corollary 9.5.36, of the handbook. These results extend Theorem 9.5.32, part 4, and Corollary 9.5.33, part 2, to a tower with a constant at each move, under the condition (H2) on the constants. With all constants `0`, an affine tower is the infinite tower of `Singularity/Valuation/T5IsoclinicLimit.lean`.

All fields are intermediate fields of an algebraically closed field `Ω` of characteristic `p` with a valuation subring `W`, as in `Singularity/Valuation/T5Data.lean`. The values are in multiplicative notation. So the additive statement `ν(z) ≥ β` with `β > 0` is `W.valuation z ≤ b` with `b < 1`, the statement `ν(z) ≥ 0` is `W.valuation z ≤ 1`, and the additive value `q ν(z)` is `W.valuation z ^ q`. We write `K₀ = k(x)` (`T5Data.baseField`), `E = k(x, t₁)` (`T5Data.firstField`) and `F^h` for the henselization of `F = k(x, t₁, t₂)` (`T5Data.secondField`) in `Ω`.

1. **Affine towers** (`IsAffineIsoclinicTower`). For each `n` the step from `s n - c n` to `s (n + 1)` is an isoclinic additive move (`T5Isoclinic.IsIsoclinicMove`) with the polynomial `A_n = additivePoly p (e n) (a n)`. So `A_n(s (n + 1)) = s n - c n`. The move asks that its old generator `s n - c n` lies in its henselian field `L n` (`IsIsoclinicMove.mem`). So the file does not add a hypothesis for this. The indices are the indices of `T5IsoclinicLimit.IsInfiniteIsoclinicTower`: the handbook writes `A_(n + 1)` and `c_(n + 1)` for the polynomial and the constant of the step from `s (n + 1)` to `s n`, and the file writes `A_n` and `c n`. With `c = 0` an affine tower is an infinite tower (`isAffineIsoclinicTower_zero_iff`).
2. **The hypotheses.** (H1): each coefficient `a n i` with `i < e n` lies in `K₀` and has `w (a n i) ≤ b`. (H2): each constant `c n` lies in `K₀`, and there is `γ ∈ k` with `w (c n - γ) ≤ b`, that is `ν(c n - γ) ≥ β`. Then `w (c n) ≤ 1` (`valuation_le_one_of_sub_le`).
3. **Integrality** (`IsAffineIsoclinicTower.valuation_le_one`, Proposition 9.5.35, part 1). Let `w (c n) ≤ 1` for all `n`. If `w (s n) > 1`, then `w (s n - c n) = w (s n)`, and the move gives `w (s n) = w (s (n + 1)) ^ q_n`. So `w (s (n + 1)) > 1`. The value `w (s n)` is then a `p ^ j`-th power of a value of `F^h` for each `j` (`T5IsoclinicLimit.exists_pow_of_descent`), and condition (V1) (`T5Data.HasMonomialValues.valuation_eq_one_of_forall_pow`) gives `w (s n) = 1`. This is not possible.
4. **The residues** (`IsAffineIsoclinicTower.exists_residue`, Proposition 9.5.35, part 2). Let `α n ∈ k` have the residue of `s n`, and let `γ n ∈ k` be as in (H2). The residue relation is `α n = α (n + 1) ^ q_n + γ n`. So `d n = s n - α n` has `d n - d (n + 1) ^ q_n = (A_n(s (n + 1)) - s (n + 1) ^ q_n) + (c n - γ n)`, with a value at most `b`. The descent of `T5IsoclinicLimit.IsInfiniteIsoclinicTower.exists_residue` then gives `w (s n - α n) ≤ b` (`valuation_le_of_sub_pow_le`).
5. **The approximation** (`IsAffineIsoclinicTower.exists_approx`, Proposition 9.5.35, part 3). For each `j` there are `y n ∈ K₀` with `w (s n - y n) ≤ b ^ (j + 1)`. The step puts `y' n = A_n(y (n + 1)) + c n ∈ K₀`. Then `s n - y' n = A_n(s (n + 1) - y (n + 1))`, because `A_n` is additive.
6. **The closure** (`IsAffineIsoclinicTower.not_hasFiniteDistance`, Proposition 9.5.35, part 3). The distance of `s 0` from `K₀` is not finite. The slope form is `IsAffineIsoclinicTower.not_hasFiniteDistance_of_slope_le`.
7. **Corollary 9.5.36.** Let `t` have a finite distance from a field `M` with `K₀ ≤ M`, and let `c₀ ∈ K₀`. Then no affine tower under (H1) and (H2) starts at `t - c₀` (`IsAffineIsoclinicTower.ne_sub_of_hasFiniteDistance`). For side 1 this is `IsAffineIsoclinicTower.ne_sub_one` with `M = K₀` and `t = t₁` (`λ₁ < ∞`). For side 2 this is `IsAffineIsoclinicTower.ne_sub_two` with `M = E` and `t = t₂` (`λ₂ < ∞`).

## Main results

* `IsAffineIsoclinicTower`: a tower of affine isoclinic additive moves.
* `IsAffineIsoclinicTower.valuation_le_one`, `IsAffineIsoclinicTower.exists_residue` and `IsAffineIsoclinicTower.not_hasFiniteDistance`: Proposition 9.5.35, parts 1 to 3.
* `IsAffineIsoclinicTower.not_hasFiniteDistance_of_slope_le`: Proposition 9.5.35, part 3, with the bound on the slopes in place of the bound on the coefficients.
* `IsAffineIsoclinicTower.ne_sub_one` and `IsAffineIsoclinicTower.ne_sub_two`: Corollary 9.5.36.

## The choices

* The handbook asks `ν(a n i) ≥ β` and `ν(c n - γ) ≥ β` for a real `β > 0`. The file asks `w (a n i) ≤ b` and `w (c n - γ) ≤ b` for a value `b < 1` of `W`. With a real weight `ev` of `T5Data.IsRealValued` this is `ev (w z) ≥ ev b` with `ev b > 0`.
* The file states (H2) as `∀ n, ∃ γ : k, w (c n - γ) ≤ b`, with the same `b` as in (H1).
* Part 1 of the proposition uses only `w (c n) ≤ 1`. Parts 2 and 3 use (H2).
* The general lemmas of this file have the constants. The file does not change `Singularity/Valuation/T5IsoclinicLimit.lean`. With `c = 0` the condition (H2) holds with `γ = 0` (`isAffineIsoclinicTower_zero_iff`).

## What is not proved

* Point 1 of Remark 9.5.34 of the handbook asks for moves with constants. The file covers this point only for constants that lie within `β` of `k`, that is under (H2). A constant `c n ∈ K₀` with `ν(c n - γ) < β` for each `γ ∈ k` is not treated.
* The file does not show that the moves of the alternating exchange of Section 3.59 are affine isoclinic additive moves. Box G8 (the second level exchange), Target T5 and resolution in dimension 4 (`Res(p, 4)`) stay open.

## References

* The handbook, Volume 9, Proposition 9.5.35 and Corollary 9.5.36.
* The handbook, Volume 9, Theorem 9.5.32, Corollary 9.5.33 and Remark 9.5.34.
* The plan of Target T5 (issue #678): block (a) of box G8.
-/

open IntermediateField

namespace Singularity

namespace T5AffineTower

open T5Isoclinic T5Data T5IsoclinicLimit

/-! ### Affine towers -/

section Defs

variable {K Ω Γ₀ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ₀]

/-- **A tower of affine isoclinic additive moves** (Volume 9, Proposition 9.5.35). For each `n` the step from `s n - c n` to `s (n + 1)` is an isoclinic additive move over the henselian field `L n`, with the polynomial of the coefficients `a n`, of degree `p ^ (e n)` and with the slope `κ n`. So `A_n(s (n + 1)) = s n - c n`. The handbook writes `c_(n + 1)` for `c n`. -/
def IsAffineIsoclinicTower (w : Valuation Ω Γ₀) (p : ℕ) (L : ℕ → IntermediateField K Ω)
    (e : ℕ → ℕ) (a : ℕ → ℕ → Ω) (κ : ℕ → Γ₀) (c s : ℕ → Ω) : Prop :=
  ∀ n, IsIsoclinicMove w p (L n) (e n) (a n) (κ n) (s n - c n) (s (n + 1))

variable {w : Valuation Ω Γ₀} {p : ℕ} {L : ℕ → IntermediateField K Ω} {e : ℕ → ℕ}
  {a : ℕ → ℕ → Ω} {κ : ℕ → Γ₀} {c s : ℕ → Ω}

/-- **The constants `0`.** An affine tower with all constants `0` is an infinite tower of isoclinic additive moves (`T5IsoclinicLimit.IsInfiniteIsoclinicTower`), and conversely. -/
theorem isAffineIsoclinicTower_zero_iff :
    IsAffineIsoclinicTower w p L e a κ (fun _ => 0) s ↔ IsInfiniteIsoclinicTower w p L e a κ s := by
  simp only [IsAffineIsoclinicTower, IsInfiniteIsoclinicTower, sub_zero]

/-- **A shifted tower.** The sequence `n ↦ s (n + m)` is an affine tower again. -/
theorem IsAffineIsoclinicTower.shift (h : IsAffineIsoclinicTower w p L e a κ c s) (m : ℕ) :
    IsAffineIsoclinicTower w p (fun n => L (n + m)) (fun n => e (n + m)) (fun n => a (n + m))
      (fun n => κ (n + m)) (fun n => c (n + m)) (fun n => s (n + m)) := fun n => by
  show IsIsoclinicMove w p (L (n + m)) (e (n + m)) (a (n + m)) (κ (n + m))
    (s (n + m) - c (n + m)) (s (n + 1 + m))
  rw [Nat.add_right_comm n 1 m]
  exact h (n + m)

end Defs

/-! ### Lemmas on values -/

section Values

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}

/-- **A constant near `k` is integral** (Volume 9, Proposition 9.5.35, (H2)). Let all elements of `k` lie in `W`, and let `w (c - γ) ≤ b ≤ 1` with `γ ∈ k`. Then `w c ≤ 1`, that is `ν(c) ≥ 0`. -/
theorem valuation_le_one_of_sub_le (hk : ∀ γ : k, algebraMap k Ω γ ∈ W) {b : W.ValueGroup}
    (hb : b ≤ 1) {c : Ω} {γ : k} (h : W.valuation (c - algebraMap k Ω γ) ≤ b) :
    W.valuation c ≤ 1 := by
  have e : c = (c - algebraMap k Ω γ) + algebraMap k Ω γ := by ring
  rw [e]
  exact W.valuation.map_add_le (h.trans hb) ((W.valuation_le_one_iff _).2 (hk γ))

end Values

/-! ### Proposition 9.5.35 -/

section Data

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {W : ValuationSubring Ω}
  {m : ℕ} {x : Fin m → Ω} {t₁ t₂ : Ω} {p : ℕ} [Fact p.Prime] [CharP Ω p]
  {L : ℕ → IntermediateField k Ω} {e : ℕ → ℕ} {a : ℕ → ℕ → Ω} {κ : ℕ → W.ValueGroup}
  {c s : ℕ → Ω}

/-- **The residue in `F^h`** (Volume 9, Lemma 9.1.2, part 2). In the data of Target T5, each element `z` of `F^h` with `w z ≤ 1` has `α ∈ k` with `w (z - α) < 1`. For `w z < 1` take `α = 0`. -/
theorem exists_valuation_sub_lt (hD : T5Data k W x t₁ t₂) {z : Ω}
    (hz : z ∈ henselization W.valuation (secondField k x t₁ t₂)) (hz1 : W.valuation z ≤ 1) :
    ∃ α : k, W.valuation (z - algebraMap k Ω α) < 1 := by
  rcases hz1.lt_or_eq with hlt | heq
  · exact ⟨0, by rwa [map_zero, sub_zero]⟩
  · exact hD.exists_valuation_sub_lt_of_isImmediateOver hD.isImmediateOver_henselization hz heq

omit [CharP Ω p] in
/-- **The descent of the differences** (Volume 9, Theorem 9.13.1, proof of part 2). In the data of Target T5, let `d n ∈ F^h` have `w (d n) < 1` and `w (d n - d (n + 1) ^ (p ^ e n)) ≤ b` with `e n ≥ 1`. Then `w (d n) ≤ b` for each `n`. Otherwise `w (d n) = w (d (n + 1)) ^ (p ^ e n)` and `w (d (n + 1)) > b`, so condition (V1) gives `w (d n) = 1`. -/
theorem valuation_le_of_sub_pow_le (hD : T5Data k W x t₁ t₂) (he : ∀ n, 1 ≤ e n) {d : ℕ → Ω}
    (hd : ∀ n, d n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (hd1 : ∀ n, W.valuation (d n) < 1) {b : W.ValueGroup}
    (hR : ∀ n, W.valuation (d n - d (n + 1) ^ (p ^ e n)) ≤ b) (n : ℕ) :
    W.valuation (d n) ≤ b := by
  have hp : p.Prime := Fact.out
  have step : ∀ n, b < W.valuation (d n) →
      b < W.valuation (d (n + 1)) ∧ W.valuation (d n) = W.valuation (d (n + 1)) ^ (p ^ e n) := by
    intro n hn
    have heq : W.valuation (d n) = W.valuation (d (n + 1)) ^ (p ^ e n) := by
      rw [← Valuation.map_pow]
      refine (Valuation.map_eq_of_sub_lt _ ?_).symm
      rw [Valuation.map_sub_swap]
      exact (hR n).trans_lt hn
    refine ⟨?_, heq⟩
    calc b < W.valuation (d n) := hn
      _ = W.valuation (d (n + 1)) ^ (p ^ e n) := heq
      _ ≤ W.valuation (d (n + 1)) ^ 1 :=
          pow_le_pow_right_of_le_one' (hd1 (n + 1)).le (Nat.one_le_pow _ _ hp.pos)
      _ = W.valuation (d (n + 1)) := pow_one _
  by_contra hgt
  rw [not_le] at hgt
  have hne : d n ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hgt
    exact absurd hgt (not_lt.2 zero_le)
  have h1 := hD.hasMonomialValues_henselization.valuation_eq_one_of_forall_pow (p := p)
    hD.isValueIndependent (hd n) hne fun j =>
      exists_pow_of_descent (P := fun j => b < W.valuation (d j)) he hd step j n hgt
  exact absurd h1 (hd1 n).ne

namespace IsAffineIsoclinicTower

/-- **The generators are integral** (Volume 9, Proposition 9.5.35, part 1). In the data of Target T5, let `s` be an affine tower in `F^h` with `w (c n) ≤ 1` for all `n`. Then `w (s n) ≤ 1`, that is `ν(s n) ≥ 0`, for each `n`. -/
theorem valuation_le_one (h : IsAffineIsoclinicTower W.valuation p L e a κ c s)
    (hD : T5Data k W x t₁ t₂) (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (hc : ∀ n, W.valuation (c n) ≤ 1) (n : ℕ) : W.valuation (s n) ≤ 1 := by
  have step : ∀ n, 1 < W.valuation (s n) →
      1 < W.valuation (s (n + 1)) ∧ W.valuation (s n) = W.valuation (s (n + 1)) ^ (p ^ e n) := by
    intro n hn
    have heq : W.valuation (s n) = W.valuation (s (n + 1)) ^ (p ^ e n) := by
      rw [← (h n).valuation_eq]
      exact (Valuation.map_sub_eq_of_lt_left _ ((hc n).trans_lt hn)).symm
    refine ⟨?_, heq⟩
    by_contra hle
    rw [not_lt] at hle
    exact absurd (lt_of_lt_of_eq hn heq) (not_lt.2 (pow_le_one' hle _))
  by_contra hgt
  rw [not_le] at hgt
  have hne : s n ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hgt
    exact absurd hgt (not_lt.2 zero_le)
  have h1 := hD.hasMonomialValues_henselization.valuation_eq_one_of_forall_pow (p := p)
    hD.isValueIndependent (hs n) hne fun j =>
      exists_pow_of_descent (P := fun j => 1 < W.valuation (s j))
        (fun i => (h i).isIsoclinicAdditive.one_le) hs step j n hgt
  exact absurd h1 hgt.ne'

/-- **The residues** (Volume 9, Proposition 9.5.35, part 2). In the data of Target T5, let `s` be an affine tower in `F^h`. Let the coefficients have `w (a n i) ≤ b` with `b < 1` (H1), and let each constant have `γ ∈ k` with `w (c n - γ) ≤ b` (H2). Then there are `α n ∈ k` with `w (s n - α n) ≤ b`, that is `ν(s n - α n) ≥ β`. -/
theorem exists_residue (h : IsAffineIsoclinicTower W.valuation p L e a κ c s)
    (hD : T5Data k W x t₁ t₂) (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    {b : W.ValueGroup} (hb : b < 1) (hab : ∀ n, ∀ i < e n, W.valuation (a n i) ≤ b)
    (hcb : ∀ n, ∃ γ : k, W.valuation (c n - algebraMap k Ω γ) ≤ b) :
    ∃ α : ℕ → k, ∀ n, W.valuation (s n - algebraMap k Ω (α n)) ≤ b := by
  have hp : p.Prime := Fact.out
  choose γ hγ using hcb
  have hv : ∀ n, W.valuation (s n) ≤ 1 :=
    h.valuation_le_one hD hs fun n => valuation_le_one_of_sub_le hD.mem hb.le (hγ n)
  choose α hα using fun n => exists_valuation_sub_lt hD (hs n) (hv n)
  refine ⟨α, ?_⟩
  -- The residue relation `α n = α (n + 1) ^ q_n + γ n`.
  have hrel : ∀ n, algebraMap k Ω (α n) = algebraMap k Ω (α (n + 1) ^ (p ^ e n) + γ n) := by
    intro n
    have hlt : W.valuation (algebraMap k Ω (α n) - algebraMap k Ω (α (n + 1) ^ (p ^ e n) + γ n))
        < 1 := by
      have hid : algebraMap k Ω (α n) - algebraMap k Ω (α (n + 1) ^ (p ^ e n) + γ n) =
          -(s n - algebraMap k Ω (α n)) + (s (n + 1) - algebraMap k Ω (α (n + 1))) ^ (p ^ e n) +
            ((additivePoly p (e n) (a n)).eval (s (n + 1)) - s (n + 1) ^ (p ^ e n)) +
              (c n - algebraMap k Ω (γ n)) := by
        rw [sub_pow_char_pow, (h n).eval_eq, map_add, map_pow]
        ring
      rw [hid]
      refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_)
        ((hγ n).trans_lt hb)
      · rw [Valuation.map_neg]
        exact hα n
      · rw [Valuation.map_pow]
        calc W.valuation (s (n + 1) - algebraMap k Ω (α (n + 1))) ^ (p ^ e n)
            ≤ W.valuation (s (n + 1) - algebraMap k Ω (α (n + 1))) ^ 1 :=
              pow_le_pow_right_of_le_one' (hα (n + 1)).le (Nat.one_le_pow _ _ hp.pos)
          _ = W.valuation (s (n + 1) - algebraMap k Ω (α (n + 1))) := pow_one _
          _ < 1 := hα (n + 1)
      · exact (valuation_eval_sub_pow_le (hab n) (hv (n + 1))).trans_lt hb
    rw [eq_of_valuation_sub_lt_one hD.mem hlt]
  -- The difference of two steps.
  have hR : ∀ n, W.valuation ((s n - algebraMap k Ω (α n)) -
      (s (n + 1) - algebraMap k Ω (α (n + 1))) ^ (p ^ e n)) ≤ b := by
    intro n
    have hid : (s n - algebraMap k Ω (α n)) -
        (s (n + 1) - algebraMap k Ω (α (n + 1))) ^ (p ^ e n) =
          ((additivePoly p (e n) (a n)).eval (s (n + 1)) - s (n + 1) ^ (p ^ e n)) +
            (c n - algebraMap k Ω (γ n)) := by
      rw [sub_pow_char_pow, hrel n, (h n).eval_eq, map_add, map_pow]
      ring
    rw [hid]
    exact W.valuation.map_add_le (valuation_eval_sub_pow_le (hab n) (hv (n + 1))) (hγ n)
  exact valuation_le_of_sub_pow_le (d := fun j => s j - algebraMap k Ω (α j)) hD
    (fun i => (h i).isIsoclinicAdditive.one_le) (fun j => sub_mem (hs j) (IntermediateField.algebraMap_mem _ (α j))) hα hR

/-- **The approximation** (Volume 9, Proposition 9.5.35, proof of part 3). In the data of Target T5, let `s` be an affine tower in `F^h` under (H1) and (H2). Then for each `j` there are `y n ∈ K₀` with `w (s n - y n) ≤ b ^ (j + 1)`, that is `ν(s n - y n) ≥ (j + 1)β`. -/
theorem exists_approx (h : IsAffineIsoclinicTower W.valuation p L e a κ c s)
    (hD : T5Data k W x t₁ t₂) (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (hK : ∀ n, ∀ i < e n, a n i ∈ baseField k x) {b : W.ValueGroup} (hb : b < 1)
    (hab : ∀ n, ∀ i < e n, W.valuation (a n i) ≤ b) (hcK : ∀ n, c n ∈ baseField k x)
    (hcb : ∀ n, ∃ γ : k, W.valuation (c n - algebraMap k Ω γ) ≤ b) (j : ℕ) :
    ∃ y : ℕ → Ω, (∀ n, y n ∈ baseField k x) ∧ ∀ n, W.valuation (s n - y n) ≤ b ^ (j + 1) := by
  induction j with
  | zero =>
    obtain ⟨α, hα⟩ := h.exists_residue hD hs hb hab hcb
    exact ⟨fun n => algebraMap k Ω (α n), fun n => IntermediateField.algebraMap_mem _ _, fun n => by
      simpa using hα n⟩
  | succ j ih =>
    obtain ⟨y, hyK, hy⟩ := ih
    refine ⟨fun n => (additivePoly p (e n) (a n)).eval (y (n + 1)) + c n,
      fun n => add_mem (eval_additivePoly_mem (hK n) (hyK (n + 1))) (hcK n), fun n => ?_⟩
    have hw : W.valuation (s (n + 1) - y (n + 1)) ≤ b :=
      calc W.valuation (s (n + 1) - y (n + 1)) ≤ b ^ (j + 1) := hy (n + 1)
        _ ≤ b ^ 1 := pow_le_pow_right_of_le_one' hb.le (Nat.le_add_left 1 j)
        _ = b := pow_one b
    have hid : s n - ((additivePoly p (e n) (a n)).eval (y (n + 1)) + c n) =
        (additivePoly p (e n) (a n)).eval (s (n + 1) - y (n + 1)) := by
      rw [eval_sub_additivePoly, (h n).eval_eq]
      ring
    calc W.valuation (s n - ((additivePoly p (e n) (a n)).eval (y (n + 1)) + c n))
        = W.valuation ((additivePoly p (e n) (a n)).eval (s (n + 1) - y (n + 1))) := by
          rw [hid]
      _ ≤ b * W.valuation (s (n + 1) - y (n + 1)) :=
          valuation_eval_le (h n).isIsoclinicAdditive.one_le hb.le (hab n) hw
      _ ≤ b * b ^ (j + 1) := mul_le_mul' le_rfl (hy (n + 1))
      _ = b ^ (j + 1 + 1) := (pow_succ' b (j + 1)).symm

/-- **The first generator lies in the closure of `K₀`** (Volume 9, Proposition 9.5.35, part 3). In the data of Target T5, let `s` be an affine tower in `F^h`. Let the coefficients lie in `K₀` and have `w (a n i) ≤ b` with `b < 1` (H1), and let the constants lie in `K₀` and have `γ ∈ k` with `w (c n - γ) ≤ b` (H2). Then the distance of `s 0` from `K₀` is not finite. -/
theorem not_hasFiniteDistance (h : IsAffineIsoclinicTower W.valuation p L e a κ c s)
    (hD : T5Data k W x t₁ t₂) (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (hK : ∀ n, ∀ i < e n, a n i ∈ baseField k x) {b : W.ValueGroup} (hb : b < 1)
    (hab : ∀ n, ∀ i < e n, W.valuation (a n i) ≤ b) (hcK : ∀ n, c n ∈ baseField k x)
    (hcb : ∀ n, ∃ γ : k, W.valuation (c n - algebraMap k Ω γ) ≤ b) :
    ¬ HasFiniteDistance W (baseField k x) (s 0) := by
  rintro ⟨y, hy0, hy⟩
  obtain ⟨π, hπ⟩ := W.valuation_surjective b
  obtain ⟨N, hN⟩ := hD.isRealValued.exists_pow_lt π y (by rw [hπ]; exact hb) hy0
  rw [hπ] at hN
  obtain ⟨d, hdK, hd⟩ := h.exists_approx hD hs hK hb hab hcK hcb N
  have h1 : W.valuation y ≤ b ^ N :=
    (hy (d 0) (hdK 0)).trans
      ((hd 0).trans (pow_le_pow_right_of_le_one' hb.le (Nat.le_succ N)))
  exact lt_irrefl _ (lt_of_le_of_lt h1 hN)

/-- **The first generator lies in the closure of `K₀`, slope form** (Volume 9, Proposition 9.5.35, part 3). The same as `not_hasFiniteDistance`, with the bound `κ n ≤ b < 1` on the slopes, that is `κ n ≥ β > 0`, in place of the bound on the coefficients. -/
theorem not_hasFiniteDistance_of_slope_le (h : IsAffineIsoclinicTower W.valuation p L e a κ c s)
    (hD : T5Data k W x t₁ t₂) (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (hK : ∀ n, ∀ i < e n, a n i ∈ baseField k x) {b : W.ValueGroup} (hb : b < 1)
    (hκ : ∀ n, κ n ≤ b) (hcK : ∀ n, c n ∈ baseField k x)
    (hcb : ∀ n, ∃ γ : k, W.valuation (c n - algebraMap k Ω γ) ≤ b) :
    ¬ HasFiniteDistance W (baseField k x) (s 0) :=
  h.not_hasFiniteDistance hD hs hK hb
    (fun n _ hi => valuation_coeff_le_of_slope_le (h n).isIsoclinicAdditive (hκ n) hb.le hi) hcK hcb

/-! ### Corollary 9.5.36 -/

/-- **No affine tower from a point at a finite distance** (Volume 9, Corollary 9.5.36). In the data of Target T5, let `t` have a finite distance from a field `M` with `K₀ ≤ M`, and let `c₀ ∈ K₀`. Let `s` be an affine tower in `F^h` under (H1) and (H2). Then `s 0 ≠ t - c₀`. -/
theorem ne_sub_of_hasFiniteDistance (h : IsAffineIsoclinicTower W.valuation p L e a κ c s)
    (hD : T5Data k W x t₁ t₂) (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (hK : ∀ n, ∀ i < e n, a n i ∈ baseField k x) {b : W.ValueGroup} (hb : b < 1)
    (hab : ∀ n, ∀ i < e n, W.valuation (a n i) ≤ b) (hcK : ∀ n, c n ∈ baseField k x)
    (hcb : ∀ n, ∃ γ : k, W.valuation (c n - algebraMap k Ω γ) ≤ b) {M : IntermediateField k Ω}
    (hM : baseField k x ≤ M) {t c₀ : Ω} (ht : HasFiniteDistance W M t)
    (hc₀ : c₀ ∈ baseField k x) : s 0 ≠ t - c₀ := by
  intro h0
  refine h.not_hasFiniteDistance hD hs hK hb hab hcK hcb ?_
  obtain ⟨y, hy0, hy⟩ := ht
  refine ⟨y, hy0, fun d hd => ?_⟩
  rw [h0, sub_sub]
  exact hy (c₀ + d) (hM (add_mem hc₀ hd))

/-- **Side 1** (Volume 9, Corollary 9.5.36). In the data of Target T5 with `λ₁ < ∞`, that is a finite distance of `t₁` from `K₀`, let `c₀ ∈ K₀`. Then no affine tower in `F^h` under (H1) and (H2) starts at `t₁ - c₀`. -/
theorem ne_sub_one (h : IsAffineIsoclinicTower W.valuation p L e a κ c s)
    (hD : T5Data k W x t₁ t₂) (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (hK : ∀ n, ∀ i < e n, a n i ∈ baseField k x) {b : W.ValueGroup} (hb : b < 1)
    (hab : ∀ n, ∀ i < e n, W.valuation (a n i) ≤ b) (hcK : ∀ n, c n ∈ baseField k x)
    (hcb : ∀ n, ∃ γ : k, W.valuation (c n - algebraMap k Ω γ) ≤ b)
    (hfin₁ : HasFiniteDistance W (baseField k x) t₁) {c₀ : Ω} (hc₀ : c₀ ∈ baseField k x) :
    s 0 ≠ t₁ - c₀ :=
  h.ne_sub_of_hasFiniteDistance hD hs hK hb hab hcK hcb le_rfl hfin₁ hc₀

/-- **Side 2** (Volume 9, Corollary 9.5.36). In the data of Target T5 with `λ₂ < ∞`, that is a finite distance of `t₂` from `E`, let `c₀ ∈ K₀`. Then no affine tower in `F^h` under (H1) and (H2) starts at `t₂ - c₀`. The proof uses `K₀ ⊆ E`. -/
theorem ne_sub_two (h : IsAffineIsoclinicTower W.valuation p L e a κ c s)
    (hD : T5Data k W x t₁ t₂) (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (hK : ∀ n, ∀ i < e n, a n i ∈ baseField k x) {b : W.ValueGroup} (hb : b < 1)
    (hab : ∀ n, ∀ i < e n, W.valuation (a n i) ≤ b) (hcK : ∀ n, c n ∈ baseField k x)
    (hcb : ∀ n, ∃ γ : k, W.valuation (c n - algebraMap k Ω γ) ≤ b)
    (hfin₂ : HasFiniteDistance W (firstField k x t₁) t₂) {c₀ : Ω} (hc₀ : c₀ ∈ baseField k x) :
    s 0 ≠ t₂ - c₀ :=
  h.ne_sub_of_hasFiniteDistance hD hs hK hb hab hcK hcb baseField_le_firstField hfin₂ hc₀

end IsAffineIsoclinicTower

end Data

end T5AffineTower

end Singularity
