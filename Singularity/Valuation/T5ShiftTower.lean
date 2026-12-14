/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5DiscreteTower

/-!
# Shifts of an affine isoclinic tower and constants of negative value

This file is part of the Lean work on Target T5 (milestone S13, issue #678), block (a) of box G8. It proves Volume 9, Proposition 9.5.41, and Corollary 9.5.39, part 3, of the handbook. It also proves the limit of the distances in Proposition 9.5.38, part 2, in valuation form. These results split an infinite affine tower with coefficients and constants in `K₀` into two cases. In the first case a shift by elements of `K₀` has constants of value at least `0`. In the second case each shift has generators and infinitely many constants of negative value.

All fields are intermediate fields of an algebraically closed field `Ω` of characteristic `p` with a valuation subring `W`, as in `Singularity/Valuation/T5Data.lean`. The values are in multiplicative notation. So the additive statement `ν(z) > 0` is `W.valuation z < 1`, the additive statement `ν(z) ≥ 0` is `W.valuation z ≤ 1`, and the additive statement `ν(z) < 0` is `1 < W.valuation z`. We write `K₀ = k(x)` (`T5Data.baseField`) and `F^h` for the henselization of `F = k(x, t₁, t₂)` (`T5Data.secondField`) in `Ω`.

1. **The shift of a move** (`T5Isoclinic.IsIsoclinicMove.sub`). Let a move go from `s` to `s'` over `L` with the polynomial `A`, and let `d ∈ L`. Then there is a move from `s - A(d)` to `s' - d` over `L` with the same polynomial. The polynomial `A` is additive, so `A(s' - d) = s - A(d)`. The element `s' - d` is not in `L`, and it has no best approximation in `L` (`T5Isoclinic.HasNoBestApprox.sub`).
2. **The shift of a tower** (`T5AffineTower.IsAffineIsoclinicTower.sub`, Proposition 9.5.41, part 1). Let `s` be an affine tower, and let `d (n + 1) ∈ L n` for each `n`. Then `n ↦ s n - d n` is an affine tower with the same polynomials and the constants `c' n = c n + A_n(d (n + 1)) - d n` (`T5AffineTower.shiftConst`). The handbook writes `c'_n = c_n + A_n(d_n) - d_(n - 1)` with the index of the handbook. If the constants, the coefficients and the `d n` lie in `K₀`, then `c' n ∈ K₀` (`T5AffineTower.shiftConst_mem`). The values `w (s n - d n - y)` with `y ∈ K₀` are the values `w (s n - y)` with `y ∈ K₀` (`T5AffineTower.image_valuation_sub_sub`). So the shift does not change the distance `μ_n` of `s n` from `K₀`.
3. **The equivalence** (`T5AffineTower.IsAffineIsoclinicTower.tfae`, Proposition 9.5.41, part 2). Let `s` be an affine tower in `F^h` with `K₀ ≤ L n`, and with coefficients and constants in `K₀`. The five conditions (a) to (e) are equivalent. The condition `μ_n > 0` is `∃ y ∈ K₀, w (s n - y) < 1`, because a supremum is positive if and only if one of its values is positive. The proof uses three facts. A generator `s (n + 1)` has no best approximation in `K₀`, because `F^h` is immediate over `K₀` and `s (n + 1) ∉ L n` (`T5AffineTower.IsAffineIsoclinicTower.hasNoBestApprox_baseField`). A positive distance at `N` gives a positive distance at each `n ≤ N` (`T5AffineTower.IsAffineIsoclinicTower.exists_valuation_sub_lt_one_of_le`), by Proposition 9.5.38, part 2. A shift with constants of value at least `0` has generators of value at least `0`, by Proposition 9.5.35, part 1.
4. **The limit of the distances** (`T5AffineTower.IsAffineIsoclinicTower.exists_forall_lt_valuation_sub`, Proposition 9.5.38, part 2, and Proposition 9.5.41, part 3). For each `b < 1` there is `N` with `b < w (s n - y)` for each `n ≥ N` and each `y ∈ K₀`. That is, `μ_n ≤ β` for large `n`. A bound `w (s (1 + j) - y) ≤ b` gives `y' ∈ K₀` with `w (s 1 - y') ≤ b ^ (j + 1)` (`T5AffineTower.IsAffineIsoclinicTower.exists_valuation_sub_le_pow`), because each `q_n` is at least `2`. The first move puts `s 1` at a finite distance from `K₀`, and the values are archimedean.
5. **Corollary 9.5.39, part 3** (`T5AffineTower.IsAffineIsoclinicTower.exists_residue_const`). Let `s` be an affine tower in `F^h` with `K₀ ≤ L 0`, coefficients and constants in `K₀`, and `w (c n) ≤ 1`. Then there are residues `ρ n ∈ k` with `w (c n - ρ n) < 1`, each coefficient has `w (a n i) < 1`, and for each `b < 1` some coefficient or some difference `c n - ρ n` has a value above `b`. This is the statement that the infimum of the additive values is `0`. Otherwise (H1) and (H2) hold with `b`, and Corollary 9.5.39, part 1, gives a contradiction (`T5AffineTower.IsAffineIsoclinicTower.exists_lt_valuation_coeff_or_sub`).
6. **The two cases** (Proposition 9.5.41, parts 3 and 4). If the conditions hold, a shift as in (a) has `w (s n - d n) ≤ 1` (`T5AffineTower.IsAffineIsoclinicTower.valuation_sub_le_one_of_shiftConst`), `κ n < 1` (`T5AffineTower.IsAffineIsoclinicTower.slope_lt_one_of_shiftConst`), and its constants satisfy Corollary 9.5.39, part 3 (`T5AffineTower.IsAffineIsoclinicTower.exists_residue_shiftConst`). If the conditions fail, there is `n₀ ≥ 1` with `1 < w (s n - y)` for each `n ≥ n₀` and each `y ∈ K₀`, and each shift has `1 < w (c' n)` for infinitely many `n` (`T5AffineTower.IsAffineIsoclinicTower.exists_one_lt_valuation_sub`).

## Main results

* `T5Isoclinic.IsIsoclinicMove.sub`, `T5AffineTower.IsAffineIsoclinicTower.sub`, `T5AffineTower.shiftConst_mem` and `T5AffineTower.image_valuation_sub_sub`: Proposition 9.5.41, part 1.
* `T5AffineTower.IsAffineIsoclinicTower.tfae`: Proposition 9.5.41, part 2.
* `T5AffineTower.IsAffineIsoclinicTower.exists_forall_lt_valuation_sub`, `T5AffineTower.IsAffineIsoclinicTower.valuation_sub_le_one_of_shiftConst`, `T5AffineTower.IsAffineIsoclinicTower.slope_lt_one_of_shiftConst` and `T5AffineTower.IsAffineIsoclinicTower.exists_residue_shiftConst`: Proposition 9.5.41, part 3.
* `T5AffineTower.IsAffineIsoclinicTower.exists_one_lt_valuation_sub`: Proposition 9.5.41, part 4.
* `T5AffineTower.IsAffineIsoclinicTower.exists_lt_valuation_coeff_or_sub` and `T5AffineTower.IsAffineIsoclinicTower.exists_residue_const`: Corollary 9.5.39, part 3.

## The choices

* The file does not state the distances `μ_n` as real numbers. The condition `μ_n > 0` is `∃ y ∈ K₀, w (s n - y) < 1`. The condition (e) is `∃ y ∈ K₀, w (s n - y) ≤ 1`. The equality of the distances in part 1 is the equality of the sets of values. The limit `μ_n → 0` is the statement that for each `b < 1` the bound `b < w (s n - y)` holds for all `y ∈ K₀` and all large `n`. With the condition (c), this is the limit `0`.
* The infimum `0` of Corollary 9.5.39, part 3, is the statement that for each value `b < 1` of `W` some coefficient or some difference `c n - ρ n` has a value above `b`. The values of `Ω` are dense in the real line, because `Ω` is algebraically closed, so this is the statement for each real `β > 0`.
* The indices are the indices of `T5AffineTower.IsAffineIsoclinicTower`. The handbook writes `A_(n + 1)` and `c_(n + 1)` for the polynomial and the constant of the step from `s (n + 1)` to `s n`, and the file writes `A_n` and `c n`. So the condition `ν(c'_n) ≥ 0` for each `n ≥ 1` of the handbook is `w (c' n) ≤ 1` for each `n` in the file.
* The handbook takes `N(U)` as the base field of a move, and `K₀ ⊆ N(U)`. A move of `T5Isoclinic.IsIsoclinicMove` has a henselian field `L` with no relation to `K₀`. So the results ask `K₀ ≤ L n` for each `n`. Corollary 9.5.39, part 3, uses this only for the first move, so it asks `K₀ ≤ L 0`.
* The shift of a tower (`T5AffineTower.IsAffineIsoclinicTower.sub`) asks only `d (n + 1) ∈ L n`. There is no condition on `d 0`.
* Corollary 9.5.39, part 3, does not use `w (c n) ≤ 1` for the infimum. The file uses it only for the residues `ρ n` and for the values of the coefficients.

## What is not proved

* The file does not decide which case of Proposition 9.5.41 occurs. It does not show that an infinite affine tower of either kind exists in `F^h`.
* Proposition 9.5.38, part 4 (no move when `m = 1`), is not in Lean.
* The file does not show that the moves of the alternating exchange of Section 3.59 are affine isoclinic additive moves. Box G8 (the second level exchange), Target T5 and resolution in dimension 4 (`Res(p, 4)`) stay open.

## References

* The handbook, Volume 9, Proposition 9.5.41, Corollary 9.5.39 and Proposition 9.5.38.
* The handbook, Volume 9, Lemma 9.5.31, Proposition 9.5.35 and Remark 9.5.42.
* The plan of Target T5 (issue #678): block (a) of box G8.
-/

open IntermediateField

namespace Singularity

/-! ### The shift of a move -/

namespace T5Isoclinic

section Move

variable {K Ω Γ₀ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ₀]
  {w : Valuation Ω Γ₀} {L : IntermediateField K Ω}

/-- **No best approximation after a shift** (Volume 9, Proposition 9.5.41, proof of part 1). Let `s` have no best approximation in `L`, and let `d ∈ L`. Then `s - d` has no best approximation in `L`. -/
theorem HasNoBestApprox.sub {s : Ω} (h : HasNoBestApprox w L s) {d : Ω} (hd : d ∈ L) :
    HasNoBestApprox w L (s - d) := by
  intro y hy
  obtain ⟨y', hy', hlt⟩ := h (d + y) (L.add_mem hd hy)
  refine ⟨y' - d, L.sub_mem hy' hd, ?_⟩
  rwa [sub_sub_sub_cancel_right, sub_sub]

variable {p : ℕ} [Fact p.Prime] [CharP Ω p] {e : ℕ} {a : ℕ → Ω} {κ : Γ₀} {s s' : Ω}

/-- **The shift of a move** (Volume 9, Proposition 9.5.41, part 1). Let a move go from `s` to `s'` over `L` with the polynomial `A`, and let `d ∈ L`. Then there is a move from `s - A(d)` to `s' - d` over `L` with the same polynomial and the same slope. The polynomial `A` is additive, so `A(s' - d) = s - A(d)`. -/
theorem IsIsoclinicMove.sub (h : IsIsoclinicMove w p L e a κ s s') {d : Ω} (hd : d ∈ L) :
    IsIsoclinicMove w p L e a κ (s - (additivePoly p e a).eval d) (s' - d) where
  isHenselianIn := h.isHenselianIn
  isIsoclinicAdditive := h.isIsoclinicAdditive
  mem := L.sub_mem h.mem (T5IsoclinicLimit.eval_additivePoly_mem h.isIsoclinicAdditive.mem hd)
  eval_eq := by rw [eval_sub_additivePoly, h.eval_eq]
  not_mem := fun hm => h.not_mem (by simpa using L.add_mem hm hd)
  hasNoBestApprox := h.hasNoBestApprox.sub hd

end Move

end T5Isoclinic

namespace T5AffineTower

open T5Isoclinic T5Data T5IsoclinicLimit

/-! ### The shift of a tower -/

section Shift

variable {K Ω Γ₀ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ₀]

/-- **The constants of a shift** (Volume 9, Proposition 9.5.41, part 1). The shift of an affine tower by `d` has the constant `c' n = c n + A_n(d (n + 1)) - d n` at the step from `s n - d n` to `s (n + 1) - d (n + 1)`. The handbook writes `c'_n = c_n + A_n(d_n) - d_(n - 1)`. -/
noncomputable def shiftConst (p : ℕ) (e : ℕ → ℕ) (a : ℕ → ℕ → Ω) (c d : ℕ → Ω) (n : ℕ) : Ω :=
  c n + (additivePoly p (e n) (a n)).eval (d (n + 1)) - d n

/-- **The constants of a shift lie in the field** (Volume 9, Proposition 9.5.41, part 1). If `c n`, the coefficients of `A_n`, `d n` and `d (n + 1)` lie in `M`, then `c' n` lies in `M`. -/
theorem shiftConst_mem {M : IntermediateField K Ω} {p : ℕ} {e : ℕ → ℕ} {a : ℕ → ℕ → Ω}
    {c d : ℕ → Ω} {n : ℕ} (hK : ∀ i < e n, a n i ∈ M) (hc : c n ∈ M) (hd₀ : d n ∈ M)
    (hd₁ : d (n + 1) ∈ M) : shiftConst p e a c d n ∈ M :=
  sub_mem (add_mem hc (eval_additivePoly_mem hK hd₁)) hd₀

/-- **A shift does not change the distance** (Volume 9, Proposition 9.5.41, part 1). Let `d ∈ M`. Then the values `w (z - d - y)` with `y ∈ M` are the values `w (z - y)` with `y ∈ M`. So `z - d` and `z` have the same distance from `M`. -/
theorem image_valuation_sub_sub (w : Valuation Ω Γ₀) {M : IntermediateField K Ω} {z d : Ω}
    (hd : d ∈ M) :
    (fun y => w (z - d - y)) '' (M : Set Ω) = (fun y => w (z - y)) '' (M : Set Ω) := by
  ext g
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨d + y, M.add_mem hd hy, ?_⟩
    show w (z - (d + y)) = w (z - d - y)
    rw [sub_sub]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y - d, M.sub_mem hy hd, ?_⟩
    show w (z - d - (y - d)) = w (z - y)
    rw [sub_sub_sub_cancel_right]

variable {w : Valuation Ω Γ₀} {p : ℕ} [Fact p.Prime] [CharP Ω p] {L : ℕ → IntermediateField K Ω}
  {e : ℕ → ℕ} {a : ℕ → ℕ → Ω} {κ : ℕ → Γ₀} {c s : ℕ → Ω}

/-- **The shift of a tower** (Volume 9, Proposition 9.5.41, part 1). Let `s` be an affine tower, and let `d (n + 1) ∈ L n` for each `n`. Then `n ↦ s n - d n` is an affine tower with the same fields, polynomials and slopes, and with the constants `shiftConst p e a c d`. -/
theorem IsAffineIsoclinicTower.sub (h : IsAffineIsoclinicTower w p L e a κ c s) {d : ℕ → Ω}
    (hd : ∀ n, d (n + 1) ∈ L n) :
    IsAffineIsoclinicTower w p L e a κ (shiftConst p e a c d) (fun n => s n - d n) := fun n => by
  have e1 : s n - d n - shiftConst p e a c d n =
      s n - c n - (additivePoly p (e n) (a n)).eval (d (n + 1)) := by
    unfold shiftConst
    ring
  show IsIsoclinicMove w p (L n) (e n) (a n) (κ n) (s n - d n - shiftConst p e a c d n)
    (s (n + 1) - d (n + 1))
  rw [e1]
  exact (h n).sub (hd n)

end Shift

/-! ### Proposition 9.5.41 -/

section Data

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {W : ValuationSubring Ω}
  {m : ℕ} {x : Fin m → Ω} {t₁ t₂ : Ω} {p : ℕ} [Fact p.Prime] [CharP Ω p]
  {L : ℕ → IntermediateField k Ω} {e : ℕ → ℕ} {a : ℕ → ℕ → Ω} {κ : ℕ → W.ValueGroup}
  {c s : ℕ → Ω}

/-- **A shift stays in `F^h`.** Let `z ∈ F^h` and `d ∈ K₀`. Then `z - d ∈ F^h`. -/
theorem sub_mem_henselization {z d : Ω}
    (hz : z ∈ henselization W.valuation (secondField k x t₁ t₂)) (hd : d ∈ baseField k x) :
    z - d ∈ henselization W.valuation (secondField k x t₁ t₂) :=
  sub_mem hz (baseField_le_henselization hd)

namespace IsAffineIsoclinicTower

omit [Fact p.Prime] [CharP Ω p] in
/-- **No best approximation in `K₀`** (Volume 9, Proposition 9.5.41, proof). In the data of Target T5, let `s` be an affine tower in `F^h` with `K₀ ≤ L n`. Then `s (n + 1)` has no best approximation in `K₀`. The field `F^h` is immediate over `K₀`, and `s (n + 1) ∉ K₀`, because `s (n + 1) ∉ L n`. -/
theorem hasNoBestApprox_baseField (h : IsAffineIsoclinicTower W.valuation p L e a κ c s)
    (hD : T5Data k W x t₁ t₂) (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    {n : ℕ} (hKL : baseField k x ≤ L n) : HasNoBestApprox W.valuation (baseField k x) (s (n + 1)) :=
  hasNoBestApprox_of_isImmediateOver W baseField_le_henselization hD.isImmediateOver_henselization
    (hs (n + 1)) fun hm => (h n).not_mem (hKL hm)

/-- **A positive distance goes down the tower** (Volume 9, Proposition 9.5.41, proof of part 2, (d) gives (c)). Let `s` be an affine tower with `K₀ ≤ L n`, and with coefficients and constants in `K₀`. If `w (s N - y) < 1` for some `y ∈ K₀`, then for each `n ≤ N` there is `y' ∈ K₀` with `w (s n - y') < 1`. That is, `μ_N > 0` gives `μ_n > 0`. -/
theorem exists_valuation_sub_lt_one_of_le (h : IsAffineIsoclinicTower W.valuation p L e a κ c s)
    (hKL : ∀ n, baseField k x ≤ L n) (hK : ∀ n, ∀ i < e n, a n i ∈ baseField k x)
    (hcK : ∀ n, c n ∈ baseField k x) {n N : ℕ} (hnN : n ≤ N)
    (hpos : ∃ y ∈ baseField k x, W.valuation (s N - y) < 1) :
    ∃ y ∈ baseField k x, W.valuation (s n - y) < 1 := by
  have hp : p.Prime := Fact.out
  have key : ∀ j n, (∃ y ∈ baseField k x, W.valuation (s (n + j) - y) < 1) →
      ∃ y ∈ baseField k x, W.valuation (s n - y) < 1 := by
    intro j
    induction j with
    | zero => exact fun n h0 => by simpa using h0
    | succ j ih =>
      intro n hj
      have e1 : n + 1 + j = n + (j + 1) := by omega
      obtain ⟨y, hy, hy1⟩ := ih (n + 1) (by rw [e1]; exact hj)
      obtain ⟨y', hy', heq⟩ := h.exists_valuation_sub_eq (hKL n) (hK n) (hcK n) hy
      refine ⟨y', hy', ?_⟩
      rw [heq]
      calc W.valuation (s (n + 1) - y) ^ (p ^ e n) ≤ W.valuation (s (n + 1) - y) ^ 1 :=
            pow_le_pow_right_of_le_one' hy1.le (Nat.one_le_pow _ _ hp.pos)
        _ = W.valuation (s (n + 1) - y) := pow_one _
        _ < 1 := hy1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnN
  exact key j n hpos

/-- **The generators of a shift are integral** (Volume 9, Proposition 9.5.41, proof of part 2, (b) gives (d), and part 3). In the data of Target T5, let `s` be an affine tower in `F^h` with `K₀ ≤ L n`, and let `d n ∈ K₀`. If the shift by `d` has `w (c' n) ≤ 1` for each `n ≥ n₁`, then `w (s n - d n) ≤ 1` for each `n ≥ n₁`. This is Proposition 9.5.35, part 1, for the shift from the index `n₁` on. -/
theorem valuation_sub_le_one_of_shiftConst (h : IsAffineIsoclinicTower W.valuation p L e a κ c s)
    (hD : T5Data k W x t₁ t₂) (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (hKL : ∀ n, baseField k x ≤ L n) {d : ℕ → Ω} (hd : ∀ n, d n ∈ baseField k x) {n₁ : ℕ}
    (hc : ∀ n, n₁ ≤ n → W.valuation (shiftConst p e a c d n) ≤ 1) {n : ℕ} (hn : n₁ ≤ n) :
    W.valuation (s n - d n) ≤ 1 := by
  have h' := (h.sub fun n => hKL n (hd (n + 1))).shift n₁
  obtain ⟨j, rfl⟩ : ∃ j, n = j + n₁ := ⟨n - n₁, by omega⟩
  exact h'.valuation_le_one hD (fun j => sub_mem_henselization (hs (j + n₁)) (hd (j + n₁)))
    (fun j => hc (j + n₁) (Nat.le_add_left n₁ j)) j

/-- **Integral generators give integral constants** (Volume 9, Proposition 9.5.41, proof of part 2, (e) gives (a)). Let `s` be an affine tower with `K₀ ≤ L n`, and let `d n ∈ K₀` have `w (s n - d n) ≤ 1` for each `n`. Then the shift by `d` has `w (c' n) ≤ 1` for each `n`. The shifted move gives `w (s n - d n - c' n) = w (s (n + 1) - d (n + 1)) ^ q_n ≤ 1`. -/
theorem valuation_shiftConst_le_one (h : IsAffineIsoclinicTower W.valuation p L e a κ c s)
    (hKL : ∀ n, baseField k x ≤ L n) {d : ℕ → Ω} (hd : ∀ n, d n ∈ baseField k x)
    (hd1 : ∀ n, W.valuation (s n - d n) ≤ 1) (n : ℕ) :
    W.valuation (shiftConst p e a c d n) ≤ 1 := by
  have hm : IsIsoclinicMove W.valuation p (L n) (e n) (a n) (κ n)
      (s n - d n - shiftConst p e a c d n) (s (n + 1) - d (n + 1)) :=
    h.sub (fun n => hKL n (hd (n + 1))) n
  have e1 : shiftConst p e a c d n = (s n - d n) - (s n - d n - shiftConst p e a c d n) := by ring
  rw [e1]
  refine W.valuation.map_sub_le (hd1 n) ?_
  rw [hm.valuation_eq]
  exact pow_le_one' (hd1 (n + 1)) _

/-- **The five conditions** (Volume 9, Proposition 9.5.41, part 2). In the data of Target T5, let `s` be an affine tower in `F^h` with `K₀ ≤ L n` for each `n`, and with coefficients and constants in `K₀`. The following conditions are equivalent.

* (a) Some shift by `d n ∈ K₀` has `w (c' n) ≤ 1`, that is `ν(c' n) ≥ 0`, for each `n`.
* (b) Some shift by `d n ∈ K₀` has `w (c' n) ≤ 1` for each `n ≥ n₁`.
* (c) For each `n` there is `y ∈ K₀` with `w (s n - y) < 1`, that is `μ_n > 0`.
* (d) For infinitely many `n` there is `y ∈ K₀` with `w (s n - y) < 1`.
* (e) For each `n` there is `y ∈ K₀` with `w (s n - y) ≤ 1`, that is `ν(s n - y) ≥ 0`. -/
theorem tfae (h : IsAffineIsoclinicTower W.valuation p L e a κ c s) (hD : T5Data k W x t₁ t₂)
    (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (hKL : ∀ n, baseField k x ≤ L n) (hK : ∀ n, ∀ i < e n, a n i ∈ baseField k x)
    (hcK : ∀ n, c n ∈ baseField k x) :
    List.TFAE
      [∃ d : ℕ → Ω, (∀ n, d n ∈ baseField k x) ∧
          ∀ n, W.valuation (shiftConst p e a c d n) ≤ 1,
        ∃ d : ℕ → Ω, (∀ n, d n ∈ baseField k x) ∧
          ∃ n₁, ∀ n, n₁ ≤ n → W.valuation (shiftConst p e a c d n) ≤ 1,
        ∀ n, ∃ y ∈ baseField k x, W.valuation (s n - y) < 1,
        ∀ N, ∃ n, N ≤ n ∧ ∃ y ∈ baseField k x, W.valuation (s n - y) < 1,
        ∀ n, ∃ y ∈ baseField k x, W.valuation (s n - y) ≤ 1] := by
  tfae_have 1 → 2 := fun ⟨d, hd, hc⟩ => ⟨d, hd, 0, fun n _ => hc n⟩
  tfae_have 2 → 4 := by
    rintro ⟨d, hd, n₁, hc⟩ N
    obtain ⟨y', hy', hlt⟩ :=
      h.hasNoBestApprox_baseField hD hs (n := N + n₁) (hKL _) (d (N + n₁ + 1)) (hd _)
    exact ⟨N + n₁ + 1, by omega, y', hy',
      hlt.trans_le (h.valuation_sub_le_one_of_shiftConst hD hs hKL hd hc (by omega))⟩
  tfae_have 4 → 3 := by
    intro h4 n
    obtain ⟨N, hN, hpos⟩ := h4 n
    exact h.exists_valuation_sub_lt_one_of_le hKL hK hcK hN hpos
  tfae_have 3 → 5 := fun h3 n => by
    obtain ⟨y, hy, h1⟩ := h3 n
    exact ⟨y, hy, h1.le⟩
  tfae_have 5 → 1 := by
    intro h5
    choose d hd hd1 using h5
    exact ⟨d, hd, h.valuation_shiftConst_le_one hKL hd hd1⟩
  tfae_finish

/-- **A bound goes down the tower** (Volume 9, Proposition 9.5.38, proof of part 2). Let `s` be an affine tower with `K₀ ≤ L n`, and with coefficients and constants in `K₀`, and let `b < 1`. If `y ∈ K₀` has `w (s (n + j) - y) ≤ b`, then there is `y' ∈ K₀` with `w (s n - y') ≤ b ^ (j + 1)`. Each step raises the value to the power `q_n ≥ 2`. -/
theorem exists_valuation_sub_le_pow (h : IsAffineIsoclinicTower W.valuation p L e a κ c s)
    (hKL : ∀ n, baseField k x ≤ L n) (hK : ∀ n, ∀ i < e n, a n i ∈ baseField k x)
    (hcK : ∀ n, c n ∈ baseField k x) {b : W.ValueGroup} (hb : b < 1) :
    ∀ j n, ∀ y ∈ baseField k x, W.valuation (s (n + j) - y) ≤ b →
      ∃ y' ∈ baseField k x, W.valuation (s n - y') ≤ b ^ (j + 1) := by
  have hp : p.Prime := Fact.out
  intro j
  induction j with
  | zero => exact fun n y hy hle => ⟨y, hy, by simpa using hle⟩
  | succ j ih =>
    intro n y hy hle
    have e1 : n + 1 + j = n + (j + 1) := by omega
    obtain ⟨y'', hy'', hle''⟩ := ih (n + 1) y hy (by rw [e1]; exact hle)
    obtain ⟨y', hy', heq⟩ := h.exists_valuation_sub_eq (hKL n) (hK n) (hcK n) hy''
    refine ⟨y', hy', ?_⟩
    rw [heq]
    have hBb : W.valuation (s (n + 1) - y'') ≤ b :=
      hle''.trans ((pow_le_pow_right_of_le_one' hb.le (Nat.le_add_left 1 j)).trans_eq (pow_one b))
    have h2 : 2 ≤ p ^ e n :=
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ e n := Nat.pow_le_pow_right hp.pos (h n).isIsoclinicAdditive.one_le
    calc W.valuation (s (n + 1) - y'') ^ (p ^ e n) ≤ W.valuation (s (n + 1) - y'') ^ 2 :=
          pow_le_pow_right_of_le_one' (hBb.trans hb.le) h2
      _ = W.valuation (s (n + 1) - y'') * W.valuation (s (n + 1) - y'') := sq _
      _ ≤ b * b ^ (j + 1) := mul_le_mul' hBb hle''
      _ = b ^ (j + 1 + 1) := (pow_succ' b (j + 1)).symm

/-- **The distances tend to `0`** (Volume 9, Proposition 9.5.38, part 2, and Proposition 9.5.41, part 3). In the data of Target T5, let `s` be an affine tower with `K₀ ≤ L n`, and with coefficients and constants in `K₀`. Then for each `b < 1` there is `N` with `b < w (s n - y)` for each `n ≥ N` and each `y ∈ K₀`. That is, for each `β > 0` the distance `μ_n` is at most `β` for large `n`. The first move puts `s 1` at a finite distance from `K₀`, and the values are archimedean. -/
theorem exists_forall_lt_valuation_sub (h : IsAffineIsoclinicTower W.valuation p L e a κ c s)
    (hD : T5Data k W x t₁ t₂) (hKL : ∀ n, baseField k x ≤ L n)
    (hK : ∀ n, ∀ i < e n, a n i ∈ baseField k x) (hcK : ∀ n, c n ∈ baseField k x)
    {b : W.ValueGroup} (hb : b < 1) :
    ∃ N, ∀ n, N ≤ n → ∀ y ∈ baseField k x, b < W.valuation (s n - y) := by
  obtain ⟨z, hz0, hz⟩ := (h 0).hasFiniteDistance (hKL 0)
  obtain ⟨π, hπ⟩ := W.valuation_surjective b
  obtain ⟨N, hN⟩ := hD.isRealValued.exists_pow_lt π z (by rw [hπ]; exact hb) hz0
  rw [hπ] at hN
  refine ⟨N + 1, fun n hn y hy => ?_⟩
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨j, rfl⟩ : ∃ j, n = 1 + j := ⟨n - 1, by omega⟩
  obtain ⟨y', hy', hy'le⟩ := h.exists_valuation_sub_le_pow hKL hK hcK hb j 1 y hy hle
  have hpow : b ^ (j + 1) ≤ b ^ N := pow_le_pow_right_of_le_one' hb.le (by omega)
  exact lt_irrefl _ (((hz y' hy').trans (hy'le.trans hpow)).trans_lt hN)

/-! ### Corollary 9.5.39, part 3 -/

/-- **The values of the coefficients and constants come close to `0`** (Volume 9, Corollary 9.5.39, part 3). In the data of Target T5, let `s` be an affine tower in `F^h` with `K₀ ≤ L 0`, and with coefficients and constants in `K₀`. Let `ρ n ∈ k`. Then for each `b < 1` some coefficient `a n i` or some difference `c n - ρ n` has a value above `b`. Otherwise (H1) and (H2) hold with `b`, and Corollary 9.5.39, part 1, gives a contradiction. -/
theorem exists_lt_valuation_coeff_or_sub (h : IsAffineIsoclinicTower W.valuation p L e a κ c s)
    (hD : T5Data k W x t₁ t₂) (hKL : baseField k x ≤ L 0)
    (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (hK : ∀ n, ∀ i < e n, a n i ∈ baseField k x) (hcK : ∀ n, c n ∈ baseField k x) (ρ : ℕ → k)
    {b : W.ValueGroup} (hb : b < 1) :
    (∃ n, ∃ i < e n, b < W.valuation (a n i)) ∨
      ∃ n, b < W.valuation (c n - algebraMap k Ω (ρ n)) := by
  by_contra hne
  push Not at hne
  obtain ⟨hab, hcb⟩ := hne
  exact not_isAffineIsoclinicTower hD hKL hs hK hb hab hcK (fun n => ⟨ρ n, hcb n⟩) h

/-- **Corollary 9.5.39, part 3** (Volume 9). In the data of Target T5, let `s` be an affine tower in `F^h` with `K₀ ≤ L 0`, with coefficients and constants in `K₀`, and with `w (c n) ≤ 1`, that is `ν(c n) ≥ 0`. Then there are `ρ n ∈ k` with the residues of `c n`, that is `w (c n - ρ n) < 1`. Each coefficient has `w (a n i) < 1`. For each `b < 1` some coefficient or some difference `c n - ρ n` has a value above `b`. So the infimum of the additive values of the nonzero coefficients and differences is `0`. -/
theorem exists_residue_const (h : IsAffineIsoclinicTower W.valuation p L e a κ c s)
    (hD : T5Data k W x t₁ t₂) (hKL : baseField k x ≤ L 0)
    (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (hK : ∀ n, ∀ i < e n, a n i ∈ baseField k x) (hcK : ∀ n, c n ∈ baseField k x)
    (hc : ∀ n, W.valuation (c n) ≤ 1) :
    ∃ ρ : ℕ → k, (∀ n, W.valuation (c n - algebraMap k Ω (ρ n)) < 1) ∧
      (∀ n, ∀ i < e n, W.valuation (a n i) < 1) ∧
      ∀ b : W.ValueGroup, b < 1 → (∃ n, ∃ i < e n, b < W.valuation (a n i)) ∨
        ∃ n, b < W.valuation (c n - algebraMap k Ω (ρ n)) := by
  choose ρ hρ using fun n => exists_valuation_sub_lt hD (baseField_le_henselization (hcK n)) (hc n)
  exact ⟨ρ, hρ, fun n _ hi => h.valuation_coeff_lt_one hD hs hc n hi,
    fun _ hb => h.exists_lt_valuation_coeff_or_sub hD hKL hs hK hcK ρ hb⟩

/-! ### Proposition 9.5.41, parts 3 and 4 -/

/-- **The slopes of a shift as in (a)** (Volume 9, Proposition 9.5.41, part 3). In the data of Target T5, let `s` be an affine tower in `F^h` with `K₀ ≤ L n`, and let the shift by `d n ∈ K₀` have `w (c' n) ≤ 1` for each `n`. Then `κ n < 1`, that is `κ n > 0`, for each `n`. With `n₁ = 0`, `valuation_sub_le_one_of_shiftConst` gives `w (s n - d n) ≤ 1`. -/
theorem slope_lt_one_of_shiftConst (h : IsAffineIsoclinicTower W.valuation p L e a κ c s)
    (hD : T5Data k W x t₁ t₂) (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (hKL : ∀ n, baseField k x ≤ L n) {d : ℕ → Ω} (hd : ∀ n, d n ∈ baseField k x)
    (hc : ∀ n, W.valuation (shiftConst p e a c d n) ≤ 1) (n : ℕ) : κ n < 1 :=
  (h.sub fun n => hKL n (hd (n + 1))).slope_lt_one hD
    (fun n => sub_mem_henselization (hs n) (hd n)) hc n

/-- **Corollary 9.5.39, part 3, for a shift as in (a)** (Volume 9, Proposition 9.5.41, part 3). In the data of Target T5, let `s` be an affine tower in `F^h` with `K₀ ≤ L n`, and with coefficients and constants in `K₀`. Let the shift by `d n ∈ K₀` have `w (c' n) ≤ 1` for each `n`. Then the coefficients and the constants `c' n` of the shift satisfy Corollary 9.5.39, part 3. -/
theorem exists_residue_shiftConst (h : IsAffineIsoclinicTower W.valuation p L e a κ c s)
    (hD : T5Data k W x t₁ t₂) (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (hKL : ∀ n, baseField k x ≤ L n) (hK : ∀ n, ∀ i < e n, a n i ∈ baseField k x)
    (hcK : ∀ n, c n ∈ baseField k x) {d : ℕ → Ω} (hd : ∀ n, d n ∈ baseField k x)
    (hc : ∀ n, W.valuation (shiftConst p e a c d n) ≤ 1) :
    ∃ ρ : ℕ → k, (∀ n, W.valuation (shiftConst p e a c d n - algebraMap k Ω (ρ n)) < 1) ∧
      (∀ n, ∀ i < e n, W.valuation (a n i) < 1) ∧
      ∀ b : W.ValueGroup, b < 1 → (∃ n, ∃ i < e n, b < W.valuation (a n i)) ∨
        ∃ n, b < W.valuation (shiftConst p e a c d n - algebraMap k Ω (ρ n)) :=
  (h.sub fun n => hKL n (hd (n + 1))).exists_residue_const hD (hKL 0)
    (fun n => sub_mem_henselization (hs n) (hd n)) hK
    (fun n => shiftConst_mem (hK n) (hcK n) (hd n) (hd (n + 1))) hc

/-- **The second case** (Volume 9, Proposition 9.5.41, part 4). In the data of Target T5, let `s` be an affine tower in `F^h` with `K₀ ≤ L n`, and with coefficients and constants in `K₀`. Let condition (c) fail. Then there is `n₀ ≥ 1` with `1 < w (s n - y)`, that is `ν(s n - y) < 0`, for each `n ≥ n₀` and each `y ∈ K₀`. In particular each shift has `1 < w (s n - d n)` for `n ≥ n₀`. Each shift by `d n ∈ K₀` has `1 < w (c' n)` for infinitely many `n`. -/
theorem exists_one_lt_valuation_sub (h : IsAffineIsoclinicTower W.valuation p L e a κ c s)
    (hD : T5Data k W x t₁ t₂) (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (hKL : ∀ n, baseField k x ≤ L n) (hK : ∀ n, ∀ i < e n, a n i ∈ baseField k x)
    (hcK : ∀ n, c n ∈ baseField k x)
    (hneg : ¬ ∀ n, ∃ y ∈ baseField k x, W.valuation (s n - y) < 1) :
    ∃ n₀, 1 ≤ n₀ ∧ (∀ n, n₀ ≤ n → ∀ y ∈ baseField k x, 1 < W.valuation (s n - y)) ∧
      ∀ d : ℕ → Ω, (∀ n, d n ∈ baseField k x) →
        ∀ n₁, ∃ n, n₁ ≤ n ∧ 1 < W.valuation (shiftConst p e a c d n) := by
  have H := h.tfae hD hs hKL hK hcK
  have h4 : ¬ ∀ N, ∃ n, N ≤ n ∧ ∃ y ∈ baseField k x, W.valuation (s n - y) < 1 :=
    fun h4 => hneg ((H.out 3 4).2 h4)
  push Not at h4
  obtain ⟨N, hN⟩ := h4
  refine ⟨N + 1, Nat.le_add_left 1 N, fun n hn y hy => ?_, fun d hd n₁ => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    obtain ⟨y', hy', hlt⟩ := h.hasNoBestApprox_baseField hD hs (hKL j) y hy
    exact (hN (j + 1) (by omega) y' hy').trans_lt hlt
  · by_contra hc
    push Not at hc
    have hb : ∃ d : ℕ → Ω, (∀ n, d n ∈ baseField k x) ∧
        ∃ n₁, ∀ n, n₁ ≤ n → W.valuation (shiftConst p e a c d n) ≤ 1 := ⟨d, hd, n₁, hc⟩
    exact hneg ((H.out 2 3).1 hb)

end IsAffineIsoclinicTower

end Data

end T5AffineTower

end Singularity
