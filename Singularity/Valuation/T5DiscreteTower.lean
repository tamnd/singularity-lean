/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5AffineTower

/-!
# No infinite tower of affine isoclinic moves under a uniform bound

This file is part of the Lean work on Target T5 (milestone S13, issue #678), block (a) of box G8. It proves Volume 9, Proposition 9.5.38, parts 1 to 3, in valuation form, Corollary 9.5.39, parts 1 and 2, and Proposition 9.5.40 of the handbook. These results show that the hypotheses of Theorem 9.5.32, part 4, and of Proposition 9.5.35, part 3, are never met in the data of Target T5. For coefficients in a subfield `K'` of `K₀` with discrete values, they need no bound on the slopes.

All fields are intermediate fields of an algebraically closed field `Ω` of characteristic `p` with a valuation subring `W`, as in `Singularity/Valuation/T5Data.lean`. The values are in multiplicative notation. So the additive statement `ν(z) > 0` is `W.valuation z < 1`, the additive statement `ν(z) ≥ β` with `β > 0` is `W.valuation z ≤ b` with `b < 1`, and the additive value `q ν(z)` is `W.valuation z ^ q`. We write `K₀ = k(x)` (`T5Data.baseField`) and `F^h` for the henselization of `F = k(x, t₁, t₂)` (`T5Data.secondField`) in `Ω`.

1. **The distance to the base** (`T5Isoclinic.IsIsoclinicMove.slope_lt_valuation_sub`, Proposition 9.5.38, part 1). Let a move go from `s` to `s'` over the henselian field `L` with the slope `κ`, and let `d ∈ L`. Then `s' - d ∉ L`, `A(s' - d) = s - A(d) ∈ L`, and `s' - d` has no best approximation in `L`, because `s'` has none. So Lemma 9.5.31, part 2, gives `κ < w (s' - d)`, that is `ν(s' - d) < κ`. Lemma 9.5.31, part 3, then gives `w (s - A(d)) = w (s' - d) ^ q` (`T5Isoclinic.IsIsoclinicMove.valuation_sub_eval_eq`). So the distance of `s'` from each field `M ≤ L` is finite (`T5Isoclinic.IsIsoclinicMove.hasFiniteDistance`).
2. **The step of the distances** (`T5AffineTower.IsAffineIsoclinicTower.exists_valuation_sub_eq`, Proposition 9.5.38, part 2, in the form of single elements). Let the coefficients and the constant of the move `n` lie in `K₀`, and let `K₀ ≤ L n`. For each `d ∈ K₀` the element `d' = c n + A_n(d)` lies in `K₀`, and `w (s n - d') = w (s (n + 1) - d) ^ q_n`. This gives the inequality of the distances `μ` from `K₀` in part 2 of the handbook. The file does not state the distances as real numbers.
3. **Positive slopes** (`T5AffineTower.IsAffineIsoclinicTower.slope_lt_one` and `T5AffineTower.IsAffineIsoclinicTower.valuation_coeff_lt_one`, Proposition 9.5.38, part 3). Let `s` be an affine tower in `F^h` with `w (c n) ≤ 1` for all `n`. Then `w (s n) ≤ 1` (Proposition 9.5.35, part 1), so `κ n < w (s (n + 1)) ≤ 1`, and `w (a n i) ≤ κ n < 1` by Lemma 9.5.31, part 1.
4. **No tower under (H1) and (H2)** (`T5AffineTower.not_isAffineIsoclinicTower`, Corollary 9.5.39, part 1). Let `K₀ ≤ L 0`. Under (H1) and (H2) the shifted tower `n ↦ s (n + 1)` puts `s 1` at an infinite distance from `K₀` (`T5AffineTower.IsAffineIsoclinicTower.not_hasFiniteDistance`). Point 1 for the first move puts `s 1` at a finite distance. So there is no such tower. The handbook uses part 2 of Proposition 9.5.38 and part 2 of Proposition 9.5.35. The file uses part 1 of Proposition 9.5.38 and part 3 of Proposition 9.5.35. For the infinite towers of Theorem 9.5.32, part 4, this is `T5IsoclinicLimit.not_isInfiniteIsoclinicTower`. The slope form `T5IsoclinicLimit.not_isInfiniteIsoclinicTower_of_slope_le` is Corollary 9.5.39, part 2, in the form of one side.
5. **Coefficients in a subfield with discrete values** (`T5AffineTower.not_isAffineIsoclinicTower_of_discrete`, Proposition 9.5.40, part 1). Let `K' ≤ K₀` be an intermediate field, so `k ⊆ K'`, and let `b < 1` be such that each `y ∈ K'` with `w y < 1` has `w y ≤ b`. Then there is no affine tower in `F^h` with `K₀ ≤ L 0`, coefficients and constants in `K'`, and `w (c n) ≤ 1`. By point 3 each coefficient has `w (a n i) < 1`, so `w (a n i) ≤ b`. This is (H1). A constant with `w (c n) < 1` has `w (c n) ≤ b`. A constant with `w (c n) = 1` has a residue `γ ∈ k`, and `c n - γ ∈ K'` has `w (c n - γ) < 1`, so `w (c n - γ) ≤ b` (`T5Data.exists_valuation_sub_le`). This is (H2), and point 4 applies. For infinite towers this is `T5IsoclinicLimit.not_isInfiniteIsoclinicTower_of_discrete` (Proposition 9.5.40, part 2, in the form of one side).
6. **The case `m = 1`** (`T5Data.exists_lt_one_forall_le`). For `m = 1` the field `K' = K₀` satisfies the hypothesis of point 5. Each nonzero `c ∈ K₀` has `w c = w (x 0) ^ n` with `n ∈ ℤ`, and `w (x 0) ≠ 1`. So `b = min (w (x 0)) (w (x 0))⁻¹` is a bound. The result `T5AffineTower.not_isAffineIsoclinicTower_of_fin_one` is point 5 with `K' = K₀`. Proposition 9.5.38, part 4, of the handbook shows more: for `m = 1` there is no move at all. The file does not prove this part.

## Main results

* `T5Isoclinic.IsIsoclinicMove.slope_lt_valuation_sub`, `T5Isoclinic.IsIsoclinicMove.valuation_sub_eval_eq` and `T5Isoclinic.IsIsoclinicMove.hasFiniteDistance`: Proposition 9.5.38, part 1.
* `T5AffineTower.IsAffineIsoclinicTower.exists_valuation_sub_eq`: Proposition 9.5.38, part 2, in the form of single elements.
* `T5AffineTower.IsAffineIsoclinicTower.slope_lt_one` and `T5AffineTower.IsAffineIsoclinicTower.valuation_coeff_lt_one`: Proposition 9.5.38, part 3.
* `T5AffineTower.not_isAffineIsoclinicTower` and `T5IsoclinicLimit.not_isInfiniteIsoclinicTower`: Corollary 9.5.39, part 1.
* `T5IsoclinicLimit.not_isInfiniteIsoclinicTower_of_slope_le`: Corollary 9.5.39, part 2, in the form of one side.
* `T5AffineTower.not_isAffineIsoclinicTower_of_discrete` and `T5IsoclinicLimit.not_isInfiniteIsoclinicTower_of_discrete`: Proposition 9.5.40.
* `T5Data.exists_lt_one_forall_le` and `T5AffineTower.not_isAffineIsoclinicTower_of_fin_one`: the case `m = 1` of Proposition 9.5.40.

## The choices

* The handbook takes `N(U)`, the henselization of a field `U` inside `F^h`, as the base field of a move, and `K₀ ⊆ N(U)`. A move of `T5Isoclinic.IsIsoclinicMove` has a henselian field `L` with no relation to `K₀`. So the results that compare with `K₀` ask `K₀ ≤ L n`. Corollary 9.5.39 and Proposition 9.5.40 use this only for the first move, so they ask `K₀ ≤ L 0`.
* The handbook asks a real `γ' > 0` with `ν(y) ≥ γ'` for each `y ∈ K'` with `ν(y) > 0`. The file asks a value `b < 1` of `W` with `w y ≤ b` for each `y ∈ K'` with `w y < 1`. The field `K'` is an intermediate field of `Ω` over `k`, so it contains `k`.
* Proposition 9.5.40, part 2, and Corollary 9.5.39, part 2, are stated on a tower of states. The file states them on the moves of one side, as infinite towers (`T5IsoclinicLimit.IsInfiniteIsoclinicTower`). The reduction from the states to the sides is not in Lean, as for Corollary 9.5.33.

## What is not proved

* Proposition 9.5.38, part 2, with the distances `μ` as real numbers, and the limit of the distances.
* Proposition 9.5.38, part 4 (no move when `m = 1`). It uses the density of `K₀` in `F` (Theorem 9.2.4, part 1).
* Corollary 9.5.39, part 3.
* The file does not show that the moves of the alternating exchange of Section 3.59 are affine isoclinic additive moves. Box G8 (the second level exchange), Target T5 and resolution in dimension 4 (`Res(p, 4)`) stay open.

## References

* The handbook, Volume 9, Proposition 9.5.38, Corollary 9.5.39 and Proposition 9.5.40.
* The handbook, Volume 9, Lemma 9.5.31, Theorem 9.5.32 and Proposition 9.5.35.
* The plan of Target T5 (issue #678): block (a) of box G8.
-/

open IntermediateField

namespace Singularity

/-! ### Proposition 9.5.38, part 1 -/

namespace T5Isoclinic.IsIsoclinicMove

section Move

variable {K Ω Γ₀ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ₀]
  [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p] {w : Valuation Ω Γ₀}
  {L : IntermediateField K Ω} {e : ℕ} {a : ℕ → Ω} {κ : Γ₀} {s s' : Ω}

/-- **The new generator is far from the base** (Volume 9, Proposition 9.5.38, part 1). After an isoclinic additive move from `s` to `s'` over `L`, each `d ∈ L` has `κ < w (s' - d)`, that is `ν(s' - d) < κ`. The element `s' - d` is not in `L`, `A(s' - d) = s - A(d)` lies in `L`, and `s' - d` has no best approximation in `L`. So Lemma 9.5.31, part 2, applies to `s' - d`. -/
theorem slope_lt_valuation_sub (h : IsIsoclinicMove w p L e a κ s s') {d : Ω} (hd : d ∈ L) :
    κ < w (s' - d) := by
  have hAs : (additivePoly p e a).eval (s' - d) ∈ L := by
    rw [eval_sub_additivePoly, h.eval_eq]
    exact L.sub_mem h.mem (T5IsoclinicLimit.eval_additivePoly_mem h.isIsoclinicAdditive.mem hd)
  refine h.isIsoclinicAdditive.slope_lt_valuation h.isHenselianIn hAs (fun hm => h.not_mem ?_) ?_
  · have h1 := L.add_mem hm hd
    rwa [sub_add_cancel] at h1
  · intro y hy
    obtain ⟨y', hy', hlt⟩ := h.hasNoBestApprox (y + d) (L.add_mem hy hd)
    refine ⟨y' - d, L.sub_mem hy' hd, ?_⟩
    have e1 : s' - d - (y' - d) = s' - y' := by ring
    have e2 : s' - d - y = s' - (y + d) := by ring
    rw [e1, e2]
    exact hlt

/-- **The value of the old generator minus a value of `A`** (Volume 9, Proposition 9.5.38, part 1). After an isoclinic additive move from `s` to `s'` over `L`, each `d ∈ L` has `w (s - A(d)) = w (s' - d) ^ q` with `q = p ^ e`. For `d = 0` this is `w s = w s' ^ q`. -/
theorem valuation_sub_eval_eq (h : IsIsoclinicMove w p L e a κ s s') {d : Ω} (hd : d ∈ L) :
    w (s - (additivePoly p e a).eval d) = w (s' - d) ^ (p ^ e) := by
  rw [← h.isIsoclinicAdditive.valuation_eval_eq (h.slope_lt_valuation_sub hd),
    eval_sub_additivePoly, h.eval_eq]

/-- **The new generator has a finite distance** (Volume 9, Proposition 9.5.38, part 1). After an isoclinic additive move from `s` to `s'` over `L`, the distance of `s'` from each field `M ≤ L` is finite and at most the slope: an element `y` with `w y = κ` has `w y ≤ w (s' - d)` for each `d ∈ M`. -/
theorem hasFiniteDistance {W : ValuationSubring Ω} {κ : W.ValueGroup}
    (h : IsIsoclinicMove W.valuation p L e a κ s s') {M : IntermediateField K Ω} (hM : M ≤ L) :
    HasFiniteDistance W M s' := by
  obtain ⟨y, hy⟩ := W.valuation_surjective κ
  refine ⟨y, fun h0 => h.isIsoclinicAdditive.slope_ne_zero ?_, fun d hd => ?_⟩
  · rw [← hy, h0, map_zero]
  · rw [hy]
    exact (h.slope_lt_valuation_sub (hM hd)).le

end Move

end T5Isoclinic.IsIsoclinicMove

/-! ### Subfields with discrete values -/

namespace T5Data

section Values

/-- **An integer power below `1`** (Volume 9, Proposition 9.5.40, the case `m = 1`). Let `g ≠ 0` and `g < 1` in a linearly ordered group with zero. If `g ^ n < 1` with `n ∈ ℤ`, then `g ^ n ≤ g`. For `n ≤ 0` the power `g ^ n` is at least `1`, and for `n ≥ 1` it is at most `g`. -/
theorem zpow_le_of_zpow_lt_one {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {g : Γ₀}
    (hg0 : g ≠ 0) (hg : g < 1) (n : ℤ) (h : g ^ n < 1) : g ^ n ≤ g := by
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast] at h ⊢
    have hj : j ≠ 0 := by
      rintro rfl
      rw [pow_zero] at h
      exact lt_irrefl _ h
    calc g ^ j ≤ g ^ 1 := pow_le_pow_right_of_le_one' hg.le (Nat.one_le_iff_ne_zero.2 hj)
      _ = g := pow_one g
  · exfalso
    rw [zpow_neg, zpow_natCast] at h
    have h1 : (g ^ j)⁻¹ * g ^ j ≤ (g ^ j)⁻¹ * 1 := mul_le_mul' le_rfl (pow_le_one' hg.le j)
    rw [inv_mul_cancel₀ (pow_ne_zero j hg0), mul_one] at h1
    exact lt_irrefl _ (h1.trans_lt h)

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}
  {t₁ t₂ : Ω}

/-- **The values of `K₀` are discrete when `m = 1`** (Volume 9, Proposition 9.5.40, the case `K' = K₀` and `m = 1`). In the data of Target T5 with `m = 1`, there is `b < 1` such that each `c ∈ K₀` with `w c < 1` has `w c ≤ b`. Each nonzero `c ∈ K₀` has `w c = w (x 0) ^ n` with `n ∈ ℤ`, and `w (x 0) ≠ 1`. So `b = min (w (x 0)) (w (x 0))⁻¹` has this property. In additive notation, each `c ∈ K₀` with `ν(c) > 0` has `ν(c) ≥ |ν(x 0)|`. -/
theorem exists_lt_one_forall_le {x : Fin 1 → Ω} (hD : T5Data k W x t₁ t₂) :
    ∃ b : W.ValueGroup, b < 1 ∧
      ∀ c ∈ baseField k x, W.valuation c < 1 → W.valuation c ≤ b := by
  have hg0 : W.valuation (x 0) ≠ 0 := (Valuation.ne_zero_iff _).2 (hD.isValueIndependent.1 0)
  have hval : ∀ c ∈ baseField k x, c ≠ 0 → ∃ n : ℤ, W.valuation c = W.valuation (x 0) ^ n := by
    intro c hc hc0
    obtain ⟨n, hn⟩ := hD.exists_valuation_eq_of_mem_baseField hc hc0
    exact ⟨n 0, by rw [hn, laurentMonomial, Fin.prod_univ_one, map_zpow₀]⟩
  have hg1 : W.valuation (x 0) ≠ 1 := by
    intro h1
    have h := hD.isValueIndependent.2 (fun _ => 1) (by simpa using h1)
    exact one_ne_zero (congrFun h 0)
  -- A generator `g < 1` of the values of `K₀` gives the bound `b = g`.
  have key : ∀ g : W.ValueGroup, g ≠ 0 → g < 1 →
      (∀ c ∈ baseField k x, c ≠ 0 → ∃ n : ℤ, W.valuation c = g ^ n) →
        ∃ b : W.ValueGroup, b < 1 ∧
          ∀ c ∈ baseField k x, W.valuation c < 1 → W.valuation c ≤ b := by
    intro g hg0 hg hv
    refine ⟨g, hg, fun c hc hc1 => ?_⟩
    by_cases hc0 : c = 0
    · rw [hc0, map_zero]
      exact zero_le
    obtain ⟨n, hn⟩ := hv c hc hc0
    rw [hn] at hc1 ⊢
    exact zpow_le_of_zpow_lt_one hg0 hg n hc1
  rcases lt_or_gt_of_ne hg1 with hlt | hgt
  · exact key _ hg0 hlt hval
  · refine key (W.valuation (x 0))⁻¹ (inv_ne_zero hg0) ?_ fun c hc hc0 => ?_
    · by_contra hle
      rw [not_lt] at hle
      have h1 : W.valuation (x 0) * 1 ≤ W.valuation (x 0) * (W.valuation (x 0))⁻¹ :=
        mul_le_mul' le_rfl hle
      rw [mul_one, mul_inv_cancel₀ hg0] at h1
      exact lt_irrefl _ (hgt.trans_le h1)
    · obtain ⟨n, hn⟩ := hval c hc hc0
      exact ⟨-n, by rw [hn, inv_zpow', neg_neg]⟩

/-- **The constants are near `k`** (Volume 9, Proposition 9.5.40, proof of part 1). In the data of Target T5, let `K' ≤ K₀` be an intermediate field, let `b` bound the values below `1` of `K'`, and let `c ∈ K'` have `w c ≤ 1`. Then there is `γ ∈ k` with `w (c - γ) ≤ b`. For `w c < 1` take `γ = 0`. For `w c = 1` take the residue `γ ∈ k` of `c`. Then `c - γ ∈ K'`, because `k ⊆ K'`. -/
theorem exists_valuation_sub_le {m : ℕ} {x : Fin m → Ω} (hD : T5Data k W x t₁ t₂)
    {K' : IntermediateField k Ω} (hK' : K' ≤ baseField k x) {b : W.ValueGroup}
    (hle : ∀ y ∈ K', W.valuation y < 1 → W.valuation y ≤ b) {c : Ω} (hcK : c ∈ K')
    (hc : W.valuation c ≤ 1) : ∃ γ : k, W.valuation (c - algebraMap k Ω γ) ≤ b := by
  rcases hc.lt_or_eq with hlt | heq
  · exact ⟨0, by rw [map_zero, sub_zero]; exact hle c hcK hlt⟩
  · obtain ⟨γ, hγ⟩ := hD.exists_valuation_sub_lt_of_mem_baseField (hK' hcK) heq
    exact ⟨γ, hle _ (sub_mem hcK (IntermediateField.algebraMap_mem _ γ)) hγ⟩

end Values

end T5Data

/-! ### Proposition 9.5.38, parts 2 and 3 -/

section Data

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {W : ValuationSubring Ω}
  {m : ℕ} {x : Fin m → Ω} {t₁ t₂ : Ω} {p : ℕ} [Fact p.Prime] [CharP Ω p]
  {L : ℕ → IntermediateField k Ω} {e : ℕ → ℕ} {a : ℕ → ℕ → Ω} {κ : ℕ → W.ValueGroup}
  {c s : ℕ → Ω}

namespace T5AffineTower

open T5Isoclinic T5Data T5IsoclinicLimit

namespace IsAffineIsoclinicTower

/-- **The step of the distances** (Volume 9, Proposition 9.5.38, part 2, in the form of single elements). Let `s` be an affine tower, let the coefficients and the constant of the move `n` lie in `K₀`, and let `K₀ ≤ L n`. Then for each `d ∈ K₀` the element `d' = c n + A_n(d)` lies in `K₀`, and `w (s n - d') = w (s (n + 1) - d) ^ q_n` with `q_n = p ^ (e n)`. -/
theorem exists_valuation_sub_eq (h : IsAffineIsoclinicTower W.valuation p L e a κ c s) {n : ℕ}
    (hKL : baseField k x ≤ L n) (hK : ∀ i < e n, a n i ∈ baseField k x)
    (hcK : c n ∈ baseField k x) {d : Ω} (hd : d ∈ baseField k x) :
    ∃ d' ∈ baseField k x, W.valuation (s n - d') = W.valuation (s (n + 1) - d) ^ (p ^ e n) := by
  refine ⟨c n + (additivePoly p (e n) (a n)).eval d,
    add_mem hcK (eval_additivePoly_mem hK hd), ?_⟩
  rw [← sub_sub]
  exact (h n).valuation_sub_eval_eq (hKL hd)

/-- **The slopes are positive** (Volume 9, Proposition 9.5.38, part 3). In the data of Target T5, let `s` be an affine tower in `F^h` with `w (c n) ≤ 1` for all `n`. Then `κ n < 1`, that is `κ n > 0` in additive notation. The move gives `κ n < w (s (n + 1))`, and `w (s (n + 1)) ≤ 1` by Proposition 9.5.35, part 1. -/
theorem slope_lt_one (h : IsAffineIsoclinicTower W.valuation p L e a κ c s)
    (hD : T5Data k W x t₁ t₂) (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (hc : ∀ n, W.valuation (c n) ≤ 1) (n : ℕ) : κ n < 1 :=
  (h n).slope_lt.trans_le (h.valuation_le_one hD hs hc (n + 1))

/-- **The coefficients have positive values** (Volume 9, Proposition 9.5.38, part 3). In the data of Target T5, let `s` be an affine tower in `F^h` with `w (c n) ≤ 1` for all `n`. Then `w (a n i) < 1` for each `i < e n`. Lemma 9.5.31, part 1, gives `w (a n i) ≤ κ n`, and `κ n < 1` by `slope_lt_one`. -/
theorem valuation_coeff_lt_one (h : IsAffineIsoclinicTower W.valuation p L e a κ c s)
    (hD : T5Data k W x t₁ t₂) (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (hc : ∀ n, W.valuation (c n) ≤ 1) (n : ℕ) {i : ℕ} (hi : i < e n) :
    W.valuation (a n i) < 1 :=
  (valuation_coeff_le_of_slope_le (h n).isIsoclinicAdditive le_rfl
    (h.slope_lt_one hD hs hc n).le hi).trans_lt (h.slope_lt_one hD hs hc n)

end IsAffineIsoclinicTower

/-! ### Corollary 9.5.39, part 1, and Proposition 9.5.40, part 1 -/

/-- **No infinite affine tower under (H1) and (H2)** (Volume 9, Corollary 9.5.39, part 1). In the data of Target T5, let `K₀ ≤ L 0`. Then there is no affine tower in `F^h` whose coefficients lie in `K₀` and have `w (a n i) ≤ b` with `b < 1` (H1), and whose constants lie in `K₀` and have `γ ∈ k` with `w (c n - γ) ≤ b` (H2). The shifted tower puts `s 1` at an infinite distance from `K₀` (Proposition 9.5.35, part 3), and the first move puts it at a finite distance (Proposition 9.5.38, part 1). -/
theorem not_isAffineIsoclinicTower (hD : T5Data k W x t₁ t₂) (hKL : baseField k x ≤ L 0)
    (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (hK : ∀ n, ∀ i < e n, a n i ∈ baseField k x) {b : W.ValueGroup} (hb : b < 1)
    (hab : ∀ n, ∀ i < e n, W.valuation (a n i) ≤ b) (hcK : ∀ n, c n ∈ baseField k x)
    (hcb : ∀ n, ∃ γ : k, W.valuation (c n - algebraMap k Ω γ) ≤ b) :
    ¬ IsAffineIsoclinicTower W.valuation p L e a κ c s := fun h =>
  (h.shift 1).not_hasFiniteDistance hD (fun n => hs (n + 1)) (fun n => hK (n + 1)) hb
    (fun n => hab (n + 1)) (fun n => hcK (n + 1)) (fun n => hcb (n + 1))
    ((h 0).hasFiniteDistance hKL)

/-- **No infinite affine tower with coefficients in a subfield with discrete values** (Volume 9, Proposition 9.5.40, part 1). In the data of Target T5, let `K' ≤ K₀` be an intermediate field, and let `b < 1` be such that each `y ∈ K'` with `w y < 1` has `w y ≤ b`. Let `K₀ ≤ L 0`. Then there is no affine tower in `F^h` whose coefficients and constants lie in `K'` and whose constants have `w (c n) ≤ 1`. There is no bound on the slopes. -/
theorem not_isAffineIsoclinicTower_of_discrete (hD : T5Data k W x t₁ t₂)
    {K' : IntermediateField k Ω} (hK' : K' ≤ baseField k x) {b : W.ValueGroup} (hb : b < 1)
    (hle : ∀ y ∈ K', W.valuation y < 1 → W.valuation y ≤ b) (hKL : baseField k x ≤ L 0)
    (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (hK : ∀ n, ∀ i < e n, a n i ∈ K') (hcK : ∀ n, c n ∈ K')
    (hc : ∀ n, W.valuation (c n) ≤ 1) : ¬ IsAffineIsoclinicTower W.valuation p L e a κ c s :=
  fun h => not_isAffineIsoclinicTower hD hKL hs (fun n i hi => hK' (hK n i hi)) hb
    (fun n i hi => hle _ (hK n i hi) (h.valuation_coeff_lt_one hD hs hc n hi))
    (fun n => hK' (hcK n)) (fun n => hD.exists_valuation_sub_le hK' hle (hcK n) (hc n)) h

end T5AffineTower

/-! ### Corollary 9.5.39 and Proposition 9.5.40 for infinite towers -/

namespace T5IsoclinicLimit

open T5Isoclinic T5Data T5AffineTower

/-- **No infinite tower under the bound of Theorem 9.5.32, part 4** (Volume 9, Corollary 9.5.39, part 1). In the data of Target T5, let `K₀ ≤ L 0`. Then there is no infinite tower of isoclinic additive moves in `F^h` whose coefficients lie in `K₀` and have `w (a n i) ≤ b` with `b < 1`. So the hypotheses of `IsInfiniteIsoclinicTower.not_hasFiniteDistance` are never met when `K₀ ≤ L 0`. This is the affine case with all constants `0`. -/
theorem not_isInfiniteIsoclinicTower (hD : T5Data k W x t₁ t₂) (hKL : baseField k x ≤ L 0)
    (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (hK : ∀ n, ∀ i < e n, a n i ∈ baseField k x) {b : W.ValueGroup} (hb : b < 1)
    (hab : ∀ n, ∀ i < e n, W.valuation (a n i) ≤ b) :
    ¬ IsInfiniteIsoclinicTower W.valuation p L e a κ s := fun h =>
  not_isAffineIsoclinicTower (c := fun _ => 0) hD hKL hs hK hb hab (fun _ => zero_mem _)
    (fun _ => ⟨0, by
      rw [map_zero, sub_zero]
      exact (map_zero W.valuation).trans_le zero_le⟩)
    (isAffineIsoclinicTower_zero_iff.2 h)

/-- **No infinite tower with slopes bounded away from `0`** (Volume 9, Corollary 9.5.39, part 2, in the form of one side). In the data of Target T5, let `K₀ ≤ L 0`. Then there is no infinite tower of isoclinic additive moves in `F^h` whose coefficients lie in `K₀` and whose slopes have `κ n ≤ b` with `b < 1`, that is `κ n ≥ β > 0`. -/
theorem not_isInfiniteIsoclinicTower_of_slope_le (hD : T5Data k W x t₁ t₂)
    (hKL : baseField k x ≤ L 0)
    (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (hK : ∀ n, ∀ i < e n, a n i ∈ baseField k x) {b : W.ValueGroup} (hb : b < 1)
    (hκ : ∀ n, κ n ≤ b) : ¬ IsInfiniteIsoclinicTower W.valuation p L e a κ s := fun h =>
  not_isInfiniteIsoclinicTower hD hKL hs hK hb
    (fun n _ hi => valuation_coeff_le_of_slope_le (h n).isIsoclinicAdditive (hκ n) hb.le hi) h

/-- **No infinite tower with coefficients in a subfield with discrete values** (Volume 9, Proposition 9.5.40, part 2, in the form of one side). In the data of Target T5, let `K' ≤ K₀` be an intermediate field, and let `b < 1` be such that each `y ∈ K'` with `w y < 1` has `w y ≤ b`. Let `K₀ ≤ L 0`. Then there is no infinite tower of isoclinic additive moves in `F^h` whose coefficients lie in `K'`. There is no bound on the slopes. -/
theorem not_isInfiniteIsoclinicTower_of_discrete (hD : T5Data k W x t₁ t₂)
    {K' : IntermediateField k Ω} (hK' : K' ≤ baseField k x) {b : W.ValueGroup} (hb : b < 1)
    (hle : ∀ y ∈ K', W.valuation y < 1 → W.valuation y ≤ b) (hKL : baseField k x ≤ L 0)
    (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (hK : ∀ n, ∀ i < e n, a n i ∈ K') : ¬ IsInfiniteIsoclinicTower W.valuation p L e a κ s :=
  fun h => not_isAffineIsoclinicTower_of_discrete (c := fun _ => 0) hD hK' hb hle hKL hs hK
    (fun _ => zero_mem _) (fun _ => (map_zero W.valuation).trans_le zero_le)
    (isAffineIsoclinicTower_zero_iff.2 h)

end T5IsoclinicLimit

end Data

/-! ### The case `m = 1` -/

section One

open T5Data

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {W : ValuationSubring Ω}
  {x : Fin 1 → Ω} {t₁ t₂ : Ω} {p : ℕ} [Fact p.Prime] [CharP Ω p]
  {L : ℕ → IntermediateField k Ω} {e : ℕ → ℕ} {a : ℕ → ℕ → Ω} {κ : ℕ → W.ValueGroup}
  {c s : ℕ → Ω}

/-- **No infinite affine tower over `K₀` when `m = 1`** (Volume 9, Proposition 9.5.40, part 1, with `K' = K₀`). In the data of Target T5 with `m = 1`, let `K₀ ≤ L 0`. Then there is no affine tower in `F^h` whose coefficients and constants lie in `K₀` and whose constants have `w (c n) ≤ 1`. The values of `K₀` are discrete (`T5Data.exists_lt_one_forall_le`). Proposition 9.5.38, part 4, of the handbook shows more: for `m = 1` there is no move at all. -/
theorem T5AffineTower.not_isAffineIsoclinicTower_of_fin_one (hD : T5Data k W x t₁ t₂)
    (hKL : baseField k x ≤ L 0)
    (hs : ∀ n, s n ∈ henselization W.valuation (secondField k x t₁ t₂))
    (hK : ∀ n, ∀ i < e n, a n i ∈ baseField k x) (hcK : ∀ n, c n ∈ baseField k x)
    (hc : ∀ n, W.valuation (c n) ≤ 1) :
    ¬ T5AffineTower.IsAffineIsoclinicTower W.valuation p L e a κ c s := by
  obtain ⟨b, hb, hle⟩ := hD.exists_lt_one_forall_le
  exact T5AffineTower.not_isAffineIsoclinicTower_of_discrete hD le_rfl hb hle hKL hs hK hcK hc

end One

end Singularity
