/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3Krasner
import Singularity.Valuation.T3PDegreeAtMostM

/-!
# The completed finite descent

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box K1 of the proof tree. Box K1 derives the field form `TemkinSplitDiscOver` of Proposition 7.4.15 of Volume 9 of the handbook from the field form `TemkinTypeFourSplit` of [Tem13, Theorem 3.2.3]. The handbook gives this reduction in Theorem 7.4.47, part 2, and Remark 7.4.49. Temkin's theorem gives a coordinate of a complete field over a complete and perfect base. Proposition 7.4.15 needs a coordinate in a field of finite level. This file proves the analytic tools of Steps A and C of the proof of Theorem 7.4.47, part 2. They are elementary: Krasner's lemma and estimates of values. The perturbation of a coordinate (Lemma 7.4.16) is already in Lean as `Singularity.T3MoveCoordinate.closure_adjoin_eq`.

Let `Ω` be algebraically closed and complete for a valuation `v` with values in `ℝ≥0` that is not trivial. A closed subfield of `Ω` is henselian, so Krasner's lemma holds over it (`Singularity.T3Krasner.mem_adjoin_of_isClosed`).

## Main results

* `Singularity.T3CompletedFiniteDescent.mem_of_valuation_sub_lt`: Krasner's lemma with the conjugates over a smaller field. Let `H₀ ≤ H` with `H` closed, let `α` be separable over `H₀`, and let `β ∈ H` be nearer to `α` than each other root of the minimal polynomial of `α` over `H₀`. Then `α ∈ H`.
* `Singularity.T3CompletedFiniteDescent.exists_mem_of_mem_closure_iUnion`: the finite descent of Step C. Let `H 0 ≤ H 1 ≤ ...` be closed subfields, and let `α` be separable over `H 0` and a limit of elements of the union. Then `α ∈ H N` for some `N`.
* `Singularity.T3CompletedFiniteDescent.mem_and_mem_of_add_mul_mem`: the absorption of a constant of Step A. Let `b` be separable over `H₀`, and let `c ∈ H₀` with `v(c Y)` less than the distance from `b` to its other conjugates. Then each closed field `H ⊇ H₀` that contains `b + c Y` contains `b` and `Y`. So the closure of `H₀(b, Y)` is the closure of `H₀(b + c Y)`.
* `Singularity.T3CompletedFiniteDescent.exists_mem_ne_zero_valuation_mul_lt`: a constant `c ∈ H₀` with `c ≠ 0` and `v(c Y)` as small as necessary. In Step A this is the factor `a^e`.

## The proofs

The finite descent: let `κ` be the least distance from `α` to the other roots of its minimal polynomial over `H 0`. Some `β` in the union has `v(α - β) < κ`, and `β ∈ H N` for some `N`. The conjugates of `α` over `H N` are roots of the minimal polynomial over `H 0`, so Krasner's lemma over `H N` gives `α ∈ (H N)(β) = H N`.

The absorption: `v(b - (b + c Y)) = v(c Y)` is less than the distance from `b` to its other conjugates over `H₀`. So Krasner's lemma over `H` gives `b ∈ H`, and then `Y = ((b + c Y) - b) / c ∈ H`.

## The scope

Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Theorem 7.4.47, part 2, Steps A and C, Remark 7.4.49, Proposition 7.4.15 and Lemma 7.4.16.
* [Tem13] M. Temkin, Inseparable local uniformization, J. Algebra 373 (2013), Theorem 3.2.3.
-/

open Polynomial IntermediateField
open scoped NNReal

namespace Singularity

namespace T3CompletedFiniteDescent

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0]

/-! ### Roots of a minimal polynomial -/

section Roots

omit [Valued Ω ℝ≥0] in
/-- The evaluation of a polynomial after the inclusion of a smaller subfield. -/
theorem aeval_map_inclusion {H₀ H : Subfield Ω} (hle : H₀ ≤ H) (f : H₀[X]) (x : Ω) :
    aeval x (f.map (Subfield.inclusion hle)) = aeval x f := by
  rw [aeval_def, aeval_def, eval₂_map]
  rfl

/-- **The least distance to the other roots.** Let `α` be integral over `H`. Then there is `κ > 0` with `κ ≤ v(α - r)` for each root `r ≠ α` of the minimal polynomial of `α` over `H`. -/
theorem exists_pos_le_valuation_sub_root (H : Subfield Ω) {α : Ω} (hα : IsIntegral H α) :
    ∃ κ : ℝ≥0, 0 < κ ∧
      ∀ r : Ω, aeval r (minpoly H α) = 0 → r ≠ α → κ ≤ Valued.v (α - r) := by
  classical
  have hmem : ∀ r : Ω, aeval r (minpoly H α) = 0 → r ≠ α →
      r ∈ ((minpoly H α).aroots Ω).toFinset.erase α := by
    intro r hr hrα
    rw [Finset.mem_erase, Multiset.mem_toFinset, mem_aroots']
    exact ⟨hrα, Polynomial.map_ne_zero (minpoly.ne_zero hα), hr⟩
  rcases (((minpoly H α).aroots Ω).toFinset.erase α).eq_empty_or_nonempty with hs | hs
  · refine ⟨1, one_pos, fun r hr hrα => ?_⟩
    have h := hmem r hr hrα
    rw [hs] at h
    simp at h
  · obtain ⟨r₀, hr₀, hmin⟩ := (((minpoly H α).aroots Ω).toFinset.erase α).exists_min_image
      (fun r => Valued.v (α - r)) hs
    refine ⟨Valued.v (α - r₀), ?_, fun r hr hrα => hmin r (hmem r hr hrα)⟩
    rw [Finset.mem_erase] at hr₀
    exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 (Ne.symm hr₀.1)))

omit [Valued Ω ℝ≥0] in
/-- **Conjugates over a bigger field.** Let `H₀ ≤ H`. Each conjugate of `α` over `H` is a root of the minimal polynomial of `α` over `H₀`. -/
theorem aeval_minpoly_eq_zero_of_isConjRoot {H₀ H : Subfield Ω} (hle : H₀ ≤ H) {α α' : Ω}
    (h : IsConjRoot H α α') : aeval α' (minpoly H₀ α) = 0 := by
  have hdvd : minpoly H α ∣ (minpoly H₀ α).map (Subfield.inclusion hle) :=
    minpoly.dvd H α (by rw [aeval_map_inclusion]; exact minpoly.aeval H₀ α)
  obtain ⟨c, hc⟩ := hdvd
  rw [← aeval_map_inclusion hle, hc, map_mul, h.aeval_eq_zero, zero_mul]

omit [Valued Ω ℝ≥0] in
/-- **Separability over a bigger field.** If `H₀ ≤ H` and `α` is separable over `H₀`, then `α` is separable over `H`. -/
theorem isSeparable_of_le {H₀ H : Subfield Ω} (hle : H₀ ≤ H) {α : Ω} (hα : IsSeparable H₀ α) :
    IsSeparable H α := by
  have hdvd : minpoly H α ∣ (minpoly H₀ α).map (Subfield.inclusion hle) :=
    minpoly.dvd H α (by rw [aeval_map_inclusion]; exact minpoly.aeval H₀ α)
  exact Polynomial.Separable.of_dvd (Polynomial.Separable.map hα) hdvd

end Roots

/-! ### Krasner's lemma and the finite descent -/

section Krasner

variable [IsAlgClosed Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [CompleteSpace Ω]

/-- **Krasner's lemma with the conjugates over a smaller field.** Let `H₀ ≤ H` with `H` closed and with a value that is not `0` or `1`. Let `α` be separable over `H₀`, and let `β ∈ H` with `v(α - β) < v(α - r)` for each root `r ≠ α` of the minimal polynomial of `α` over `H₀`. Then `α ∈ H`. -/
theorem mem_of_valuation_sub_lt {H₀ H : Subfield Ω} (hle : H₀ ≤ H)
    (hHc : IsClosed (H : Set Ω)) (hHv : ∃ x ∈ H, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1) {α β : Ω}
    (hα : IsSeparable H₀ α) (hβ : β ∈ H)
    (hlt : ∀ r : Ω, aeval r (minpoly H₀ α) = 0 → r ≠ α → Valued.v (α - β) < Valued.v (α - r)) :
    α ∈ H := by
  have hβi : IsIntegral H β := by
    have e : algebraMap H Ω ⟨β, hβ⟩ = β := rfl
    rw [← e]
    exact isIntegral_algebraMap
  have hmem := T3Krasner.mem_adjoin_of_isClosed hHc hHv (isSeparable_of_le hle hα) hβi
    fun α' hc hne => hlt α' (aeval_minpoly_eq_zero_of_isConjRoot hle hc)
      (Ne.symm hne)
  have hbot : H⟮β⟯ = ⊥ := adjoin_simple_eq_bot_iff.2 (mem_bot.2 ⟨⟨β, hβ⟩, rfl⟩)
  rw [hbot] at hmem
  obtain ⟨y, rfl⟩ := mem_bot.1 hmem
  exact y.2

/-- **The finite descent.** Let `H 0 ≤ H 1 ≤ ...` be closed subfields of `Ω`, where `H 0` has a value that is not `0` or `1`. Let `α` be separable over `H 0` and a limit of elements of the union of the `H n`. Then `α ∈ H N` for some `N`. -/
theorem exists_mem_of_mem_closure_iUnion {H : ℕ → Subfield Ω} (hmono : Monotone H)
    (hHc : ∀ n, IsClosed (H n : Set Ω)) (hHv : ∃ x ∈ H 0, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    {α : Ω} (hα : IsSeparable (H 0) α) (hcl : α ∈ closure (⋃ n, (H n : Set Ω))) :
    ∃ N, α ∈ H N := by
  obtain ⟨κ, hκ, hκr⟩ := exists_pos_le_valuation_sub_root (H 0) hα.isIntegral
  obtain ⟨β, hβ, hαβ⟩ := T3PDegreeAtMostM.mem_closure_iff_valuation.1 hcl κ hκ
  obtain ⟨N, hβN⟩ := Set.mem_iUnion.1 hβ
  have hle : H 0 ≤ H N := hmono (Nat.zero_le N)
  obtain ⟨x, hx, hx'⟩ := hHv
  exact ⟨N, mem_of_valuation_sub_lt hle (hHc N) ⟨x, hle hx, hx'⟩ hα hβN
    fun r hr hrα => lt_of_lt_of_le hαβ (hκr r hr hrα)⟩

/-- **The absorption of a constant.** Let `H₀ ≤ H` with `H` closed and with a value that is not `0` or `1`. Let `b` be separable over `H₀`, let `c ∈ H₀` with `c ≠ 0`, and let `v(c Y) < v(b - r)` for each root `r ≠ b` of the minimal polynomial of `b` over `H₀`. If `b + c Y ∈ H`, then `b ∈ H` and `Y ∈ H`. -/
theorem mem_and_mem_of_add_mul_mem {H₀ H : Subfield Ω} (hle : H₀ ≤ H)
    (hHc : IsClosed (H : Set Ω)) (hHv : ∃ x ∈ H, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1) {b Y c : Ω}
    (hb : IsSeparable H₀ b) (hc : c ∈ H₀) (hc0 : c ≠ 0) (hbY : b + c * Y ∈ H)
    (hlt : ∀ r : Ω, aeval r (minpoly H₀ b) = 0 → r ≠ b → Valued.v (c * Y) < Valued.v (b - r)) :
    b ∈ H ∧ Y ∈ H := by
  have hb' : b ∈ H := mem_of_valuation_sub_lt hle hHc hHv hb hbY fun r hr hrb => by
    rw [show b - (b + c * Y) = -(c * Y) by ring, Valuation.map_neg]
    exact hlt r hr hrb
  refine ⟨hb', ?_⟩
  have e : Y = (b + c * Y - b) / c := by rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hc0]
  rw [e]
  exact div_mem (sub_mem hbY hb') (hle hc)

omit [IsAlgClosed Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [CompleteSpace Ω] in
/-- **A small constant.** Let `H₀` have a value that is not `0` or `1`, and let `κ > 0`. For each `Y` there is `c ∈ H₀` with `c ≠ 0` and `v(c Y) < κ`. -/
theorem exists_mem_ne_zero_valuation_mul_lt {H₀ : Subfield Ω}
    (hv : ∃ x ∈ H₀, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1) (Y : Ω) {κ : ℝ≥0} (hκ : 0 < κ) :
    ∃ c ∈ H₀, c ≠ 0 ∧ Valued.v (c * Y) < κ := by
  obtain ⟨x, hx, hx0, hx1⟩ := hv
  obtain ⟨y, hy, hy0, hy1⟩ : ∃ y ∈ H₀, y ≠ 0 ∧ Valued.v y < 1 := by
    rcases lt_or_gt_of_ne hx1 with h | h
    · exact ⟨x, hx, (Valuation.ne_zero_iff _).1 hx0, h⟩
    · refine ⟨x⁻¹, inv_mem hx, inv_ne_zero ((Valuation.ne_zero_iff _).1 hx0), ?_⟩
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
  by_cases hY : Y = 0
  · exact ⟨1, one_mem _, one_ne_zero, by rw [hY, mul_zero, map_zero]; exact hκ⟩
  have hYv : 0 < Valued.v Y := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hY)
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one (div_pos hκ hYv) hy1
  refine ⟨y ^ n, pow_mem hy n, pow_ne_zero n hy0, ?_⟩
  rw [map_mul, map_pow]
  calc Valued.v y ^ n * Valued.v Y < κ / Valued.v Y * Valued.v Y :=
        mul_lt_mul_of_pos_right hn hYv
    _ = κ := div_mul_cancel₀ κ hYv.ne'

end Krasner

end T3CompletedFiniteDescent

end Singularity
