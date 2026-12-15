/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Spec.Defs
import Singularity.Charts.Letter.Spec.MoveChain

/-!
# Weights of a shape along a move chain

Part S3 of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435). Let `f` be a semi-invariant of Gauss families `T i` over `K`: a forward move of
`T i` by `a'` multiplies the value of `f` at a point by `χ i a'`. The weight of a shape in the
direction `b` is the product of `χ i` at the block constants of block `j` over the move letters
`((i, b), j)` of the shape.

Along a move chain from `Q` to `Q'`, with `f` fixed by the automorphism of `T i₀`, the value of
`f` at `Q'` times the backward weight is the value at `Q` times the forward weight, and the
forward weight is not zero when `f` is not. A balanced shape has equal weights in both
directions, so a move chain along a balanced shape fixes the value of `f`. No division is used.

## Main definitions

* `Singularity.Charts.Letter.letterWeight`: the weight of a letter in a direction.
* `Singularity.Charts.Letter.wordWeight`: the weight of a shape in a direction.

## Main statements

* `Singularity.Charts.Letter.wordWeight_true_eq_false_of_isBalanced`: a balanced shape has equal
  weights in both directions.
* `Singularity.Charts.Letter.mul_wordWeight_of_isMoveChain`: the value of `f` at the end of a
  move chain, times the backward weight, is the value at the start times the forward weight.
* `Singularity.Charts.Letter.IsMoveChain.apply_eq_of_isBalanced`: a move chain along a balanced
  shape fixes every semi-invariant fixed by `T i₀`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

variable {K : IntermediateField k (HahnSeries ℝ κ)} {I : Type*} {N M : ℕ}
  {E : I → IntermediateField k (HahnSeries ℝ κ)}

/-- The weight of a letter in the direction `b`: `χ i` at the block constants of block `j` for a
move letter `((i, b), j)`, and `1` for the other letters. -/
noncomputable def letterWeight (χ : I → (Fin N → HahnSeries ℝ κ) → HahnSeries ℝ κ)
    (α₀ : Fin (M * N) → κ) (b : Bool) : Words.ShapeLetter I (Fin M) → HahnSeries ℝ κ
  | .inl ((i, b'), j) => if b' = b then χ i (blockConstants α₀ j) else 1
  | .inr _ => 1

/-- The weight of a shape in the direction `b`: the product of the weights of its letters. -/
noncomputable def wordWeight (χ : I → (Fin N → HahnSeries ℝ κ) → HahnSeries ℝ κ)
    (α₀ : Fin (M * N) → κ) (b : Bool) (l : Words.Shape I M) : HahnSeries ℝ κ :=
  (l.map (letterWeight χ α₀ b)).prod

/-- A balanced shape has the same weight in both directions. -/
theorem wordWeight_true_eq_false_of_isBalanced (χ : I → (Fin N → HahnSeries ℝ κ) → HahnSeries ℝ κ)
    (α₀ : Fin (M * N) → κ) {l : Words.Shape I M} (h : Words.IsBalanced l) :
    wordWeight χ α₀ true l = wordWeight χ α₀ false l := by
  have hflip : letterWeight χ α₀ true ∘ Words.ShapeLetter.flip = letterWeight χ α₀ false := by
    funext x
    rcases x with ⟨⟨i, b⟩, j⟩ | b
    · cases b <;> rfl
    · rfl
  rw [wordWeight, wordWeight, ← hflip, ← List.map_map]
  exact ((h.map _).prod_eq).symm

variable {T : ∀ i, GaussFamily (E i) K N} {i₀ : I} {α₀ : Fin (M * N) → κ} {dv : Fin N → κ}

/-- Along a move chain from `Q` to `Q'`, with `f` fixed by the automorphism of `T i₀` and each
forward move of `T i` multiplying `f` by `χ i`, the value of `f` at `Q'` times the backward
weight is the value at `Q` times the forward weight, and the forward weight is not zero when `f`
is not. -/
theorem mul_wordWeight_of_isMoveChain {OK : (K →ₐ[k] HahnSeries ℝ κ) → Prop}
    (hOK : ∀ Q, OK Q → Q ∈ pointsOver K) {f : K} {χ : I → (Fin N → HahnSeries ℝ κ) → HahnSeries ℝ κ}
    (hχ : ∀ i, ∀ Q ∈ pointsOver K, ∀ a' Q', (T i).IsTransformedEmbedding true a' Q Q' →
      Q' f = Q f * χ i a')
    (hΦ : (T i₀).Φ ((T i₀).ι f) = (T i₀).ι f) {l : Words.Shape I M} {Q Q' : K →ₐ[k] HahnSeries ℝ κ}
    (hQ : Q ∈ pointsOver K) (h : IsMoveChain T i₀ α₀ dv OK l Q Q') :
    Q' f * wordWeight χ α₀ false l = Q f * wordWeight χ α₀ true l ∧
      (f ≠ 0 → wordWeight χ α₀ true l ≠ 0) := by
  induction l generalizing Q with
  | nil =>
    rw [IsMoveChain] at h
    subst h
    exact ⟨rfl, fun _ => one_ne_zero⟩
  | cons x l ih =>
    rw [IsMoveChain] at h
    obtain ⟨Q₁, hQ₁, hx, hl⟩ := h
    obtain ⟨ih₁, ih₂⟩ := ih (hOK _ hQ₁) hl
    have hc : ∀ b, wordWeight χ α₀ b (x :: l) = letterWeight χ α₀ b x * wordWeight χ α₀ b l :=
      fun _ => by rw [wordWeight, wordWeight, List.map_cons, List.prod_cons]
    rw [hc, hc]
    rcases x with ⟨⟨i, b⟩, j⟩ | b
    · rw [IsLetterMove] at hx
      cases b
      · have e := hχ i Q₁ (hOK _ hQ₁) _ Q hx.symm
        simp only [letterWeight, Bool.false_eq_true, ite_true, ite_false, one_mul]
        exact ⟨by linear_combination χ i (blockConstants α₀ j) * ih₁ - wordWeight χ α₀ true l * e,
          ih₂⟩
      · have e := hχ i Q hQ _ Q₁ hx
        simp only [letterWeight, Bool.true_eq_false, ite_true, ite_false, one_mul]
        refine ⟨by linear_combination ih₁ + wordWeight χ α₀ true l * e, fun hf => ?_⟩
        have h0 : Q₁ f ≠ 0 := (map_ne_zero Q₁).2 hf
        exact mul_ne_zero (right_ne_zero_of_mul (e ▸ h0 : Q f * χ i (blockConstants α₀ j) ≠ 0))
          (ih₂ hf)
    · rw [IsLetterMove] at hx
      obtain ⟨j, -, hjι, -, hQ₁f⟩ := hx
      have hfix : (if b then (T i₀).Φ else (T i₀).Φ.symm) ((T i₀).ι f) = (T i₀).ι f := by
        cases b
        · exact (T i₀).Φ.symm_apply_eq.2 hΦ.symm
        · exact hΦ
      have e : Q₁ f = Q f := by rw [hQ₁f, hfix, hjι]
      simp only [letterWeight, one_mul]
      exact ⟨by rw [ih₁, e], ih₂⟩

/-- A move chain along a balanced shape fixes every semi-invariant fixed by the automorphism of
`T i₀`. -/
theorem IsMoveChain.apply_eq_of_isBalanced {OK : (K →ₐ[k] HahnSeries ℝ κ) → Prop}
    (hOK : ∀ Q, OK Q → Q ∈ pointsOver K) {f : K} (hf : IsSemiInvariant T f)
    (hΦ : (T i₀).Φ ((T i₀).ι f) = (T i₀).ι f) {l : Words.Shape I M} (hl : Words.IsBalanced l)
    {Q Q' : K →ₐ[k] HahnSeries ℝ κ} (hQ : Q ∈ pointsOver K) (h : IsMoveChain T i₀ α₀ dv OK l Q Q') :
    Q' f = Q f := by
  rcases eq_or_ne f 0 with rfl | hf0
  · rw [map_zero, map_zero]
  choose χ hχ using hf
  obtain ⟨h₁, h₂⟩ := mul_wordWeight_of_isMoveChain hOK hχ hΦ hQ h
  rw [wordWeight_true_eq_false_of_isBalanced χ α₀ hl] at h₁ h₂
  exact mul_right_cancel₀ (h₂ hf0) h₁

end Singularity.Charts.Letter
