/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.HullDefs
import Singularity.Valuation.StepByPthRoot

/-!
# Newton's method in a closed subfield

Let `w` be a valuation of `P` with values in `ℝ≥0`, sequentially complete, and let `K1` be a
subfield of `P` that is closed for `w`. Let `g` be a polynomial with coefficients in `K1` of value
at most `1`, and let `α₀ ∈ K1` have value at most `1`, with `|g(α₀)| < 1` and `|g'(α₀)| = 1`. Then
`g` has a root `θ ∈ K1` with `|θ - α₀| < 1` and `|g'(θ)| = 1`
(`Singularity.LargeField.exists_root_of_valuation_eval_lt`).

## The proof

The Newton step `x ↦ x - g(x) / g'(x)` moves `x` by `|g(x)|` and, by the Taylor expansion of `g`
at `x` over the valuation ring, squares the value of `g`, while `|g'|` stays `1`. So from
`c = |g(α₀)| < 1` the steps have values at most `c ^ 2 ^ n`, the iterates form a Cauchy sequence,
and its limit `θ` lies in `K1` because `K1` is closed. Since `|g(x) - g(y)| ≤ |x - y|` for integral
`x, y`, the value of `g(θ)` is below every `c ^ 2 ^ n`, so `g(θ) = 0`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

namespace Singularity.LargeField

open Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0}

private theorem eval_map_coe (gO : w.valuationSubring[X]) (x : w.valuationSubring) :
    (gO.map w.valuationSubring.subtype).eval (x : P) = ((gO.eval x : w.valuationSubring) : P) := by
  rw [eval_map]
  exact eval₂_at_apply _ _

/-- **An integral polynomial is `1`-Lipschitz on the unit disc.** For a polynomial over the
valuation ring of `w` and points `x, y` of the valuation ring, `|g(x) - g(y)| ≤ |x - y|`. -/
theorem valuation_eval_sub_eval_le (gO : w.valuationSubring[X]) (x y : w.valuationSubring) :
    w ((gO.map w.valuationSubring.subtype).eval (x : P) -
      (gO.map w.valuationSubring.subtype).eval (y : P)) ≤ w ((x : P) - y) := by
  obtain ⟨z, hz⟩ := gO.evalSubFactor x y
  rw [eval_map_coe, eval_map_coe,
    show ((gO.eval x : w.valuationSubring) : P) - (gO.eval y : w.valuationSubring) =
      ((gO.eval x - gO.eval y : w.valuationSubring) : P) from rfl, hz,
    show ((z * (x - y) : w.valuationSubring) : P) = (z : P) * ((x : P) - y) from rfl, map_mul]
  exact mul_le_of_le_one_left' ((w.mem_valuationSubring_iff _).1 z.2)

/-- **The Newton step.** Let `g` be a polynomial over the valuation ring of `w` and `x` a point of
value at most `1` with `|g(x)| < 1` and `|g'(x)| = 1`. Then `x' = x - g(x) / g'(x)` has value at
most `1`, `|x' - x| = |g(x)|`, `|g(x')| ≤ |g(x)| ^ 2` and `|g'(x')| = 1`. -/
theorem newton_step (gO : w.valuationSubring[X]) {g : P[X]}
    (hgO : gO.map w.valuationSubring.subtype = g) {x : P} (hx : w x ≤ 1) (h1 : w (g.eval x) < 1)
    (h2 : w (g.derivative.eval x) = 1) :
    w (x - g.eval x / g.derivative.eval x) ≤ 1 ∧
      w (x - g.eval x / g.derivative.eval x - x) = w (g.eval x) ∧
      w (g.eval (x - g.eval x / g.derivative.eval x)) ≤ w (g.eval x) ^ 2 ∧
      w (g.derivative.eval (x - g.eval x / g.derivative.eval x)) = 1 := by
  subst hgO
  set g := gO.map w.valuationSubring.subtype with hg
  have hd0 : g.derivative.eval x ≠ 0 := by
    intro h; rw [h, map_zero] at h2; exact zero_ne_one h2
  set δ : P := -(g.eval x / g.derivative.eval x) with hδ
  have hvδ : w δ = w (g.eval x) := by rw [hδ, Valuation.map_neg, map_div₀, h2, div_one]
  have hxδ : x - g.eval x / g.derivative.eval x = x + δ := by rw [hδ, ← sub_eq_add_neg]
  have hδ1 : w δ ≤ 1 := hvδ ▸ h1.le
  obtain ⟨xO, rfl⟩ : ∃ xO : w.valuationSubring, (xO : P) = x :=
    ⟨⟨x, (w.mem_valuationSubring_iff x).2 hx⟩, rfl⟩
  obtain ⟨δO, hδO⟩ : ∃ δO : w.valuationSubring, (δO : P) = δ :=
    ⟨⟨δ, (w.mem_valuationSubring_iff δ).2 hδ1⟩, rfl⟩
  have hgd : g.derivative = (derivative gO).map w.valuationSubring.subtype := derivative_map _ _
  have e1 : g.eval ((xO : P) + δ) = ((gO.eval (xO + δO) : w.valuationSubring) : P) := by
    rw [← eval_map_coe, ← hδO]; rfl
  have e2 : g.derivative.eval (xO : P) =
      ((gO.derivative.eval xO : w.valuationSubring) : P) := by
    rw [hgd, eval_map_coe]
  obtain ⟨k, hk⟩ := gO.binomExpansion xO δO
  have hk' : g.eval ((xO : P) + δ) =
      g.eval (xO : P) + g.derivative.eval (xO : P) * δ + (k : P) * δ ^ 2 := by
    rw [e1, e2, eval_map_coe, hk, ← hδO]; rfl
  have hcancel : g.eval (xO : P) + g.derivative.eval (xO : P) * δ = 0 := by
    rw [hδ, mul_neg, mul_div_cancel₀ _ hd0, add_neg_cancel]
  rw [hxδ]
  refine ⟨w.map_add_le hx hδ1, by rw [add_sub_cancel_left, hvδ], ?_, ?_⟩
  · rw [hk', hcancel, zero_add, map_mul, map_pow, hvδ]
    exact mul_le_of_le_one_left' ((w.mem_valuationSubring_iff _).1 k.2)
  · have hle := valuation_eval_sub_eval_le (derivative gO) (xO + δO) xO
    rw [← hgd, show ((xO + δO : w.valuationSubring) : P) = (xO : P) + δ by rw [← hδO]; rfl,
      add_sub_cancel_left, hvδ] at hle
    have hlt : w (g.derivative.eval ((xO : P) + δ) - g.derivative.eval (xO : P)) <
        w (g.derivative.eval (xO : P)) := by
      rw [h2]; exact hle.trans_lt h1
    rw [Valuation.map_eq_of_sub_lt _ hlt, h2]

/-- **Newton's method in a closed subfield.** Let `w` be sequentially complete and `K1` a subfield
closed for `w`. Let `g` have coefficients in `K1` of value at most `1`, and let `α₀ ∈ K1` have value
at most `1` with `|g(α₀)| < 1` and `|g'(α₀)| = 1`. Then `g` has a root `θ ∈ K1` with
`|θ - α₀| < 1` and `|g'(θ)| = 1`. -/
theorem exists_root_of_valuation_eval_lt (hw : IsSequentiallyComplete w) {K1 : Subfield P}
    (hK1 : IsValuedClosed w (K1 : Set P)) {g : P[X]} (hg : ∀ i, g.coeff i ∈ K1 ∧ w (g.coeff i) ≤ 1)
    {α₀ : P} (hα : α₀ ∈ K1) (h0 : w α₀ ≤ 1) (h1 : w (g.eval α₀) < 1)
    (h2 : w (g.derivative.eval α₀) = 1) :
    ∃ θ ∈ K1, g.eval θ = 0 ∧ w (θ - α₀) < 1 ∧ w (g.derivative.eval θ) = 1 := by
  obtain ⟨gO, hgO⟩ : ∃ gO : w.valuationSubring[X], gO.map w.valuationSubring.subtype = g :=
    (mem_lifts g).1 ((lifts_iff_coeff_lifts g).2 fun n =>
      ⟨⟨_, (w.mem_valuationSubring_iff _).2 (hg n).2⟩, rfl⟩)
  have hK : ∀ {y : P}, y ∈ K1 → g.eval y ∈ K1 ∧ g.derivative.eval y ∈ K1 := fun {y} hy => by
    refine ⟨?_, ?_⟩ <;> rw [eval_eq_sum_range]
    · exact K1.sum_mem fun i _ => K1.mul_mem (hg i).1 (K1.pow_mem hy i)
    · refine K1.sum_mem fun i _ => K1.mul_mem ?_ (K1.pow_mem hy i)
      rw [coeff_derivative]
      exact K1.mul_mem (hg _).1 (K1.add_mem (natCast_mem K1 i) K1.one_mem)
  set c := w (g.eval α₀) with hc
  have hc1 : c ≤ 1 := h1.le
  let a : ℕ → P := fun n => Nat.rec α₀ (fun _ y => y - g.eval y / g.derivative.eval y) n
  have haS : ∀ n, a (n + 1) = a n - g.eval (a n) / g.derivative.eval (a n) := fun _ => rfl
  -- The invariant of the iteration.
  have hinv : ∀ n, a n ∈ K1 ∧ w (a n) ≤ 1 ∧ w (g.eval (a n)) ≤ c ^ 2 ^ n ∧
      w (g.derivative.eval (a n)) = 1 := by
    intro n
    induction n with
    | zero => exact ⟨hα, h0, by rw [pow_zero, pow_one]; exact le_rfl, h2⟩
    | succ n ih =>
      obtain ⟨hKn, hvn, hgn, hdn⟩ := ih
      have hlt : w (g.eval (a n)) < 1 :=
        (hgn.trans (pow_le_of_le_one zero_le hc1 (pow_ne_zero n two_ne_zero))).trans_lt h1
      obtain ⟨hv', -, hg', hd'⟩ := newton_step gO hgO hvn hlt hdn
      rw [haS]
      refine ⟨K1.sub_mem hKn (K1.div_mem (hK hKn).1 (hK hKn).2), hv', hg'.trans ?_, hd'⟩
      rw [show 2 ^ (n + 1) = 2 ^ n * 2 from pow_succ 2 n, pow_mul]
      exact pow_le_pow_left₀ zero_le hgn 2
  have hstep : ∀ n, w (a (n + 1) - a n) ≤ c ^ 2 ^ n := fun n => by
    obtain ⟨-, hvn, hgn, hdn⟩ := hinv n
    have hlt : w (g.eval (a n)) < 1 :=
      (hgn.trans (pow_le_of_le_one zero_le hc1 (pow_ne_zero n two_ne_zero))).trans_lt h1
    rw [haS, (newton_step gO hgO hvn hlt hdn).2.1]
    exact hgn
  have hdist : ∀ N m, w (a (N + m) - a N) ≤ c ^ 2 ^ N := fun N m => by
    induction m with
    | zero => rw [add_zero, sub_self, map_zero]; exact zero_le
    | succ m ih =>
      rw [← add_assoc, show a (N + m + 1) - a N = (a (N + m + 1) - a (N + m)) + (a (N + m) - a N)
        by ring]
      refine w.map_add_le ((hstep _).trans ?_) ih
      exact pow_le_pow_right_of_le_one' hc1 (Nat.pow_le_pow_right two_pos (Nat.le_add_right N m))
  have hsmall : ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n → c ^ 2 ^ n < ε := fun ε hε => by
    obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hε h1
    refine ⟨N, fun n hn => lt_of_le_of_lt ?_ hN⟩
    exact pow_le_pow_right_of_le_one' hc1 (hn.trans n.lt_two_pow_self.le)
  have hcauchy : ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j →
      w (a i - a j) < ε := fun ε hε => by
    obtain ⟨N, hN⟩ := hsmall ε hε
    refine ⟨N, fun i j hi hj => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [show a (N + m) - a (N + m') = (a (N + m) - a N) + -(a (N + m') - a N) by ring]
    refine w.map_add_lt ((hdist N m).trans_lt (hN N le_rfl)) ?_
    rw [Valuation.map_neg]
    exact (hdist N m').trans_lt (hN N le_rfl)
  obtain ⟨θ, hθ⟩ := hw a hcauchy
  have hθK : θ ∈ K1 := hK1 fun ε hε => by
    obtain ⟨N, hN⟩ := hθ ε hε
    exact ⟨a N, (hinv N).1, by rw [Valuation.map_sub_swap]; exact hN N le_rfl⟩
  obtain ⟨N₁, hN₁⟩ := hθ 1 one_pos
  have hθ1 : w θ ≤ 1 := by
    rw [show θ = a N₁ + -(a N₁ - θ) by ring]
    refine w.map_add_le (hinv N₁).2.1 ?_
    rw [Valuation.map_neg]
    exact (hN₁ N₁ le_rfl).le
  have hθα : w (θ - α₀) < 1 := by
    have ha0 : a 0 = α₀ := rfl
    rw [show θ - α₀ = -(a N₁ - θ) + (a (0 + N₁) - a 0) by rw [zero_add, ha0]; ring]
    refine w.map_add_lt (by rw [Valuation.map_neg]; exact hN₁ N₁ le_rfl) ?_
    exact (hdist 0 N₁).trans_lt (by rw [pow_zero, pow_one]; exact h1)
  obtain ⟨θO, rfl⟩ : ∃ θO : w.valuationSubring, (θO : P) = θ :=
    ⟨⟨θ, (w.mem_valuationSubring_iff θ).2 hθ1⟩, rfl⟩
  refine ⟨θO, hθK, ?_, hθα, ?_⟩
  · by_contra hne
    have hε : 0 < w (g.eval (θO : P)) := pos_iff_ne_zero.2 ((w.ne_zero_iff).2 hne)
    obtain ⟨N, hN⟩ := hθ _ hε
    obtain ⟨M, hM⟩ := hsmall _ hε
    set i := max N M
    have hi : w (g.eval (θO : P) - g.eval (a i)) < w (g.eval (θO : P)) := by
      have := valuation_eval_sub_eval_le gO θO ⟨a i, (w.mem_valuationSubring_iff _).2 (hinv i).2.1⟩
      rw [hgO] at this
      refine this.trans_lt ?_
      rw [Valuation.map_sub_swap]
      exact hN i (le_max_left _ _)
    have hgi : w (g.eval (a i)) < w (g.eval (θO : P)) :=
      ((hinv i).2.2.1).trans_lt (hM i (le_max_right _ _))
    have := w.map_add_lt hi hgi
    rw [sub_add_cancel] at this
    exact lt_irrefl _ this
  · have hle := valuation_eval_sub_eval_le (derivative gO) θO
      ⟨α₀, (w.mem_valuationSubring_iff _).2 h0⟩
    rw [← derivative_map, hgO] at hle
    have hlt : w (g.derivative.eval (θO : P) - g.derivative.eval α₀) <
        w (g.derivative.eval α₀) := by
      rw [h2]; exact hle.trans_lt hθα
    rw [Valuation.map_eq_of_sub_lt _ hlt, h2]

end Singularity.LargeField
