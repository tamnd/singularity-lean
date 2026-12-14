/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ShiftTower
import Singularity.Valuation.T2DistanceKernel

/-!
# The exact distances along an affine isoclinic tower

This file is part of the Lean work on Target T5 (milestone S13, issue #678), block (a) of box G8. It proves Volume 9, Proposition 9.5.43, part 2, of the handbook, and the core of Corollary 9.5.53. Proposition 9.5.38, part 2, gives only the inequality `μ_(n - 1) ≥ q_n μ_n` for the distances `μ_n = dist(s_n, K₀)`. This file proves the other inequality, so `μ_(n - 1) = q_n μ_n`. Then it shows that an affine isoclinic move whose two generators have the same distances to `K₀` forces this common distance to be `0`.

All fields are intermediate fields of an algebraically closed field `Ω` of characteristic `p`. The values are in multiplicative notation. So the additive statement `ν(z) ≥ β` is `w z ≤ b`, the additive value `q ν(z)` is `w z ^ q`, and the additive statement `dist(z, M) = 0` is the statement that `1` is the greatest lower bound of the values `w (z - y)` with `y ∈ M`.

1. **The algebraic point condition** (Proposition 9.5.43, part 1). For a field `M` and an element `s'` we ask that each `β ∈ Ω` algebraic over `M` has `d ∈ M` with `w (s' - d) < w (s' - β)`. In additive notation this is `ν(s' - β) < dist(s', M)`. It holds if `s'` is a limit of a pseudo Cauchy sequence in `M` of transcendental type (`T5ExactDistance.forall_exists_valuation_sub_lt_of_isTranscendentalPseudoLimit`, from `Singularity.IsTranscendentalPseudoLimit.exists_valuation_sub_lt_valuation_sub_of_isAlgebraic`).
2. **The new inequality** (`T5Isoclinic.IsIsoclinicMove.exists_valuation_sub_pow_lt`, Proposition 9.5.43, part 2). Let a move go from `s` to `s'` with the polynomial `A` of degree `q = p ^ e`, let the coefficients of `A` lie in `M`, and let `s'` satisfy the algebraic point condition over `M`. Then for each `y ∈ M` there is `d ∈ M` with `w (s' - d) ^ q < w (s - y)`. The polynomial `A - y` is monic of degree `q`, so it is the product of the factors `X - β` over its `q` roots `β` in `Ω`. So `s - y = A(s') - y` is the product of the elements `s' - β`. Each root `β` is algebraic over `M` (`T5ExactDistance.isAlgebraic_of_eval_eq`). One `d ∈ M` is nearer to `s'` than all roots (`T5ExactDistance.exists_forall_valuation_sub_lt`), and the product of `q` values above `w (s' - d)` is above `w (s' - d) ^ q` (`T5ExactDistance.pow_card_lt_prod`).
3. **The exact distances** (`T5Isoclinic.IsIsoclinicMove.lowerBounds_image_eq`, `T5AffineTower.IsAffineIsoclinicTower.lowerBounds_image_eq`, Proposition 9.5.43, part 2). For an affine move from `u - c₀` to `η` over `L` with `M ≤ L`, the coefficients and `c₀` in `M`, and the algebraic point condition for `η` over `M`, the set of the values `w (u - y)` and the set of the values `w (η - d) ^ q`, with `y, d ∈ M`, have the same lower bounds. This is `dist(u, M) = q dist(η, M)`. Proposition 9.5.38, part 1 (`T5Isoclinic.IsIsoclinicMove.valuation_sub_eval_eq`), gives one inclusion, and part 2 above gives the other. For the step `n` of an affine tower this is `μ_n = q_n μ_(n + 1)` in the indices of the file. So the two sets have the same greatest lower bounds (`T5AffineTower.IsAffineIsoclinicTower.isGLB_iff`).
4. **A distance with `D = q D`** (`T5ExactDistance.isGLB_one_of_lowerBounds_eq`). Let the values be real (`T5Data.IsRealValued`), let `z` have a finite distance from `M`, and let the set of the values `w (z - y)` and the set of the values `w (z - y) ^ q` with `q ≥ 2` have the same lower bounds. Then `1` is the greatest lower bound of the values `w (z - y)`. That is, `dist(z, M) = 0`. A value `w (z - y) < 1` is not possible. A lower bound `g ≠ 0` has a `q ^ j`-th root that is again a lower bound, so `g ≤ w (z - y) ^ (q ^ j)` for each `j`, and this fails for large `j` because the values are archimedean. A lower bound `b > 1` is not possible either, because each power `b ^ (q ^ j)` is a lower bound too.
5. **Corollary 9.5.53** (`T5Isoclinic.IsIsoclinicMove.isGLB_one`, `T5Isoclinic.IsIsoclinicMove.not_isIsoclinicMove_of_not_isGLB`). Let an affine move go from `u - c₀` to `η` as in point 3, and let `u` and `η` have the same distances to `M`: `w (η - d) = w (u - d)` for each `d ∈ M`. Then `dist(u, M) = dist(η, M) = 0`. So if this distance is not `0`, then no such move exists.

## Main results

* `T5Isoclinic.IsIsoclinicMove.exists_valuation_sub_pow_lt` and `T5AffineTower.IsAffineIsoclinicTower.exists_valuation_sub_pow_lt`: the new inequality `μ_(n - 1) ≤ q_n μ_n` of Proposition 9.5.43, part 2.
* `T5Isoclinic.IsIsoclinicMove.lowerBounds_image_eq`, `T5AffineTower.IsAffineIsoclinicTower.lowerBounds_image_eq` and `T5AffineTower.IsAffineIsoclinicTower.isGLB_iff`: the equality `μ_(n - 1) = q_n μ_n` of Proposition 9.5.43, part 2.
* `T5ExactDistance.isGLB_one_of_lowerBounds_eq`: a finite distance `D` with `D = q D` and `q ≥ 2` is `0`.
* `T5Isoclinic.IsIsoclinicMove.isGLB_one`, `T5Isoclinic.IsIsoclinicMove.not_isIsoclinicMove_of_not_isGLB` and `T5AffineTower.IsAffineIsoclinicTower.isGLB_one`: the core of Corollary 9.5.53.

## The choices

* The handbook gets the algebraic point condition from the transcendental approximation type of `s_n` over `K₀` (Proposition 9.5.43, part 1). This needs the algebraic maximality of the henselization of `K₀` (Volume 5, Corollary 4.5.6) and Proposition 9.8.6, which are not in Lean in the form that the data of Target T5 need. So the results take the algebraic point condition as a hypothesis `hT`. The lemma `T5ExactDistance.forall_exists_valuation_sub_lt_of_isTranscendentalPseudoLimit` gives it from a pseudo Cauchy sequence in `M` of transcendental type with the limit `s'`.
* The file states a distance as a cut, not as a real number. The equality `μ_(n - 1) = q_n μ_n` is the equality of the sets of lower bounds, and `dist(z, M) = 0` is `IsGLB _ 1`. The new inequality is strict: `w (s' - d) ^ q < w (s - y)`.
* The handbook takes `K₀` as the field of the distances. The file takes an arbitrary intermediate field `M`. The new inequality does not need `M ≤ L`. The equality of the lower bounds asks `M ≤ L`, as in Proposition 9.5.38, part 1.
* Definition 9.5.51 (the exchange) and Theorem 9.5.52 are in `Singularity/Valuation/T5ExchangeStep.lean`, which imports this file. Corollary 9.5.53 uses Theorem 9.5.52, part 3, only for the fact that the two generators `y` and `η` of the step have the same distances to `K₀`. So `T5Isoclinic.IsIsoclinicMove.isGLB_one` takes this fact as the hypothesis `hsame`. The finite distance of `η` comes from Proposition 9.5.38, part 1 (`T5Isoclinic.IsIsoclinicMove.hasFiniteDistance`), and the real values come from `T5Data.IsRealValued`.

## What is not proved

* Proposition 9.5.43, part 1, is not proved in the data of Target T5. The file does not show that `s_n` is transcendental over `K₀` or that its approximation type over `K₀` is transcendental. The formula `μ_n = μ_0 / (q_1 ⋯ q_n)` and part 3 are not stated.
* This file does not show that a step of an exchange after the first has two generators with the same distances to `K₀`. `Singularity/Valuation/T5ExchangeStep.lean` shows it (Theorem 9.5.52, parts 2 and 3) and proves Corollary 9.5.53 for the steps of an exchange with the hypothesis `hT`. Proposition 9.5.54 and Corollary 9.5.55 stay open.
* Box G8 (the second level exchange), Target T5 and resolution in dimension 4 (`Res(p, 4)`) stay open.

## References

* The handbook, Volume 9, Proposition 9.5.43, parts 1 and 2, and Corollary 9.5.53.
* The handbook, Volume 9, Proposition 9.5.38, Definition 9.5.51 and Theorem 9.5.52.
* The plan of Target T5 (issue #678): block (a) of box G8.
-/

open Polynomial IntermediateField

namespace Singularity

open T5Isoclinic

namespace T5ExactDistance

/-! ### Products of values -/

section Values

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **A product of large values.** Let `S` be a nonempty multiset, and let `g < f i` for each `i ∈ S`. Then `g ^ card S` is less than the product of the values `f i` over `S`. -/
theorem pow_card_lt_prod {ι : Type*} {f : ι → Γ₀} {g : Γ₀} (S : Multiset ι) (hS : S ≠ 0)
    (h : ∀ i ∈ S, g < f i) : g ^ Multiset.card S < (S.map f).prod := by
  revert hS h
  induction S using Multiset.induction_on with
  | empty => intro hS; exact absurd rfl hS
  | cons i S ih =>
    intro _ h
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ']
    have hi : g < f i := h i (Multiset.mem_cons.2 (Or.inl rfl))
    rcases eq_or_ne S 0 with rfl | hS0
    · simpa using hi
    · have ih' := ih hS0 fun j hj => h j (Multiset.mem_cons.2 (Or.inr hj))
      calc g * g ^ Multiset.card S ≤ f i * g ^ Multiset.card S := mul_le_mul' hi.le le_rfl
        _ < f i * (S.map f).prod := mul_lt_mul_of_pos_left ih' (zero_le.trans_lt hi)

end Values

/-! ### Roots over a subfield -/

section Roots

variable {K Ω Γ₀ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ₀]
  {w : Valuation Ω Γ₀} {M : IntermediateField K Ω}

/-- **One element nearer than finitely many points.** Let `S` be a finite multiset of elements of `Ω`, and let each `β ∈ S` have `d ∈ M` with `w (s' - d) < w (s' - β)`. Then one `d ∈ M` has `w (s' - d) < w (s' - β)` for each `β ∈ S`. -/
theorem exists_forall_valuation_sub_lt {s' : Ω} (S : Multiset Ω)
    (h : ∀ β ∈ S, ∃ d ∈ M, w (s' - d) < w (s' - β)) :
    ∃ d ∈ M, ∀ β ∈ S, w (s' - d) < w (s' - β) := by
  revert h
  induction S using Multiset.induction_on with
  | empty => intro _; exact ⟨0, M.zero_mem, fun β hβ => by simp at hβ⟩
  | cons β S ih =>
    intro h
    obtain ⟨d₁, hd₁, h₁⟩ := ih fun γ hγ => h γ (Multiset.mem_cons.2 (Or.inr hγ))
    obtain ⟨d₂, hd₂, h₂⟩ := h β (Multiset.mem_cons.2 (Or.inl rfl))
    rcases le_total (w (s' - d₁)) (w (s' - d₂)) with hle | hle
    · refine ⟨d₁, hd₁, fun γ hγ => ?_⟩
      rcases Multiset.mem_cons.1 hγ with rfl | hγ
      · exact hle.trans_lt h₂
      · exact h₁ γ hγ
    · refine ⟨d₂, hd₂, fun γ hγ => ?_⟩
      rcases Multiset.mem_cons.1 hγ with rfl | hγ
      · exact h₂
      · exact hle.trans_lt (h₁ γ hγ)

variable {p : ℕ} [CharP Ω p]

/-- **A root of `A - y` is algebraic.** Let `e ≥ 1`, `a 0 ≠ 0`, let the coefficients `a i` with `i < e` lie in `M`, and let `y ∈ M`. Then each `β` with `A(β) = y` is algebraic over `M`. The polynomial `A - y` has its coefficients in `M`, and it is not `0`, because it is separable. -/
theorem isAlgebraic_of_eval_eq {e : ℕ} {a : ℕ → Ω} (he : 1 ≤ e) (ha0 : a 0 ≠ 0)
    (hM : ∀ i < e, a i ∈ M) {y β : Ω} (hy : y ∈ M) (hβ : (additivePoly p e a).eval β = y) :
    IsAlgebraic M β := by
  let aM : ℕ → M := fun i => if h : i < e then ⟨a i, hM i h⟩ else 0
  let g : M[X] := additivePoly p e aM - C ⟨y, hy⟩
  have hmap : g.map (algebraMap M Ω) = additivePoly p e a - C y := by
    simp only [g, Polynomial.map_sub, map_additivePoly, map_C]
    congr 1
    exact additivePoly_congr fun i hi => by simp [aM, hi]
  refine ⟨g, fun hg => ?_, ?_⟩
  · have h1 := (separable_additivePoly_sub_C (p := p) he ha0 y).ne_zero
    rw [← hmap, hg, Polynomial.map_zero] at h1
    exact h1 rfl
  · rw [aeval_def, eval₂_eq_eval_map, hmap, eval_sub, eval_C, hβ, sub_self]

end Roots

/-! ### The algebraic point condition from a transcendental type -/

section Transcendental

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {W : ValuationSubring Ω}
  {M : IntermediateField K Ω}

/-- **The algebraic point condition** (Volume 9, Proposition 9.5.43, part 1, second claim). Let `t` be a limit of a pseudo Cauchy sequence `cs` in `M` of transcendental type. Then each `β ∈ Ω` algebraic over `M` has `d ∈ M` with `w (t - d) < w (t - β)`. In additive notation, `ν(t - β) < dist(t, M)`. This is the hypothesis `hT` of the results below. -/
theorem forall_exists_valuation_sub_lt_of_isTranscendentalPseudoLimit {cs : ℕ → M} {t : Ω}
    (h : IsTranscendentalPseudoLimit W cs t) :
    ∀ β : Ω, IsAlgebraic M β → ∃ d ∈ M, W.valuation (t - d) < W.valuation (t - β) :=
  fun _ hβ =>
    let ⟨b, hb⟩ := h.exists_valuation_sub_lt_valuation_sub_of_isAlgebraic hβ
    ⟨b, b.2, hb⟩

end Transcendental

/-! ### A distance with `D = q D` -/

section Real

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {W : ValuationSubring Ω}

/-- **Real values are archimedean above `1`.** If the values are real, then for each `b > 1` and each value `g` there is `N` with `g < b ^ N`. -/
theorem exists_lt_pow (hW : T5Data.IsRealValued W) {b : W.ValueGroup} (hb : 1 < b)
    (g : W.ValueGroup) : ∃ N : ℕ, g < b ^ N := by
  obtain ⟨ev, hev, hev'⟩ := hW
  have hb0 : b ≠ 0 := (zero_lt_one.trans hb).ne'
  rcases eq_or_ne g 0 with rfl | hg0
  · exact ⟨0, by rw [pow_zero]; exact zero_lt_one⟩
  have h1 : ev 1 = 0 := by
    have h := hev 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h
    linarith
  have hpow : ∀ n : ℕ, ev (b ^ n) = n * ev b := by
    intro n
    induction n with
    | zero => simp [h1]
    | succ n ih =>
      rw [pow_succ, hev _ _ (pow_ne_zero _ hb0) hb0, ih]
      push_cast
      ring
  have hneg : ev b < 0 := by
    have h2 := hev' 1 b one_ne_zero hb
    rwa [h1] at h2
  obtain ⟨N, hN⟩ := exists_nat_gt (ev g / ev b)
  have h2 : (N : ℝ) * ev b < ev g := by
    have h3 := mul_lt_mul_of_neg_right hN hneg
    rwa [div_mul_cancel₀ _ hneg.ne] at h3
  refine ⟨N, lt_of_not_ge fun hle => ?_⟩
  rcases hle.lt_or_eq with hlt | heq
  · have h3 := hev' _ _ (pow_ne_zero _ hb0) hlt
    rw [hpow] at h3
    linarith
  · rw [← heq, hpow] at h2
    linarith

variable [IsAlgClosed Ω] {M : IntermediateField K Ω}

/-- **A finite distance with `D = q D` is `0`** (Volume 9, Corollary 9.5.53, the last step of the proof). Let the values be real, let `z` have a finite distance from `M`, and let `q ≥ 2`. Let the set of the values `w (z - y)` and the set of the values `w (z - y) ^ q`, with `y ∈ M`, have the same lower bounds. That is, `dist(z, M) = q dist(z, M)`. Then `1` is the greatest lower bound of the values `w (z - y)`, that is, `dist(z, M) = 0`. -/
theorem isGLB_one_of_lowerBounds_eq (hW : T5Data.IsRealValued W) {z : Ω}
    (hfin : HasFiniteDistance W M z) {q : ℕ} (hq : 2 ≤ q)
    (hlb : lowerBounds ((fun y => W.valuation (z - y)) '' (M : Set Ω)) =
      lowerBounds ((fun y => W.valuation (z - y) ^ q) '' (M : Set Ω))) :
    IsGLB ((fun y => W.valuation (z - y)) '' (M : Set Ω)) 1 := by
  have hq0 : q ≠ 0 := by omega
  have hq1 : 1 < q := by omega
  have hT1 : ∀ b, b ∈ lowerBounds ((fun y => W.valuation (z - y)) '' (M : Set Ω)) ↔
      ∀ y ∈ M, b ≤ W.valuation (z - y) := fun b => by
    simp only [mem_lowerBounds, Set.forall_mem_image, SetLike.mem_coe]
  have hT2 : ∀ b, b ∈ lowerBounds ((fun y => W.valuation (z - y)) '' (M : Set Ω)) ↔
      ∀ y ∈ M, b ≤ W.valuation (z - y) ^ q := fun b => by
    rw [hlb]
    simp only [mem_lowerBounds, Set.forall_mem_image, SetLike.mem_coe]
  -- Each value has a `q`-th root.
  have hroot : ∀ g : W.ValueGroup, ∃ r, r ^ q = g := fun g => by
    obtain ⟨x, rfl⟩ := W.valuation_surjective g
    obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_pow_nat_eq x (Nat.pos_of_ne_zero hq0)
    exact ⟨W.valuation ξ, by rw [← map_pow, hξ]⟩
  -- The `q`-th root of a lower bound is a lower bound.
  have hup : ∀ b, b ∈ lowerBounds ((fun y => W.valuation (z - y)) '' (M : Set Ω)) →
      ∃ r, r ∈ lowerBounds ((fun y => W.valuation (z - y)) '' (M : Set Ω)) ∧ r ^ q = b := by
    intro b hb
    obtain ⟨r, hr⟩ := hroot b
    refine ⟨r, (hT1 r).2 fun y hy => ?_, hr⟩
    by_contra hlt
    rw [not_le] at hlt
    have h1 := (hT2 b).1 hb y hy
    rw [← hr] at h1
    exact absurd h1 (not_le.2 (pow_lt_pow_left₀ hlt zero_le hq0))
  -- The `q`-th power of a lower bound is a lower bound.
  have hdown : ∀ b, b ∈ lowerBounds ((fun y => W.valuation (z - y)) '' (M : Set Ω)) →
      b ^ q ∈ lowerBounds ((fun y => W.valuation (z - y)) '' (M : Set Ω)) := fun b hb =>
    (hT2 _).2 fun y hy => pow_le_pow_left₀ zero_le ((hT1 b).1 hb y hy) q
  have hiterUp : ∀ j : ℕ, ∀ b, b ∈ lowerBounds ((fun y => W.valuation (z - y)) '' (M : Set Ω)) →
      ∃ r, r ∈ lowerBounds ((fun y => W.valuation (z - y)) '' (M : Set Ω)) ∧
        r ^ (q ^ j) = b := by
    intro j
    induction j with
    | zero => intro b hb; exact ⟨b, hb, by rw [pow_zero, pow_one]⟩
    | succ j ih =>
      intro b hb
      obtain ⟨r, hr, hrb⟩ := ih b hb
      obtain ⟨r', hr', hr'r⟩ := hup r hr
      exact ⟨r', hr', by rw [pow_succ' q j, pow_mul r' q (q ^ j), hr'r, hrb]⟩
  have hiterDown : ∀ j : ℕ, ∀ b, b ∈ lowerBounds ((fun y => W.valuation (z - y)) '' (M : Set Ω)) →
      b ^ (q ^ j) ∈ lowerBounds ((fun y => W.valuation (z - y)) '' (M : Set Ω)) := by
    intro j
    induction j with
    | zero => intro b hb; rwa [pow_zero, pow_one]
    | succ j ih =>
      intro b hb
      rw [pow_succ q j, pow_mul b (q ^ j) q]
      exact hdown _ (ih b hb)
  obtain ⟨y₀, hy₀, hfin'⟩ := hfin
  have hg0 := (hT1 (W.valuation y₀)).2 hfin'
  -- Each value is at least `1`.
  have hone : ∀ y ∈ M, 1 ≤ W.valuation (z - y) := by
    intro y hy
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨N, hN⟩ := hW.exists_pow_lt (z - y) y₀ hlt hy₀
    obtain ⟨r, hr, hrg⟩ := hiterUp N _ hg0
    have h1 : W.valuation y₀ ≤ W.valuation (z - y) ^ (q ^ N) := by
      rw [← hrg]
      exact pow_le_pow_left₀ zero_le ((hT1 r).1 hr y hy) _
    have h2 : W.valuation (z - y) ^ (q ^ N) ≤ W.valuation (z - y) ^ N :=
      pow_le_pow_right_of_le_one' hlt.le (Nat.lt_pow_self hq1).le
    exact absurd (h1.trans h2) (not_le.2 hN)
  -- No lower bound is above `1`.
  refine ⟨(hT1 1).2 hone, fun b hb => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨N, hN⟩ := exists_lt_pow hW hlt (W.valuation z)
  have h1 := (hT1 _).1 (hiterDown N b hb) 0 M.zero_mem
  rw [sub_zero] at h1
  have h2 : b ^ N ≤ b ^ (q ^ N) := pow_le_pow_right' hlt.le (Nat.lt_pow_self hq1).le
  exact absurd (h2.trans h1) (not_le.2 hN)

end Real

end T5ExactDistance

/-! ### Proposition 9.5.43, part 2, for one move -/

namespace T5Isoclinic.IsIsoclinicMove

section Move

variable {K Ω Γ₀ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ₀]
  [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p] {w : Valuation Ω Γ₀}
  {L M : IntermediateField K Ω} {e : ℕ} {a : ℕ → Ω} {κ : Γ₀}

/-- **The new inequality** (Volume 9, Proposition 9.5.43, part 2). Let a move go from `s` to `s'` over `L` with the polynomial `A` of degree `q = p ^ e`. Let the coefficients of `A` lie in `M`, and let each `β ∈ Ω` algebraic over `M` have `d ∈ M` with `w (s' - d) < w (s' - β)` (the hypothesis `hT`, Proposition 9.5.43, part 1). Then for each `y ∈ M` there is `d ∈ M` with `w (s' - d) ^ q < w (s - y)`. In additive notation, `ν(s - y) < q dist(s', M)`, so `dist(s, M) ≤ q dist(s', M)`. The element `s - y` is the product of the elements `s' - β` over the `q` roots `β` of `A - y`, and each root is algebraic over `M`. The field `M` need not lie in `L`. -/
theorem exists_valuation_sub_pow_lt {s s' : Ω} (h : IsIsoclinicMove w p L e a κ s s')
    (hM : ∀ i < e, a i ∈ M) (hT : ∀ β : Ω, IsAlgebraic M β → ∃ d ∈ M, w (s' - d) < w (s' - β))
    {y : Ω} (hy : y ∈ M) : ∃ d ∈ M, w (s' - d) ^ (p ^ e) < w (s - y) := by
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  set P := additivePoly p e a - C y with hP
  have hdeg : P.natDegree = p ^ e := by
    rw [hP, natDegree_sub_C, natDegree_additivePoly hp1]
  have hmon : P.Monic := by
    refine (monic_additivePoly hp1 e a).sub_of_left (degree_C_le.trans_lt ?_)
    rw [← natDegree_pos_iff_degree_pos, natDegree_additivePoly hp1]
    exact pow_pos (by omega) e
  have hcard : Multiset.card P.roots = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hfac : (P.roots.map fun β => X - C β).prod = P :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hcard
  have hPs : P.eval s' = s - y := by
    rw [hP, eval_sub, eval_C, h.eval_eq]
  have heval : s - y = (P.roots.map fun β => s' - β).prod := by
    conv_lhs => rw [← hPs, ← hfac, eval_multiset_prod, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun β _ => ?_)
    simp
  have halg : ∀ β ∈ P.roots, IsAlgebraic M β := fun β hβ => by
    have h1 := ((mem_roots hmon.ne_zero).1 hβ).eq_zero
    rw [hP, eval_sub, eval_C, sub_eq_zero] at h1
    exact T5ExactDistance.isAlgebraic_of_eval_eq h.isIsoclinicAdditive.one_le
      h.isIsoclinicAdditive.ne_zero hM hy h1
  obtain ⟨d, hd, hlt⟩ :=
    T5ExactDistance.exists_forall_valuation_sub_lt P.roots fun β hβ => hT β (halg β hβ)
  refine ⟨d, hd, ?_⟩
  have hne : P.roots ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero, hdeg] at hcard
    exact (pow_pos (by omega : 0 < p) e).ne hcard
  rw [heval, map_multiset_prod, Multiset.map_map, ← hdeg, ← hcard]
  exact T5ExactDistance.pow_card_lt_prod P.roots hne fun β hβ => hlt β hβ

/-- **The exact distances** (Volume 9, Proposition 9.5.43, part 2). Let an affine move go from `u - c₀` to `η` over `L` with the polynomial `A` of degree `q = p ^ e`. Let `M ≤ L`, let the coefficients of `A` and `c₀` lie in `M`, and let `η` satisfy the algebraic point condition `hT` over `M`. Then the set of the values `w (u - y)` and the set of the values `w (η - d) ^ q`, with `y, d ∈ M`, have the same lower bounds. In additive notation, `dist(u, M) = q dist(η, M)`. -/
theorem lowerBounds_image_eq {u c₀ η : Ω} (h : IsIsoclinicMove w p L e a κ (u - c₀) η)
    (hML : M ≤ L) (hM : ∀ i < e, a i ∈ M) (hc : c₀ ∈ M)
    (hT : ∀ β : Ω, IsAlgebraic M β → ∃ d ∈ M, w (η - d) < w (η - β)) :
    lowerBounds ((fun y => w (u - y)) '' (M : Set Ω)) =
      lowerBounds ((fun d => w (η - d) ^ (p ^ e)) '' (M : Set Ω)) := by
  ext g
  simp only [mem_lowerBounds, Set.forall_mem_image, SetLike.mem_coe]
  constructor
  · intro hg d hd
    have h1 := h.valuation_sub_eval_eq (hML hd)
    rw [sub_sub] at h1
    rw [← h1]
    exact hg (M.add_mem hc (T5IsoclinicLimit.eval_additivePoly_mem hM hd))
  · intro hg y hy
    obtain ⟨d, hd, hlt⟩ := h.exists_valuation_sub_pow_lt hM hT (M.sub_mem hy hc)
    rw [sub_sub_sub_cancel_right] at hlt
    exact (hg hd).trans hlt.le

end Move

/-! ### The core of Corollary 9.5.53 -/

section Corollary

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime]
  [CharP Ω p] {W : ValuationSubring Ω} {L M : IntermediateField K Ω} {e : ℕ} {a : ℕ → Ω}
  {κ : W.ValueGroup}

/-- **The core of Corollary 9.5.53.** Let the values be real, and let an affine move go from `u - c₀` to `η` over `L` with the polynomial `A` of degree `q = p ^ e`. Let `M ≤ L`, let the coefficients of `A` and `c₀` lie in `M`, and let `η` satisfy the algebraic point condition `hT` over `M`. Let `u` and `η` have the same distances to `M`: `w (η - d) = w (u - d)` for each `d ∈ M` (the hypothesis `hsame`, Theorem 9.5.52, part 3). Then `1` is the greatest lower bound of the values `w (u - d)` with `d ∈ M`. In additive notation, `dist(u, M) = dist(η, M) = 0`. Proposition 9.5.43, part 2, gives `D = q D` with `q ≥ 2`, and `D` is finite by Proposition 9.5.38, part 1. -/
theorem isGLB_one (hW : T5Data.IsRealValued W) {u c₀ η : Ω}
    (h : IsIsoclinicMove W.valuation p L e a κ (u - c₀) η) (hML : M ≤ L)
    (hM : ∀ i < e, a i ∈ M) (hc : c₀ ∈ M)
    (hT : ∀ β : Ω, IsAlgebraic M β → ∃ d ∈ M, W.valuation (η - d) < W.valuation (η - β))
    (hsame : ∀ d ∈ M, W.valuation (η - d) = W.valuation (u - d)) :
    IsGLB ((fun d => W.valuation (u - d)) '' (M : Set Ω)) 1 := by
  have himg : (fun d => W.valuation (u - d)) '' (M : Set Ω) =
      (fun d => W.valuation (η - d)) '' (M : Set Ω) :=
    Set.image_congr fun d hd => (hsame d hd).symm
  have hlb := h.lowerBounds_image_eq hML hM hc hT
  rw [himg] at hlb ⊢
  have hq : 2 ≤ p ^ e := (Fact.out : p.Prime).two_le.trans
    (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 h.isIsoclinicAdditive.one_le) p)
  exact T5ExactDistance.isGLB_one_of_lowerBounds_eq hW (h.hasFiniteDistance hML) hq hlb

/-- **No move if the distance is not `0`** (Volume 9, Corollary 9.5.53). Let the values be real, and let `1` not be the greatest lower bound of the values `w (u - d)` with `d ∈ M`. That is, `dist(u, M) ≠ 0`. Let `η` have the same distances to `M` as `u`, and let `η` satisfy the algebraic point condition over `M`. Then there is no affine move from `u - c₀` to `η` over a field `L ≥ M` whose polynomial has its coefficients in `M`, with `c₀ ∈ M`. -/
theorem not_isIsoclinicMove_of_not_isGLB (hW : T5Data.IsRealValued W) {u c₀ η : Ω}
    (hD : ¬ IsGLB ((fun d => W.valuation (u - d)) '' (M : Set Ω)) 1) (hML : M ≤ L)
    (hM : ∀ i < e, a i ∈ M) (hc : c₀ ∈ M)
    (hT : ∀ β : Ω, IsAlgebraic M β → ∃ d ∈ M, W.valuation (η - d) < W.valuation (η - β))
    (hsame : ∀ d ∈ M, W.valuation (η - d) = W.valuation (u - d)) :
    ¬ IsIsoclinicMove W.valuation p L e a κ (u - c₀) η := fun h =>
  hD (h.isGLB_one hW hML hM hc hT hsame)

end Corollary

end T5Isoclinic.IsIsoclinicMove

/-! ### Proposition 9.5.43, part 2, along an affine tower -/

namespace T5AffineTower.IsAffineIsoclinicTower

variable {K Ω Γ₀ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ₀]
  [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p] {w : Valuation Ω Γ₀}
  {L : ℕ → IntermediateField K Ω} {M : IntermediateField K Ω} {e : ℕ → ℕ} {a : ℕ → ℕ → Ω}
  {κ : ℕ → Γ₀} {c s : ℕ → Ω} {n : ℕ}

/-- **The new inequality along a tower** (Volume 9, Proposition 9.5.43, part 2). Let `s` be an affine tower. Let the coefficients of `A_n` and the constant `c n` lie in `M`, and let `s (n + 1)` satisfy the algebraic point condition over `M`. Then for each `y ∈ M` there is `d ∈ M` with `w (s (n + 1) - d) ^ q_n < w (s n - y)`, where `q_n = p ^ (e n)`. In additive notation, `dist(s n, M) ≤ q_n dist(s (n + 1), M)`. -/
theorem exists_valuation_sub_pow_lt (h : IsAffineIsoclinicTower w p L e a κ c s)
    (hM : ∀ i < e n, a n i ∈ M) (hc : c n ∈ M)
    (hT : ∀ β : Ω, IsAlgebraic M β → ∃ d ∈ M, w (s (n + 1) - d) < w (s (n + 1) - β))
    {y : Ω} (hy : y ∈ M) : ∃ d ∈ M, w (s (n + 1) - d) ^ (p ^ e n) < w (s n - y) := by
  obtain ⟨d, hd, hlt⟩ := (h n).exists_valuation_sub_pow_lt hM hT (M.sub_mem hy hc)
  exact ⟨d, hd, by rwa [sub_sub_sub_cancel_right] at hlt⟩

/-- **The exact distances along a tower** (Volume 9, Proposition 9.5.43, part 2). Let `s` be an affine tower, let `M ≤ L n`, let the coefficients of `A_n` and the constant `c n` lie in `M`, and let `s (n + 1)` satisfy the algebraic point condition over `M`. Then the set of the values `w (s n - y)` and the set of the values `w (s (n + 1) - d) ^ q_n`, with `y, d ∈ M`, have the same lower bounds. In additive notation, `μ_n = q_n μ_(n + 1)`. The handbook writes this as `μ_(n - 1) = q_n μ_n`. -/
theorem lowerBounds_image_eq (h : IsAffineIsoclinicTower w p L e a κ c s) (hML : M ≤ L n)
    (hM : ∀ i < e n, a n i ∈ M) (hc : c n ∈ M)
    (hT : ∀ β : Ω, IsAlgebraic M β → ∃ d ∈ M, w (s (n + 1) - d) < w (s (n + 1) - β)) :
    lowerBounds ((fun y => w (s n - y)) '' (M : Set Ω)) =
      lowerBounds ((fun d => w (s (n + 1) - d) ^ (p ^ e n)) '' (M : Set Ω)) :=
  (h n).lowerBounds_image_eq hML hM hc hT

/-- **The same greatest lower bounds** (Volume 9, Proposition 9.5.43, part 2). Under the hypotheses of `lowerBounds_image_eq`, a value `g` is the greatest lower bound of the values `w (s n - y)` if and only if it is the greatest lower bound of the values `w (s (n + 1) - d) ^ q_n`. -/
theorem isGLB_iff (h : IsAffineIsoclinicTower w p L e a κ c s) (hML : M ≤ L n)
    (hM : ∀ i < e n, a n i ∈ M) (hc : c n ∈ M)
    (hT : ∀ β : Ω, IsAlgebraic M β → ∃ d ∈ M, w (s (n + 1) - d) < w (s (n + 1) - β)) (g : Γ₀) :
    IsGLB ((fun y => w (s n - y)) '' (M : Set Ω)) g ↔
      IsGLB ((fun d => w (s (n + 1) - d) ^ (p ^ e n)) '' (M : Set Ω)) g := by
  unfold IsGLB
  rw [h.lowerBounds_image_eq hML hM hc hT]

/-- **The core of Corollary 9.5.53 along a tower.** Let the values be real, let `s` be an affine tower, let `M ≤ L n`, let the coefficients of `A_n` and the constant `c n` lie in `M`, and let `s (n + 1)` satisfy the algebraic point condition over `M`. If `s n` and `s (n + 1)` have the same distances to `M`, then `1` is the greatest lower bound of the values `w (s n - d)` with `d ∈ M`, that is, `dist(s n, M) = 0`. -/
theorem isGLB_one {W : ValuationSubring Ω} (hW : T5Data.IsRealValued W) {κ : ℕ → W.ValueGroup}
    (h : IsAffineIsoclinicTower W.valuation p L e a κ c s) (hML : M ≤ L n)
    (hM : ∀ i < e n, a n i ∈ M) (hc : c n ∈ M)
    (hT : ∀ β : Ω, IsAlgebraic M β →
      ∃ d ∈ M, W.valuation (s (n + 1) - d) < W.valuation (s (n + 1) - β))
    (hsame : ∀ d ∈ M, W.valuation (s (n + 1) - d) = W.valuation (s n - d)) :
    IsGLB ((fun d => W.valuation (s n - d)) '' (M : Set Ω)) 1 :=
  (h n).isGLB_one hW hML hM hc hT hsame

end T5AffineTower.IsAffineIsoclinicTower

end Singularity
