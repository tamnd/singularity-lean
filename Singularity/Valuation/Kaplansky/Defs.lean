/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.SuccPred.Basic
import Mathlib.RingTheory.Valuation.Basic

/-!
# Pseudo Cauchy sequences: the definitions

This file starts the theory of pseudo Cauchy sequences of Kaplansky [Kap42] for a field `K` with a valuation `v : Valuation K Γ₀`. The valuations are multiplicative, as in the other files of the repository. A smaller value means that two elements are nearer. So the additive statement "the values increase" of [Kap42] is the multiplicative statement "the values decrease strictly" (`StrictAnti`).

The sequences are indexed by a linearly ordered type `ι` with a successor function (`SuccOrder`), with no largest element and nonempty. Kaplansky indexes them by the ordinals below a limit ordinal. Each well-ordered type has a successor function (`SuccOrder.ofLinearWellFoundedLT`), so this covers his case, and `ι = ℕ` is the case of the other files of the repository. The successor of `n` is `Order.succ n`.

## Main definitions

* `Singularity.Kaplansky.IsPseudoCauchy v a`: the sequence `a : ι → K` is pseudo Cauchy. For `ρ < σ < τ`, `v (a τ - a σ) < v (a σ - a ρ)`. This is the definition of [Kap42, Section 2].
* `Singularity.Kaplansky.gap v a n`: the value `v (a (succ n) - a n)`. For a pseudo Cauchy sequence, `v (a m - a n) = gap v a n` for each `m > n` (`IsPseudoCauchy.valuation_sub_eq_gap`), and the gaps decrease strictly (`IsPseudoCauchy.gap_strictAnti`).
* `Singularity.Kaplansky.IsPseudoLimit v a x`: the element `x` is a pseudo limit of `a`. For `ρ < σ`, `v (x - a ρ) = v (a σ - a ρ)`.
* `Singularity.Kaplansky.ValEventuallyConst v a f`: the value `v (f (a n))` is eventually constant.
* `Singularity.Kaplansky.IsTranscendentalType v a`: for each polynomial `f ∈ K[X]`, the value `v (f (a n))` is eventually constant. `Singularity.Kaplansky.IsAlgebraicType v a` is the negation.
* `Singularity.Kaplansky.eventualVal s`: the eventual value of a sequence `s : ι → Γ₀` that is eventually constant, and `0` if `s` is not eventually constant. `Singularity.Kaplansky.evalVal v a f` is the eventual value of `v (f (a n))`.
* `Singularity.Kaplansky.Extends v u`: the valuation `u` of an extension field `L` of `K` restricts to `v`, with the same group of values.
* `Singularity.Kaplansky.IsImmediate v u`: the extension `(L, u)` of `(K, v)` is immediate. Each `y ≠ 0` in `L` has an element `c ∈ K` with `u (y - c) < u y`. This gives the same value group and the same residue field.

## Main results

* `Singularity.Kaplansky.IsPseudoCauchy.valuation_sub_eq_gap`, `IsPseudoCauchy.gap_strictAnti`, `IsPseudoCauchy.injective`: the basic facts.
* `Singularity.Kaplansky.IsPseudoCauchy.isPseudoLimit_iff`: `x` is a pseudo limit if and only if `v (x - a n) = gap v a n` for each `n`.
* `Singularity.Kaplansky.eventually_const_or_eq`: Lemma 1 of [Kap42] in a general form. Let `v (b n - b m) = δ m` for `N ≤ m < n`, with `δ` strictly decreasing. Then for each `y`, the value `v (y - b n)` is eventually constant, or it is `δ n` for each `n ≥ N`.
* `Singularity.Kaplansky.IsPseudoCauchy.isPseudoLimit_or_eventually_const`: Lemma 1 of [Kap42]. Each `y` is a pseudo limit of `a`, or `v (y - a n)` is eventually a constant that is larger than the gaps.
* `Singularity.Kaplansky.eventually_lt_and_eq`: the absorption lemma. Let `u (y n - w n) = δ n` eventually with `δ` strictly decreasing, and let `u (w n)` and `u (y n)` be eventually constant. Then the two constants are equal, and eventually `δ n` is smaller than them.
* `Singularity.Kaplansky.IsImmediate.exists_eq`: in an immediate extension, each value is a value of `K`.

## References

* I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942), 303 to 321, Section 2 and Lemma 1.
-/

open Filter Polynomial Order

namespace Singularity.Kaplansky

section Order

variable {ι Γ₀ : Type*} [LinearOrder ι] [LinearOrderedCommGroupWithZero Γ₀]

/-- Multiplication by a nonzero element keeps a strict inequality. -/
theorem mul_lt_mul_of_ne_zero_left {a b c : Γ₀} (ha : a ≠ 0) (h : b < c) : a * b < a * c :=
  mul_lt_mul_of_pos_left h (zero_lt_iff.2 ha)

/-- A strictly decreasing sequence in `Γ₀` has no zero term. -/
theorem ne_zero_of_strictAnti [NoMaxOrder ι] {g : ι → Γ₀} (hg : StrictAnti g) (n : ι) : g n ≠ 0 :=
  have ⟨_, hm⟩ := exists_gt n
  ne_of_gt (lt_of_le_of_lt zero_le (hg hm))

/-- For `c ≠ 0` and `j ≥ 1`, the sequence `c * g n ^ j` is strictly decreasing if `g` is. -/
theorem strictAnti_const_mul_pow {g : ι → Γ₀} (hg : StrictAnti g) {c : Γ₀} (hc : c ≠ 0) {j : ℕ}
    (hj : j ≠ 0) : StrictAnti fun n => c * g n ^ j := fun _ _ hmn =>
  mul_lt_mul_of_ne_zero_left hc (pow_lt_pow_left₀ (hg hmn) zero_le hj)

/-- A strictly decreasing sequence multiplied by a nonzero constant is strictly decreasing. -/
theorem strictAnti_mul_const {g : ι → Γ₀} (hg : StrictAnti g) {c : Γ₀} (hc : c ≠ 0) :
    StrictAnti fun n => g n * c := fun _ _ hmn => by
  simp only [mul_comm _ c]
  exact mul_lt_mul_of_ne_zero_left hc (hg hmn)

/-- A strictly decreasing sequence is not eventually constant. -/
theorem not_eventually_eq_of_strictAnti [NoMaxOrder ι] [Nonempty ι] {g : ι → Γ₀}
    (hg : StrictAnti g) (c : Γ₀) : ¬ ∀ᶠ n in atTop, g n = c := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  obtain ⟨M, hM⟩ := exists_gt N
  exact absurd ((hN M hM.le).trans (hN N le_rfl).symm) (ne_of_lt (hg hM))

end Order

section Defs

variable {ι K Γ₀ : Type*} [LinearOrder ι] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation K Γ₀)

/-- **A pseudo Cauchy sequence** [Kap42, Section 2]. For `ρ < σ < τ`, `v (a τ - a σ) < v (a σ - a ρ)`. In additive notation, the distances increase strictly. -/
def IsPseudoCauchy (a : ι → K) : Prop :=
  ∀ ρ σ τ : ι, ρ < σ → σ < τ → v (a τ - a σ) < v (a σ - a ρ)

/-- The gap of a sequence at `n`: the value `v (a (succ n) - a n)`. For a pseudo Cauchy sequence it is `v (a m - a n)` for each `m > n`. -/
def gap [SuccOrder ι] (a : ι → K) (n : ι) : Γ₀ :=
  v (a (succ n) - a n)

/-- **A pseudo limit** [Kap42, Section 2]. For `ρ < σ`, `v (x - a ρ) = v (a σ - a ρ)`. -/
def IsPseudoLimit (a : ι → K) (x : K) : Prop :=
  ∀ ρ σ : ι, ρ < σ → v (x - a ρ) = v (a σ - a ρ)

/-- The value `v (f (a n))` is eventually constant. -/
def ValEventuallyConst (a : ι → K) (f : K[X]) : Prop :=
  ∃ c : Γ₀, ∀ᶠ n in atTop, v (f.eval (a n)) = c

/-- **A pseudo Cauchy sequence of transcendental type** [Kap42, Section 2]. For each polynomial `f`, the value `v (f (a n))` is eventually constant. -/
def IsTranscendentalType (a : ι → K) : Prop :=
  ∀ f : K[X], ValEventuallyConst v a f

/-- **A pseudo Cauchy sequence of algebraic type** [Kap42, Section 2]: some polynomial `f` has a value `v (f (a n))` that is not eventually constant. -/
def IsAlgebraicType (a : ι → K) : Prop :=
  ¬ IsTranscendentalType v a

/-- The eventual value of a sequence in `Γ₀`. If the sequence is eventually constant, this is the constant. Otherwise it is `0`. -/
noncomputable def eventualVal (s : ι → Γ₀) : Γ₀ := by
  classical
  exact if h : ∃ c, ∀ᶠ n in atTop, s n = c then h.choose else 0

/-- The eventual value of `v (f (a n))`. -/
noncomputable def evalVal (a : ι → K) (f : K[X]) : Γ₀ :=
  eventualVal fun n => v (f.eval (a n))

variable {L : Type*} [Field L] [Algebra K L]

/-- The valuation `u` of `L` extends the valuation `v` of `K`, with the same group of values. -/
def Extends (u : Valuation L Γ₀) : Prop :=
  ∀ c : K, u (algebraMap K L c) = v c

/-- **An immediate extension.** The valuation `u` extends `v`, and each `y ≠ 0` in `L` has an element `c ∈ K` with `u (y - c) < u y`. This says that `L` has the value group and the residue field of `K` (`IsImmediate.exists_eq`). -/
def IsImmediate (u : Valuation L Γ₀) : Prop :=
  Extends v u ∧ ∀ y : L, y ≠ 0 → ∃ c : K, u (y - algebraMap K L c) < u y

end Defs

section EventualVal

variable {ι Γ₀ : Type*} [LinearOrder ι] [Nonempty ι] [LinearOrderedCommGroupWithZero Γ₀]

/-- If `s n = c` eventually, then the eventual value is `c`. -/
theorem eventualVal_eq {s : ι → Γ₀} {c : Γ₀} (h : ∀ᶠ n in atTop, s n = c) : eventualVal s = c := by
  classical
  have hex : ∃ c, ∀ᶠ n in atTop, s n = c := ⟨c, h⟩
  have he : eventualVal s = hex.choose := by
    rw [eventualVal]
    split_ifs
    rfl
  rw [he]
  obtain ⟨n, h1, h2⟩ := (hex.choose_spec.and h).exists
  exact h1.symm.trans h2

/-- If `s` is eventually constant, then `s n` is eventually its eventual value. -/
theorem eventually_eq_eventualVal {s : ι → Γ₀} (h : ∃ c, ∀ᶠ n in atTop, s n = c) :
    ∀ᶠ n in atTop, s n = eventualVal s := by
  obtain ⟨c, hc⟩ := h
  rw [eventualVal_eq hc]
  exact hc

end EventualVal

section EvalVal

variable {ι K Γ₀ : Type*} [LinearOrder ι] [Nonempty ι] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation K Γ₀} {a : ι → K}

theorem evalVal_eq {f : K[X]} {c : Γ₀} (h : ∀ᶠ n in atTop, v (f.eval (a n)) = c) :
    evalVal v a f = c :=
  eventualVal_eq h

theorem ValEventuallyConst.eventually_eq {f : K[X]} (h : ValEventuallyConst v a f) :
    ∀ᶠ n in atTop, v (f.eval (a n)) = evalVal v a f :=
  eventually_eq_eventualVal h

omit [Nonempty ι] in
theorem valEventuallyConst_C (c : K) : ValEventuallyConst v a (C c) :=
  ⟨v c, Eventually.of_forall fun n => by simp⟩

theorem evalVal_C (c : K) : evalVal v a (C c) = v c :=
  evalVal_eq (Eventually.of_forall fun n => by simp)

theorem ValEventuallyConst.mul {f g : K[X]} (hf : ValEventuallyConst v a f)
    (hg : ValEventuallyConst v a g) : ValEventuallyConst v a (f * g) :=
  ⟨evalVal v a f * evalVal v a g, (hf.eventually_eq.and hg.eventually_eq).mono fun n hn => by
    rw [eval_mul, map_mul, hn.1, hn.2]⟩

theorem evalVal_mul {f g : K[X]} (hf : ValEventuallyConst v a f) (hg : ValEventuallyConst v a g) :
    evalVal v a (f * g) = evalVal v a f * evalVal v a g :=
  evalVal_eq ((hf.eventually_eq.and hg.eventually_eq).mono fun n hn => by
    rw [eval_mul, map_mul, hn.1, hn.2])

theorem evalVal_add_le {f g : K[X]} (hf : ValEventuallyConst v a f)
    (hg : ValEventuallyConst v a g) (hfg : ValEventuallyConst v a (f + g)) :
    evalVal v a (f + g) ≤ max (evalVal v a f) (evalVal v a g) := by
  obtain ⟨n, h1, h2, h3⟩ := (hf.eventually_eq.and (hg.eventually_eq.and hfg.eventually_eq)).exists
  rw [← h1, ← h2, ← h3, eval_add]
  exact v.map_add _ _

theorem valEventuallyConst_iff_exists {f : K[X]} :
    ValEventuallyConst v a f ↔ ∃ N, ∀ n, N ≤ n → v (f.eval (a n)) = v (f.eval (a N)) := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hc
    exact ⟨N, fun n hn => (hN n hn).trans (hN N le_rfl).symm⟩
  · rintro ⟨N, hN⟩
    exact ⟨_, eventually_atTop.2 ⟨N, hN⟩⟩

/-- The definition of the transcendental type in the form of `Singularity.IsTranscendentalType`. -/
theorem isTranscendentalType_iff :
    IsTranscendentalType v a ↔
      ∀ f : K[X], ∃ N, ∀ n, N ≤ n → v (f.eval (a n)) = v (f.eval (a N)) :=
  forall_congr' fun _ => valEventuallyConst_iff_exists

end EvalVal

section Basic

variable {ι K Γ₀ : Type*} [LinearOrder ι] [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] [Field K]
  [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀} {a : ι → K}

omit [Nonempty ι] in
/-- For a pseudo Cauchy sequence, `v (a σ - a ρ)` is the gap at `ρ` for each `σ > ρ`. -/
theorem IsPseudoCauchy.valuation_sub_eq_gap (ha : IsPseudoCauchy v a) {ρ σ : ι} (h : ρ < σ) :
    v (a σ - a ρ) = gap v a ρ := by
  rcases lt_or_ge (succ ρ) σ with h' | h'
  · have : a σ - a ρ = (a σ - a (succ ρ)) + (a (succ ρ) - a ρ) := by ring
    rw [this, v.map_add_eq_of_lt_right (ha ρ (succ ρ) σ (lt_succ ρ) h')]
    rfl
  · obtain rfl : σ = succ ρ := le_antisymm h' (succ_le_of_lt h)
    rfl

omit [Nonempty ι] in
/-- The gaps of a pseudo Cauchy sequence decrease strictly. -/
theorem IsPseudoCauchy.gap_strictAnti (ha : IsPseudoCauchy v a) : StrictAnti (gap v a) :=
  fun m n hmn => by
    have h := ha m n (succ n) hmn (lt_succ n)
    rw [ha.valuation_sub_eq_gap hmn] at h
    exact h

omit [Nonempty ι] in
theorem IsPseudoCauchy.gap_ne_zero (ha : IsPseudoCauchy v a) (n : ι) : gap v a n ≠ 0 :=
  ne_zero_of_strictAnti ha.gap_strictAnti n

omit [Nonempty ι] in
/-- A pseudo Cauchy sequence is injective. -/
theorem IsPseudoCauchy.injective (ha : IsPseudoCauchy v a) : Function.Injective a := by
  intro m n hmn
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := ha.valuation_sub_eq_gap h
    rw [hmn, sub_self, map_zero] at this
    exact ha.gap_ne_zero m this.symm
  · have := ha.valuation_sub_eq_gap h
    rw [hmn, sub_self, map_zero] at this
    exact ha.gap_ne_zero n this.symm

omit [Nonempty ι] in
/-- A pseudo limit is an element `x` with `v (x - a n) = gap v a n` for each `n`. -/
theorem IsPseudoCauchy.isPseudoLimit_iff (ha : IsPseudoCauchy v a) {x : K} :
    IsPseudoLimit v a x ↔ ∀ n, v (x - a n) = gap v a n := by
  constructor
  · intro h n
    exact h n (succ n) (lt_succ n)
  · intro h ρ σ hρσ
    rw [h ρ, ha.valuation_sub_eq_gap hρσ]

omit [Nonempty ι] in
/-- It is enough that `v (x - a n)` is the gap at `n` for each `n ≥ N`: then `x` is a pseudo limit. -/
theorem IsPseudoCauchy.isPseudoLimit_of_le (ha : IsPseudoCauchy v a) {x : K} {N : ι}
    (h : ∀ n, N ≤ n → v (x - a n) = gap v a n) : IsPseudoLimit v a x := by
  refine ha.isPseudoLimit_iff.2 fun n => ?_
  have hm : n < max N (succ n) := (lt_succ n).trans_le (le_max_right _ _)
  have hlt : v (x - a (max N (succ n))) < v (a (max N (succ n)) - a n) := by
    rw [h _ (le_max_left _ _), ha.valuation_sub_eq_gap hm]
    exact ha.gap_strictAnti hm
  rw [← sub_add_sub_cancel x (a (max N (succ n))), v.map_add_eq_of_lt_right hlt,
    ha.valuation_sub_eq_gap hm]

/-- A nonzero polynomial is not eventually zero along a pseudo Cauchy sequence. -/
theorem IsPseudoCauchy.not_eventually_eval_eq_zero (ha : IsPseudoCauchy v a) {f : K[X]}
    (hf : f ≠ 0) : ¬ ∀ᶠ n in atTop, f.eval (a n) = 0 := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  apply hf
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine ((Set.infinite_image_iff ha.injective.injOn).2 (Set.Ici_infinite N)).mono ?_
  rintro _ ⟨n, hn, rfl⟩
  exact hN n hn

/-- The eventual value of a polynomial is `0` only for the polynomial `0`. -/
theorem IsPseudoCauchy.evalVal_eq_zero_iff (ha : IsPseudoCauchy v a) {f : K[X]}
    (hf : ValEventuallyConst v a f) : evalVal v a f = 0 ↔ f = 0 := by
  constructor
  · intro h
    by_contra hne
    exact ha.not_eventually_eval_eq_zero hne (hf.eventually_eq.mono fun n hn => by
      rwa [h, map_eq_zero] at hn)
  · rintro rfl
    exact evalVal_eq (Eventually.of_forall fun n => by simp)

/-- The value of `X - b` at `a n` is eventually the gap at `ρ` if `b = a ρ`. -/
theorem IsPseudoCauchy.evalVal_X_sub_C (ha : IsPseudoCauchy v a) (ρ : ι) :
    evalVal v a (X - C (a ρ)) = gap v a ρ :=
  evalVal_eq (eventually_atTop.2 ⟨succ ρ, fun n hn => by
    rw [eval_sub, eval_X, eval_C, ha.valuation_sub_eq_gap (succ_le_iff.1 hn)]⟩)

end Basic

section Lemma1

variable {ι L Γ₀ : Type*} [LinearOrder ι] [SuccOrder ι] [NoMaxOrder ι] [Field L]
  [LinearOrderedCommGroupWithZero Γ₀] (u : Valuation L Γ₀)

/-- **Lemma 1 of [Kap42], in a general form.** Let `u (b n - b m) = δ m` for `N ≤ m < n`, with `δ` strictly decreasing. Then for each `y`, either `u (y - b n)` is eventually a constant `c` with `δ n < c`, or `u (y - b n) = δ n` for each `n ≥ N`. In the second case `y` is a pseudo limit of `b` from `N` on. -/
theorem eventually_const_or_eq {b : ι → L} {δ : ι → Γ₀} {N : ι}
    (hb : ∀ m n, N ≤ m → m < n → u (b n - b m) = δ m) (hδ : StrictAnti δ) (y : L) :
    (∃ M c, ∀ n, M ≤ n → u (y - b n) = c ∧ δ n < c) ∨ ∀ n, N ≤ n → u (y - b n) = δ n := by
  by_cases h : ∀ n, N ≤ n → u (y - b n) = δ n
  · exact Or.inr h
  left
  push Not at h
  obtain ⟨ρ, hρN, hρ⟩ := h
  rcases lt_or_gt_of_ne hρ with hlt | hgt
  · -- `u (y - b ρ) < δ ρ`: from `succ ρ` on, the value is `δ ρ`.
    refine ⟨succ ρ, δ ρ, fun n hn => ⟨?_, hδ (succ_le_iff.1 hn)⟩⟩
    have hρn := succ_le_iff.1 hn
    have : y - b n = (y - b ρ) + -(b n - b ρ) := by ring
    rw [this, u.map_add_eq_of_lt_right (by rwa [u.map_neg, hb ρ n hρN hρn]), u.map_neg,
      hb ρ n hρN hρn]
  · -- `δ ρ < u (y - b ρ)`: from `ρ` on, the value is `u (y - b ρ)`.
    refine ⟨ρ, u (y - b ρ), fun n hn => ⟨?_, lt_of_le_of_lt (hδ.antitone hn) hgt⟩⟩
    rcases eq_or_lt_of_le hn with rfl | hn'
    · rfl
    have : y - b n = (y - b ρ) + -(b n - b ρ) := by ring
    rw [this, u.map_add_eq_of_lt_left (by rwa [u.map_neg, hb ρ n hρN hn'])]

/-- **Lemma 1 of [Kap42], for all indices.** Let `u (b n - b m) = δ m` for `m < n`, with `δ` strictly decreasing. Then for each `y`, either `u (y - b n)` is eventually a constant `c` with `δ n < c`, or `u (y - b n) = δ n` for each `n`. -/
theorem eventually_const_or_forall_eq {b : ι → L} {δ : ι → Γ₀}
    (hb : ∀ m n, m < n → u (b n - b m) = δ m) (hδ : StrictAnti δ) (y : L) :
    (∃ M c, ∀ n, M ≤ n → u (y - b n) = c ∧ δ n < c) ∨ ∀ n, u (y - b n) = δ n := by
  by_cases h : ∀ n, u (y - b n) = δ n
  · exact Or.inr h
  push Not at h
  obtain ⟨N, hN⟩ := h
  exact Or.inl ((eventually_const_or_eq u (N := N) (fun m n _ => hb m n) hδ y).resolve_right
    fun h' => hN (h' N le_rfl))

/-- **The absorption lemma.** Let `u (y n - w n) = δ n` eventually with `δ` strictly decreasing, let `u (w n) = β` eventually, and let `u (y n) = d` eventually. Then `d = β`, and `δ n < β` eventually. -/
theorem eventually_lt_and_eq [Nonempty ι] {y w : ι → L} {δ : ι → Γ₀} (hδ : StrictAnti δ)
    {β d : Γ₀}
    (hyw : ∀ᶠ n in atTop, u (y n - w n) = δ n) (hw : ∀ᶠ n in atTop, u (w n) = β)
    (hy : ∀ᶠ n in atTop, u (y n) = d) : d = β ∧ ∀ᶠ n in atTop, δ n < β := by
  have hlt : ∀ᶠ n in atTop, δ n < β := by
    by_cases h : ∃ n₀, δ n₀ ≤ β
    · obtain ⟨n₀, hn₀⟩ := h
      exact eventually_atTop.2 ⟨succ n₀, fun n hn => lt_of_lt_of_le (hδ (succ_le_iff.1 hn)) hn₀⟩
    · push Not at h
      exfalso
      apply not_eventually_eq_of_strictAnti hδ d
      filter_upwards [hyw, hw, hy] with n h1 h2 h3
      have : y n = (y n - w n) + w n := by ring
      rw [← h3, this, u.map_add_eq_of_lt_left (by rw [h1, h2]; exact h n), h1]
  refine ⟨?_, hlt⟩
  obtain ⟨n, h1, h2, h3, h4⟩ := (hyw.and (hw.and (hy.and hlt))).exists
  have : y n = (y n - w n) + w n := by ring
  rw [← h3, this, u.map_add_eq_of_lt_right (by rw [h1, h2]; exact h4), h2]

end Lemma1

section Lemma1Seq

variable {ι K Γ₀ : Type*} [LinearOrder ι] [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] [Field K]
  [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀} {a : ι → K}

omit [Nonempty ι] in
/-- **Lemma 1 of [Kap42].** Let `a` be pseudo Cauchy. Each `y ∈ K` is a pseudo limit of `a`, or `v (y - a n)` is eventually a constant `c` that is larger than the gap at `n`. -/
theorem IsPseudoCauchy.isPseudoLimit_or_eventually_const (ha : IsPseudoCauchy v a) (y : K) :
    IsPseudoLimit v a y ∨ ∃ M c, ∀ n, M ≤ n → v (y - a n) = c ∧ gap v a n < c := by
  rcases eventually_const_or_forall_eq v (fun _ _ hmn => ha.valuation_sub_eq_gap hmn)
    ha.gap_strictAnti y with h | h
  · exact Or.inr h
  · exact Or.inl (ha.isPseudoLimit_iff.2 h)

/-- If `y` is not a pseudo limit, then `v (y - a n)` is eventually constant. -/
theorem IsPseudoCauchy.valEventuallyConst_X_sub_C (ha : IsPseudoCauchy v a) {y : K}
    (hy : ¬ IsPseudoLimit v a y) : ValEventuallyConst v a (X - C y) := by
  rcases ha.isPseudoLimit_or_eventually_const y with h | ⟨M, c, h⟩
  · exact absurd h hy
  · exact ⟨c, eventually_atTop.2 ⟨M, fun n hn => by
      rw [eval_sub, eval_X, eval_C, v.map_sub_swap]; exact (h n hn).1⟩⟩

/-- A pseudo limit `y` gives a value `v (a n - y)` that is not eventually constant. -/
theorem IsPseudoCauchy.not_valEventuallyConst_X_sub_C (ha : IsPseudoCauchy v a) {y : K}
    (hy : IsPseudoLimit v a y) : ¬ ValEventuallyConst v a (X - C y) := by
  rintro ⟨c, hc⟩
  apply not_eventually_eq_of_strictAnti ha.gap_strictAnti c
  filter_upwards [hc] with n hn
  rw [← hn, eval_sub, eval_X, eval_C, v.map_sub_swap, ha.isPseudoLimit_iff.1 hy n]

/-- A pseudo Cauchy sequence of transcendental type has no pseudo limit in `K`. -/
theorem IsPseudoCauchy.not_isPseudoLimit_of_isTranscendentalType (ha : IsPseudoCauchy v a)
    (ht : IsTranscendentalType v a) (y : K) : ¬ IsPseudoLimit v a y := fun hy =>
  ha.not_valEventuallyConst_X_sub_C hy (ht _)

end Lemma1Seq

section Extension

variable {ι K L Γ₀ : Type*} [LinearOrder ι] [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] [Field K]
  [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀}
  {u : Valuation L Γ₀} {a : ι → K}

omit [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] in
/-- The image of a pseudo Cauchy sequence in an extension is pseudo Cauchy. -/
theorem IsPseudoCauchy.map (hu : Extends v u) (ha : IsPseudoCauchy v a) :
    IsPseudoCauchy u fun n => algebraMap K L (a n) := fun ρ σ τ h1 h2 => by
  simp only [← map_sub]
  rw [hu, hu]
  exact ha ρ σ τ h1 h2

omit [NoMaxOrder ι] [Nonempty ι] in
theorem gap_map (hu : Extends v u) (n : ι) :
    gap u (fun n => algebraMap K L (a n)) n = gap v a n := by
  simp only [gap, ← map_sub]
  exact hu _

omit [Nonempty ι] in
/-- An element `x ∈ L` is a pseudo limit of the image of `a` if and only if `u (x - a n)` is the gap of `a` at `n` for each `n`. -/
theorem IsPseudoCauchy.isPseudoLimit_map_iff (hu : Extends v u) (ha : IsPseudoCauchy v a)
    {x : L} : IsPseudoLimit u (fun n => algebraMap K L (a n)) x ↔
      ∀ n, u (x - algebraMap K L (a n)) = gap v a n := by
  rw [(ha.map hu).isPseudoLimit_iff]
  simp only [gap_map hu]

/-- In an immediate extension, each nonzero value is a value of `K`. -/
theorem IsImmediate.exists_eq (hi : IsImmediate v u) (y : L) :
    ∃ c : K, u y = v c := by
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy]⟩
  obtain ⟨c, hc⟩ := hi.2 y hy
  refine ⟨c, ?_⟩
  have : algebraMap K L c = y + -(y - algebraMap K L c) := by ring
  rw [← hi.1 c, this, u.map_add_eq_of_lt_left (by rwa [u.map_neg])]

end Extension

end Singularity.Kaplansky
