/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Induction.BigField
import Singularity.Monomialization.Induction.TerminalPairInvariants

/-!
# Towers

Definition 14.1.5 of Volume 10 of the handbook. A tower in `Ω = κ((t^ℝ))` is a chain `k ⊂ l ⊂ L` of subfields of `Ω` in which `l` and `L` are function fields in `Ω` and `trdeg_k L = trdeg_k l + 1`. The tower lies over a function field `K` in `Ω` if `L^h = K^h`.

## Main definitions

* `IsTower l L`: Definition 14.1.5, `k ⊂ l ⊂ L` is a tower in `Ω`.
* `IsTowerOver K l L`: Definition 14.1.5, the tower `k ⊂ l ⊂ L` lies over `K`.

## Main results

* `IsFunctionFieldIn.bot_lt`: a function field in `Ω` is strictly larger than `k`.
* `IsTower.bot_lt`, `IsTower.lt`: the inclusions `k ⊂ l ⊂ L` of a tower are strict.
* `IsTowerOver.trdeg_eq`, `IsTowerOver.trdeg_add_one`: if the tower lies over `K`, then `trdeg_k L = trdeg_k K = trdeg_k l + 1`.
* `IsTerminalPair.isTowerOver`, `isTerminalPair_iff`: `(l, T)` is a terminal pair for `K` (Definition 14.2.1) if and only if `k ⊂ l ⊂ l(T)` is a tower lying over `K` and `l` has the rational rank and the residue transcendence degree of `K`.

## Choices

The book writes the chain with strict inclusions. Here a tower asks only `l ≤ L`; both inclusions are then strict (`IsTower.bot_lt` and `IsTower.lt`), because a function field in `Ω` is not algebraic over `k` and `l` has finite transcendence degree. The henselization `F^h` is `Singularity.Charts.henselization F`, as in Definition 14.2.1 (`IsTerminalPair`).
-/

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K l L : IntermediateField k (HahnSeries ℝ κ)} {T : HahnSeries ℝ κ}

/-- A function field in `Ω` is strictly larger than `k`: its absolute value is nontrivial, while every nonzero element algebraic over `k` has absolute value `1` (Lemma 14.1.2). -/
theorem IsFunctionFieldIn.bot_lt (hL : IsFunctionFieldIn L) : ⊥ < L := by
  refine bot_lt_iff_ne_bot.2 fun h => ?_
  obtain ⟨f, hf, h0, h1⟩ := hL.2
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact h0 (map_zero _)
  rw [h, IntermediateField.mem_bot] at hf
  obtain ⟨c, rfl⟩ := hf
  exact h1 (absVal_eq_one_of_isAlgebraic hf0 (isAlgebraic_algebraMap c))

/-- **Definition 14.1.5**, a tower `k ⊂ l ⊂ L` in `Ω`: `l ⊆ L` are function fields in `Ω` with `trdeg_k L = trdeg_k l + 1`. The inclusions `k ⊂ l ⊂ L` are strict (`IsTower.bot_lt`, `IsTower.lt`). -/
structure IsTower (l L : IntermediateField k (HahnSeries ℝ κ)) : Prop where
  le : l ≤ L
  isFunctionFieldIn_left : IsFunctionFieldIn l
  isFunctionFieldIn_right : IsFunctionFieldIn L
  trdeg_add_one : Algebra.trdeg k l + 1 = Algebra.trdeg k L

/-- **Definition 14.1.5**, a tower lying over `K`: `k ⊂ l ⊂ L` is a tower and `L^h = K^h`. -/
structure IsTowerOver (K l L : IntermediateField k (HahnSeries ℝ κ)) : Prop extends IsTower l L where
  henselization_eq : Charts.henselization L = Charts.henselization K

namespace IsTower

/-- Definition 14.1.5: the inclusion `k ⊂ l` of a tower is strict. -/
theorem bot_lt (h : IsTower l L) : ⊥ < l :=
  h.isFunctionFieldIn_left.bot_lt

/-- Definition 14.1.5: the inclusion `l ⊂ L` of a tower is strict, since the transcendence degree of `l` is finite. -/
theorem lt (h : IsTower l L) : l < L := by
  refine lt_of_le_of_ne h.le fun hlL => ?_
  have hdeg := h.trdeg_add_one
  rw [hlL] at hdeg
  have : Algebra.EssFiniteType k L :=
    IntermediateField.essFiniteType_iff.2 h.isFunctionFieldIn_right.1
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 k L)
  rw [hn] at hdeg
  have hn' : ((n + 1 : ℕ) : Cardinal.{u}) = n := by exact_mod_cast hdeg
  exact absurd (Nat.cast_injective hn') (by omega)

/-- The base `l` of a tower has positive transcendence degree (Lemma 14.1.2). -/
theorem trdeg_left_ne_zero (h : IsTower l L) : Algebra.trdeg k l ≠ 0 :=
  h.isFunctionFieldIn_left.trdeg_ne_zero

end IsTower

namespace IsTowerOver

/-- If the tower `k ⊂ l ⊂ L` lies over `K`, then `trdeg_k L = trdeg_k K`: `L` and `K` have the same henselization, so each is algebraic over the other. -/
theorem trdeg_eq (h : IsTowerOver K l L) : Algebra.trdeg k L = Algebra.trdeg k K :=
  le_antisymm
    (trdeg_le_of_isAlgebraic fun _ hy => isAlgebraic_of_henselization_eq h.henselization_eq.symm hy)
    (trdeg_le_of_isAlgebraic fun _ hy => isAlgebraic_of_henselization_eq h.henselization_eq hy)

/-- If the tower `k ⊂ l ⊂ L` lies over `K`, then `trdeg_k K = trdeg_k l + 1`. -/
theorem trdeg_add_one_eq (h : IsTowerOver K l L) : Algebra.trdeg k l + 1 = Algebra.trdeg k K :=
  h.trdeg_add_one.trans h.trdeg_eq

end IsTowerOver

/-- A terminal pair `(l, T)` for `K` gives the tower `k ⊂ l ⊂ l(T)` lying over `K` (Lemma 14.2.3). -/
theorem IsTerminalPair.isTowerOver (hlT : IsTerminalPair K l T) :
    IsTowerOver K l (adjoinOne l T) where
  le := le_adjoinOne l T
  isFunctionFieldIn_left := hlT.isFunctionFieldIn
  isFunctionFieldIn_right := hlT.isFunctionFieldIn_adjoinOne
  trdeg_add_one := hlT.trdeg_add_one.trans hlT.trdeg_adjoinOne.symm
  henselization_eq := hlT.henselization_eq

/-- Definitions 14.1.5 and 14.2.1: `(l, T)` is a terminal pair for `K` if and only if `k ⊂ l ⊂ l(T)` is a tower lying over `K` and `l` has the rational rank and the residue transcendence degree of `K`. -/
theorem isTerminalPair_iff :
    IsTerminalPair K l T ↔ IsTowerOver K l (adjoinOne l T) ∧ ratRank l = ratRank K ∧
      Charts.residueTrdeg l = Charts.residueTrdeg K :=
  ⟨fun hlT => ⟨hlT.isTowerOver, hlT.ratRank_eq, hlT.residueTrdeg_eq⟩,
    fun ⟨h, hr, hs⟩ =>
      { isFunctionFieldIn := h.isFunctionFieldIn_left
        trdeg_add_one := h.trdeg_add_one_eq
        henselization_eq := h.henselization_eq
        ratRank_eq := hr
        residueTrdeg_eq := hs }⟩

end Singularity.Monomialization
