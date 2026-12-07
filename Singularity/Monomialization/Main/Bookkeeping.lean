/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.Measure

/-!
# Bookkeeping for the measure induction

Lemma 17.3.1(a) and (b) of Volume 10 of the handbook. The wild steps of the measure induction lower the potential by a factor `p`, and may change the flag `[|U| = 1]`. The first measure entry `n = 2 pot(l, U, ψ) + [|U| = 1]` still drops, because of the factor `2`. The characteristic `p` enters only through `2 ≤ p`.

## Main results

* `fst_measure_lt_of_absVal_lt`: Lemma 17.3.1(a), the step of case W-out.
* `fst_measure_lt_of_absVal_lt'`: Lemma 17.3.1(b), the step of case W-in.
* `measure_lt_of_fst_lt`: a smaller first entry gives a smaller measure.

Lemma 17.3.1(c) is the bookkeeping inside the proof of Theorem 15.5.3, and is part of that result.
-/

open NNReal

universe u

namespace Singularity.Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {l l'' : IntermediateField k (HahnSeries ℝ κ)} {U U'' : HahnSeries ℝ κ} {ψ : Polynomial l}
  {ψ'' : Polynomial l''}

open scoped Classical in
/-- The first measure entry of `μ(l, U, ψ)` is `2 pot(l, U, ψ) + [|U| = 1]`. -/
theorem fst_measure (l : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ)
    (ψ : Polynomial l) :
    (ofLex (measure l U ψ)).1 = 2 * pot l U ψ + if Charts.absVal U = 1 then 1 else 0 :=
  rfl

/-- The first measure entry is `2 pot(l, U, ψ)` when `|U| < 1`. -/
theorem fst_measure_of_absVal_lt (hU : Charts.absVal U < 1) :
    (ofLex (measure l U ψ)).1 = 2 * pot l U ψ := by
  rw [fst_measure, ite_eq_right hU.ne, add_zero]

/-- The first measure entry lies between `2 pot(l, U, ψ)` and `2 pot(l, U, ψ) + 1`. -/
theorem fst_measure_le (l : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ)
    (ψ : Polynomial l) : 2 * pot l U ψ ≤ (ofLex (measure l U ψ)).1 ∧
    (ofLex (measure l U ψ)).1 ≤ 2 * pot l U ψ + 1 := by
  rw [fst_measure]
  split_ifs <;> omega

/-- A smaller first entry gives a smaller measure in the lexicographic order. -/
theorem measure_lt_of_fst_lt
    (h : (ofLex (measure l'' U'' ψ'')).1 < (ofLex (measure l U ψ)).1) :
    measure l'' U'' ψ'' < measure l U ψ :=
  Prod.Lex.lt_iff.2 (Or.inl h)

/-- Lemma 17.3.1(a), bookkeeping for case W-out: let `2 ≤ p`, `|U| < 1`, `π = pot(l, U, ψ) ≥ 1` and `d'' = pot(l'', U'', ψ'')` with `p d'' ≤ π`. Then the first measure entry of `(l'', U'', ψ'')` is less than that of `(l, U, ψ)`, whatever `|U''|` is. -/
theorem fst_measure_lt_of_absVal_lt {p : ℕ} (hp : 2 ≤ p) (hU : Charts.absVal U < 1)
    (hπ : 1 ≤ pot l U ψ) (hpot : p * pot l'' U'' ψ'' ≤ pot l U ψ) :
    (ofLex (measure l'' U'' ψ'')).1 < (ofLex (measure l U ψ)).1 := by
  have h2 : 2 * pot l'' U'' ψ'' ≤ p * pot l'' U'' ψ'' := Nat.mul_le_mul_right _ hp
  have h'' := (fst_measure_le l'' U'' ψ'').2
  rw [fst_measure_of_absVal_lt hU]
  omega

/-- Lemma 17.3.1(b), bookkeeping for case W-in: let `2 ≤ p`, let the first measure entry of `(l, U, ψ)` be positive, and let `|U''| < 1` and `p pot(l'', U'', ψ'') ≤ pot(l, U, ψ)`. Then the first measure entry of `(l'', U'', ψ'')` is less than that of `(l, U, ψ)`. -/
theorem fst_measure_lt_of_absVal_lt' {p : ℕ} (hp : 2 ≤ p)
    (hn : 0 < (ofLex (measure l U ψ)).1) (hU'' : Charts.absVal U'' < 1)
    (hpot : p * pot l'' U'' ψ'' ≤ pot l U ψ) :
    (ofLex (measure l'' U'' ψ'')).1 < (ofLex (measure l U ψ)).1 := by
  have h2 : 2 * pot l'' U'' ψ'' ≤ p * pot l'' U'' ψ'' := Nat.mul_le_mul_right _ hp
  have h := fst_measure_le l U ψ
  rw [fst_measure_of_absVal_lt hU'']
  omega

end Singularity.Monomialization
