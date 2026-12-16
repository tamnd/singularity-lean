/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Abhyankar.Main
import Singularity.Monomialization.Induction.BigField
import Singularity.Monomialization.Induction.Relative
import Singularity.Monomialization.Induction.TerminalPair

/-!
# The induction on transcendence degree

Section 14.4 of Volume 10 of the handbook, in the big field `Ω = κ((t^ℝ))`: Theorem 14.4.1, the induction on transcendence degree, and Corollary 14.4.2, the induction with Chapter 13.

## Main results

* `lm_of_corankZero_oneVariable_terminal`: Theorem 14.4.1 in `Ω`. Fix `n ≥ 1`. If (i) every function field in `Ω` of corank `0` and transcendence degree at most `n` has LM, (ii) `OV_d` holds for `1 ≤ d ≤ n - 1`, and (iii) every function field in `Ω` of positive corank and transcendence degree at most `n` has a terminal pair, then `LM_m(Ω)` holds for `1 ≤ m ≤ n`.
* `lm_of_oneVariable_terminal`: Corollary 14.4.2 in `Ω`, with Theorem 13.4.5 (`lm_of_corank_eq_zero` of `Abhyankar/Main.lean`) for (i). Fix `n ≥ 1`. If `OV_d` holds for `1 ≤ d ≤ n - 1` and every function field in `Ω` of positive corank and transcendence degree at most `n` has a terminal pair, then `LM_m(Ω)` holds for `1 ≤ m ≤ n`.

## The proof

The book's proof, by induction on `m`. Let `K` be a function field in `Ω` of transcendence degree `m`. If its corank is `0`, it has LM by (i). Otherwise (iii) gives a terminal pair `(l, T)`, with `trdeg_k l = m - 1`. The base `l` is a function field in `Ω`, so `m - 1 ≥ 1` by Lemma 14.1.2(b), and `OV_{m-1}` from (ii), with the induction hypothesis `LM_{m-1}(Ω)`, gives LM for `K`. The book shows instead that a function field of transcendence degree `1` has corank `0`; that needs Abhyankar's inequality, and Lemma 14.1.2(b) makes it unnecessary here.

## What is not proved

Theorem 13.4.5 uses Theorem 13.4.3, which the book cites from [Kuh10, Theorem 1.1], only in the case that is proved (`mem_henselizationIn_gaussTower` of `Abhyankar/Defectless.lean`), and Theorem 13.3.7 (`henselizationInvariance` of `Chart/HenselizationInvariance.lean`), so Corollary 14.4.2 has no named input. The last sentence of Theorem 14.4.1, on abstract valued fields, needs Proposition 14.1.1(b) and is not stated here; Theorem 17.5.1 (`monomialization_of_perfect`) carries out that transfer.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The base of a terminal pair for a field of transcendence degree `m` has transcendence degree `m - 1`, and `m ≥ 2`. -/
theorem IsTerminalPair.trdeg_eq_sub_one {K l : IntermediateField k (HahnSeries ℝ κ)}
    {T : HahnSeries ℝ κ} {m : ℕ} (hlT : IsTerminalPair K l T) (hK : Algebra.trdeg k K = m) :
    Algebra.trdeg k l = (m - 1 : ℕ) ∧ 2 ≤ m := by
  have hm : 1 ≤ m := by
    by_contra h'
    have h := hlT.trdeg_add_one
    rw [hK, show m = 0 by omega, Nat.cast_zero] at h
    exact one_ne_zero (le_antisymm (h ▸ le_add_self) zero_le)
  have hl : Algebra.trdeg k l = (m - 1 : ℕ) := by
    have h := hlT.trdeg_add_one
    rw [hK, show m = m - 1 + 1 by omega, Nat.cast_succ] at h
    exact Cardinal.add_one_inj.1 h
  refine ⟨hl, ?_⟩
  by_contra h'
  rw [show m - 1 = 0 by omega, Nat.cast_zero] at hl
  exact hlT.isFunctionFieldIn.trdeg_ne_zero hl

/-- Theorem 14.4.1, the induction on transcendence degree, in the big field `Ω = κ((t^ℝ))`: fix `n`. If (i) every function field in `Ω` of corank `0` and transcendence degree at most `n` has LM, (ii) `OV_d` holds for `1 ≤ d ≤ n - 1`, and (iii) every function field in `Ω` of positive corank and transcendence degree at most `n` has a terminal pair, then `LM_m(Ω)` holds for `1 ≤ m ≤ n`. -/
theorem lm_of_corankZero_oneVariable_terminal {n : ℕ}
    (h0 : ∀ L : IntermediateField k (HahnSeries ℝ κ), IsFunctionFieldIn L →
      Algebra.trdeg k L ≤ n → corank L = 0 → HasLM L)
    (hOV : ∀ d, 1 ≤ d → d ≤ n - 1 → OneVariableProperty k κ d)
    (hT : ∀ L : IntermediateField k (HahnSeries ℝ κ), IsFunctionFieldIn L →
      Algebra.trdeg k L ≤ n → 0 < corank L →
        ∃ (l : IntermediateField k (HahnSeries ℝ κ)) (T : HahnSeries ℝ κ), IsTerminalPair L l T) :
    ∀ m, 1 ≤ m → m ≤ n → LMInDim k κ m := by
  have step : ∀ m, m ≤ n → (2 ≤ m → LMInDim k κ (m - 1)) → LMInDim k κ m := by
    intro m hmn ih L hL htr
    have htrn : Algebra.trdeg k L ≤ n := htr ▸ Nat.cast_le.2 hmn
    rcases Nat.eq_zero_or_pos (corank L) with hc | hc
    · exact h0 L hL htrn hc
    obtain ⟨l, T, hlT⟩ := hT L hL htrn hc
    obtain ⟨hl, hm⟩ := hlT.trdeg_eq_sub_one htr
    exact hOV (m - 1) (by omega) (by omega) (ih hm) L hL ⟨l, T, hlT, hl⟩
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact fun hn => step 1 hn fun h => absurd h (by norm_num)
  | succ m _ ih => exact fun hn => step (m + 1) hn fun _ => by simpa using ih (by omega)

/-- Corollary 14.4.2, the induction with Chapter 13, in the big field `Ω = κ((t^ℝ))`, for `k` perfect and `Ω` algebraically closed, with Theorem 13.4.5 (`lm_of_corank_eq_zero`): if `OV_d` holds for `1 ≤ d ≤ n - 1` and every function field in `Ω` of positive corank and transcendence degree at most `n` has a terminal pair, then `LM_m(Ω)` holds for `1 ≤ m ≤ n`. -/
theorem lm_of_oneVariable_terminal [PerfectField k] [IsAlgClosed (HahnSeries ℝ κ)] {n : ℕ}
    (hOV : ∀ d, 1 ≤ d → d ≤ n - 1 → OneVariableProperty k κ d)
    (hT : ∀ L : IntermediateField k (HahnSeries ℝ κ), IsFunctionFieldIn L →
      Algebra.trdeg k L ≤ n → 0 < corank L →
        ∃ (l : IntermediateField k (HahnSeries ℝ κ)) (T : HahnSeries ℝ κ), IsTerminalPair L l T) :
    ∀ m, 1 ≤ m → m ≤ n → LMInDim k κ m :=
  lm_of_corankZero_oneVariable_terminal (fun _ hL _ hc => lm_of_corank_eq_zero hL hc) hOV hT

end Singularity.Monomialization
