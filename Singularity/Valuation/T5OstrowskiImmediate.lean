/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5SettingSRoot
import Singularity.Monomialization.Valuation.PerfectHullExample
import Singularity.Monomialization.Valuation.Ostrowski
import Singularity.Monomialization.Valuation.MaximalImmediate
import Singularity.Monomialization.Valuation.Distance

/-!
# The theorem of Ostrowski for immediate simple extensions

This file is part of the work on Target T5 of the milestone HR3 (milestone S13, issue #678), box G2. It proves the named hypothesis `Singularity.T5SettingS.OstrowskiImmediate` of `Singularity.Valuation.T5SettingSRoot` for each algebraically closed field `Ω` with a valuation ring `W`, with `p` the characteristic exponent of the residue field of `W` (`ostrowskiImmediate_holds`).

## The proof

1. **Henselian in the two senses.** The hypothesis `IsHenselianIn W.valuation H` says that `W ∩ H` is a henselian local ring. Since `Ω` is algebraically closed, `W ∩ H` then has a unique extension to each algebraic extension of `H` (`Singularity.Monomialization.isHenselian_of_henselianLocalRing`). This is the sense of henselian of Theorem 4.4.4 of Volume 10.
2. **Immediate in the two senses** (`isImmediate_of_isImmediateOver`). Let `L` be an intermediate field of `Ω/H` with `L/H` immediate in the sense of `IsImmediateOver`: each value of `L` is a value of `H`, and each unit of `L` is close to an element of `H`. Then each `y ≠ 0` in `L` has `c ∈ H` with `v(y - c) < v(y)`. Take `a ∈ H` with `v(y) = v(a)`, then `b ∈ H` with `v(y / a - b) < 1`, and let `c = a b`. So `e(L/H) = f(L/H) = 1` (`Singularity.Monomialization.isImmediate_iff`).
3. **The degree** (`ostrowskiImmediate_holds`). Let `L = H(x)`. Theorem 4.4.4 of Volume 10 (`Singularity.Monomialization.exists_defect_eq_pow_of_isHenselian`) gives `[L : H] = p ^ ν e f` with `p` the characteristic exponent of the residue field of `W ∩ H`, which is also that of `W`. Since `e = f = 1`, the degree of `x` over `H` is `[L : H] = p ^ ν`.

## Main results

* `isImmediate_of_isImmediateOver`: an immediate extension in the sense of `IsImmediateOver` has `e = f = 1`.
* `ostrowskiImmediate_holds`: the theorem of Ostrowski `OstrowskiImmediate p K W`, with `p` the characteristic exponent of the residue field of `W`.

## References

* The handbook, Volume 3, Theorem 3.1.4 (Ostrowski), and Volume 10, Theorem 4.4.4.
* F.-V. Kuhlmann, "Valuation theory", book in preparation, the lemma of Ostrowski.
-/

open Polynomial IntermediateField

namespace Singularity

namespace T5SettingS

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (W : ValuationSubring Ω)

/-- **Immediate in the two senses.** Let `H` be an intermediate field of `Ω/K` and let `L` be an intermediate field of `Ω/H` with `L/H` immediate in the sense of `IsImmediateOver`. Then `L/H` is immediate for the restriction of `W` to `L`: `e(L/H) = f(L/H) = 1`. For `y ≠ 0` in `L` take `a ∈ H` with `v(y) = v(a)` and `b ∈ H` with `v(y / a - b) < 1`. Then `v(y - a b) = v(a) v(y / a - b) < v(y)`. -/
theorem isImmediate_of_isImmediateOver {H : IntermediateField K Ω} {L : IntermediateField H Ω}
    (hI : IsImmediateOver W H (L.restrictScalars K)) :
    Monomialization.IsImmediate H (W.comap (algebraMap L Ω)) := by
  rw [Monomialization.isImmediate_iff]
  intro y hy
  have hy' : (y : Ω) ≠ 0 := by exact_mod_cast hy
  obtain ⟨a, ha, hya⟩ := hI.1 y ((mem_restrictScalars K).2 y.2)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, Valuation.zero_iff] at hya
    exact hy' hya
  have hva : W.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
  have hz : (y : Ω) / a ∈ L.restrictScalars K :=
    (mem_restrictScalars K).2 (div_mem y.2 (L.algebraMap_mem ⟨a, ha⟩))
  have hz1 : W.valuation ((y : Ω) / a) = 1 := by
    rw [map_div₀, hya, div_self hva]
  obtain ⟨b, hb, hzb⟩ := hI.2 _ hz hz1
  refine ⟨⟨a, ha⟩ * ⟨b, hb⟩, ?_⟩
  have key : W.valuation ((y : Ω) - a * b) < W.valuation (y : Ω) := by
    have hsplit : (y : Ω) - a * b = a * ((y : Ω) / a - b) := by
      rw [mul_sub, mul_div_cancel₀ _ ha0]
    rw [hsplit, map_mul, hya]
    calc W.valuation a * W.valuation ((y : Ω) / a - b) < W.valuation a * 1 :=
          (mul_lt_mul_iff_right₀ (zero_lt_iff.2 hva)).2 hzb
      _ = W.valuation a := mul_one _
  rw [← not_le, Monomialization.valuation_comap_le_iff, not_le]
  exact key

/-- **The theorem of Ostrowski for immediate simple extensions** (Volume 3, Theorem 3.1.4, of the handbook). Let `Ω` be algebraically closed, let `H` be a henselian intermediate field of `Ω/K` and let `x` be integral over `H` with `H(x)/H` immediate. Then the degree of `x` over `H` is `p ^ e` for some `e`, where `p` is the characteristic exponent of the residue field of `W`. The degree is `[H(x) : H] = p ^ ν e f` by Theorem 4.4.4 of Volume 10, and `e = f = 1`. -/
theorem ostrowskiImmediate_holds [IsAlgClosed Ω] :
    OstrowskiImmediate (ringExpChar (IsLocalRing.ResidueField W)) K W where
  natDegree_minpoly H hH x hx hI := by
    unfold IsHenselianIn at hH
    rw [ValuationSubring.valuationSubring_valuation] at hH
    haveI := hH
    have hV := Monomialization.isHenselian_of_henselianLocalRing (E := H) W
    haveI : FiniteDimensional H (adjoin H {x}) := adjoin.finiteDimensional hx
    have hext : Monomialization.IsExtension (W.comap (algebraMap H Ω))
        (W.comap (algebraMap (adjoin H {x}) Ω)) := by
      unfold Monomialization.IsExtension
      rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
    obtain ⟨q, hq⟩ := ExpChar.exists (IsLocalRing.ResidueField (W.comap (algebraMap H Ω)))
    haveI := hext.expChar_residueField q
    have hextW : Monomialization.IsExtension (W.comap (algebraMap (adjoin H {x}) Ω)) W := rfl
    haveI := hextW.expChar_residueField q
    rw [ringExpChar.eq (IsLocalRing.ResidueField W) q]
    obtain ⟨ν, hν⟩ := Monomialization.exists_defect_eq_pow_of_isHenselian _ hV q _ hext
    obtain ⟨he, hf⟩ := isImmediate_of_isImmediateOver W hI
    unfold Monomialization.defect at hν
    rw [he, hf] at hν
    have hfin : (Module.finrank H (adjoin H {x}) : ℚ) = (q : ℚ) ^ ν := by simpa using hν
    refine ⟨ν, ?_⟩
    rw [← adjoin.finrank hx]
    exact_mod_cast hfin

end T5SettingS

end Singularity
