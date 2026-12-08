/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Singularity.Link.ValuationRing

/-!
# Discrete valuation rings that dominate a Noetherian local domain

This file states result A.1.16 of Appendix A of Volume 10 of the handbook, [EGA2, (7.1.7)], as a named input. It is proved in `Singularity/Link/DominatingDVRExists.lean` (`dominatingDVR_holds`). Let `R` be a Noetherian local domain that is not a field. Then a discrete valuation ring of the fraction field of `R` dominates `R`. The handbook cites it without proof and uses it in Sections 6.2 and 8.2.

Mathlib has valuation rings that dominate a local subring (`LocalSubring.exists_le_valuationSubring`), but their rank can be larger than `1`. The value of a valuation of higher rank is not a real number, so it gives no point of `X^beth`. Mathlib does not prove that a discrete one exists. The proof in EGA blows up the maximal ideal and localizes the normalization at a height one prime, which needs the theorem of Krull and Akizuki; the proof in `DominatingDVRExists.lean` avoids the normalization.

From a dominating discrete valuation ring with normalized valuation `v`, Lemma 8.2.4(3) of the handbook builds the seminorm `|f| = e^{-v(f)/v(t)}` on `R` for a nonzero `t` in the maximal ideal (`DominatingDVR.exists_seminorm`). It is at most `1` on `R`, smaller than `1` on the maximal ideal, and `|t| = e⁻¹`.

## Main definitions

* `Singularity.DominatingDVR`: result A.1.16, as a named input (proved as `dominatingDVR_holds`).

## Main results

* `Singularity.DominatingDVR.exists_valuation`: a valuation of the fraction field with values in `ℤᵐ⁰` that is at most `1` on `R` and smaller than `1` on the maximal ideal.
* `Singularity.DominatingDVR.exists_seminorm`: the seminorm of Lemma 8.2.4(3).

## References

* [EGA2] A. Grothendieck, Éléments de géométrie algébrique II, Publ. Math. IHÉS 8 (1961).
-/

open IsLocalRing

open scoped NNReal WithZero

universe u

namespace Singularity

/-- **A.1.16 (dominating discrete valuation rings)** [EGA2, (7.1.7)], as a named input (Appendix A.1.16 of Volume 10), proved as `dominatingDVR_holds`. Let `R` be a Noetherian local domain in the universe `u` that is not a field. Then there is a discrete valuation ring `V` of the fraction field of `R` that dominates `R`: `R` lies in `V`, and the valuation of `V` is smaller than `1` on the maximal ideal of `R`. -/
def DominatingDVR : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsDomain R] [IsNoetherianRing R], ¬IsField R →
    ∃ V : ValuationSubring (FractionRing R), IsDiscreteValuationRing V ∧
      ∀ r : R, algebraMap R (FractionRing R) r ∈ V ∧
        (r ∈ maximalIdeal R → V.valuation (algebraMap R (FractionRing R) r) < 1)

namespace DominatingDVR

variable (h : DominatingDVR.{u}) {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R]
  [IsNoetherianRing R]
include h

/-- The normalized valuation of a dominating discrete valuation ring: a valuation of the fraction field of `R` with values in `ℤᵐ⁰` that is at most `1` on `R` and smaller than `1` on the maximal ideal of `R`. -/
theorem exists_valuation (hR : ¬IsField R) :
    ∃ v : Valuation (FractionRing R) ℤᵐ⁰, ∀ r : R, v (algebraMap R (FractionRing R) r) ≤ 1 ∧
      (r ∈ maximalIdeal R → v (algebraMap R (FractionRing R) r) < 1) := by
  obtain ⟨V, hV, hdom⟩ := h R hR
  let P : IsDedekindDomain.HeightOneSpectrum V :=
    ⟨maximalIdeal V, inferInstance, IsDiscreteValuationRing.not_a_field V⟩
  exact ⟨P.valuation (FractionRing R), fun r => ⟨P.valuation_le_one ⟨_, (hdom r).1⟩, fun hr =>
    (P.valuation_lt_one_iff_mem ⟨_, (hdom r).1⟩).2 ((V.valuation_lt_one_iff _).2 ((hdom r).2 hr))⟩⟩

/-- The seminorm of Lemma 8.2.4(3) of Volume 10. For a nonzero `t` in the maximal ideal of `R` there is a multiplicative seminorm on `R` that is at most `1`, smaller than `1` on the maximal ideal, and takes the value `e⁻¹` at `t`. It is `|f| = e^{-v(f)/v(t)}` for the normalized valuation `v` of a dominating discrete valuation ring. -/
theorem exists_seminorm {t : R} (ht : t ≠ 0) (htm : t ∈ maximalIdeal R) :
    ∃ v : MulRingSeminorm R, (∀ f, v f ≤ 1) ∧ (∀ f ∈ maximalIdeal R, v f < 1) ∧
      v t = Real.exp (-1) := by
  have hR : ¬IsField R := by
    rw [isField_iff_maximalIdeal_eq]
    intro hm
    rw [hm, Ideal.mem_bot] at htm
    exact ht htm
  obtain ⟨v, hv⟩ := h.exists_valuation hR
  let ψ := algebraMap R (FractionRing R)
  have hvt : v (ψ t) ≠ 0 :=
    (Valuation.ne_zero_iff v).2 ((map_ne_zero_iff _ (IsFractionRing.injective R _)).2 ht)
  have hz : WithZero.log (v (ψ t)) < 0 :=
    (WithZero.log_lt_iff_lt_exp hvt).2 (by rw [WithZero.exp_zero]; exact (hv t).2 htm)
  set z := WithZero.log (v (ψ t))
  have hz' : (z : ℝ) < 0 := by exact_mod_cast hz
  let e : ℝ≥0 := ⟨Real.exp (-1 / z), (Real.exp_pos _).le⟩
  have he : 1 < e := by
    rw [← NNReal.coe_lt_coe]
    exact Real.one_lt_exp_iff.2 (div_pos_of_neg_of_neg (by norm_num) hz')
  let φ : ℤᵐ⁰ →*₀o ℝ≥0 := { WithZeroMulInt.toNNReal he.ne_zero with
    monotone' := (WithZeroMulInt.toNNReal_strictMono he).monotone }
  refine ⟨seminormOfValuation (v.map φ) ψ, fun f => ?_, fun f hf => ?_, ?_⟩
  · show (WithZeroMulInt.toNNReal he.ne_zero (v (ψ f)) : ℝ) ≤ 1
    exact_mod_cast (WithZeroMulInt.toNNReal_le_one_iff he).2 (hv f).1
  · show (WithZeroMulInt.toNNReal he.ne_zero (v (ψ f)) : ℝ) < 1
    exact_mod_cast (WithZeroMulInt.toNNReal_lt_one_iff he).2 ((hv f).2 hf)
  · show (WithZeroMulInt.toNNReal he.ne_zero (v (ψ t)) : ℝ) = Real.exp (-1)
    rw [WithZeroMulInt.toNNReal_neg_apply he.ne_zero hvt, NNReal.coe_zpow]
    change Real.exp (-1 / z) ^ z = _
    rw [← Real.rpow_intCast, ← Real.exp_mul, div_mul_cancel₀ _ hz'.ne]

end DominatingDVR

end Singularity
