/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1RationalChart
import Singularity.Valuation.T1EtaleLift
import Singularity.Valuation.DefectOneFinitelyGenerated
import Singularity.Valuation.AbhyankarSubfield
import Singularity.Valuation.DecompositionField

/-!
# Target T1 from the descent

This file is part of the Lean proof of Target T1 (milestone S10), Level 6 of the plan. Target T1 is a case of local uniformization in characteristic `p`: a function field `K` of transcendence degree `r + 1` over an algebraically closed field `k` with a valuation of rank 1, residue field `k` and value group `ℤ ^ r`. The statement is `Singularity.LocalUniformizationDefectOneFinitelyGenerated`.

The file deduces the statement of Target T1 from the descent. The descent is the content of Levels 2 to 5 of the plan. Here it is the hypothesis `Singularity.T1LocalUniformization.T1Descent`. The deduction uses the two steps of Level 6:

1. The rational chart (`Singularity.T1RationalChart.hasLocalUniformization`) gives local uniformization of the restriction of `V` to the field `E = k(x, t)`.
2. The étale lift (`Singularity.T1EtaleLift.hasLocalUniformization_of_denseSubfield`) carries it from `E` to `K`, because `K/E` is finite and separable and `E` is dense in `K`.

## Main results

* `Singularity.T1LocalUniformization.T1Descent`: the output of the descent, as a named proposition. It is not proved.
* `Singularity.T1LocalUniformization.exists_valuation_sub_lt_one`: if the residue field of `V` is `k`, then each element of value 1 is a constant up to an element of value less than 1.
* `Singularity.T1LocalUniformization.localUniformizationDefectOneFinitelyGenerated_of_descent`: the descent gives the statement of Target T1.

## The descent hypothesis

`T1Descent p r` says: for each datum of Target T1 there are a subfield `E` of `K` that contains `k`, elements `x_1, ..., x_r` and `t` of `E`, with these properties.

* `K/E` is finite and separable, and `E` is dense in `K` for `V`. In the handbook this is `E ⊆ K ⊆ E^h` (Theorem 4.6.15, part 1) together with the rank one.
* `(x, t)` is rational chart data for the restriction of `V` to `E` (`Singularity.T1RationalChart.IsRationalChartData`): the values of the `x_i` are a basis of the value group of `E`, `E = k(x, t)`, `t` is transcendental over `k(x)`, and `t` has Taylor points over `k(x)` (Lemma 4.6.12).

## What is not proved

* The descent (Levels 2 to 5 of the plan, the henselian rationality of Theorem 4.6.15, part 1, with Lemma 4.6.12) is a hypothesis. This file does not prove it.
* Property M of Volume 9, Section 3.45 is not formalized.
* Target T1 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Section 4.6, Lemma 4.6.12, Proposition 4.6.13, Lemma 4.6.14 and Theorem 4.6.15.
-/

open IsLocalRing

namespace Singularity

namespace T1LocalUniformization

universe u

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **The residue field is `k`.** Let the map from `k` to the residue field of `V` be surjective. Then for each `y` of value 1 there is `c ∈ k` with `v(y - c) < 1`. -/
theorem exists_valuation_sub_lt_one {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
    (hres : Function.Surjective (algebraMap k (ResidueField V))) {y : K}
    (hy : V.valuation y = 1) : ∃ c : k, V.valuation (y - algebraMap k K c) < 1 := by
  have hyV : y ∈ V := (V.valuation_le_one_iff y).mp hy.le
  obtain ⟨c, hc⟩ := hres (residue V ⟨y, hyV⟩)
  refine ⟨c, ?_⟩
  rw [IsScalarTower.algebraMap_apply k V (ResidueField V), ResidueField.algebraMap_eq] at hc
  have h0 : residue V (⟨y, hyV⟩ - algebraMap k V c) = 0 := by
    rw [map_sub, hc, sub_self]
  have hm := (V.valuation_lt_one_iff _).mp ((residue_eq_zero_iff _).mp h0)
  rw [IsScalarTower.algebraMap_apply k V K]
  exact hm

/-- The restriction of `V` to a subfield `E` that contains `k` contains `k`. -/
theorem algebraMap_mem_comap {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
    (E : IntermediateField k K) (c : k) : algebraMap k E c ∈ V.comap (algebraMap E K) := by
  rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply k V K]
  exact (algebraMap k V c).2

/-- If the residue field of `V` is `k`, then the residue field of the restriction of `V` to a subfield `E` that contains `k` is `k`. -/
theorem exists_valuation_comap_sub_lt_one {V : ValuationSubring K} [Algebra k V]
    [IsScalarTower k V K] (hres : Function.Surjective (algebraMap k (ResidueField V)))
    (E : IntermediateField k K) (y : E) (hy : (V.comap (algebraMap E K)).valuation y = 1) :
    ∃ c : k, (V.comap (algebraMap E K)).valuation (y - algebraMap k E c) < 1 := by
  rw [comap_valuation_eq_one_iff] at hy
  obtain ⟨c, hc⟩ := exists_valuation_sub_lt_one hres hy
  refine ⟨c, ?_⟩
  rw [valuation_comap_lt_one_iff, map_sub, ← IsScalarTower.algebraMap_apply]
  exact hc

/-- **The descent of Target T1** (Levels 2 to 5 of the plan). This is a named proposition and not a theorem: this file does not prove it.

For each datum of Target T1 (`k` algebraically closed with `CharP k p`, a function field `K` with `trdeg_k K = r + 1`, and a valuation subring `V` of rank 1 with residue field `k` and a finitely generated value group of rational rank `r`), there are a subfield `E` of `K` that contains `k`, and elements `x_1, ..., x_r` and `t` of `E`, such that `K/E` is finite and separable, `E` is dense in `K` for `V`, and `(x, t)` is rational chart data for the restriction of `V` to `E`. In the handbook this is Theorem 4.6.15, part 1, in the strong form of Remark 4.6.18, together with Lemma 4.6.12. -/
def T1Descent (p r : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
          Module.Finite ℤ (Additive V.ValueGroupˣ) → rationalRank V = r →
            ∃ (E : IntermediateField k K) (x : Fin r → E) (t : E),
              FiniteDimensional E K ∧ Algebra.IsSeparable E K ∧
                DenseSubfield V.valuation E.toSubfield ∧
                  T1RationalChart.IsRationalChartData k (V.comap (algebraMap E K)) x t

/-- **Target T1 from the descent.** The descent `T1Descent p r` gives the statement of Target T1 for the rational rank `r`. The rational chart gives local uniformization of the restriction of `V` to `E`, and the étale lift carries it to `K`.

This theorem does not prove Target T1. The descent is a hypothesis. -/
theorem localUniformizationDefectOneFinitelyGenerated_of_descent {p r : ℕ}
    (hD : T1Descent.{u} p r) : LocalUniformizationDefectOneFinitelyGenerated.{u} p r := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hfg hr
  obtain ⟨E, x, t, hfin, hsep, hE, hdata⟩ := hD k K hK htr V hV hres hfg hr
  have := hfin
  have := hsep
  exact T1EtaleLift.hasLocalUniformization_of_denseSubfield hE
    (T1RationalChart.hasLocalUniformization (algebraMap_mem_comap E)
      (exists_valuation_comap_sub_lt_one hres E) hdata)

end T1LocalUniformization

end Singularity
