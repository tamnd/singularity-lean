/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.Progress
import Singularity.Monomialization.Wild.HenselDatumOut
import Singularity.Monomialization.Wild.PowerDenominator

/-!
# The minimal polynomial as a unit Hensel datum

Item 5 of the Lean plan for the descent datum of the inside case (item W9b of Statement M), used
for the fields `isUnitHenselDatumRoot` and `natDegree_eq` of `IsInsideDescentDatum`
(`Wild/ChartUpDownIn.lean`). Let `N ⊆ Ω` be integrally closed with `|a| ≤ 1` on `N` and field of
fractions `K`, and let `Z` be a root of a monic `f` with coefficients in `N`, with
`|f'(Z)| = 1` and `|Z| < 1`. Then the minimal polynomial `H` of `Z` over `K` is a unit Hensel
datum over `N` with root `Z`, with `|H'(Z)| = 1` and `deg H = [K(Z) : K]`.

## Main results

* `minpoly_map_eq_of_isIntegrallyClosed`: for `Z` integral over `N`, the minimal polynomial of
  `Z` over `K` is its minimal polynomial over `N`.
* `isUnitHenselDatumRoot_minpoly_of_isIntegrallyClosed`: the statement above.

## Proof

Since `N` is integrally closed with field of fractions `K`, the minimal polynomial `H` of `Z` over
`K` has coefficients in `N` and divides `f` in `N[X]`, say `f = H g`. Then
`f'(Z) = H'(Z) g(Z)`, both factors have absolute value at most `1`, and `|f'(Z)| = 1`, so
`|H'(Z)| = 1`. Since `|Z| < 1`, the values `H(0)` and `H'(0)` are within less than `1` of
`H(Z) = 0` and `H'(Z)`, which gives `|H(0)| < 1` and `|H'(0)| = 1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {N : Subalgebra k (HahnSeries ℝ κ)} {K : IntermediateField k (HahnSeries ℝ κ)}

/-- For `N ⊆ Ω` integrally closed with field of fractions `K` and `Z` integral over `N`, the
minimal polynomial of `Z` over `K` is its minimal polynomial over `N`. -/
theorem minpoly_map_eq_of_isIntegrallyClosed [IsIntegrallyClosed N]
    (hNK : (N : Set (HahnSeries ℝ κ)) ⊆ K)
    (hKN : ∀ x ∈ K, ∃ a ∈ N, ∃ b ∈ N, b ≠ 0 ∧ x = a / b) {Z : HahnSeries ℝ κ}
    (hZ : IsIntegral N Z) :
    (minpoly K Z).map (algebraMap K (HahnSeries ℝ κ)) =
      (minpoly N Z).map (algebraMap N (HahnSeries ℝ κ)) := by
  let i : N →+* K :=
    { toFun := fun a => ⟨a, hNK a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra N K := i.toAlgebra
  have : IsScalarTower N K (HahnSeries ℝ κ) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul N K := (faithfulSMul_iff_algebraMap_injective _ _).2
    fun _ _ h => Subtype.ext (congrArg (fun z : K => (z : HahnSeries ℝ κ)) h)
  have : IsFractionRing N K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨a, ha, b, hb, -, hz⟩ := hKN z z.2
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext (by rw [hz]; rfl)⟩
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' K hZ, Polynomial.map_map,
    ← IsScalarTower.algebraMap_eq]

/-- **The minimal polynomial as a unit Hensel datum** (item 5 of the Lean plan for W9b). Let
`N ⊆ Ω` be integrally closed with `|a| ≤ 1` on `N` and field of fractions `K`, and let `Z` be a
root of a monic `f` with coefficients in `N`, `|f'(Z)| = 1` and `|Z| < 1`. Then the minimal
polynomial `H` of `Z` over `K` is monic, is a unit Hensel datum over `N` with root `Z`, has
`|H'(Z)| = 1`, and has degree `[K(Z) : K]`. -/
theorem isUnitHenselDatumRoot_minpoly_of_isIntegrallyClosed [IsIntegrallyClosed N]
    (hN : ∀ a ∈ N, absVal a ≤ 1) (hNK : (N : Set (HahnSeries ℝ κ)) ⊆ K)
    (hKN : ∀ x ∈ K, ∃ a ∈ N, ∃ b ∈ N, b ≠ 0 ∧ x = a / b) {f : (HahnSeries ℝ κ)[X]}
    (hfm : f.Monic) (hf : ∀ n, f.coeff n ∈ N) {Z : HahnSeries ℝ κ} (hfZ : f.eval Z = 0)
    (hf' : absVal (f.derivative.eval Z) = 1) (hZ : absVal Z < 1) :
    ((minpoly K Z).map (algebraMap K (HahnSeries ℝ κ))).Monic ∧
      IsUnitHenselDatumRoot N ((minpoly K Z).map (algebraMap K (HahnSeries ℝ κ))) Z ∧
      absVal (((minpoly K Z).map (algebraMap K (HahnSeries ℝ κ))).derivative.eval Z) = 1 ∧
      ((minpoly K Z).map (algebraMap K (HahnSeries ℝ κ))).natDegree =
        K.relfinrank (adjoinOne K Z) := by
  have hint : IsIntegral N Z :=
    isIntegral_of_monic_of_coeff_mem_range hfm (fun n => ⟨⟨_, hf n⟩, rfl⟩) hfZ
  have hintK : IsIntegral K Z :=
    isIntegral_of_monic_of_coeff_mem_range hfm (fun n => ⟨⟨_, hNK (hf n)⟩, rfl⟩) hfZ
  set m := (minpoly K Z).map (algebraMap K (HahnSeries ℝ κ)) with hm
  have hmN : m = (minpoly N Z).map (algebraMap N (HahnSeries ℝ κ)) :=
    minpoly_map_eq_of_isIntegrallyClosed hNK hKN hint
  have hmC : ∀ n, m.coeff n ∈ N := fun n => by
    rw [hmN, coeff_map]
    exact ((minpoly N Z).coeff n).2
  have hmZ : m.eval Z = 0 := by rw [hm, eval_map_algebraMap, minpoly.aeval]
  have hbound : ∀ q : N[X], absVal (aeval Z q) ≤ 1 := fun q => by
    rw [aeval_eq_sum_range]
    refine absVal.map_sum_le fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    exact mul_le_one' (hN _ (q.coeff i).2) (pow_le_one' hZ.le i)
  have hm' : absVal (m.derivative.eval Z) = 1 := by
    obtain ⟨fN, hfN⟩ := (mem_lifts f).1 ((lifts_iff_coeff_lifts f).2 fun n =>
      (⟨⟨_, hf n⟩, rfl⟩ : f.coeff n ∈ Set.range (algebraMap N (HahnSeries ℝ κ))))
    have hfN0 : aeval Z fN = 0 := by rw [← eval_map_algebraMap, hfN, hfZ]
    obtain ⟨g, hg⟩ := minpoly.isIntegrallyClosed_dvd hint hfN0
    have hf2 : f = m * g.map (algebraMap N (HahnSeries ℝ κ)) := by
      rw [← hfN, hg, Polynomial.map_mul, hmN]
    have hd := congrArg (fun p => (derivative p).eval Z) hf2
    simp only [derivative_mul, eval_add, eval_mul, hmZ, zero_mul, add_zero] at hd
    have hg1 : absVal ((g.map (algebraMap N (HahnSeries ℝ κ))).eval Z) ≤ 1 := by
      rw [eval_map_algebraMap]
      exact hbound g
    have hm1 : absVal (m.derivative.eval Z) ≤ 1 := by
      rw [hmN, derivative_map, eval_map_algebraMap]
      exact hbound _
    refine le_antisymm hm1 ?_
    have h1 := congrArg absVal hd
    rw [hf', map_mul] at h1
    rw [h1]
    exact mul_le_of_le_one_right (by positivity) hg1
  have hH := isUnitHenselDatumRoot_comp_X_add_C hN hmC hmZ hm' (zero_mem N)
    (by rwa [sub_zero])
  simp only [map_zero, add_zero, comp_X, sub_zero] at hH
  refine ⟨(minpoly.monic hintK).map _, hH, hm', ?_⟩
  rw [hm, natDegree_map_eq_of_injective (algebraMap K (HahnSeries ℝ κ)).injective,
    relfinrank_adjoinOne hintK]

end Singularity.Monomialization
