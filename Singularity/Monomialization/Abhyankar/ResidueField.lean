/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Abhyankar.ValueGroup
import Singularity.Monomialization.OneVariable.Measure
import Singularity.Monomialization.OneVariable.Smallness

/-!
# The residue field of a field of corank `0`

Step 1 of the proof of Proposition 13.4.2 of Volume 10 of the handbook, for the residues: let `K` be a function field in `Ω` of corank `0`. Then the residue field `κ_K` of `K` is finitely generated over `k`, and it is also the residue field of the henselization `K^h`.

The book quotes Theorem 4.3.2 for the finite generation. Here it is proved directly, with the Gauss tower of `ValueGroup.lean`. The field `K` is finite over a subfield `E = k(W)(y)`, where the residues `W̄` of `W` are algebraically independent over `k`. The residues of `E` lie in `C = k(W̄)` (`residue_mem_gaussTower` and `residue_mem_adjoin`). Elements of absolute value at most `1` whose residues are linearly independent over `C` are linearly independent over `E` (`linearIndependent_of_linearIndependent_residue`), so `[κ_K : C] ≤ [K : E]`, and `κ_K` is finite over the finitely generated field `C`.

## Main results

* `linearIndependent_of_linearIndependent_residue`: lifts of residues linearly independent over a field containing the residues of `E` are linearly independent over `E`.
* `fg_residueField`: Theorem 4.3.2 for the residues, the residue field of a function field of corank `0` is finitely generated over `k`.
* `residueField_henselizationIn`: by (H1), `K^h` has the residue field of `K`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Cardinal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)}

/-- Let `C ⊆ κ` contain the residues of the elements `f ∈ E` with `|f| ≤ 1`. Elements `u_i ∈ Ω` with `|u_i| ≤ 1` whose residues are linearly independent over `C` are linearly independent over `E`. -/
theorem linearIndependent_of_linearIndependent_residue {ι : Type*}
    {E : IntermediateField k (HahnSeries ℝ κ)} {C : IntermediateField k κ} (hEC : residueSet E ⊆ C)
    {u : ι → HahnSeries ℝ κ}
    (hu : ∀ i, absVal (u i) ≤ 1) (hres : LinearIndependent C fun i => residue (u i)) :
    LinearIndependent E u := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hgi
  -- Divide by a coefficient `g j` of largest absolute value.
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun i => absVal (g i : HahnSeries ℝ κ)) ⟨i, hi⟩
  have hgj : (g j : HahnSeries ℝ κ) ≠ 0 := by
    intro h
    have h' := hmax i hi
    rw [h, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at h'
    exact hgi (Subtype.ext h')
  set h : ι → HahnSeries ℝ κ := fun i => g i / g j
  have hh1 (i : ι) (hi : i ∈ s) : absVal (h i) ≤ 1 := by
    rw [map_div₀]
    exact div_le_one_of_le₀ (hmax i hi) zero_le
  have hsum : ∑ i ∈ s, h i * u i = 0 := by
    have h0 := congrArg (· / (g j : HahnSeries ℝ κ)) hg
    simp only [zero_div, Finset.sum_div] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [IntermediateField.smul_def, div_mul_eq_mul_div]
    rfl
  -- The residues give a relation over `C` with coefficient `1` at `j`.
  set c : ι → C := fun i => if hi : absVal (h i) ≤ 1 then
    ⟨residue (h i), hEC ⟨h i, ⟨div_mem (g i).2 (g j).2, hi⟩, rfl⟩⟩ else 0
  have hc : ∑ i ∈ s, c i • residue (u i) = 0 := by
    have h0 := congrArg residue hsum
    rw [residue_sum, show residue (0 : HahnSeries ℝ κ) = 0 from HahnSeries.coeff_zero] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [residue_mul (hh1 i hi) (hu i)]
    simp only [c, dite_eq_left (hh1 i hi)]
    rfl
  have hcj := linearIndependent_iff'.1 hres s c hc j hj
  have h1 : h j = 1 := div_self hgj
  simp only [c, dite_eq_left (hh1 j hj), h1] at hcj
  have := congrArg Subtype.val hcj
  simp only [ZeroMemClass.coe_zero] at this
  exact one_ne_zero ((show (1 : κ) = residue (1 : HahnSeries ℝ κ) by
    simpa using (residue_C (1 : κ)).symm).trans this)

/-- An element of `κ` lies in the residue field `κ_L` exactly when it is the residue of some `f ∈ L` with `|f| ≤ 1`. -/
theorem mem_residueField_iff {L : IntermediateField k (HahnSeries ℝ κ)} {x : κ} :
    x ∈ residueField L ↔ ∃ f, (f ∈ L ∧ absVal f ≤ 1) ∧ residue f = x :=
  Iff.rfl

/-- **Theorem 4.3.2**, the residues, in Step 1 of the proof of Proposition 13.4.2: the residue field `κ_K` of a function field `K` in `Ω` of corank `0` is finitely generated over `k`. -/
theorem fg_residueField (hK : K.FG) (h0 : corank K = 0) : (residueField K).FG := by
  obtain ⟨W, z, hW, hres, hzi, hEK, hfd⟩ := exists_finiteDimensional_gaussTower hK h0
  have hW1 := fun l => (hW l).2
  have hF := fun c hc hc0 => absVal_eq_one_of_mem_adjoin hW1 hres (c := c) hc hc0
  set E := gaussTower (IntermediateField.adjoin k (Set.range W)) z (ratRank K).toNat
  set C := IntermediateField.adjoin k (Set.range fun l => residue (W l))
  -- The residues of `E` lie in `C = k(W̄)`.
  have hEC : residueSet E ⊆ C := by
    rintro _ ⟨f, ⟨hf, hf1⟩, rfl⟩
    refine IntermediateField.adjoin_le_iff.2 ?_ (residue_mem_gaussTower hF hzi le_rfl hf hf1)
    rintro _ ⟨c, ⟨hc, -⟩, rfl⟩
    exact residue_mem_adjoin hW1 hres hc
  have hCK : C ≤ residueField K := IntermediateField.adjoin_le_iff.2
    (Set.range_subset_iff.2 fun l => mem_residueField (hW l).1 (hW l).2)
  -- `[κ_K : C] ≤ [K : E]`.
  have hfin : FiniteDimensional C (IntermediateField.extendScalars hCK) := by
    refine Module.rank_lt_aleph0_iff.1 ((rank_le (n := Module.finrank E
      (IntermediateField.extendScalars hEK)) fun s hs => ?_).trans_lt natCast_lt_aleph0)
    choose f hfK hfr using fun x : s => mem_residueField_iff.1
      ((IntermediateField.mem_extendScalars hCK).1 (x : IntermediateField.extendScalars hCK).2)
    set v : s → IntermediateField.extendScalars hEK := fun x => ⟨f x, (hfK x).1⟩
    have hv : LinearIndependent E v := by
      refine LinearIndependent.of_comp (IntermediateField.extendScalars hEK).val.toLinearMap
        (linearIndependent_of_linearIndependent_residue hEC (fun x => (hfK x).2) ?_)
      have h := hs.map' (IntermediateField.extendScalars hCK).val.toLinearMap
        (LinearMap.ker_eq_bot.2 Subtype.val_injective)
      convert h using 1
      funext x
      exact hfr x
    simpa using hv.fintype_card_le_finrank
  -- So `κ_K` is generated over `k` by `W̄` and finitely many more elements.
  obtain ⟨t, ht⟩ := IntermediateField.fg_of_fg_toSubalgebra _
    (Subalgebra.fg_of_fg_toSubmodule
      ((Module.Finite.iff_fg (N := (IntermediateField.extendScalars hCK).toSubalgebra.toSubmodule)).1 hfin))
  have h := congrArg (IntermediateField.restrictScalars k) ht
  rw [IntermediateField.restrictScalars_adjoin, IntermediateField.extendScalars_restrictScalars,
    IntermediateField.adjoin_union, IntermediateField.adjoin_self] at h
  rw [← h]
  exact IntermediateField.fg_sup (IntermediateField.fg_adjoin_of_finite (Set.finite_range _))
    (IntermediateField.fg_adjoin_finset t)

/-- By **Proposition 13.3.2 (H1)**, for `Ω` algebraically closed: the henselization `K^h` of a subfield `K` of `Ω` has the residue field of `K`. -/
theorem residueField_henselizationIn [IsAlgClosed (HahnSeries ℝ κ)]
    (K : IntermediateField k (HahnSeries ℝ κ)) :
    residueField (henselizationIn K) = residueField K := by
  refine le_antisymm ?_ fun _ ⟨f, ⟨hf, hf1⟩, hr⟩ => ⟨f, ⟨le_henselizationIn K hf, hf1⟩, hr⟩
  rintro _ ⟨z, ⟨hz, hz1⟩, rfl⟩
  obtain ⟨c, hc, hzc⟩ := exists_absVal_sub_lt_of_mem_henselizationIn hz one_pos
  refine ⟨c, ⟨hc, ?_⟩, (residue_eq_of_absVal_sub_lt_one hzc).symm⟩
  simpa using absVal.map_sub_le hz1 hzc.le

end Singularity.Monomialization
