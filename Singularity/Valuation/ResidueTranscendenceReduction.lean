/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.GroundFieldTrdeg
import Singularity.Valuation.LocalUniformizationCurves
import Singularity.Valuation.LocalUniformizationTrdegTwo

/-!
# The reduction of local uniformization to valuations with an algebraic residue field

Let `k` be a field of characteristic `p`, let `K/k` be a function field and let `v` be a valuation of `K/k`. This file shows that local uniformization in transcendence degree `n` follows from two parts: local uniformization in each transcendence degree `m < n`, and local uniformization in transcendence degree `n` for the valuations with a residue field that is algebraic over `k`. In particular, if the theorems of Lipman and of Cossart and Piltant hold, then local uniformization in dimension 4 is equivalent to local uniformization in dimension 4 for the valuations with an algebraic residue field.

## Main definitions

* `Singularity.LocalUniformizationZeroDimensionalInDim`: local uniformization in transcendence degree `n` over fields of characteristic `p`, for the valuations with a residue field that is algebraic over `k`.

## Main results

* `Singularity.exists_isTranscendenceBasis_residue`: there are elements of `V` whose residues form a transcendence basis of `κ_v` over `k`.
* `Singularity.trdeg_residueField_le_trdeg`: `trdeg_k κ_v ≤ trdeg_k K`.
* `Singularity.exists_intermediateField_trdeg_add_trdeg_residueField`: the new ground field `k'` of Volume 5, Lemma 1.4.2 of the handbook, with its properties.
* `Singularity.hasLocalUniformization_of_trdeg_le_trdeg_residueField_add`: if local uniformization holds in each transcendence degree `m ≤ d`, then each valuation `v` with `trdeg_k K ≤ trdeg_k κ_v + d` has local uniformization.
* `Singularity.localUniformizationInDim_iff_zeroDimensional`: if local uniformization holds in each transcendence degree `m < n`, then it holds in transcendence degree `n` if and only if it holds for the valuations with an algebraic residue field.
* `Singularity.localUniformizationFour_iff_zeroDimensional`: the case `n = 4`, with the theorems of Lipman and of Cossart and Piltant as hypotheses.

## The proof

The proof is the proof of Volume 5, Corollary 3.1.3 of the handbook (`Singularity.hasLocalUniformization_of_trdeg_le_trdeg_residueField_add_two`). Choose `y_1, ..., y_m ∈ V` whose residues form a transcendence basis of `κ_v` over `k`, and let `k' = k(y_1, ..., y_m)`. Then `k' ⊆ V` (`Singularity.mem_of_mem_adjoin_residue`), `k'` is finitely generated over `k`, `K` is a function field over `k'`, and `trdeg_{k'} K + trdeg_k κ_v = trdeg_k K` (`Singularity.trdeg_adjoin_add_trdeg_residueField`). The field `k'` has characteristic `p`. If `trdeg_k K ≤ trdeg_k κ_v + d`, then `trdeg_{k'} K` is a natural number `m ≤ d`, so the hypothesis in transcendence degree `m` gives local uniformization over `k'`. The change of the ground field (Volume 5, Lemma 1.4.2, `Singularity.HasLocalUniformization.of_intermediateField`) gives local uniformization over `k`.

For the equivalence in transcendence degree `n`, let `v` be a valuation with `trdeg_k κ_v ≠ 0`. Then `1 ≤ trdeg_k κ_v ≤ n`, so `trdeg_k K = n ≤ trdeg_k κ_v + (n - 1)`, and the first result with `d = n - 1` applies. The transcendence degrees are cardinals, and the proof uses that `trdeg_k κ_v` is finite to cancel it. For `n = 4`, the library proves the transcendence degrees 0 and 1 (`Singularity.localUniformizationInDim_zero`, `Singularity.localUniformizationInDim_one`), and the hypotheses give the transcendence degrees 2 and 3.

## What is not proved

This file does not prove local uniformization in dimension 4. The statements `LocalUniformizationTrdegTwo` (Lipman) and `localUniformization_three` (Cossart and Piltant) are known theorems, but they are not proved in Lean, and they are hypotheses here. Local uniformization of the valuations of a function field of transcendence degree 4 with an algebraic residue field is open in positive characteristic. The file only shows that this case is the remaining case.

## References

* Volume 5, Lemma 1.4.2 of the handbook (the change of the ground field).
* Volume 5, Corollary 3.1.3 of the handbook (valuations with a residue field of large transcendence degree).
* V. Cossart and O. Piltant, *Resolution of singularities of arithmetical threefolds*, J. Algebra 529 (2019), 268-535.
-/

open IsLocalRing Cardinal

universe u

namespace Singularity

/-- Local uniformization in transcendence degree `n` over fields of characteristic `p`, for the valuations with a residue field that is algebraic over `k`: let `k` be a field with `CharP k p`, let `K` be a function field over `k` with `trdeg_k K = n`, and let `V` be a valuation of `K/k` with `trdeg_k κ_V = 0`. Then `V` has local uniformization. These are the valuations with a residue field that is algebraic over `k`. -/
def LocalUniformizationZeroDimensionalInDim (p n : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [CharP k p] [Field K] [Algebra k K], IsFunctionField k K →
    Algebra.trdeg k K = n → ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
      Algebra.trdeg k (ResidueField V) = 0 → HasLocalUniformization k V

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- There are elements `y_i` of `V` whose residues form a transcendence basis of the residue field `κ_V` over `k`. -/
theorem exists_isTranscendenceBasis_residue (V : ValuationSubring K) [Algebra k V]
    [IsScalarTower k V K] :
    ∃ (ι : Type u) (y : ι → V), IsTranscendenceBasis k fun i => residue V (y i) := by
  obtain ⟨b, hb⟩ := exists_isTranscendenceBasis k (ResidueField V)
  choose y hy using fun e : b => residue_surjective (R := V) (e : ResidueField V)
  refine ⟨b, y, ?_⟩
  convert hb using 1
  funext j
  exact hy j

/-- The transcendence degree of the residue field is at most the transcendence degree of the field: `trdeg_k κ_V ≤ trdeg_k K`. -/
theorem trdeg_residueField_le_trdeg (V : ValuationSubring K) [Algebra k V]
    [IsScalarTower k V K] : Algebra.trdeg k (ResidueField V) ≤ Algebra.trdeg k K := by
  obtain ⟨ι, y, hy⟩ := exists_isTranscendenceBasis_residue (k := k) V
  rw [← trdeg_adjoin_add_trdeg_residueField hy]
  exact le_add_self

/-- **Volume 5, Lemma 1.4.2 of the handbook**, the new ground field. Let `K/k` be a function field and let `V` be a valuation of `K/k`. Then there is a subfield `k'` of `K` that contains `k` with these properties: `k'` is finitely generated over `k`, `k' ⊆ V`, `K` is a function field over `k'`, and `trdeg_{k'} K + trdeg_k κ_V = trdeg_k K`. The field `k'` is `k(y_1, ..., y_m)`, where the residues of the `y_i ∈ V` form a transcendence basis of `κ_V` over `k`. -/
theorem exists_intermediateField_trdeg_add_trdeg_residueField (hK : IsFunctionField k K)
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] :
    ∃ F : IntermediateField k K, F.FG ∧ (∀ c ∈ F, c ∈ V) ∧ IsFunctionField F K ∧
      Algebra.trdeg F K + Algebra.trdeg k (ResidueField V) = Algebra.trdeg k K := by
  have hKft : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hK
  obtain ⟨ι, y, hy⟩ := exists_isTranscendenceBasis_residue (k := k) V
  have hle : #ι ≤ Algebra.trdeg k K := by
    rw [← cardinalMk_add_trdeg_adjoin (algebraicIndependent_of_residue hy.1)]
    exact le_self_add
  have : Finite ι := Cardinal.lt_aleph0_iff_finite.mp (hle.trans_lt (trdeg_lt_aleph0 k K))
  refine ⟨IntermediateField.adjoin k (Set.range fun i => (y i : K)),
    IntermediateField.fg_adjoin_of_finite (Set.finite_range _),
    fun c hc => mem_of_mem_adjoin_residue hy.1 hc, ?_, trdeg_adjoin_add_trdeg_residueField hy⟩
  have : Algebra.EssFiniteType (IntermediateField.adjoin k (Set.range fun i => (y i : K))) K :=
    Algebra.EssFiniteType.of_comp k _ K
  exact IntermediateField.fg_top_iff.mpr this

/-- **Volume 5, Corollary 3.1.3 of the handbook, in each degree.** Let `k` be a field of characteristic `p`, let `K/k` be a function field, and let `V` be a valuation of `K/k` with `trdeg_k K ≤ trdeg_k κ_V + d`. If local uniformization holds in each transcendence degree `m ≤ d` over fields of characteristic `p`, then `V` has local uniformization. -/
theorem hasLocalUniformization_of_trdeg_le_trdeg_residueField_add {p d : ℕ} [CharP k p]
    (H : ∀ m ≤ d, LocalUniformizationInDim.{u} p m) (hK : IsFunctionField k K)
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K]
    (htr : Algebra.trdeg k K ≤ Algebra.trdeg k (ResidueField V) + d) :
    HasLocalUniformization k V := by
  have hKft : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hK
  obtain ⟨F, hFfg, hFV, hKF, hadd⟩ := exists_intermediateField_trdeg_add_trdeg_residueField hK V
  let := subfieldAlgebra V F hFV
  have := subfieldAlgebra_isScalarTower F hFV
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have hfin : Algebra.trdeg k (ResidueField V) < ℵ₀ :=
    (trdeg_residueField_le_trdeg V).trans_lt (trdeg_lt_aleph0 k K)
  have hle : Algebra.trdeg F K ≤ d := by
    refine (add_le_add_iff_of_lt_aleph0 hfin).mp ?_
    rw [hadd, add_comm]
    exact htr
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp (hle.trans_lt natCast_lt_aleph0)
  rw [hm, Nat.cast_le] at hle
  exact (H m hle F K hKF hm V).of_intermediateField hFfg hFV

/-- **The reduction to valuations with an algebraic residue field.** Assume local uniformization in each transcendence degree `m < n` over fields of characteristic `p`. Then local uniformization holds in transcendence degree `n` if and only if it holds in transcendence degree `n` for the valuations with a residue field that is algebraic over `k`. -/
theorem localUniformizationInDim_iff_zeroDimensional {p n : ℕ}
    (H : ∀ m < n, LocalUniformizationInDim.{u} p m) :
    LocalUniformizationInDim.{u} p n ↔ LocalUniformizationZeroDimensionalInDim.{u} p n := by
  refine ⟨fun h k K _ _ _ _ hK htr V _ _ _ => h k K hK htr V,
    fun h k K _ _ _ _ hK htr V _ _ => ?_⟩
  by_cases h0 : Algebra.trdeg k (ResidueField V) = 0
  · exact h k K hK htr V h0
  have h1 : 1 ≤ Algebra.trdeg k (ResidueField V) := Cardinal.one_le_iff_ne_zero.mpr h0
  have hn : 1 ≤ n := by
    have := h1.trans ((trdeg_residueField_le_trdeg V).trans htr.le)
    exact_mod_cast this
  refine hasLocalUniformization_of_trdeg_le_trdeg_residueField_add (d := n - 1)
    (fun m hm => H m (by omega)) hK V ?_
  have hcast : (n : Cardinal) = 1 + ((n - 1 : ℕ) : Cardinal) := by
    exact_mod_cast (by omega : n = 1 + (n - 1))
  rw [htr, hcast]
  gcongr

/-- **Local uniformization in dimension 4 and valuations with an algebraic residue field.** Assume the theorem of Lipman in transcendence degree 2 (`LocalUniformizationTrdegTwo`) and the theorem of Cossart and Piltant in transcendence degree 3 (`localUniformization_three`). Then `LocalUniformizationFour` holds if and only if, for each prime `p`, local uniformization in transcendence degree 4 over fields of characteristic `p` holds for the valuations with a residue field that is algebraic over `k`. This theorem does not prove either side. -/
theorem localUniformizationFour_iff_zeroDimensional (H2 : LocalUniformizationTrdegTwo.{u})
    (H3 : localUniformization_three.{u}) :
    LocalUniformizationFour.{u} ↔
      ∀ p : ℕ, p.Prime → LocalUniformizationZeroDimensionalInDim.{u} p 4 := by
  unfold LocalUniformizationFour
  refine forall₂_congr fun p hp => localUniformizationInDim_iff_zeroDimensional fun m hm => ?_
  interval_cases m
  · exact localUniformizationInDim_zero p
  · exact localUniformizationInDim_one p
  · intro k K _ _ _ _ hK htr V _ _
    exact H2 k K hK htr V
  · exact H3 p hp

end Singularity
