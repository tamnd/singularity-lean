/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.DefectOneFinitelyGenerated
import Singularity.Valuation.DenseSubfield
import Singularity.Valuation.OpenCaseRankOne

/-!
# The statements of Target T6

This file is box B0 of Target T6 of the milestone S15 (issue #687). Target T6 is the table of the cells of local uniformization in dimension 4. The file states Level 0 of the plan of #687: the statements over an algebraically closed field, the complete case of Knaf and Kuhlmann, the cited and the open statements, and the structure `Singularity.T6CellTableFour` that collects the cited and the open parts of the table. It proves the easy relations between the statements and the main theorems with the arrows that are not yet in Lean as named hypotheses.

Local uniformization in characteristic `p` and dimension 4 is open. This file does not prove it. Each statement that is open in the literature stays open here.

## Main definitions

* `Singularity.LocalUniformizationAlgClosedInDim`: local uniformization in transcendence degree `n` over the algebraically closed fields of characteristic `p`.
* `Singularity.LocalUniformizationCellAlgClosed`: the cell `(r, s)` over the algebraically closed fields of characteristic `p`.
* `Singularity.IsCompleteCase`: the complete case. The function field lies in the completion of a subfield on which the valuation is an Abhyankar valuation.
* `Singularity.LocalUniformizationCompleteCase`: the complete case has local uniformization. This is cited from [KK09, Theorem 1.5].
* `Singularity.LocalUniformizationAbhyankarInseparable`: the Abhyankar valuations have local uniformization over each field, with no condition on the residue field. This is cited from [Cut20].
* `Singularity.LocalUniformizationDefectOneNotFinitelyGenerated`: the kernel K2, the cell `(r, 1)` with a value group that is not finitely generated. It is proved in Lean for each prime `p` (`Singularity.T3KernelTwo.localUniformizationDefectOneNotFinitelyGenerated_holds`). This is a result of this project, and no reader outside the project has checked it.
* `Singularity.LocalUniformizationNotCompleteCell`: the kernel K3, the cell `(r, s)` outside the complete case. This is open for `r ≤ 2` and `r + s = 4`.
* `Singularity.LocalUniformizationOfAlgClosedFour`: the ground field, from algebraically closed fields to all fields in dimension 4. This is open.
* `Singularity.T6CellTableFour`: the table of the cells of dimension 4, with three cited fields and the fields K2 and K3. K2 is proved in Lean, and K3 is open.

## Main results

* `Singularity.isCompleteCase_of_isAbhyankarValuation`: an Abhyankar valuation is in the complete case, with the subfield `K` itself.
* `Singularity.localUniformizationCellAlgClosed_defectOne`: the finitely generated part (Target T1) and K2 give the cell `(r, 1)` over an algebraically closed field.
* `Singularity.localUniformizationCellAlgClosed_of_completeCase`: the complete case and K3 give the cell `(r, s)` over an algebraically closed field.
* `Singularity.localUniformizationCellAlgClosed_abhyankar_of_completeCase`: the complete case gives the Abhyankar cell `(n, 0)` over an algebraically closed field.
* `Singularity.localUniformizationAbhyankarCell_of_abhyankarInseparable`: the theorem of [Cut20] gives the Abhyankar cell `(n, 0)` over each field.
* `Singularity.localUniformizationAlgClosedInDim_of_cells`: the reduction to rank 1, the lower transcendence degrees and the cells give local uniformization in transcendence degree `n` over an algebraically closed field.
* `Singularity.localUniformizationAlgClosedFour_of_cellTable_of_arrows`: the table and two named arrows give local uniformization in dimension 4 over the algebraically closed fields.
* `Singularity.localUniformizationFour_of_cellTable_of_arrows`: with the ground field statement in addition, they give `LocalUniformizationFour`.

## The proof

The proof of the main theorems is the case split of `Singularity/Valuation/LocalUniformizationCells.lean` over an algebraically closed field `k`.

1. **The rank.** The reduction to rank 1 over `k` (`Singularity.RankOneReductionOverField k 4`, arrow (a)) reduces to the valuations of rank 1 of the function fields of transcendence degree `m ≤ 4` over `k`. For `m < 4` the theorems in transcendence degree 0 to 3 give local uniformization (`Singularity.localUniformizationInDim_lt_four`).
2. **The residue field.** If the residue field of `V` is not algebraic over `k`, then the proved reduction `Singularity.hasLocalUniformization_of_residueTrdeg_ne_zero` (arrow (b)) gives local uniformization. It uses the theorems in transcendence degree less than 4 over all fields of characteristic `p`.
3. **The cells.** Otherwise `V` lies in a cell `(r, 4 - r)` with `1 ≤ r ≤ 4` (`Singularity.exists_rationalRank_eq_of_ringKrullDim_eq_one`).
   * For `r = 4` the valuation is an Abhyankar valuation. It is in the complete case with the subfield `K`, so the cited complete case gives local uniformization.
   * For `r = 3` the value group is finitely generated or it is not. In the first case the valuation is a valuation of Target T1, because the residue field of `V` is `k` (`Singularity.surjective_algebraMap_residueField_iff`). In the second case the field `k2` of the table (kernel K2) applies.
   * For `r = 1` and `r = 2` the valuation is in the complete case or it is not. In the first case the cited complete case applies. In the second case the field `k3` of the table (kernel K3) applies.
4. **The ground field.** The statement `Singularity.LocalUniformizationOfAlgClosedFour` changes the algebraically closed fields to all fields of characteristic `p`.

## The choices

The statements over an algebraically closed field have the same form as `LocalUniformizationInDim` and `Singularity.LocalUniformizationCell`, with the extra instance `IsAlgClosed k`. Targets T1 to T5 are stated over an algebraically closed field, and the table of #687 has the same ground field.

The complete case asks for an intermediate field `F₀` of `K/k` that is dense in `K` for the valuation (`Singularity.DenseSubfield`). Then `K` lies in the completion of `F₀`. A dense subfield has the same value group and the same residue field as `K`, so the restriction of `V` to `F₀` is an Abhyankar valuation if and only if the rational rank plus the residue transcendence degree of `V` is `trdeg_k F₀`. The definition uses this equation. Then it does not need an algebra structure on the restriction of `V` to `F₀`. [KK09, Theorem 1.5] also asks that the value group of `F₀` has no torsion and that the residue field of `F₀` is separable over `k`. The first condition holds for each valuation. The second condition holds because `k` is algebraically closed, so it is perfect.

Arrow (a) is the hypothesis `RankOneReductionOverField k 4` for each algebraically closed field `k` of characteristic `p`. The form `Singularity.RankOneReductionInDim` asks for local uniformization of rank 1 over each field of characteristic `p`, and the table gives the cells only over an algebraically closed field. So the main theorem uses the form over a fixed field `k`. Volume 9, Proposition 3.43.8 of the handbook proves arrow (a) on paper. Boxes B5 and A1 of #687 prove the form `Singularity.RankOneReductionInDim` in Lean (`Singularity.T6RankReduction.rankOneReductionInDim_holds`). The proof uses local uniformization in lower transcendence degree over other fields, for example over the residue field of a coarsening. In transcendence degree 4 these lower degrees are the cited theorems of Lipman and of Cossart and Piltant, which are fields of the table. So box A7 of #687 proves the form over a fixed field `k` from them (`Singularity.T6Proof.rankOneReductionOverField_of_lt`), and the main theorems of `Singularity/Valuation/T6Proof.lean` do not have this hypothesis.

## What is not proved

* Local uniformization in characteristic `p` and dimension 4 is open. The main theorems are conditional. They do not prove it.
* The kernel K3 and the ground field statement are open problems. They are fields or hypotheses of the main theorems. The kernel K2 is a field of the table. It is proved in Lean in `Singularity/Valuation/T3KernelTwo.lean` (`Singularity.T3KernelTwo.localUniformizationDefectOneNotFinitelyGenerated_holds`). This is a result of this project, and no reader outside the project has checked it.
* The complete case [KK09, Theorem 1.5], the theorem of Cutkosky [Cut20], the theorem of Lipman in transcendence degree 2 and the theorem of Cossart and Piltant in transcendence degree 3 are cited. They are not proved in Lean. The file does not check that the hypotheses of [KK09] and [Cut20] match the form of `HasLocalUniformization` exactly.
* Arrow (a), the reduction to rank 1 over a field, is a hypothesis in this file. Boxes B5 and A1 of #687 prove the form `Singularity.RankOneReductionInDim` (`Singularity.T6RankReduction.rankOneReductionInDim_holds`). Box A7 proves the form over a fixed field from local uniformization in lower transcendence degree (`Singularity.T6Proof.rankOneReductionOverField_of_lt`).
* Target T1 is a hypothesis of the main theorems. It is proved in `Singularity/Valuation/T1Proof.lean` (`Singularity.T1Proof.localUniformizationDefectOneFinitelyGeneratedFour_holds`). This file does not import that proof. The main theorems of `Singularity/Valuation/T6Proof.lean` (box A7) do not have this hypothesis.

## References

* Volume 9, Section 2.7 of the handbook (the cells and the kernels): Theorem 2.7.7 (the complete case), Proposition 2.7.9, Conjectures 2.7.11 and 2.7.12 (the kernels K2 and K3) and Proposition 2.7.14 (the kernels give Layer I).
* Volume 9, Section 3.43 of the handbook (the reduction to rank 1): Proposition 3.43.8 and Remark 3.43.13 (the ground field).
* [Cut20] S. D. Cutkosky, *Local uniformization of Abhyankar valuations*, Michigan Math. J. 71 (2022), Theorem 1.1 (arXiv 2003.06374).
* [KK05] H. Knaf and F.-V. Kuhlmann, *Abhyankar places admit local uniformization in any characteristic*, Ann. Sci. École Norm. Sup. 38 (2005).
* [KK09] H. Knaf and F.-V. Kuhlmann, *Every place admits local uniformization in a finite extension of the function field*, Adv. Math. 221 (2009), Theorem 1.5.
* [NS14] J. Novacoski and M. Spivakovsky, *Reduction of local uniformization to the rank one case*, in: Valuation theory in interaction, EMS Series of Congress Reports (2014).
-/

open IsLocalRing

universe u

namespace Singularity

section CompleteCase

variable (k : Type*) [Field k] {K : Type*} [Field K] [Algebra k K]

/-- **The complete case** (Volume 9, Theorem 2.7.7 of the handbook). There is an intermediate field `F₀` of `K/k` that is dense in `K` for the valuation of `V`, and the restriction of `V` to `F₀` is an Abhyankar valuation of `F₀/k`. A dense subfield has the value group and the residue field of `K`, so the Abhyankar condition is the equation `rationalRank V + residueTrdeg k V = trdeg_k F₀`. -/
def IsCompleteCase (V : ValuationSubring K) [Algebra k V] : Prop :=
  ∃ F₀ : IntermediateField k K, DenseSubfield V.valuation F₀.toSubfield ∧
    rationalRank V + residueTrdeg k V = Algebra.trdeg k F₀

variable {k}

/-- **An Abhyankar valuation is in the complete case.** Take `F₀ = K`. Each field is dense in itself, and the Abhyankar equation for `K` is the equation of `Singularity.IsCompleteCase`. -/
theorem isCompleteCase_of_isAbhyankarValuation (V : ValuationSubring K) [Algebra k V]
    (h : IsAbhyankarValuation k V) : IsCompleteCase k V := by
  refine ⟨⊤, fun z y hy => ⟨z, IntermediateField.mem_top (F := k), ?_⟩, ?_⟩
  · rw [sub_self, Valuation.map_zero]
    exact (Valuation.pos_iff _).mpr hy
  · rw [(isAbhyankarValuation_iff V).mp h]
    exact IntermediateField.topEquiv.trdeg_eq.symm

end CompleteCase

section Statements

/-- **Local uniformization in transcendence degree `n` over an algebraically closed field**: let `k` be an algebraically closed field with `CharP k p`, let `K` be a function field over `k` with `trdeg_k K = n`, and let `V` be a valuation of `K/k`. Then `V` has local uniformization.

This is `LocalUniformizationInDim p n` with the extra instance `IsAlgClosed k`. It is a definition of a proposition, not an axiom. For a prime `p` it is open for `n ≥ 4`. -/
def LocalUniformizationAlgClosedInDim (p n : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = n →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K], HasLocalUniformization k V

/-- **The cell `(r, s)` over an algebraically closed field**: let `k` be an algebraically closed field with `CharP k p`, let `K` be a function field over `k` with `trdeg_k K = r + s`, and let `V` be a valuation of `K/k` of rank 1 with a residue field that is algebraic over `k` and with rational rank `r`. Then `V` has local uniformization.

This is `Singularity.LocalUniformizationCell p r s` with the extra instance `IsAlgClosed k`. The residue field of `V` is then `k` (`Singularity.surjective_algebraMap_residueField_iff`). It is a definition of a proposition, not an axiom. The status of each cell of dimension 4 is in the table of Volume 9, Section 2.7 of the handbook. -/
def LocalUniformizationCellAlgClosed (p r s : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = (r + s : ℕ) →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → residueTrdeg k V = 0 → rationalRank V = r →
          HasLocalUniformization k V

/-- **The complete case of Knaf and Kuhlmann** ([KK09, Theorem 1.5], Volume 9, Theorem 2.7.7 of the handbook): let `k` be an algebraically closed field with `CharP k p`, let `K` be a function field over `k`, and let `V` be a valuation of `K/k` in the complete case (`Singularity.IsCompleteCase`). Then `V` has local uniformization.

Source: [KK09, Theorem 1.5]. Status: cited. It is a theorem of the literature, and it is not proved in Lean. [KK09] also asks that the value group of the subfield has no torsion and that its residue field is separable over `k`. Both conditions hold over an algebraically closed field. -/
def LocalUniformizationCompleteCase (p : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
      IsCompleteCase k V → HasLocalUniformization k V

/-- **Local uniformization of Abhyankar valuations with no condition on the residue field** ([Cut20, Theorem 1.1]): let `K` be a function field over a field `k` and let `V` be an Abhyankar valuation of `K/k`. Then `V` has local uniformization.

Source: [Cut20, Theorem 1.1]. Status: cited. It is a theorem of the literature, and it is not proved in Lean. It is `localUniformization_abhyankar` of Knaf and Kuhlmann [KK05] without the condition that the residue field is separably generated over `k`. -/
def LocalUniformizationAbhyankarInseparable : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K], IsFunctionField k K →
    ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
      IsAbhyankarValuation k V → HasLocalUniformization k V

/-- **The kernel K2** (Volume 9, Conjecture 2.7.11 of the handbook): the cell `(r, 1)` over an algebraically closed field `k` of characteristic `p`, for the valuations with a value group that is not finitely generated.

Status: proved in Lean for each prime `p` and each `r` (`Singularity.T3KernelTwo.localUniformizationDefectOneNotFinitelyGenerated_holds`), from Target T3. This is a result of this project, and no reader outside the project has checked it. It is a definition of a proposition, not an axiom. The finitely generated part of the cell is Target T1 (`Singularity.LocalUniformizationDefectOneFinitelyGenerated`), and the two parts give the cell (`Singularity.localUniformizationCellAlgClosed_defectOne`). -/
def LocalUniformizationDefectOneNotFinitelyGenerated (p r : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → residueTrdeg k V = 0 → rationalRank V = r →
          ¬ Module.Finite ℤ (Additive V.ValueGroupˣ) → HasLocalUniformization k V

/-- **The kernel K3** (Volume 9, Conjecture 2.7.12 of the handbook): the cell `(r, s)` over an algebraically closed field `k` of characteristic `p`, for the valuations that are not in the complete case (`Singularity.IsCompleteCase`).

Status: for a prime `p`, open for each cell with `1 ≤ r`, `2 ≤ s` and `r + s ≥ 4`. For `m = r + s ≥ 4` these cells are the kernel `K3_m(p)`, and for `m = 4` they are the cells `(2, 2)` and `(1, 3)`. The cells with `s ≤ 1` hold, because the whole cell holds over the algebraically closed fields (`Singularity.T0OpenInDim.localUniformizationCellAlgClosed_of_le_one`). It is a definition of a proposition, not an axiom. The complete part of the cell is cited from [KK09, Theorem 1.5], and the two parts give the cell (`Singularity.localUniformizationCellAlgClosed_of_completeCase`). -/
def LocalUniformizationNotCompleteCell (p r s : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = (r + s : ℕ) →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → residueTrdeg k V = 0 → rationalRank V = r →
          ¬ IsCompleteCase k V → HasLocalUniformization k V

/-- **The ground field in dimension 4** (Volume 9, Remark 3.43.13 of the handbook): for each prime `p`, local uniformization in transcendence degree 4 over the algebraically closed fields of characteristic `p` gives it over all fields of characteristic `p`.

Status: open. It is a definition of a proposition, not an axiom. No reduction from a perfect field to its algebraic closure is known. -/
def LocalUniformizationOfAlgClosedFour : Prop :=
  ∀ p : ℕ, p.Prime → LocalUniformizationAlgClosedInDim.{u} p 4 → LocalUniformizationInDim.{u} p 4

/-- **The table of the cells of dimension 4** (Volume 9, Section 2.7 of the handbook). The fields `two`, `three` and `complete` are cited theorems. The field `k2` is proved in Lean (`Singularity.T3KernelTwo.localUniformizationDefectOneNotFinitelyGenerated_holds`). The field `k3` is an open problem. So the structure is not proved. `Singularity.T3KernelTwo.t6CellTableFour_of_kernelThree` builds it from the other four fields. The main theorems of this file take it as a hypothesis. -/
structure T6CellTableFour : Prop where
  /-- The theorem of Lipman in transcendence degree 2 over each field (cited). -/
  two : LocalUniformizationTrdegTwo.{u}
  /-- The theorem of Cossart and Piltant in transcendence degree 3 (cited). -/
  three : localUniformization_three.{u}
  /-- The complete case [KK09, Theorem 1.5] over an algebraically closed field (cited). -/
  complete : ∀ p : ℕ, p.Prime → LocalUniformizationCompleteCase.{u} p
  /-- The kernel K2 in the cell `(3, 1)` (proved in Lean, `Singularity.T3KernelTwo.localUniformizationDefectOneNotFinitelyGenerated_holds`). -/
  k2 : ∀ p : ℕ, p.Prime → LocalUniformizationDefectOneNotFinitelyGenerated.{u} p 3
  /-- The kernel K3 in the cells `(2, 2)` and `(1, 3)` (open). -/
  k3 : ∀ p : ℕ, p.Prime → ∀ r s : ℕ, r + s = 4 → r ≤ 2 →
    LocalUniformizationNotCompleteCell.{u} p r s

end Statements

section Relations

variable {p n r s : ℕ}

/-- **Local uniformization over all fields gives it over the algebraically closed fields.** -/
theorem LocalUniformizationAlgClosedInDim.of_localUniformizationInDim
    (h : LocalUniformizationInDim.{u} p n) : LocalUniformizationAlgClosedInDim.{u} p n :=
  fun k K _ _ _ _ _ hK htr V _ _ => h k K hK htr V

/-- **A cell over all fields gives the cell over the algebraically closed fields.** -/
theorem LocalUniformizationCellAlgClosed.of_cell (h : LocalUniformizationCell.{u} p r s) :
    LocalUniformizationCellAlgClosed.{u} p r s :=
  fun k K _ _ _ _ _ hK htr V _ _ => h k K hK htr V

/-- **Local uniformization in transcendence degree `r + s` over the algebraically closed fields gives the cell `(r, s)` over them.** -/
theorem localUniformizationCellAlgClosed_of_algClosedInDim
    (h : LocalUniformizationAlgClosedInDim.{u} p (r + s)) :
    LocalUniformizationCellAlgClosed.{u} p r s :=
  fun k K _ _ _ _ _ hK htr V _ _ _ _ _ => h k K hK htr V

/-- **The cell `(0, s)` over an algebraically closed field is empty**, so its statement is true (`Singularity.localUniformizationCell_zero_left`). -/
theorem localUniformizationCellAlgClosed_zero_left : LocalUniformizationCellAlgClosed.{u} p 0 s :=
  .of_cell localUniformizationCell_zero_left

/-- **The cell `(r, 1)` over an algebraically closed field gives Target T1.** A valuation of Target T1 has residue field `k`, so its residue transcendence degree is 0 (`Singularity.residueTrdeg_eq_zero_of_surjective`). -/
theorem localUniformizationDefectOneFinitelyGenerated_of_cellAlgClosed
    (h : LocalUniformizationCellAlgClosed.{u} p r 1) :
    LocalUniformizationDefectOneFinitelyGenerated.{u} p r := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres _ hr
  exact h k K hK htr V hV (residueTrdeg_eq_zero_of_surjective V hres) hr

/-- **The cell `(r, 1)` over an algebraically closed field gives the kernel K2.** -/
theorem LocalUniformizationDefectOneNotFinitelyGenerated.of_cellAlgClosed
    (h : LocalUniformizationCellAlgClosed.{u} p r 1) :
    LocalUniformizationDefectOneNotFinitelyGenerated.{u} p r :=
  fun k K _ _ _ _ _ hK htr V _ _ hV h0 hr _ => h k K hK htr V hV h0 hr

/-- **The cell `(r, s)` over an algebraically closed field gives the kernel K3.** -/
theorem LocalUniformizationNotCompleteCell.of_cellAlgClosed
    (h : LocalUniformizationCellAlgClosed.{u} p r s) :
    LocalUniformizationNotCompleteCell.{u} p r s :=
  fun k K _ _ _ _ _ hK htr V _ _ hV h0 hr _ => h k K hK htr V hV h0 hr

/-- **Target T1 and the kernel K2 give the cell `(r, 1)` over an algebraically closed field.** The value group is finitely generated or it is not. Over an algebraically closed field `k` an algebraic residue field is `k` (`Singularity.surjective_algebraMap_residueField_iff`), so a valuation of the cell with a finitely generated value group is a valuation of Target T1. -/
theorem localUniformizationCellAlgClosed_defectOne
    (hfg : LocalUniformizationDefectOneFinitelyGenerated.{u} p r)
    (hnfg : LocalUniformizationDefectOneNotFinitelyGenerated.{u} p r) :
    LocalUniformizationCellAlgClosed.{u} p r 1 := by
  intro k K _ _ _ _ _ hK htr V _ _ hV h0 hr
  by_cases hfin : Module.Finite ℤ (Additive V.ValueGroupˣ)
  · exact hfg k K hK htr V hV ((surjective_algebraMap_residueField_iff V).mpr h0) hfin hr
  · exact hnfg k K hK htr V hV h0 hr hfin

/-- **The complete case and the kernel K3 give the cell `(r, s)` over an algebraically closed field.** The valuation is in the complete case or it is not. -/
theorem localUniformizationCellAlgClosed_of_completeCase
    (hc : LocalUniformizationCompleteCase.{u} p)
    (hn : LocalUniformizationNotCompleteCell.{u} p r s) :
    LocalUniformizationCellAlgClosed.{u} p r s := by
  intro k K _ _ _ _ _ hK htr V _ _ hV h0 hr
  by_cases hcc : IsCompleteCase k V
  · exact hc k K hK V hcc
  · exact hn k K hK htr V hV h0 hr hcc

/-- **The complete case gives the Abhyankar cell `(n, 0)` over an algebraically closed field.** A valuation of the cell `(n, 0)` is an Abhyankar valuation (`Singularity.isAbhyankarValuation_iff_of_cell`), so it is in the complete case with the subfield `K` (`Singularity.isCompleteCase_of_isAbhyankarValuation`). The theorem does not prove the cited complete case. -/
theorem localUniformizationCellAlgClosed_abhyankar_of_completeCase
    (hc : LocalUniformizationCompleteCase.{u} p) : LocalUniformizationCellAlgClosed.{u} p n 0 := by
  intro k K _ _ _ _ _ hK htr V _ _ _ h0 hr
  exact hc k K hK V (isCompleteCase_of_isAbhyankarValuation V
    ((isAbhyankarValuation_iff_of_cell htr V h0 hr).mpr rfl))

/-- **The theorem of Knaf and Kuhlmann gives the Abhyankar cell `(n, 0)` over an algebraically closed field.** The residue field of a valuation of the cell is algebraic over `k`. The field `k` is perfect, so the residue field is separable over `k` and it is separably generated. The theorem does not prove `localUniformization_abhyankar`. -/
theorem localUniformizationCellAlgClosed_abhyankar_of_localUniformization_abhyankar
    (h : localUniformization_abhyankar.{u}) : LocalUniformizationCellAlgClosed.{u} p n 0 := by
  intro k K _ _ _ _ _ hK htr V _ _ _ h0 hr
  have : Algebra.IsAlgebraic k (ResidueField V) := (residueTrdeg_eq_zero_iff V).mp h0
  have : Algebra.IsSeparable k (ResidueField V) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact h k K hK V ((isAbhyankarValuation_iff_of_cell htr V h0 hr).mpr rfl) inferInstance

/-- **The theorem of Cutkosky gives the theorem of Knaf and Kuhlmann.** The statement `Singularity.LocalUniformizationAbhyankarInseparable` is `localUniformization_abhyankar` without the condition on the residue field. -/
theorem localUniformization_abhyankar_of_abhyankarInseparable
    (h : LocalUniformizationAbhyankarInseparable.{u}) : localUniformization_abhyankar.{u} :=
  fun k K _ _ _ hK V _ _ hA _ => h k K hK V hA

/-- **The theorem of Cutkosky gives the Abhyankar cell `(n, 0)` over each field of characteristic `p`.** A valuation of the cell `(n, 0)` is an Abhyankar valuation (`Singularity.isAbhyankarValuation_iff_of_cell`). The theorem does not prove the cited statement. -/
theorem localUniformizationAbhyankarCell_of_abhyankarInseparable
    (h : LocalUniformizationAbhyankarInseparable.{u}) :
    LocalUniformizationAbhyankarCell.{u} p n := by
  intro k K _ _ _ _ hK htr V _ _ _ h0 hr
  exact h k K hK V ((isAbhyankarValuation_iff_of_cell htr V h0 hr).mpr rfl)

end Relations

section Main

variable {p n : ℕ}

/-- **Local uniformization in transcendence degree `n` over the algebraically closed fields, from the cells, with named hypotheses.** Assume these statements.

* (a) `hred`: the reduction to rank 1 over each algebraically closed field `k` of characteristic `p` in transcendence degree `n` (`Singularity.RankOneReductionOverField`, cited from [NS14]). `Singularity.T6Proof.rankOneReductionOverField_of_lt` proves it from `hlow`, and `Singularity.T6Proof.localUniformizationAlgClosedInDim_of_lt_of_cells` is this theorem without `hred`.
* (b) `hlow`: local uniformization in each transcendence degree `m < n` over all fields of characteristic `p`. The proved reduction to an algebraic residue field (`Singularity.hasLocalUniformization_of_residueTrdeg_ne_zero`) uses it.
* (c) `hcell`: each cell `(r, s)` with `r + s = n` and `1 ≤ r` over the algebraically closed fields of characteristic `p`.

Then local uniformization holds in transcendence degree `n` over the algebraically closed fields of characteristic `p`. The theorem proves only the case split. -/
theorem localUniformizationAlgClosedInDim_of_cells
    (hred : ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p], RankOneReductionOverField.{u} k n)
    (hlow : ∀ m < n, LocalUniformizationInDim.{u} p m)
    (hcell : ∀ r s : ℕ, r + s = n → 1 ≤ r → LocalUniformizationCellAlgClosed.{u} p r s) :
    LocalUniformizationAlgClosedInDim.{u} p n := by
  intro k K _ _ _ _ _ hK htr V _ _
  refine hred k (fun K' _ _ hK' hle V' _ _ hV' => ?_) K hK htr V
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 (hle.trans_lt Cardinal.natCast_lt_aleph0)
  have hmn : m ≤ n := by
    rw [hm] at hle
    exact_mod_cast hle
  rcases hmn.lt_or_eq with hmn | rfl
  · exact hlow m hmn k K' hK' hm V'
  by_cases h0 : residueTrdeg k V' = 0
  · obtain ⟨r, hr1, hrm, hr⟩ := exists_rationalRank_eq_of_ringKrullDim_eq_one hm V' hV'
    refine hcell r (m - r) (Nat.add_sub_cancel' hrm) hr1 k K' hK' ?_ V' hV' h0 hr
    rw [Nat.add_sub_cancel' hrm]
    exact hm
  · exact hasLocalUniformization_of_residueTrdeg_ne_zero hlow hK' hm V' h0

/-- **The table gives the four cells of dimension 4 over an algebraically closed field.** Let `p` be prime, and assume Target T1 in dimension 4. Then the table gives each cell `(r, s)` with `r + s = 4` and `1 ≤ r`: the cell `(4, 0)` from the complete case, the cell `(3, 1)` from Target T1 and K2, and the cells `(2, 2)` and `(1, 3)` from the complete case and K3. -/
theorem localUniformizationCellAlgClosed_four_of_cellTable (h : T6CellTableFour.{u})
    (hp : p.Prime) (hT1 : LocalUniformizationDefectOneFinitelyGeneratedFour.{u} p) :
    ∀ r s : ℕ, r + s = 4 → 1 ≤ r → LocalUniformizationCellAlgClosed.{u} p r s := by
  intro r s hrs hr
  obtain rfl : s = 4 - r := by omega
  have hr4 : r ≤ 4 := by omega
  interval_cases r
  · exact localUniformizationCellAlgClosed_of_completeCase (h.complete p hp)
      (h.k3 p hp 1 3 rfl (by norm_num))
  · exact localUniformizationCellAlgClosed_of_completeCase (h.complete p hp)
      (h.k3 p hp 2 2 rfl le_rfl)
  · exact localUniformizationCellAlgClosed_defectOne hT1 (h.k2 p hp)
  · exact localUniformizationCellAlgClosed_abhyankar_of_completeCase (h.complete p hp)

/-- **Local uniformization in dimension 4 over the algebraically closed fields, from the table and two named arrows.** Assume the table `Singularity.T6CellTableFour`. Assume also, for each prime `p`, these statements.

* `hred`: arrow (a), the reduction to rank 1 in transcendence degree 4 over each algebraically closed field of characteristic `p` (`Singularity.RankOneReductionOverField`). Box A7 of #687 proves it from the fields `two` and `three` of the table (`Singularity.T6Proof.rankOneReductionOverField_four`).
* `hT1`: Target T1 in dimension 4 (`Singularity.LocalUniformizationDefectOneFinitelyGeneratedFour`). It is proved in `Singularity/Valuation/T1Proof.lean`. `Singularity.T6Proof.localUniformizationAlgClosedFour_of_cellTable` is this theorem without `hred` and `hT1`.

Then local uniformization holds in transcendence degree 4 over the algebraically closed fields of each characteristic `p`. The table has the open field K3, so this theorem does not prove local uniformization in dimension 4. The field K2 is proved in Lean in `Singularity/Valuation/T3KernelTwo.lean`. -/
theorem localUniformizationAlgClosedFour_of_cellTable_of_arrows (h : T6CellTableFour.{u})
    (hred : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p],
      RankOneReductionOverField.{u} k 4)
    (hT1 : ∀ p : ℕ, p.Prime → LocalUniformizationDefectOneFinitelyGeneratedFour.{u} p) :
    ∀ p : ℕ, p.Prime → LocalUniformizationAlgClosedInDim.{u} p 4 := fun p hp =>
  localUniformizationAlgClosedInDim_of_cells (hred p hp)
    (localUniformizationInDim_lt_four p hp h.two h.three)
    (localUniformizationCellAlgClosed_four_of_cellTable h hp (hT1 p hp))

/-- **`LocalUniformizationFour` from the table, two named arrows and the ground field.** This is `Singularity.localUniformizationAlgClosedFour_of_cellTable_of_arrows` with the open statement `Singularity.LocalUniformizationOfAlgClosedFour` for the ground field. The table and the ground field statement have open parts, so this theorem does not prove local uniformization in dimension 4. -/
theorem localUniformizationFour_of_cellTable_of_arrows (h : T6CellTableFour.{u})
    (hred : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p],
      RankOneReductionOverField.{u} k 4)
    (hT1 : ∀ p : ℕ, p.Prime → LocalUniformizationDefectOneFinitelyGeneratedFour.{u} p)
    (hground : LocalUniformizationOfAlgClosedFour.{u}) : LocalUniformizationFour.{u} :=
  fun p hp => hground p hp (localUniformizationAlgClosedFour_of_cellTable_of_arrows h hred hT1 p hp)

end Main

end Singularity
