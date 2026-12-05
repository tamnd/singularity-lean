/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1Proof
import Singularity.Valuation.T2Proof
import Singularity.Valuation.T3Assembly
import Singularity.Valuation.T6Statements
import Singularity.Valuation.TameCorankOne

/-!
# The cell (3, 1) of Target T6

This file is Level 6 of Target T6 of the milestone S15 (issue #687). It serves boxes B9 and A6. Over an algebraically closed field, the cell `(r, 1)` with a finitely generated value group is the statement of Target T1, and Target T1 is proved (`Singularity.T1Proof.localUniformizationDefectOneFinitelyGenerated_holds`, #667). So the finitely generated part of the cell `(3, 1)` holds with no hypothesis. So the hypothesis `hT1` of the main theorems of `Singularity/Valuation/T6Statements.lean` is proved. The main theorems without `hT1` and without `hred` are in `Singularity/Valuation/T6Proof.lean` (box A7). It also proves that Target T2 (the tame part) and Target T3 (the wild part) give the kernel K2. Target T2 is proved (`Singularity.T2Proof.localUniformizationTameCorankOne_holds`, #580), so Target T3 alone gives K2 and the cell `(r, 1)`.

Local uniformization in characteristic `p` and dimension 4 is open. This file does not prove it. Target T3 is proved in Lean (`Singularity.T3Main.localUniformizationWildCorankOne_holds`), so the kernel K2 is proved in Lean (`Singularity.T3KernelTwo.localUniformizationDefectOneNotFinitelyGenerated_holds`). This is a result of this project, and no reader outside the project has checked it.

## Main results

* `Singularity.T6DefectOneCell.hasLocalUniformization_defectOne_of_finite`: for a prime `p`, the part of the cell `(r, 1)` with a finitely generated value group holds over an algebraically closed field, with no hypothesis (box A6).
* `Singularity.T6DefectOneCell.localUniformizationDefectOneFinitelyGeneratedFour_holds`: for each prime `p`, Target T1 in dimension 4. This is the hypothesis `hT1` of the main theorems of `Singularity/Valuation/T6Statements.lean` (box A6).
* `Singularity.T6DefectOneCell.localUniformizationCellAlgClosed_defectOne_of_notFinitelyGenerated`: for a prime `p`, the kernel K2 alone gives the cell `(r, 1)` over an algebraically closed field (box B9).
* `Singularity.T6DefectOneCell.localUniformizationDefectOneNotFinitelyGenerated_of_tame_of_wild`: Target T2 and Target T3 give the kernel K2 (box B9).
* `Singularity.T6DefectOneCell.localUniformizationDefectOneNotFinitelyGenerated_of_wild` and `Singularity.T6DefectOneCell.localUniformizationCellAlgClosed_defectOne_of_wild`: for a prime `p`, Target T3 alone gives K2 and the cell `(r, 1)` (box B9).
* `Singularity.T6DefectOneCell.localUniformizationCellAlgClosed_defectOne_of_t3Hypotheses`: for a prime `p`, the four named hypotheses `Singularity.T3Assembly.T3Hypotheses p r` give the cell `(r, 1)`.

## The proof

1. **Target T1.** `Singularity.T1Proof.localUniformizationDefectOneFinitelyGenerated_holds` proves `LocalUniformizationDefectOneFinitelyGenerated p r` for a prime `p` and each `r`. The case `r = 3` is `LocalUniformizationDefectOneFinitelyGeneratedFour p`. Over an algebraically closed field `k`, a residue field that is algebraic over `k` is `k` (`Singularity.surjective_algebraMap_residueField_iff`). So a valuation of the cell `(r, 1)` with a finitely generated value group is a valuation of Target T1.
2. **The cell `(r, 1)`.** The value group is finitely generated or it is not (`Singularity.localUniformizationCellAlgClosed_defectOne`). In the first case Target T1 applies. In the second case the kernel K2 applies.
3. **The kernel K2.** Let `V` be a valuation of K2. By step 1, the residue field of `V` is `k`. Then `V` is a valuation of the class of Targets T2 and T3, and `Singularity.localUniformization_of_tame_of_wild` applies. It splits on the condition `dim_{F_p} Γ/pΓ = r` of Target T2. Target T2 is `Singularity.T2Proof.localUniformizationTameCorankOne_holds`. The proof does not use that the value group is not finitely generated. A finitely generated value group is `ℤ ^ r` (`Singularity.nonempty_valueGroup_linearEquiv_fin`), so it satisfies the condition of Target T2. Thus the wild case of Target T3 has a value group that is not finitely generated, and K2 is the same as Target T3 for these valuations.
4. **Target T3 from its hypotheses.** `Singularity.T3Assembly.localUniformizationWildCorankOne_of_hypotheses` gives Target T3 from `T3Hypotheses p r`.

## What is not proved

* The kernel K3 is an open field of the table, and the ground field statement is open. So local uniformization in dimension 4 is not proved. The field `k2` of the table is proved in Lean (`Singularity.T3KernelTwo.t6CellTableFour_of_kernelThree`).
* This file does not prove Target T3. Target T3 is a hypothesis of the reduction of K2. It is proved in Lean in `Singularity/Valuation/T3Main.lean` (#673), and `Singularity/Valuation/T3KernelTwo.lean` proves K2 from it. This is a result of this project, and no reader outside the project has checked it.

## References

* Volume 9, Chapter 13, Section 13.9 of the handbook: the cell `(3, 1)`.
* Volume 9, Section 2.7 of the handbook: the table of the cells, Conjecture 2.7.11 (the kernel K2).
* Volume 9, Part 4 of the handbook (Sections 4.2 to 4.8): the proof of Target T1.
-/

universe u

namespace Singularity

namespace T6DefectOneCell

variable {p r : ℕ}

/-- **The finitely generated part of the cell `(r, 1)` over an algebraically closed field** (box A6 of #687). Let `p` be prime, and let `k` be an algebraically closed field of characteristic `p`. Let `K` be a function field over `k` of transcendence degree `r + 1`, and let `V` be a valuation of `K/k` of rank 1, with residue transcendence degree 0, rational rank `r` and a finitely generated value group. Then `V` has local uniformization. The residue field of `V` is `k` (`Singularity.surjective_algebraMap_residueField_iff`), so this is Target T1 (`Singularity.T1Proof.localUniformizationDefectOneFinitelyGenerated_holds`). -/
theorem hasLocalUniformization_defectOne_of_finite (hp : p.Prime) :
    ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
      IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
        ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
          ringKrullDim V = 1 → residueTrdeg k V = 0 → rationalRank V = r →
            Module.Finite ℤ (Additive V.ValueGroupˣ) → HasLocalUniformization k V := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro k K _ _ _ _ _ hK htr V _ _ hV h0 hr hfin
  exact T1Proof.localUniformizationDefectOneFinitelyGenerated_holds p r k K hK htr V hV
    ((surjective_algebraMap_residueField_iff V).mpr h0) hfin hr

/-- **Target T1 in dimension 4 for each prime** (box A6 of #687). For each prime `p`, `LocalUniformizationDefectOneFinitelyGeneratedFour p` holds. This is the hypothesis `hT1` of `Singularity.localUniformizationAlgClosedFour_of_cellTable_of_arrows`. The proof is `Singularity.T1Proof.localUniformizationDefectOneFinitelyGeneratedFour_holds`. -/
theorem localUniformizationDefectOneFinitelyGeneratedFour_holds :
    ∀ p : ℕ, p.Prime → LocalUniformizationDefectOneFinitelyGeneratedFour.{u} p := fun p hp =>
  haveI : Fact p.Prime := ⟨hp⟩
  T1Proof.localUniformizationDefectOneFinitelyGeneratedFour_holds p

/-- **The kernel K2 gives the cell `(r, 1)` over an algebraically closed field** (box B9 of #687). Let `p` be prime. The part of the cell with a finitely generated value group is Target T1, and it is proved (`Singularity.T1Proof.localUniformizationDefectOneFinitelyGenerated_holds`). So K2 is the only other part of the cell. The theorem does not prove K2. K2 is proved in Lean (`Singularity.T3KernelTwo.localUniformizationDefectOneNotFinitelyGenerated_holds`), and the cell is `Singularity.T3KernelTwo.localUniformizationCellAlgClosed_defectOne_holds`. -/
theorem localUniformizationCellAlgClosed_defectOne_of_notFinitelyGenerated (hp : p.Prime)
    (h : LocalUniformizationDefectOneNotFinitelyGenerated.{u} p r) :
    LocalUniformizationCellAlgClosed.{u} p r 1 :=
  haveI : Fact p.Prime := ⟨hp⟩
  localUniformizationCellAlgClosed_defectOne
    (T1Proof.localUniformizationDefectOneFinitelyGenerated_holds p r) h

/-- **Target T2 and Target T3 give the kernel K2** (box B9 of #687). Over an algebraically closed field `k`, a residue field that is algebraic over `k` is `k` (`Singularity.surjective_algebraMap_residueField_iff`). So a valuation of K2 is in the class of Targets T2 and T3, and `Singularity.localUniformization_of_tame_of_wild` gives local uniformization. Target T2 is proved (`Singularity.T2Proof.localUniformizationTameCorankOne_holds`), and `localUniformizationDefectOneNotFinitelyGenerated_of_wild` uses it. The theorem does not prove Target T3. Target T3 is proved in Lean (`Singularity.T3Main.localUniformizationWildCorankOne_holds`). -/
theorem localUniformizationDefectOneNotFinitelyGenerated_of_tame_of_wild
    (hT : LocalUniformizationTameCorankOne.{u} p r)
    (hW : LocalUniformizationWildCorankOne.{u} p r) :
    LocalUniformizationDefectOneNotFinitelyGenerated.{u} p r := by
  intro k K _ _ _ _ _ hK htr V _ _ hV h0 hr _
  exact localUniformization_of_tame_of_wild hT hW k K hK htr V hV
    ((surjective_algebraMap_residueField_iff V).mpr h0) hr

/-- **Target T3 gives the kernel K2** (box B9 of #687). Let `p` be prime. Target T2 is proved (`Singularity.T2Proof.localUniformizationTameCorankOne_holds`), so `localUniformizationDefectOneNotFinitelyGenerated_of_tame_of_wild` needs only Target T3. The theorem does not prove Target T3. Target T3 is proved in Lean (`Singularity.T3Main.localUniformizationWildCorankOne_holds`), and `Singularity.T3KernelTwo.localUniformizationDefectOneNotFinitelyGenerated_holds` applies this theorem to it. -/
theorem localUniformizationDefectOneNotFinitelyGenerated_of_wild (hp : p.Prime)
    (hW : LocalUniformizationWildCorankOne.{u} p r) :
    LocalUniformizationDefectOneNotFinitelyGenerated.{u} p r :=
  haveI : Fact p.Prime := ⟨hp⟩
  localUniformizationDefectOneNotFinitelyGenerated_of_tame_of_wild
    (T2Proof.localUniformizationTameCorankOne_holds p r) hW

/-- **Target T3 gives the cell `(r, 1)` over an algebraically closed field** (box B9 of #687). Let `p` be prime. Target T1 and Target T2 are proved, so Target T3 is the only input of the cell. The theorem does not prove Target T3. Target T3 is proved in Lean, and the cell is `Singularity.T3KernelTwo.localUniformizationCellAlgClosed_defectOne_holds`. -/
theorem localUniformizationCellAlgClosed_defectOne_of_wild (hp : p.Prime)
    (hW : LocalUniformizationWildCorankOne.{u} p r) :
    LocalUniformizationCellAlgClosed.{u} p r 1 :=
  localUniformizationCellAlgClosed_defectOne_of_notFinitelyGenerated hp
    (localUniformizationDefectOneNotFinitelyGenerated_of_wild hp hW)

/-- **The hypotheses of Target T3 give the cell `(r, 1)` over an algebraically closed field.** Let `p` be prime. The four named hypotheses `Singularity.T3Assembly.T3Hypotheses p r` give Target T3 (`Singularity.T3Assembly.localUniformizationWildCorankOne_of_hypotheses`), and Target T3 gives the cell. The theorem does not prove the hypotheses. They are proved in Lean (`Singularity.T3Main.t3Hypotheses_holds`). -/
theorem localUniformizationCellAlgClosed_defectOne_of_t3Hypotheses (hp : p.Prime)
    (h : T3Assembly.T3Hypotheses.{u} p r) : LocalUniformizationCellAlgClosed.{u} p r 1 :=
  localUniformizationCellAlgClosed_defectOne_of_wild hp
    (T3Assembly.localUniformizationWildCorankOne_of_hypotheses h)

end T6DefectOneCell

end Singularity
