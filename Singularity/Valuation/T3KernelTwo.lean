/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3Main
import Singularity.Valuation.T6DefectOneCell
import Singularity.Valuation.T6Proof
import Singularity.Valuation.T7Proof
import Singularity.Valuation.T0DefectOne
import Singularity.Valuation.T0GroundField

/-!
# The kernel K2 from Target T3

This file serves issue #1087 and box B9 of Target T6 (milestone S15, issue #687). Target T3 is proved in Lean with no named hypothesis (`Singularity.T3Main.localUniformizationWildCorankOne_holds`, #673). Target T2 is proved in Lean for a prime `p` (`Singularity.T2Proof.localUniformizationTameCorankOne_holds`). So the kernel K2 of Volume 9, Conjecture 2.7.11 of the handbook (`Singularity.LocalUniformizationDefectOneNotFinitelyGenerated p r`) is proved in Lean for each prime `p` and each `r`. This is a result of this project, and no reader outside the project has checked it. The file proves K2 and the statements of Targets T6, T7 and T0 that use K2 as an input.

Local uniformization in characteristic `p` and dimension 4 is open. This file does not prove it. The kernel K3 and the ground field statement stay open.

## Main results

* `localUniformizationDefectOneNotFinitelyGenerated_holds`: the kernel K2 for each prime `p` and each `r`.
* `localUniformizationCellAlgClosed_defectOne_holds`: the cell `(r, 1)` over the algebraically closed fields of characteristic `p`, for each prime `p` and each `r`. This is also the cell `(r, 1)` of Target T0 (`Singularity/Valuation/T0DefectOne.lean`).
* `localUniformizationCellAlgClosed_three_one_holds`: the cell `(3, 1)` of Target T6.
* `t6CellTableFour_of_kernelThree`: the table `Singularity.T6CellTableFour` from its three cited fields and the kernel K3. The field `k2` is proved.
* `localUniformizationAlgClosedFour_of_kernelThree` and `localUniformizationFour_of_kernelThree`: the main theorems of `Singularity/Valuation/T6Proof.lean` with the cited theorems, K3 and the ground field statement as the only inputs.
* `localUniformizationPthRootStepCellFour_holds` and `regularCenterPthRootStepCellFour_holds`: Target T7 and T7`^rc` in the cell 4, for a prime `p` and each `n`.
* `t7Hypotheses_of_cellFive`, `t7RCHypotheses_of_cellFive`, `localUniformizationPthRootStep_of_cellFive`, `regularCenterPthRootStep_of_cellFive`, `localUniformizationPthRootStep_of_regularCenterCellFive` and `hasLocalUniformization_of_cellFive`: the main theorems of Target T7 with the cell 5 as the only open input.
* `t0KernelsFourSharp_of_kernels` and `resolutionDimFourCharP_of_kernels`: the sharp kernels of Target T0 without the field `k2`.

## The proof

1. `Singularity.T6DefectOneCell.localUniformizationDefectOneNotFinitelyGenerated_of_wild` gives K2 from Target T3 for a prime `p`. It uses Target T2 for the tame part. Target T3 is `Singularity.T3Main.localUniformizationWildCorankOne_holds`.
2. `Singularity.T6DefectOneCell.localUniformizationCellAlgClosed_defectOne_of_notFinitelyGenerated` gives the cell `(r, 1)` from K2. The part with a finitely generated value group is Target T1.
3. The theorems of Targets T6, T7 and T0 in the list above take K2 or Target T3 as a hypothesis. This file fills it.

The kernel K2 of Target T8 (`Singularity.T8FundamentalRoute.KernelTwoFour`, Volume 9, Conjecture 12.1.10) is a different statement. It asks for models with the condition (A^w). This file does not prove it.

## What is not proved

* Local uniformization in characteristic `p` and dimension 4 is open. The kernel K3 (Volume 9, Conjecture 2.7.12) and the ground field statement (Volume 9, Remark 3.43.13) stay open.
* Target T7 in the cell 5 is open for `n ≥ 4`.
* The kernel K2 of Target T8 and the patching statement of Target T0 stay open.
* The Lean proof of Target T3 follows Sections 7.12 to 7.14 of Volume 9 of the handbook. No reader outside the project has checked these sections.

## References

* Volume 9, Section 2.7 of the handbook: Conjecture 2.7.11 (the kernel K2) and Conjecture 2.7.12 (the kernel K3).
* Volume 9, Theorem 7.1.3 and Section 7.14 of the handbook: Target T3.
* Volume 9, Section 11.1 (Definition 11.1.4) and Chapter 13 (Sections 13.9 to 13.12) of the handbook.
-/

universe u

namespace Singularity

namespace T3KernelTwo

section KernelTwo

/-- **The kernel K2** (Volume 9, Conjecture 2.7.11 of the handbook, box B9 of #687). Let `p` be a prime. For each `r`, each valuation of rank 1, with residue transcendence degree 0, rational rank `r` and a value group that is not finitely generated, of a function field of transcendence degree `r + 1` over an algebraically closed field of characteristic `p`, has local uniformization. This is `Singularity.T6DefectOneCell.localUniformizationDefectOneNotFinitelyGenerated_of_wild` with Target T3 (`Singularity.T3Main.localUniformizationWildCorankOne_holds`). This is a result of this project, and no reader outside the project has checked it. -/
theorem localUniformizationDefectOneNotFinitelyGenerated_holds (p r : ℕ) (hp : p.Prime) :
    LocalUniformizationDefectOneNotFinitelyGenerated.{u} p r :=
  T6DefectOneCell.localUniformizationDefectOneNotFinitelyGenerated_of_wild hp
    (T3Main.localUniformizationWildCorankOne_holds p r)

/-- **The cell `(r, 1)` over an algebraically closed field** (Volume 9, Section 2.7 and Proposition 14.4.4 of the handbook, box B9 of #687 and boxes B3 and B4 of #702). Let `p` be a prime. For each `r`, `LocalUniformizationCellAlgClosed p r 1` holds. Target T1 gives the part with a finitely generated value group, and the kernel K2 (`localUniformizationDefectOneNotFinitelyGenerated_holds`) gives the other part. -/
theorem localUniformizationCellAlgClosed_defectOne_holds (p r : ℕ) (hp : p.Prime) :
    LocalUniformizationCellAlgClosed.{u} p r 1 :=
  T6DefectOneCell.localUniformizationCellAlgClosed_defectOne_of_notFinitelyGenerated hp
    (localUniformizationDefectOneNotFinitelyGenerated_holds p r hp)

/-- **The cell `(3, 1)` of Target T6** (Volume 9, Section 13.9 of the handbook, box B9 of #687). Let `p` be a prime. The cell `(3, 1)` over the algebraically closed fields of characteristic `p` has local uniformization. This is `Singularity.T6Proof.localUniformizationCellAlgClosed_three_one` with the kernel K2. -/
theorem localUniformizationCellAlgClosed_three_one_holds (p : ℕ) (hp : p.Prime) :
    LocalUniformizationCellAlgClosed.{u} p 3 1 :=
  T6Proof.localUniformizationCellAlgClosed_three_one hp
    (localUniformizationDefectOneNotFinitelyGenerated_holds p 3 hp)

end KernelTwo

section TargetSix

/-- **The table of Target T6 with the field `k2` proved** (Volume 9, Section 2.7 of the handbook). The cited fields `two`, `three` and `complete` and the open kernel K3 give the table `Singularity.T6CellTableFour`. The field `k2` is `localUniformizationDefectOneNotFinitelyGenerated_holds`. -/
theorem t6CellTableFour_of_kernelThree (htwo : LocalUniformizationTrdegTwo.{u})
    (hthree : localUniformization_three.{u})
    (hcomplete : ∀ p : ℕ, p.Prime → LocalUniformizationCompleteCase.{u} p)
    (hk3 : ∀ p : ℕ, p.Prime → ∀ r s : ℕ, r + s = 4 → r ≤ 2 →
      LocalUniformizationNotCompleteCell.{u} p r s) :
    T6CellTableFour.{u} where
  two := htwo
  three := hthree
  complete := hcomplete
  k2 p hp := localUniformizationDefectOneNotFinitelyGenerated_holds p 3 hp
  k3 := hk3

/-- **Target T6 over an algebraically closed field, from the cited theorems and K3** (Volume 9, Section 13.10 of the handbook). Assume the theorem of Lipman in transcendence degree 2, the theorem of Cossart and Piltant in transcendence degree 3 and the complete case [KK09, Theorem 1.5] (all cited), and the kernel K3 for the cells `(2, 2)` and `(1, 3)` (open). Then for each prime `p`, local uniformization holds in transcendence degree 4 over the algebraically closed fields of characteristic `p`. This is `Singularity.T6Proof.localUniformizationAlgClosedFour_of_cellTable` with the table of `t6CellTableFour_of_kernelThree`. K3 is open, so this theorem does not prove local uniformization in dimension 4. -/
theorem localUniformizationAlgClosedFour_of_kernelThree (htwo : LocalUniformizationTrdegTwo.{u})
    (hthree : localUniformization_three.{u})
    (hcomplete : ∀ p : ℕ, p.Prime → LocalUniformizationCompleteCase.{u} p)
    (hk3 : ∀ p : ℕ, p.Prime → ∀ r s : ℕ, r + s = 4 → r ≤ 2 →
      LocalUniformizationNotCompleteCell.{u} p r s) :
    ∀ p : ℕ, p.Prime → LocalUniformizationAlgClosedInDim.{u} p 4 :=
  T6Proof.localUniformizationAlgClosedFour_of_cellTable
    (t6CellTableFour_of_kernelThree htwo hthree hcomplete hk3)

/-- **Target T6 over all fields, from the cited theorems, K3 and the ground field** (Volume 9, Section 13.10 and Remark 3.43.13 of the handbook). The inputs of `localUniformizationAlgClosedFour_of_kernelThree` and the ground field statement `Singularity.LocalUniformizationOfAlgClosedFour` (open) give `LocalUniformizationFour`. This is `Singularity.T6Proof.localUniformizationFour_of_cellTable` with the table of `t6CellTableFour_of_kernelThree`. K3 and the ground field statement are open, so this theorem does not prove local uniformization in dimension 4. -/
theorem localUniformizationFour_of_kernelThree (htwo : LocalUniformizationTrdegTwo.{u})
    (hthree : localUniformization_three.{u})
    (hcomplete : ∀ p : ℕ, p.Prime → LocalUniformizationCompleteCase.{u} p)
    (hk3 : ∀ p : ℕ, p.Prime → ∀ r s : ℕ, r + s = 4 → r ≤ 2 →
      LocalUniformizationNotCompleteCell.{u} p r s)
    (hground : LocalUniformizationOfAlgClosedFour.{u}) : LocalUniformizationFour.{u} :=
  T6Proof.localUniformizationFour_of_cellTable
    (t6CellTableFour_of_kernelThree htwo hthree hcomplete hk3) hground

end TargetSix

section TargetSeven

variable {p n : ℕ}

/-- **Target T7 in the cell 4** (Volume 9, Definition 11.1.4 of the handbook, box C2 of #685). Let `p` be a prime. For each `n`, Target T7 holds in the cell 4. This is `Singularity.T7Assembly.localUniformizationPthRootStepCellFour_of_notFinitelyGenerated` with the kernel K2 for `r = n - 1`. -/
theorem localUniformizationPthRootStepCellFour_holds (p n : ℕ) [hp : Fact p.Prime] :
    LocalUniformizationPthRootStepCellFour.{u} p n :=
  T7Assembly.localUniformizationPthRootStepCellFour_of_notFinitelyGenerated
    (localUniformizationDefectOneNotFinitelyGenerated_holds p (n - 1) hp.out)

/-- **T7`^rc` in the cell 4** (Volume 9, Definitions 11.1.3 and 11.1.4 of the handbook, box C2 of #685). Let `p` be a prime. For each `n`, T7`^rc` holds in the cell 4. This is `Singularity.T7Proof.regularCenterPthRootStepCellFour_of_notFinitelyGenerated` with the kernel K2 for `r = n - 1`. -/
theorem regularCenterPthRootStepCellFour_holds (p n : ℕ) [hp : Fact p.Prime] :
    RegularCenterPthRootStepCellFour.{u} p n :=
  T7Proof.regularCenterPthRootStepCellFour_of_notFinitelyGenerated
    (localUniformizationDefectOneNotFinitelyGenerated_holds p (n - 1) hp.out)

/-- **`T7Hypotheses` without the cell 4.** Let `p` be a prime. The cited theorems of Lipman and of Cossart and Piltant and Target T7 in the cell 5 (open) give `Singularity.T7Hypotheses p n`. The field `cellFour` is `localUniformizationPthRootStepCellFour_holds`. -/
theorem t7Hypotheses_of_cellFive [Fact p.Prime] (htwo : LocalUniformizationTrdegTwo.{u})
    (hthree : localUniformization_three.{u}) (h5 : LocalUniformizationPthRootStepCellFive.{u} p n) :
    T7Hypotheses.{u} p n :=
  ⟨htwo, hthree, localUniformizationPthRootStepCellFour_holds p n, h5⟩

/-- **`T7RCHypotheses` without the cell 4.** Let `p` be a prime. The cited theorems of Lipman and of Cossart and Piltant and T7`^rc` in the cell 5 (open) give `Singularity.T7RCHypotheses p n`. The field `cellFour` is `regularCenterPthRootStepCellFour_holds`. -/
theorem t7RCHypotheses_of_cellFive [Fact p.Prime] (htwo : LocalUniformizationTrdegTwo.{u})
    (hthree : localUniformization_three.{u}) (h5 : RegularCenterPthRootStepCellFive.{u} p n) :
    T7RCHypotheses.{u} p n :=
  ⟨htwo, hthree, regularCenterPthRootStepCellFour_holds p n, h5⟩

/-- **Target T7 for `n ≥ 4` from the cell 5.** Let `p` be a prime and let `n ≥ 4`. Target T7 in the cell 5 (open) gives `Singularity.LocalUniformizationPthRootStep p n`. This is `Singularity.T7Assembly.localUniformizationPthRootStep_of_four_le` with the cell 4 proved. The theorem does not prove the cell 5. -/
theorem localUniformizationPthRootStep_of_cellFive [Fact p.Prime] (hn : 4 ≤ n)
    (h5 : LocalUniformizationPthRootStepCellFive.{u} p n) :
    LocalUniformizationPthRootStep.{u} p n :=
  T7Assembly.localUniformizationPthRootStep_of_four_le hn
    (localUniformizationPthRootStepCellFour_holds p n) h5

/-- **T7`^rc` for `n ≥ 4` from the cell 5.** Let `p` be a prime and let `n ≥ 4`. T7`^rc` in the cell 5 (open) gives `Singularity.RegularCenterPthRootStep p n`. This is `Singularity.T7Proof.regularCenterPthRootStep_of_four_le` with the cell 4 proved. The theorem does not prove the cell 5. -/
theorem regularCenterPthRootStep_of_cellFive [Fact p.Prime] (hn : 4 ≤ n)
    (h5 : RegularCenterPthRootStepCellFive.{u} p n) : RegularCenterPthRootStep.{u} p n :=
  T7Proof.regularCenterPthRootStep_of_four_le hn (regularCenterPthRootStepCellFour_holds p n) h5

/-- **Target T7 for `n ≥ 4` from the cell 5 of T7`^rc`** (Volume 9, Exercise 11.1.2 of the handbook). Let `p` be a prime and let `n ≥ 4`. T7`^rc` in the cell 5 (open) gives `Singularity.LocalUniformizationPthRootStep p n`. This is `Singularity.T7Proof.localUniformizationPthRootStep_of_four_le'` with the cell 4 proved. The theorem does not prove the cell 5. -/
theorem localUniformizationPthRootStep_of_regularCenterCellFive [Fact p.Prime] (hn : 4 ≤ n)
    (h5 : RegularCenterPthRootStepCellFive.{u} p n) : LocalUniformizationPthRootStep.{u} p n :=
  T7Proof.localUniformizationPthRootStep_of_four_le' hn (regularCenterPthRootStepCellFour_holds p n)
    h5

/-- **The end theorem of Target T7 for `n ≥ 4` from the cell 5** (Volume 9, Theorem 11.1.8, part 1, of the handbook, box A6 of #685). Let `p` be a prime, let `k` be an algebraically closed field of characteristic `p`, let `n ≥ 4`, and let `(F, V)` be in the class `C(n, k)`. Assume the theorem of Temkin (`Singularity.localUniformization_inseparable`, cited) and T7`^rc` in the cell 5 (`Singularity.RegularCenterPthRootStepCellFive p n`, open). Then `V` has local uniformization over `k`. This is `Singularity.T7Proof.hasLocalUniformization_of_four_le` with the cell 4 proved. -/
theorem hasLocalUniformization_of_cellFive [Fact p.Prime] {k F : Type u} [Field k] [IsAlgClosed k]
    [CharP k p] [Field F] [Algebra k F] {V : ValuationSubring F} [Algebra k V]
    [IsScalarTower k V F] (hn : 4 ≤ n) (htem : localUniformization_inseparable.{u})
    (h5 : RegularCenterPthRootStepCellFive.{u} p n) (hV : IsInT7Class k n V) :
    HasLocalUniformization k V :=
  T7Proof.hasLocalUniformization_of_four_le hn htem (regularCenterPthRootStepCellFour_holds p n)
    h5 hV

end TargetSeven

section TargetZero

open T0GroundField

/-- **The sharp kernels of Target T0 without the field `k2`** (issue #702, boxes B3 to B5). The cited theorems in transcendence degree 2 and 3, the cells `(2, 2)` and `(1, 3)` over the algebraically closed fields (kernel K3, open), the ground field statement (kernel G, open) and the patching statement (kernel P, open) give `Singularity.T0GroundField.T0KernelsFourSharp`. The field `k2` is Target T3 for `r = 3` (`Singularity.T3Main.localUniformizationWildCorankOne_holds`). -/
theorem t0KernelsFourSharp_of_kernels (htwo : LocalUniformizationTrdegTwo.{u})
    (hthree : localUniformization_three.{u})
    (h22 : ∀ p : ℕ, p.Prime → LocalUniformizationCellAlgClosed.{u} p 2 2)
    (h13 : ∀ p : ℕ, p.Prime → LocalUniformizationCellAlgClosed.{u} p 1 3)
    (hground : LocalUniformizationOfAlgClosedFour.{u})
    (hpatch : resolution_of_localUniformization_four.{u}) : T0KernelsFourSharp.{u} where
  twoDim := htwo
  threeDim := hthree
  k2 p _ := T3Main.localUniformizationWildCorankOne_holds p 3
  cell22 := h22
  cell13 := h13
  ground := hground
  patch := hpatch

/-- **Target T0 from the kernels K3, G and P** (issue #702). The inputs of `t0KernelsFourSharp_of_kernels` give `Singularity.ResolutionDimFourCharP`. This is `Singularity.T0GroundField.resolutionDimFourCharP_of_sharpKernels`. The kernels K3, G and P are open, so this theorem does not prove Target T0. -/
theorem resolutionDimFourCharP_of_kernels (htwo : LocalUniformizationTrdegTwo.{u})
    (hthree : localUniformization_three.{u})
    (h22 : ∀ p : ℕ, p.Prime → LocalUniformizationCellAlgClosed.{u} p 2 2)
    (h13 : ∀ p : ℕ, p.Prime → LocalUniformizationCellAlgClosed.{u} p 1 3)
    (hground : LocalUniformizationOfAlgClosedFour.{u})
    (hpatch : resolution_of_localUniformization_four.{u}) : ResolutionDimFourCharP.{u} :=
  resolutionDimFourCharP_of_sharpKernels
    (t0KernelsFourSharp_of_kernels htwo hthree h22 h13 hground hpatch)

end TargetZero

end T3KernelTwo

end Singularity
