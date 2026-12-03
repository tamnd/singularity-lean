/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2Proof
import Singularity.Valuation.T3Assembly
import Singularity.Valuation.T6Statements

/-!
# The cell `(r, 1)` of Target T0 over an algebraically closed field

This file is Level 2 of the Lean work on Target T0 (milestone S17, issue #702), boxes B3 and B4. Target T0 is resolution of singularities in characteristic `p` and dimension 4 (`Singularity.ResolutionDimFourCharP`). T0 with no hypothesis is the open problem `Res(p, 4)`. This file does not prove it.

Let `p` be a prime and let `k` be an algebraically closed field of characteristic `p`. The cell `(r, 1)` over `k` (`Singularity.LocalUniformizationCellAlgClosed p r 1`) splits by the value group (Volume 9, Proposition 14.4.4 of the handbook). The part with a finitely generated value group is Target T1, proved on main for each `r` (box B3). The other part is kernel K2 (`Singularity.LocalUniformizationDefectOneNotFinitelyGenerated p r`, box B4). Kernel K2 splits again by the rank of `Γ/pΓ`. The tame part is Target T2, proved on main for each `r`. The wild part is Target T3 (`Singularity.LocalUniformizationWildCorankOne p r`), and it is open for `r = 3`. A wild value group is not finitely generated, so Target T3 is a part of kernel K2.

## Main results

* `hasLocalUniformization_of_finite`: a valuation of the cell `(r, 1)` over `k` with a finitely generated value group has local uniformization. This is Target T1 (box B3), with no hypothesis.
* `localUniformizationCellAlgClosed_defectOne_of_notFinitelyGenerated`: kernel K2 gives the cell `(r, 1)` over the algebraically closed fields (box B4).
* `localUniformizationCellAlgClosed_defectOne_iff`: the cell `(r, 1)` over the algebraically closed fields holds if and only if kernel K2 holds.
* `localUniformizationWildCorankOne_of_notFinitelyGenerated`: kernel K2 gives Target T3, because a wild value group is not finitely generated.
* `localUniformizationCellAlgClosed_defectOne_of_wild`: Target T3 gives the cell `(r, 1)` over the algebraically closed fields, with Target T2 for the tame part.
* `localUniformizationCellAlgClosed_defectOne_iff_wild`, `localUniformizationDefectOneNotFinitelyGenerated_iff_wild`: the cell `(r, 1)` over the algebraically closed fields, kernel K2 and Target T3 are the same statement.

## The proof

Let `V` be a valuation of the cell `(r, 1)` over `k`. The residue field of `V` is algebraic over `k`, so it is `k` (`Singularity.surjective_algebraMap_residueField_iff`). If the value group is finitely generated, then `V` is a valuation of Target T1, and `Singularity.T1Proof.localUniformizationDefectOneFinitelyGenerated_holds` applies. If not, kernel K2 applies. For the second split, if `r` elements of the value group are independent modulo `p`, then `V` is a valuation of Target T2, and `Singularity.T2Proof.localUniformizationTameCorankOne_holds` applies. If not, Target T3 applies. A finitely generated value group of rational rank `r` is `ℤ ^ r`, and it has `r` elements that are independent modulo `p` (`Singularity.T3Assembly.not_finite_of_wild`). So a valuation of Target T3 is a valuation of kernel K2.

## What is not proved

This file does not prove kernel K2 or Target T3. They are open for `r = 3` and `p` prime. The file proves only the splits and uses the proved Targets T1 and T2. The ground field is not treated here: the statements of this file are over the algebraically closed fields. The change to each field of characteristic `p` is kernel G (`Singularity/Valuation/T0GroundField.lean`).

## References

* Volume 9, Section 2.7 and Section 14.4 of the handbook (Theorem 14.4.2 and Proposition 14.4.4).
-/

universe u

namespace Singularity.T0DefectOne

variable {p r : ℕ}

/-- **The finitely generated part of the cell `(r, 1)`** (box B3 of #702, Volume 9, Theorem 14.4.2 of the handbook). Let `p` be a prime, let `k` be an algebraically closed field of characteristic `p`, and let `K/k` be a function field with `trdeg_k K = r + 1`. Let `V` be a valuation of `K/k` of rank 1, with a residue field that is algebraic over `k`, rational rank `r` and a finitely generated value group. Then `V` has local uniformization. This is Target T1 (`Singularity.T1Proof.localUniformizationDefectOneFinitelyGenerated_holds`), with no other hypothesis. -/
theorem hasLocalUniformization_of_finite (hp : p.Prime) {k K : Type u} [Field k] [IsAlgClosed k]
    [CharP k p] [Field K] [Algebra k K] (hK : IsFunctionField k K)
    (htr : Algebra.trdeg k K = (r + 1 : ℕ)) (V : ValuationSubring K) [Algebra k V]
    [IsScalarTower k V K] (hV : ringKrullDim V = 1) (h0 : residueTrdeg k V = 0)
    (hr : rationalRank V = r) (hfin : Module.Finite ℤ (Additive V.ValueGroupˣ)) :
    HasLocalUniformization k V :=
  haveI : Fact p.Prime := ⟨hp⟩
  T1Proof.localUniformizationDefectOneFinitelyGenerated_holds p r k K hK htr V hV
    ((surjective_algebraMap_residueField_iff V).mpr h0) hfin hr

/-- **Kernel K2 gives the cell `(r, 1)` over the algebraically closed fields** (box B4 of #702). Let `p` be a prime. The value group of a valuation of the cell is finitely generated or it is not. In the first case Target T1 applies (`hasLocalUniformization_of_finite`), and in the second case kernel K2 applies. -/
theorem localUniformizationCellAlgClosed_defectOne_of_notFinitelyGenerated (hp : p.Prime)
    (h : LocalUniformizationDefectOneNotFinitelyGenerated.{u} p r) :
    LocalUniformizationCellAlgClosed.{u} p r 1 :=
  haveI : Fact p.Prime := ⟨hp⟩
  localUniformizationCellAlgClosed_defectOne
    (T1Proof.localUniformizationDefectOneFinitelyGenerated_holds p r) h

/-- **The cell `(r, 1)` over the algebraically closed fields is kernel K2** (Volume 9, Proposition 14.4.4 of the handbook). For a prime `p`, the cell holds if and only if kernel K2 holds. The direction from the cell to K2 is a restriction, and the other direction is `localUniformizationCellAlgClosed_defectOne_of_notFinitelyGenerated`. -/
theorem localUniformizationCellAlgClosed_defectOne_iff (hp : p.Prime) :
    LocalUniformizationCellAlgClosed.{u} p r 1 ↔
      LocalUniformizationDefectOneNotFinitelyGenerated.{u} p r :=
  ⟨LocalUniformizationDefectOneNotFinitelyGenerated.of_cellAlgClosed,
    localUniformizationCellAlgClosed_defectOne_of_notFinitelyGenerated hp⟩

/-- **The cell `(r, 1)` over the algebraically closed fields gives Target T3.** A valuation of Target T3 has residue field `k`, so its residue field is algebraic over `k` (`Singularity.residueTrdeg_eq_zero_of_surjective`), and it lies in the cell `(r, 1)`. -/
theorem localUniformizationWildCorankOne_of_cellAlgClosed
    (h : LocalUniformizationCellAlgClosed.{u} p r 1) :
    LocalUniformizationWildCorankOne.{u} p r := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hr _
  exact h k K hK htr V hV (residueTrdeg_eq_zero_of_surjective V hres) hr

/-- **Kernel K2 gives Target T3.** A valuation of Target T3 has no `r` elements of the value group that are independent modulo `p`, so its value group is not finitely generated (`Singularity.T3Assembly.not_finite_of_wild`). Its residue field is `k`, so it is algebraic over `k`. So it is a valuation of kernel K2. Thus Target T3 is a part of kernel K2. -/
theorem localUniformizationWildCorankOne_of_notFinitelyGenerated
    (h : LocalUniformizationDefectOneNotFinitelyGenerated.{u} p r) :
    LocalUniformizationWildCorankOne.{u} p r := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hr hw
  exact h k K hK htr V hV (residueTrdeg_eq_zero_of_surjective V hres) hr
    (T3Assembly.not_finite_of_wild V hr hw)

/-- **Target T3 gives the cell `(r, 1)` over the algebraically closed fields.** Let `p` be a prime. The residue field of a valuation of the cell is `k` (`Singularity.surjective_algebraMap_residueField_iff`). If `r` elements of the value group are independent modulo `p`, then Target T2 applies (`Singularity.T2Proof.localUniformizationTameCorankOne_holds`). If not, Target T3 applies. -/
theorem localUniformizationCellAlgClosed_defectOne_of_wild (hp : p.Prime)
    (h : LocalUniformizationWildCorankOne.{u} p r) :
    LocalUniformizationCellAlgClosed.{u} p r 1 := by
  have : Fact p.Prime := ⟨hp⟩
  intro k K _ _ _ _ _ hK htr V _ _ hV h0 hr
  exact localUniformization_of_tame_of_wild (T2Proof.localUniformizationTameCorankOne_holds p r) h
    k K hK htr V hV ((surjective_algebraMap_residueField_iff V).mpr h0) hr

/-- **The cell `(r, 1)` over the algebraically closed fields is Target T3.** For a prime `p`, the cell holds if and only if Target T3 holds. -/
theorem localUniformizationCellAlgClosed_defectOne_iff_wild (hp : p.Prime) :
    LocalUniformizationCellAlgClosed.{u} p r 1 ↔ LocalUniformizationWildCorankOne.{u} p r :=
  ⟨localUniformizationWildCorankOne_of_cellAlgClosed,
    localUniformizationCellAlgClosed_defectOne_of_wild hp⟩

/-- **Kernel K2 is Target T3.** For a prime `p`, kernel K2 holds if and only if Target T3 holds. The tame part of kernel K2 is Target T2, and it is proved. So the open part of kernel K2 is Target T3. -/
theorem localUniformizationDefectOneNotFinitelyGenerated_iff_wild (hp : p.Prime) :
    LocalUniformizationDefectOneNotFinitelyGenerated.{u} p r ↔
      LocalUniformizationWildCorankOne.{u} p r :=
  (localUniformizationCellAlgClosed_defectOne_iff hp).symm.trans
    (localUniformizationCellAlgClosed_defectOne_iff_wild hp)

end Singularity.T0DefectOne
