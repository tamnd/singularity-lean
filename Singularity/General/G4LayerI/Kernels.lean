/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.Targets
import Singularity.Valuation.T0OpenInDim
import Singularity.Valuation.T3KernelTwo

/-!
# The kernels of Layer I in every dimension

This file states the kernels K2 and K3 of Layer I in each dimension `m` (Volume 9, Definition 14.7.1 of the handbook) and relates them to the target `Singularity.General.G4` and to the field `cell` of `Singularity.T0OpenInDim.T0OpenKernelsInDim`, the structure of the assembly in dimension `n`. Local uniformization in characteristic `p` and dimension `m ≥ 4` is open. This file does not prove it.

* Target: G4, G4.1.
* Handbook: Volume 10, Chapter 4; Volume 9, Definition 14.7.1, Theorem 14.11.10 and Lemma 14.11.2.
* Status: `kernelTwoInDim_holds` is proved (K2 in each dimension, a result of this project that no reader outside the project has checked). The kernel K3 is open for each prime `p` and each `m ≥ 4`.
* Source: notes 01 and 10 of the target tree, issue #1254, tracking issue #1235.

## The kernels

Let `p` be a prime and let `m` be a natural number. The cell `(r, s)` is the class of the valuations of rank 1 with residue transcendence degree 0 and rational rank `r` of a function field of transcendence degree `r + s` over an algebraically closed field of characteristic `p`.

* `KernelTwoInDim p m` is K2 in dimension `m`: the cell `(m - 1, 1)` for the valuations with a value group that is not finitely generated. It is `Singularity.LocalUniformizationDefectOneNotFinitelyGenerated p (m - 1)`.
* `KernelThreeInDim p m` is K3 in dimension `m`: the cells `(r, s)` with `r + s = m`, `1 ≤ r` and `2 ≤ s` for the valuations that are not in the complete case (`Singularity.IsCompleteCase`). The file `Singularity/General/G4LayerI/Parts.lean` splits it into the `2m - 5` open parts `Z(r, m - r)` with `2 ≤ r ≤ m - 2` and `N(r, m - r)` with `1 ≤ r ≤ m - 2`.
* `KernelThreeEveryDim` is K3 in each dimension `m ≥ 4` for each prime `p`.
* `CellsTwoLeInDim p m` is the cells `(r, s)` with `r + s = m`, `1 ≤ r` and `2 ≤ s`, with the complete part. The field `cell` of `T0OpenKernelsInDim p n` is `CellsTwoLeInDim p m` for each `m` with `4 ≤ m ≤ n` (`t0OpenKernelsInDim_iff`).

## Main results

* `kernelTwoInDim_holds`: K2 in each dimension for each prime `p`, from `Singularity.T3KernelTwo.localUniformizationDefectOneNotFinitelyGenerated_holds`.
* `t0OpenKernelsInDim_iff`: the structure `T0OpenKernelsInDim p n` is the conjunction of its fields, with the field `cell` written as `CellsTwoLeInDim p m` for `4 ≤ m ≤ n`. The proof is the identity.
* `KernelThreeInDim.of_cellsTwoLeInDim` and `kernelThreeInDim_iff_cellsTwoLeInDim`: the cells give K3, and with the complete case of Knaf and Kuhlmann ([KK09, Theorem 1.5], cited, `Singularity.LocalUniformizationCompleteCase`) K3 gives the cells.
* `kernelThreeEveryDim_of_G4`: G4 gives K3 in each dimension.
* `G4_iff_kernelThreeEveryDim`: given the cited theorems in transcendence degree 2 and 3, the complete case and G7, G4 holds if and only if K3 holds in each dimension `m ≥ 4`.

## What is not proved

K3 is open for each prime `p` and each `m ≥ 4`. The cited theorems (Lipman in transcendence degree 2, Cossart and Piltant in transcendence degree 3, [KK09, Theorem 1.5]) are hypotheses here, and G7 is open for `m ≥ 4`. So `G4_iff_kernelThreeEveryDim` does not prove G4.

## References

* Volume 9, Definition 14.7.1, Section 14.11 (Definition 14.11.1, Lemma 14.11.2, Proposition 14.11.5, Theorem 14.11.10) of the handbook.
* [KK09] H. Knaf and F.-V. Kuhlmann, *Every place admits local uniformization in a finite extension of the function field*, Adv. Math. 221 (2009), Theorem 1.5.
-/

universe u

namespace Singularity.General

open T0Statements T0OpenInDim

variable {p m n : ℕ}

section Statements

/-- **The kernel K2 in dimension `m`** (Volume 9, Definition 14.7.1, part 1 of the handbook): let `k` be an algebraically closed field of characteristic `p` and let `K/k` be a function field of transcendence degree `m`. Each valuation of `K/k` of rank 1, with residue transcendence degree 0, rational rank `m - 1` and a value group that is not finitely generated, has local uniformization. These are the tame part and the wild part of the cell `(m - 1, 1)`. This is `Singularity.LocalUniformizationDefectOneNotFinitelyGenerated p (m - 1)`. The subtraction is truncated, so for `m = 0` the statement is the cell `(0, 1)`. It is a definition of a proposition, not an axiom. `kernelTwoInDim_holds` proves it for each prime `p`. -/
def KernelTwoInDim (p m : ℕ) : Prop :=
  LocalUniformizationDefectOneNotFinitelyGenerated.{u} p (m - 1)

/-- **The kernel K3 in dimension `m`** (Volume 9, Definition 14.7.1, part 2 of the handbook): let `k` be an algebraically closed field of characteristic `p` and let `K/k` be a function field of transcendence degree `m`. Each valuation of `K/k` of rank 1, with residue transcendence degree 0 and rational rank `r` with `1 ≤ r ≤ m - 2`, that is not in the complete case (`Singularity.IsCompleteCase`), has local uniformization. Each cell `(r, s)` with `r + s = m`, `1 ≤ r` and `2 ≤ s` gives the statement `Singularity.LocalUniformizationNotCompleteCell p r s`. These are the `2m - 5` open parts of dimension `m` (Volume 9, Lemma 14.11.2, part 3; see `Singularity/General/G4LayerI/Parts.lean`). It is a definition of a proposition, not an axiom. It is open for each prime `p` and each `m ≥ 4`. -/
def KernelThreeInDim (p m : ℕ) : Prop :=
  ∀ r s : ℕ, r + s = m → 1 ≤ r → 2 ≤ s → LocalUniformizationNotCompleteCell.{u} p r s

/-- **The kernel K3 in every dimension**: for each prime `p` and each `m ≥ 4`, `KernelThreeInDim p m`. This is the open part of Layer I in every dimension. Given the cited theorems in transcendence degree 2 and 3, the complete case [KK09, Theorem 1.5] and G7, it is equivalent to `Singularity.General.G4` (`G4_iff_kernelThreeEveryDim`). It is a definition of a proposition, not an axiom. It is open. -/
def KernelThreeEveryDim : Prop :=
  ∀ p : ℕ, p.Prime → ∀ m, 4 ≤ m → KernelThreeInDim.{u} p m

/-- **The cells with `2 ≤ s` in dimension `m`**: each cell `(r, s)` with `r + s = m`, `1 ≤ r` and `2 ≤ s` over the algebraically closed fields of characteristic `p` (`Singularity.LocalUniformizationCellAlgClosed p r s`). This is the complete part with K3 in dimension `m`. The field `cell` of `Singularity.T0OpenInDim.T0OpenKernelsInDim p n` is this statement for each `m` with `4 ≤ m ≤ n` (`t0OpenKernelsInDim_iff`). It is a definition of a proposition, not an axiom. -/
def CellsTwoLeInDim (p m : ℕ) : Prop :=
  ∀ r s : ℕ, r + s = m → 1 ≤ r → 2 ≤ s → LocalUniformizationCellAlgClosed.{u} p r s

end Statements

section KernelTwo

/-- **The kernel K2 in each dimension** (Volume 9, Proposition 14.11.5 of the handbook). Let `p` be a prime. For each `m`, `KernelTwoInDim p m` holds. This is `Singularity.T3KernelTwo.localUniformizationDefectOneNotFinitelyGenerated_holds p (m - 1)`, from Targets T2 and T3. This is a result of this project, and no reader outside the project has checked it. -/
theorem kernelTwoInDim_holds (hp : p.Prime) (m : ℕ) : KernelTwoInDim.{u} p m :=
  T3KernelTwo.localUniformizationDefectOneNotFinitelyGenerated_holds p (m - 1) hp

end KernelTwo

section Assembly

/-- **The structure of the assembly in dimension `n` in terms of the cells.** `Singularity.T0OpenInDim.T0OpenKernelsInDim p n` holds if and only if its five fields hold, with the field `cell` written as `CellsTwoLeInDim p m` for each `m` with `4 ≤ m ≤ n`. The field `cell` has this type by definition, so the proof is the identity on each field. -/
theorem t0OpenKernelsInDim_iff :
    T0OpenKernelsInDim.{u} p n ↔
      LocalUniformizationInDim.{u} p 2 ∧ LocalUniformizationInDim.{u} p 3 ∧
        (∀ m, 4 ≤ m → m ≤ n → CellsTwoLeInDim.{u} p m) ∧
        (∀ m, 4 ≤ m → m ≤ n →
          LocalUniformizationAlgClosedInDim.{u} p m → LocalUniformizationInDim.{u} p m) ∧
        PatchInDim.{u} p n :=
  ⟨fun h => ⟨h.two, h.three, h.cell, h.ground, h.patch⟩,
    fun ⟨h2, h3, hc, hg, hP⟩ => ⟨h2, h3, hc, hg, hP⟩⟩

/-- **The field `cell` is `CellsTwoLeInDim`.** The field `cell` of `T0OpenKernelsInDim p n` gives `CellsTwoLeInDim p m` for each `m` with `4 ≤ m ≤ n`, with no change of the term. -/
theorem T0OpenKernelsInDim.cellsTwoLeInDim (h : T0OpenKernelsInDim.{u} p n) :
    ∀ m, 4 ≤ m → m ≤ n → CellsTwoLeInDim.{u} p m :=
  h.cell

end Assembly

section KernelThree

/-- **The cells with `2 ≤ s` give K3.** K3 is the restriction of the cells to the valuations that are not in the complete case (`Singularity.LocalUniformizationNotCompleteCell.of_cellAlgClosed`). -/
theorem KernelThreeInDim.of_cellsTwoLeInDim (h : CellsTwoLeInDim.{u} p m) :
    KernelThreeInDim.{u} p m :=
  fun r s hrs hr hs => LocalUniformizationNotCompleteCell.of_cellAlgClosed (h r s hrs hr hs)

/-- **K3 and the complete case give the cells with `2 ≤ s`.** Each valuation of a cell is in the complete case or it is not. The complete case is [KK09, Theorem 1.5] (`Singularity.LocalUniformizationCompleteCase`, cited, a hypothesis here). -/
theorem CellsTwoLeInDim.of_kernelThreeInDim (hc : LocalUniformizationCompleteCase.{u} p)
    (h : KernelThreeInDim.{u} p m) : CellsTwoLeInDim.{u} p m :=
  fun r s hrs hr hs => localUniformizationCellAlgClosed_of_completeCase hc (h r s hrs hr hs)

/-- **K3 is the cells with `2 ≤ s`, given the complete case.** Assume the complete case [KK09, Theorem 1.5] (cited). Then `KernelThreeInDim p m` holds if and only if `CellsTwoLeInDim p m` holds. So, given the complete case, the field `cell` of `T0OpenKernelsInDim p n` is K3 in each dimension `m` with `4 ≤ m ≤ n`. -/
theorem kernelThreeInDim_iff_cellsTwoLeInDim (hc : LocalUniformizationCompleteCase.{u} p) :
    KernelThreeInDim.{u} p m ↔ CellsTwoLeInDim.{u} p m :=
  ⟨CellsTwoLeInDim.of_kernelThreeInDim hc, KernelThreeInDim.of_cellsTwoLeInDim⟩

/-- **Local uniformization over the algebraically closed fields gives the cells.** `Singularity.LocalUniformizationAlgClosedInDim p m` gives each cell `(r, s)` with `r + s = m` over the algebraically closed fields. -/
theorem CellsTwoLeInDim.of_algClosedInDim (h : LocalUniformizationAlgClosedInDim.{u} p m) :
    CellsTwoLeInDim.{u} p m := by
  intro r s hrs _ _
  subst hrs
  exact localUniformizationCellAlgClosed_of_algClosedInDim h

/-- **Local uniformization over the algebraically closed fields gives K3.** -/
theorem KernelThreeInDim.of_algClosedInDim (h : LocalUniformizationAlgClosedInDim.{u} p m) :
    KernelThreeInDim.{u} p m :=
  .of_cellsTwoLeInDim (.of_algClosedInDim h)

end KernelThree

section TargetG4

/-- **Local uniformization in each transcendence degree from K3.** Let `p` be a prime. Assume local uniformization in transcendence degree 2 and 3 (cited), the complete case [KK09, Theorem 1.5] (cited), the change of the ground field in each transcendence degree `m ≥ 4` (G7 at `p`, open) and K3 in each dimension `m ≥ 4` (open). Then local uniformization holds in each transcendence degree over each field of characteristic `p`. The proof is a strong induction on `m`, as in `Singularity.T0OpenInDim.T0OpenKernelsInDim.localUniformizationInDim_le`. -/
theorem localUniformizationInDim_of_kernelThree (hp : p.Prime)
    (h2 : LocalUniformizationInDim.{u} p 2) (h3 : LocalUniformizationInDim.{u} p 3)
    (hc : LocalUniformizationCompleteCase.{u} p)
    (hg : ∀ m, 4 ≤ m → LocalUniformizationAlgClosedInDim.{u} p m → LocalUniformizationInDim.{u} p m)
    (hk : ∀ m, 4 ≤ m → KernelThreeInDim.{u} p m) :
    ∀ m, LocalUniformizationInDim.{u} p m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h4 : m < 4
    · exact T0Induction.localUniformizationInDim_lt_four_of h2 h3 m h4
    · have h4m : 4 ≤ m := Nat.le_of_not_lt h4
      exact hg m h4m (localUniformizationAlgClosedInDim_of_lt_of_cells_two_le hp ih
        (CellsTwoLeInDim.of_kernelThreeInDim hc (hk m h4m)))

/-- **G4 gives K3 in each dimension.** `Singularity.General.G4` gives local uniformization over the algebraically closed fields in each transcendence degree `m`, and this gives `KernelThreeInDim p m` (`KernelThreeInDim.of_algClosedInDim`). -/
theorem kernelThreeEveryDim_of_G4 (h : G4.{u}) : KernelThreeEveryDim.{u} :=
  fun p hp m _ => .of_algClosedInDim (h p m hp)

/-- **K3 in each dimension gives G4, with the cited theorems and G7.** Assume local uniformization in transcendence degree 2 and 3 for each prime `p` (cited: Lipman, Cossart and Piltant), the complete case [KK09, Theorem 1.5] for each prime `p` (cited), and `Singularity.General.G7` (open for `m ≥ 4`). Then K3 in each dimension `m ≥ 4` gives `Singularity.General.G4`. -/
theorem G4_of_kernelThreeEveryDim (h2 : ∀ p : ℕ, p.Prime → LocalUniformizationInDim.{u} p 2)
    (h3 : ∀ p : ℕ, p.Prime → LocalUniformizationInDim.{u} p 3)
    (hc : ∀ p : ℕ, p.Prime → LocalUniformizationCompleteCase.{u} p) (h7 : G7.{u})
    (hk : KernelThreeEveryDim.{u}) : G4.{u} :=
  fun p m hp => .of_localUniformizationInDim (localUniformizationInDim_of_kernelThree hp (h2 p hp)
    (h3 p hp) (hc p hp) (fun m _ => h7 p m hp) (hk p hp) m)

/-- **G4 is K3 in each dimension, given the cited theorems and G7** (Volume 9, Theorem 14.11.10 of the handbook, the part on Layer I). Assume local uniformization in transcendence degree 2 and 3 for each prime `p` (cited), the complete case [KK09, Theorem 1.5] for each prime `p` (cited), and `Singularity.General.G7` (open for `m ≥ 4`). Then `Singularity.General.G4` holds if and only if `KernelThreeEveryDim` holds. The direction from G4 to K3 needs no hypothesis (`kernelThreeEveryDim_of_G4`). -/
theorem G4_iff_kernelThreeEveryDim (h2 : ∀ p : ℕ, p.Prime → LocalUniformizationInDim.{u} p 2)
    (h3 : ∀ p : ℕ, p.Prime → LocalUniformizationInDim.{u} p 3)
    (hc : ∀ p : ℕ, p.Prime → LocalUniformizationCompleteCase.{u} p) (h7 : G7.{u}) :
    G4.{u} ↔ KernelThreeEveryDim.{u} :=
  ⟨kernelThreeEveryDim_of_G4, G4_of_kernelThreeEveryDim h2 h3 hc h7⟩

end TargetG4

end Singularity.General
