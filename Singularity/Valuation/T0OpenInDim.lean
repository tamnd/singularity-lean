/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T0Open

/-!
# The open kernels of Target T0 in dimension `n`

This file is a step of the Lean work on Target T0 (milestone S17, issue #702). It gives the form of `Singularity.T0Statements.T0KernelsInDim p n` without the parts that are proved on main. Resolution in characteristic `p` and dimension `n ≥ 4` is open. This file does not prove it.

## The cells that are proved

Let `p` be a prime. Over the algebraically closed fields of characteristic `p`, the cells `(r, 0)` and `(r, 1)` are proved for each `r`.

* The cell `(r, 0)` is `Singularity.localUniformizationCellAlgClosed_abhyankar_holds`.
* The cell `(r, 1)` is `Singularity.T3KernelTwo.localUniformizationCellAlgClosed_defectOne_holds`. The part with a finitely generated value group is Target T1 (`Singularity.T1Proof.localUniformizationDefectOneFinitelyGenerated_holds`), the tame part is Target T2 (`Singularity.T2Proof.localUniformizationTameCorankOne_holds`), and the wild part is Target T3 (`Singularity.T3Main.localUniformizationWildCorankOne_holds`). Each of the three theorems is proved for each `r`. So kernel K2 is proved for each `r` (`Singularity.T3KernelTwo.localUniformizationDefectOneNotFinitelyGenerated_holds`).

The reduction to rank 1 is proved in each transcendence degree (`Singularity.T6RankReduction.rankOneReductionInDim_holds`).

## The open kernels in dimension `n`

The structure `T0OpenKernelsInDim p n` has these fields.

* `two` and `three`: local uniformization in transcendence degree 2 and 3 at `p` (cited).
* `cell`: the cells `(r, s)` with `r + s = m`, `1 ≤ r`, `2 ≤ s` and `4 ≤ m ≤ n` over the algebraically closed fields (open).
* `ground`: the change of the ground field in each transcendence degree `m` with `4 ≤ m ≤ n` (open).
* `patch`: the patching statement in dimension `n` (open).

The cells of `T0KernelsInDim p n` are over each field of characteristic `p`. The cells `(r, 0)` and `(r, 1)` over each field are not proved, because the change of the ground field is open. So the cells of `T0OpenKernelsInDim p n` are over the algebraically closed fields, and the change of the ground field is the field `ground`. For a prime `p`, the structure holds if and only if `T0KernelsInDim p n` holds (`t0OpenKernelsInDim_iff`).

## Main results

* `localUniformizationCellAlgClosed_of_le_one`: the cells `(r, s)` with `s ≤ 1` over the algebraically closed fields.
* `localUniformizationAlgClosedInDim_of_lt_of_cells_two_le`: local uniformization in transcendence degree `n` over the algebraically closed fields from the lower transcendence degrees and the cells with `2 ≤ s` only.
* `T0OpenKernelsInDim`, `T0OpenKernelsInDim.toKernelsInDim`, `T0OpenKernelsInDim.of_kernelsInDim`, `t0OpenKernelsInDim_iff`: the open kernels in dimension `n` and their equivalence with `T0KernelsInDim p n`.
* `resolutionInDim_of_openKernelsInDim`: the open kernels in dimension `n` give `ResolutionInDim p n`.
* `T0Open.T0OpenKernelsFour.toInDim`: the open kernels of Target T0 give the open kernels in dimension 4 for each prime `p`.

## What is not proved

This file does not prove `T0OpenKernelsInDim p n`. The fields `two` and `three` are cited theorems. The fields `cell`, `ground` and `patch` are open. For `n ≥ 5` the cells with `2 ≤ s` have no method in Lean or on paper beyond the complete case, and no form of the patching in dimension `n` is known.

## References

* Volume 9, Section 2.7, Section 3.43 and Section 14.5 of the handbook.
-/

universe u

namespace Singularity.T0OpenInDim

open T0Statements

variable {p n : ℕ}

/-- **The cells with `s ≤ 1` over the algebraically closed fields.** Let `p` be a prime. Each cell `(r, s)` with `s ≤ 1` holds over the algebraically closed fields of characteristic `p`. The cell `(r, 0)` is `Singularity.localUniformizationCellAlgClosed_abhyankar_holds`, and the cell `(r, 1)` is `Singularity.T3KernelTwo.localUniformizationCellAlgClosed_defectOne_holds`. -/
theorem localUniformizationCellAlgClosed_of_le_one (hp : p.Prime) {r s : ℕ} (hs : s ≤ 1) :
    LocalUniformizationCellAlgClosed.{u} p r s := by
  have : Fact p.Prime := ⟨hp⟩
  interval_cases s
  · exact localUniformizationCellAlgClosed_abhyankar_holds p r
  · exact T3KernelTwo.localUniformizationCellAlgClosed_defectOne_holds p r hp

/-- **Local uniformization over the algebraically closed fields from the cells with `2 ≤ s`.** Let `p` be a prime. Assume local uniformization in each transcendence degree `m < n` over each field of characteristic `p`, and each cell `(r, s)` with `r + s = n`, `1 ≤ r` and `2 ≤ s` over the algebraically closed fields of characteristic `p`. Then local uniformization holds in transcendence degree `n` over the algebraically closed fields of characteristic `p`. The cells with `s ≤ 1` are `localUniformizationCellAlgClosed_of_le_one`. -/
theorem localUniformizationAlgClosedInDim_of_lt_of_cells_two_le (hp : p.Prime)
    (hlow : ∀ m < n, LocalUniformizationInDim.{u} p m)
    (hcell : ∀ r s : ℕ, r + s = n → 1 ≤ r → 2 ≤ s → LocalUniformizationCellAlgClosed.{u} p r s) :
    LocalUniformizationAlgClosedInDim.{u} p n :=
  T6Proof.localUniformizationAlgClosedInDim_of_lt_of_cells hlow fun r s hrs hr => by
    rcases Nat.lt_or_ge s 2 with hs | hs
    · exact localUniformizationCellAlgClosed_of_le_one hp (by omega)
    · exact hcell r s hrs hr hs

/-- **The open kernels in dimension `n`**, for one `p` (issue #702). The fields of `Singularity.T0Statements.T0KernelsInDim p n` without the parts that are proved on main. The reduction to rank 1 is proved (`Singularity.T6RankReduction.rankOneReductionInDim_holds`), and the cells `(r, 0)` and `(r, 1)` are proved over the algebraically closed fields (`localUniformizationCellAlgClosed_of_le_one`). So the cells are over the algebraically closed fields with `2 ≤ s`, and the change of the ground field is the field `ground`. For a prime `p`, the structure holds if and only if `T0KernelsInDim p n` holds (`t0OpenKernelsInDim_iff`). Some fields are open, so the structure is not proved. -/
structure T0OpenKernelsInDim (p n : ℕ) : Prop where
  /-- Cited. The theorem of Lipman in transcendence degree 2 at `p` (Volume 5, Proposition 3.1.2 of the handbook). `Singularity.LocalUniformizationTrdegTwo` gives it for each `p`. It is not proved in Lean. -/
  two : LocalUniformizationInDim.{u} p 2
  /-- Cited. The theorem of Cossart and Piltant in transcendence degree 3 at `p` [CP08, CP09, CP19]. `Singularity.localUniformization_three` gives it for each prime `p`. It is not proved in Lean. -/
  three : LocalUniformizationInDim.{u} p 3
  /-- Open kernels. The cells `(r, s)` with `r + s = m`, `1 ≤ r`, `2 ≤ s` and `4 ≤ m ≤ n` over the algebraically closed fields of characteristic `p` (`Singularity.LocalUniformizationCellAlgClosed`). For `m = 4` these are the cells `(2, 2)` and `(1, 3)`. -/
  cell : ∀ m, 4 ≤ m → m ≤ n → ∀ r s : ℕ, r + s = m → 1 ≤ r → 2 ≤ s →
    LocalUniformizationCellAlgClosed.{u} p r s
  /-- Open kernel G in each transcendence degree `m` with `4 ≤ m ≤ n`. Local uniformization in transcendence degree `m` over the algebraically closed fields of characteristic `p` gives it over each field of characteristic `p`. For `m = 4` this is `Singularity.LocalUniformizationOfAlgClosedFour` at `p`. -/
  ground : ∀ m, 4 ≤ m → m ≤ n →
    LocalUniformizationAlgClosedInDim.{u} p m → LocalUniformizationInDim.{u} p m
  /-- Open kernel P for `n = 4` (Target T8, milestone #686), and open for each `n ≥ 4`. The patching statement in dimension `n` (`Singularity.T0Statements.PatchInDim p n`). -/
  patch : PatchInDim.{u} p n

namespace T0OpenKernelsInDim

/-- **The open kernels in dimension `n` give local uniformization up to `n`.** Let `p` be a prime. The transcendence degrees less than 4 come from the fields `two` and `three`. For `4 ≤ m ≤ n`, the lower transcendence degrees and the field `cell` give local uniformization in transcendence degree `m` over the algebraically closed fields (`localUniformizationAlgClosedInDim_of_lt_of_cells_two_le`), and the field `ground` gives it over each field. The proof is a strong induction on `m`. -/
theorem localUniformizationInDim_le (hp : p.Prime) (h : T0OpenKernelsInDim.{u} p n) :
    ∀ m ≤ n, LocalUniformizationInDim.{u} p m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases h4 : m < 4
    · exact T0Induction.localUniformizationInDim_lt_four_of h.two h.three m h4
    · have h4m : 4 ≤ m := Nat.le_of_not_lt h4
      exact h.ground m h4m hm (localUniformizationAlgClosedInDim_of_lt_of_cells_two_le hp
        (fun j hj => ih j hj (hj.le.trans hm)) (h.cell m h4m hm))

/-- **The open kernels in dimension `n` give `T0KernelsInDim p n`.** Let `p` be a prime. The open kernels give local uniformization in each transcendence degree `m ≤ n` (`localUniformizationInDim_le`), and `Singularity.T0Statements.T0KernelsInDim.of_layers` applies. -/
theorem toKernelsInDim (hp : p.Prime) (h : T0OpenKernelsInDim.{u} p n) :
    T0KernelsInDim.{u} p n :=
  T0KernelsInDim.of_layers h.two h.three (fun m _ hm => h.localUniformizationInDim_le hp m hm)
    h.patch

/-- **`T0KernelsInDim p n` gives the open kernels in dimension `n`.** `T0KernelsInDim p n` gives local uniformization in each transcendence degree `m ≤ n` (`Singularity.T0Induction.localUniformizationInDim_le_of_kernels`), and this gives the field `ground`. Each cell over each field gives the cell over the algebraically closed fields. -/
theorem of_kernelsInDim (h : T0KernelsInDim.{u} p n) : T0OpenKernelsInDim.{u} p n where
  two := h.two
  three := h.three
  cell m h4 hm r s hrs hr _ := LocalUniformizationCellAlgClosed.of_cell (h.cell m h4 hm r s hrs hr)
  ground m _ hm _ := T0Induction.localUniformizationInDim_le_of_kernels h m hm
  patch := h.patch

end T0OpenKernelsInDim

/-- **The open kernels in dimension `n` are `T0KernelsInDim p n`.** For a prime `p`, `T0OpenKernelsInDim p n` holds if and only if `Singularity.T0Statements.T0KernelsInDim p n` holds. -/
theorem t0OpenKernelsInDim_iff (hp : p.Prime) :
    T0OpenKernelsInDim.{u} p n ↔ T0KernelsInDim.{u} p n :=
  ⟨T0OpenKernelsInDim.toKernelsInDim hp, T0OpenKernelsInDim.of_kernelsInDim⟩

/-- **Resolution in dimension `n` from the open kernels in dimension `n`.** For a prime `p`, the open kernels in dimension `n` give `T0KernelsInDim p n` (`T0OpenKernelsInDim.toKernelsInDim`), and `Singularity.T0Assembly.resolutionInDim_of_kernels` applies. Some fields of the open kernels are open, so this theorem does not prove resolution in dimension `n`. -/
theorem resolutionInDim_of_openKernelsInDim (hp : p.Prime) (h : T0OpenKernelsInDim.{u} p n) :
    ResolutionInDim.{u} p n :=
  T0Assembly.resolutionInDim_of_kernels (h.toKernelsInDim hp)

end Singularity.T0OpenInDim

namespace Singularity.T0Open.T0OpenKernelsFour

open T0OpenInDim

/-- **The open kernels of Target T0 give the open kernels in dimension 4.** For a prime `p`, `Singularity.T0Open.T0OpenKernelsFour` gives `T0OpenKernelsInDim p 4`. The cells `(r, s)` with `r + s = 4`, `1 ≤ r` and `2 ≤ s` are the cells `(2, 2)` and `(1, 3)`. -/
theorem toInDim (h : T0OpenKernelsFour.{u}) (p : ℕ) (hp : p.Prime) :
    T0OpenKernelsInDim.{u} p 4 where
  two k K _ _ _ _ hK htr V _ _ := h.twoDim k K hK htr V
  three := h.threeDim p hp
  cell m h4 hm r s hrs hr hs := by
    obtain rfl : m = 4 := by omega
    obtain rfl : s = 4 - r := by omega
    have hr2 : r ≤ 2 := by omega
    interval_cases r
    · exact h.cell13 p hp
    · exact h.cell22 p hp
  ground m h4 hm := by
    obtain rfl : m = 4 := by omega
    exact h.ground p hp
  patch := h.patch p hp

end Singularity.T0Open.T0OpenKernelsFour
