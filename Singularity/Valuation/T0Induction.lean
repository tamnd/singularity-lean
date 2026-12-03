/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.OpenCaseRankOne
import Singularity.Valuation.T0Statements

/-!
# Local uniformization in each dimension up to `n` from the cells

This file is Level 1 of the Lean work on Target T0 (milestone S17, issue #702), boxes B1 and B2. Target T0 is resolution of singularities in characteristic `p` and dimension 4 (`Singularity.ResolutionDimFourCharP`). T0 with no hypothesis is the open problem `Res(p, 4)`. This file does not prove it.

The file proves local uniformization in each transcendence degree `m ≤ n` by strong induction on `m`. In each step it uses `Singularity.localUniformizationInDim_of_cells` with the reduction to rank 1 in transcendence degree `m` and the cells `(r, s)` with `r + s = m` and `1 ≤ r`.

## Main results

* `localUniformizationInDim_le_of_cells_of_lt`: local uniformization in each transcendence degree less than `b`, and the reduction to rank 1 and the cells in each transcendence degree `m` with `b ≤ m ≤ n`, give local uniformization in each transcendence degree `m ≤ n`.
* `localUniformizationInDim_le_of_cells`: the case `b = 0` (box B1).
* `localUniformizationInDim_lt_four_of`: the transcendence degrees 2 and 3 at `p` give local uniformization in each transcendence degree less than 4. The transcendence degrees 0 and 1 are proved.
* `localUniformizationInDim_le_three`: local uniformization in each transcendence degree `m ≤ 3` from the cited theorems of Lipman and of Cossart and Piltant (box B2).
* `localUniformizationInDim_le_of_kernels`: `T0KernelsInDim p n` gives local uniformization in each transcendence degree `m ≤ n`.
* `t0KernelsInDim_iff`: `T0KernelsInDim p n` holds if and only if local uniformization holds in the transcendence degrees 2 and 3 and in each transcendence degree `m` with `4 ≤ m ≤ n`, and `PatchInDim p n` holds.

## What is not proved

This file proves only the induction. It does not prove the reduction to rank 1, the theorems in transcendence degree 2 and 3, or any cell. The cells of transcendence degree 4 with transcendence defect at least 1 are open problems in characteristic `p`.
-/

universe u

namespace Singularity.T0Induction

open T0Statements

variable {p n : ℕ}

/-- **Local uniformization up to transcendence degree `n` from a base `b` and the cells.** Assume local uniformization in each transcendence degree `m < b`. Assume, for each `m` with `b ≤ m ≤ n`, the reduction to rank 1 in transcendence degree `m` and local uniformization in each cell `(r, s)` with `r + s = m` and `1 ≤ r`. Then local uniformization holds in each transcendence degree `m ≤ n`. The proof is a strong induction on `m` with `Singularity.localUniformizationInDim_of_cells`. -/
theorem localUniformizationInDim_le_of_cells_of_lt {b : ℕ}
    (hlow : ∀ m < b, LocalUniformizationInDim.{u} p m)
    (hred : ∀ m, b ≤ m → m ≤ n → RankOneReductionInDim.{u} p m)
    (hcell : ∀ m, b ≤ m → m ≤ n → ∀ r s : ℕ, r + s = m → 1 ≤ r →
      LocalUniformizationCell.{u} p r s) :
    ∀ m ≤ n, LocalUniformizationInDim.{u} p m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hb : m < b
    · exact hlow m hb
    · have hbm : b ≤ m := Nat.le_of_not_lt hb
      exact localUniformizationInDim_of_cells (hred m hbm hm)
        (fun j hj => ih j hj (hj.le.trans hm)) (hcell m hbm hm)

/-- **Local uniformization up to transcendence degree `n` from the cells** (box B1 of #702). Assume, for each `m ≤ n`, the reduction to rank 1 in transcendence degree `m` and local uniformization in each cell `(r, s)` with `r + s = m` and `1 ≤ r`. Then local uniformization holds in each transcendence degree `m ≤ n`. -/
theorem localUniformizationInDim_le_of_cells
    (hred : ∀ m ≤ n, RankOneReductionInDim.{u} p m)
    (hcell : ∀ m ≤ n, ∀ r s : ℕ, r + s = m → 1 ≤ r → LocalUniformizationCell.{u} p r s) :
    ∀ m ≤ n, LocalUniformizationInDim.{u} p m :=
  localUniformizationInDim_le_of_cells_of_lt (b := 0) (fun _ hm => absurd hm (Nat.not_lt_zero _))
    (fun m _ hm => hred m hm) (fun m _ hm => hcell m hm)

/-- **The transcendence degrees less than 4 from the transcendence degrees 2 and 3 at `p`.** The transcendence degrees 0 and 1 are proved (`Singularity.localUniformizationInDim_zero`, `Singularity.localUniformizationInDim_one`). -/
theorem localUniformizationInDim_lt_four_of (h2 : LocalUniformizationInDim.{u} p 2)
    (h3 : LocalUniformizationInDim.{u} p 3) : ∀ m < 4, LocalUniformizationInDim.{u} p m := by
  intro m hm
  interval_cases m
  · exact localUniformizationInDim_zero p
  · exact localUniformizationInDim_one p
  · exact h2
  · exact h3

/-- **Local uniformization up to transcendence degree 3 from the cited theorems** (box B2 of #702). For a prime `p`, the theorem of Lipman in transcendence degree 2 (`Singularity.LocalUniformizationTrdegTwo`) and the theorem of Cossart and Piltant in transcendence degree 3 (`Singularity.localUniformization_three`) give local uniformization in each transcendence degree `m ≤ 3`. This is `Singularity.localUniformizationInDim_lt_four`. -/
theorem localUniformizationInDim_le_three (hp : p.Prime) (htwo : LocalUniformizationTrdegTwo.{u})
    (hthree : localUniformization_three.{u}) : ∀ m ≤ 3, LocalUniformizationInDim.{u} p m :=
  fun m hm => localUniformizationInDim_lt_four p hp htwo hthree m (by omega)

/-- **The kernels in dimension `n` give local uniformization in each transcendence degree `m ≤ n`.** The transcendence degrees less than 4 come from the fields `two` and `three`. The transcendence degrees from 4 to `n` come from the induction `localUniformizationInDim_le_of_cells_of_lt` with `b = 4`. -/
theorem localUniformizationInDim_le_of_kernels (h : T0KernelsInDim.{u} p n) :
    ∀ m ≤ n, LocalUniformizationInDim.{u} p m :=
  localUniformizationInDim_le_of_cells_of_lt (localUniformizationInDim_lt_four_of h.two h.three)
    h.rankOne h.cell

/-- **The kernels in dimension `n` are local uniformization up to `n` and the patching** (box B0 of #702, for each `n`). `T0KernelsInDim p n` holds if and only if local uniformization holds in the transcendence degrees 2 and 3 and in each transcendence degree `m` with `4 ≤ m ≤ n`, and `PatchInDim p n` holds. -/
theorem t0KernelsInDim_iff :
    T0KernelsInDim.{u} p n ↔ LocalUniformizationInDim.{u} p 2 ∧ LocalUniformizationInDim.{u} p 3 ∧
      (∀ m, 4 ≤ m → m ≤ n → LocalUniformizationInDim.{u} p m) ∧ PatchInDim.{u} p n :=
  ⟨fun h => ⟨h.two, h.three, fun m _ hm => localUniformizationInDim_le_of_kernels h m hm, h.patch⟩,
    fun ⟨h2, h3, hlu, hpatch⟩ => T0KernelsInDim.of_layers h2 h3 hlu hpatch⟩

end Singularity.T0Induction
