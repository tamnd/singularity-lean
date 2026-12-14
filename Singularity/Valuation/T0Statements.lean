/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.LocalUniformizationCells

/-!
# The statements of Target T0

This file is Level 0 of the Lean work on Target T0 (milestone S17, issue #702), boxes B0 and B6. Target T0 is resolution of singularities in characteristic `p` and dimension 4: `Singularity.ResolutionDimFourCharP` in `Singularity/Statements/Main.lean`. T0 with no hypothesis is the open problem `Res(p, 4)`. This file does not prove it.

The proof of T0 has two layers (Volume 9, Section 2.5 of the handbook). Layer I is local uniformization in dimension 4 (`LocalUniformizationFour`). Target T6 (#687) splits it into the cells `(r, s)` of Section 2.7. Layer II is the patching statement in dimension 4 (`resolution_of_localUniformization_four`). This is Target T8 (#686). This file puts the parts of the two layers in two structures of named statements. Each field of a structure is a theorem of the literature (cited), a target of this project with a milestone, or an open kernel. The docstring of each field gives its source and its status.

## Main definitions

* `PatchInDim p n`: the patching statement in dimension `n` (box B6). If local uniformization holds in each transcendence degree `m ≤ n` over fields of characteristic `p`, then each variety of dimension at most `n` over a field of characteristic `p` has a resolution.
* `T0KernelsInDim p n`: the named statements of the assembly in dimension `n`, for one `p`.
* `T0KernelsFour`: the named statements of Target T0, for each prime `p`.

## Main results

* `resolution_of_localUniformization_four_iff`: `resolution_of_localUniformization_four` holds if and only if `PatchInDim p 4` holds for each prime `p` (box B6).
* `T0KernelsFour.localUniformizationFour`: the fields of Layer I give `LocalUniformizationFour`.
* `T0KernelsFour.of_layers`: the two layers and the cited statements in transcendence degree 2 and 3 give `T0KernelsFour` (box B0).
* `t0KernelsFour_iff`: `T0KernelsFour` holds if and only if the two layers and the cited statements in transcendence degree 2 and 3 hold. So the structure is not stronger than the two layers.
* `T0KernelsFour.toInDim`: `T0KernelsFour` gives `T0KernelsInDim p 4` for each prime `p`.
* `T0KernelsInDim.of_layers`: local uniformization in the transcendence degrees 2, 3 and from 4 to `n`, with `PatchInDim p n`, gives `T0KernelsInDim p n`.

## The choices

The field `k` is any field of characteristic `p`, as in `ResolutionInDim` and `LocalUniformizationInDim`. The structures live in `Prop`, so a proof of a structure is the conjunction of its fields.

`T0KernelsInDim p n` asks for the reduction to rank 1 and for the cells only in the transcendence degrees `m` with `4 ≤ m ≤ n`. The transcendence degrees 0 and 1 are proved in Lean (`localUniformizationInDim_zero`, `localUniformizationInDim_one`), and the transcendence degrees 2 and 3 are fields of their own. So the reduction to rank 1 and the cells are needed only from 4 on.

The cells of `T0KernelsFour` are the cells of `localUniformizationFour_of_cells`: `(4, 0)` is `LocalUniformizationAbhyankarCell p 4`, `(3, 1)` is `LocalUniformizationDefectOneCell p 3`, and `(2, 2)` and `(1, 3)` are `LocalUniformizationCell p 2 2` and `LocalUniformizationCell p 1 3`.

## What is not proved

This file does not prove any field of the structures. The fields `cell31`, `cell22`, `cell13` and `patch` of `T0KernelsFour` are open problems in characteristic `p`. A proof of T0 needs a proof of each kernel: K2 (the cell `(3, 1)` with a value group that is not finitely generated, over an algebraically closed field), K3 (the cells `(2, 2)` and `(1, 3)` outside the complete case), G (the change from an algebraically closed field to each field of characteristic `p`) and P (the patching in dimension 4). K2 is proved in Lean (`Singularity.T3KernelTwo.localUniformizationDefectOneNotFinitelyGenerated_holds`). This is a result of this project, and no reader outside the project has checked it. K3, G and P are open.

## References

* Volume 9, Sections 2.5, 2.7 and 2.9 of the handbook.
* [KK05] H. Knaf and F.-V. Kuhlmann, *Abhyankar places admit local uniformization in any characteristic*, Ann. Sci. École Norm. Sup. 38 (2005).
* [KK09] H. Knaf and F.-V. Kuhlmann, *Every place admits local uniformization in a finite extension of the function field*, Adv. Math. 221 (2009).
* [NS14] J. Novacoski and M. Spivakovsky, *Reduction of local uniformization to the rank one case*, in: Valuation theory in interaction, EMS Series of Congress Reports (2014).
-/

universe u

namespace Singularity.T0Statements

/-! ### The patching statement in dimension `n` -/

/-- **The patching statement in dimension `n`** over fields of characteristic `p` (box B6 of #702): if local uniformization holds in each transcendence degree `m ≤ n` over fields of characteristic `p`, then each variety of dimension at most `n` over a field of characteristic `p` has a resolution (`ResolutionInDim p n`).

For `n = 4` and a prime `p` this is `resolution_of_localUniformization_four` at `p` (`resolution_of_localUniformization_four_iff`). That is Target T8 (milestone #686), and it is open. For `n ≥ 5` no form of the patching is known in characteristic `p`. This is a definition of a proposition, not an axiom.

`PatchInDim p n` does not formally give `PatchInDim p (n - 1)` (handbook Remark 14.7.10). For an induction on `n`, use the step form `Singularity.General.G8Patching.PatchStepInDim p n`, which also assumes `ResolutionInDim p (n - 1)`: with the resolution in dimension 3, the step forms in the dimensions `4 ≤ m ≤ n` give `PatchInDim p m` for each `m ≤ n` (`Singularity.General.G8Patching.patchInDim_of_patchStep`, note 31, Lemma 3.1). -/
def PatchInDim (p n : ℕ) : Prop :=
  (∀ m ≤ n, LocalUniformizationInDim.{u} p m) → ResolutionInDim.{u} p n

/-- **The patching statement in dimension 4 is `PatchInDim p 4` for each prime `p`** (box B6 of #702). The two statements are the same by definition. -/
theorem resolution_of_localUniformization_four_iff :
    resolution_of_localUniformization_four.{u} ↔ ∀ p : ℕ, p.Prime → PatchInDim.{u} p 4 :=
  Iff.rfl

/-! ### The kernels in dimension `n` -/

/-- **The named statements of the assembly in dimension `n`**, for one `p` (box B0 of #702). Each field is a statement over all fields of characteristic `p`. `Singularity.T0Assembly.resolutionInDim_of_kernels` proves `ResolutionInDim p n` from this structure.

For `n ≥ 5` the cells `(r, s)` with `r + s = n` and `s ≥ 2` have no method in Lean or on paper beyond the complete case, and no form of the patching in dimension `n` is known. -/
structure T0KernelsInDim (p n : ℕ) : Prop where
  /-- Cited. The theorem of Lipman in transcendence degree 2 at `p` (Volume 5, Proposition 3.1.2 of the handbook). `Singularity.LocalUniformizationTrdegTwo` gives it for each `p`. It is not proved in Lean. -/
  two : LocalUniformizationInDim.{u} p 2
  /-- Cited. The theorem of Cossart and Piltant in transcendence degree 3 at `p` [CP08, CP09, CP19]. `Singularity.localUniformization_three` gives it for each prime `p`. It is not proved in Lean. -/
  three : LocalUniformizationInDim.{u} p 3
  /-- Proved in Lean. The reduction to rank 1 of Novacoski and Spivakovsky [NS14] in each transcendence degree `m` with `4 ≤ m ≤ n` (`Singularity.RankOneReductionInDim`). Target T6 (milestone #687) proves it for each `p` and each `m` (`Singularity.T6RankReduction.rankOneReductionInDim_holds`). This file does not import that theorem, so the field stays in the structure. `Singularity.T0OpenInDim.T0OpenKernelsInDim` has no such field. -/
  rankOne : ∀ m, 4 ≤ m → m ≤ n → RankOneReductionInDim.{u} p m
  /-- Open kernels. Local uniformization in each cell `(r, s)` with `r + s = m`, `1 ≤ r` and `4 ≤ m ≤ n` (`Singularity.LocalUniformizationCell`). For `m = 4` these are the fields `cell40`, `cell31`, `cell22` and `cell13` of `T0KernelsFour`. For `m ≥ 5` they are the new kernels of dimension `m`. -/
  cell : ∀ m, 4 ≤ m → m ≤ n → ∀ r s : ℕ, r + s = m → 1 ≤ r → LocalUniformizationCell.{u} p r s
  /-- Open kernel P for `n = 4` (Target T8, milestone #686), and open for each `n ≥ 4`. The patching statement in dimension `n` (`PatchInDim p n`). -/
  patch : PatchInDim.{u} p n

/-! ### The kernels of Target T0 -/

/-- **The named statements of Target T0** (box B0 of #702). Each field is a theorem of the literature (cited), a target of this project with its milestone, or an open kernel. `Singularity.T0Assembly.resolutionDimFourCharP_of_kernels` proves `ResolutionDimFourCharP` from this structure. A field leaves the structure when its milestone proves it on main. -/
structure T0KernelsFour : Prop where
  /-- Cited. The theorem of Lipman in transcendence degree 2 (Volume 5, Proposition 3.1.2 of the handbook): each valuation of a function field of transcendence degree 2 over any field has local uniformization (`Singularity.LocalUniformizationTrdegTwo`). It is not proved in Lean. -/
  twoDim : LocalUniformizationTrdegTwo.{u}
  /-- Cited. The theorem of Cossart and Piltant in transcendence degree 3 [CP08, CP09, CP19] (`Singularity.localUniformization_three`, node SG0000001F). It is not proved in Lean. -/
  threeDim : localUniformization_three.{u}
  /-- Proved in Lean. The reduction to rank 1 of Novacoski and Spivakovsky [NS14] in transcendence degree 4, for each prime `p` (`Singularity.RankOneReductionInDim`). Target T6 (milestone #687) proves it (`Singularity.T6RankReduction.rankOneReductionInDim_holds`). This file does not import that theorem, so the field stays in the structure. The exact hypotheses of [NS14] are not checked against this form. -/
  rankOne : ∀ p : ℕ, p.Prime → RankOneReductionInDim.{u} p 4
  /-- Cited in part, with the rest in kernel G. The Abhyankar cell `(4, 0)` for each prime `p` (`Singularity.LocalUniformizationAbhyankarCell`). Knaf and Kuhlmann [KK05] prove it when the residue field is separable over `k`, for example over a perfect field. The cell asks for each field `k` of characteristic `p`, and the change of the ground field is kernel G (Target T6, milestone #687, item C3). -/
  cell40 : ∀ p : ℕ, p.Prime → LocalUniformizationAbhyankarCell.{u} p 4
  /-- Open kernel G, with kernel K2. The cell `(3, 1)` for each prime `p` (`Singularity.LocalUniformizationDefectOneCell`). Over an algebraically closed field, the part with a finitely generated value group is Target T1 (milestone #509), proved on main as `Singularity.T1Proof.localUniformizationDefectOneFinitelyGenerated_holds`. The part with a value group that is not finitely generated is kernel K2 (Targets T2 and T3, milestones #580 and #673). K2 is proved in Lean (`Singularity.T3KernelTwo.localUniformizationDefectOneNotFinitelyGenerated_holds`). The change to each field of characteristic `p` is kernel G (milestone #687, item C3). -/
  cell31 : ∀ p : ℕ, p.Prime → LocalUniformizationDefectOneCell.{u} p 3
  /-- Open kernel K3. The cell `(2, 2)` for each prime `p` (`Singularity.LocalUniformizationCell p 2 2`). The complete case is [KK09, Theorem 1.5]. The rest is Targets T4, T5 and T9 (milestones #676, #678 and #677), with Target T7 (milestone #685) for one step of degree `p`. -/
  cell22 : ∀ p : ℕ, p.Prime → LocalUniformizationCell.{u} p 2 2
  /-- Open kernel K3. The cell `(1, 3)` for each prime `p` (`Singularity.LocalUniformizationCell p 1 3`). The complete case is [KK09, Theorem 1.5]. The rest is Target T9 (milestone #677), with Target T7 (milestone #685) for one step of degree `p`. -/
  cell13 : ∀ p : ℕ, p.Prime → LocalUniformizationCell.{u} p 1 3
  /-- Open kernel P. Layer II, the patching statement in dimension 4 (`Singularity.resolution_of_localUniformization_four`, node SG0000001J). This is Target T8 (milestone #686), with its kernels K1, K2 and K4. -/
  patch : resolution_of_localUniformization_four.{u}

namespace T0KernelsFour

/-- **Layer I from the kernels.** The fields of `T0KernelsFour` other than `patch` give local uniformization in dimension 4. This is `Singularity.localUniformizationFour_of_cells`. -/
theorem localUniformizationFour (h : T0KernelsFour.{u}) : LocalUniformizationFour.{u} :=
  localUniformizationFour_of_cells h.rankOne h.twoDim h.threeDim h.cell40 h.cell31 h.cell22
    h.cell13

/-- **The two layers give the kernels** (the fidelity lemma of box B0 of #702). Local uniformization in dimension 4 (Layer I), the patching statement in dimension 4 (Layer II), and the cited theorems in transcendence degree 2 and 3 give `T0KernelsFour`. Local uniformization in transcendence degree 4 gives the reduction to rank 1 at once, and it gives each cell (`Singularity.localUniformizationCell_of_localUniformizationInDim`). So the structure is not stronger than the two layers. -/
theorem of_layers (htwo : LocalUniformizationTrdegTwo.{u})
    (hthree : localUniformization_three.{u}) (hlu : LocalUniformizationFour.{u})
    (hpatch : resolution_of_localUniformization_four.{u}) : T0KernelsFour.{u} where
  twoDim := htwo
  threeDim := hthree
  rankOne p hp _ := hlu p hp
  cell40 p hp := localUniformizationCell_of_localUniformizationInDim (hlu p hp)
  cell31 p hp := localUniformizationCell_of_localUniformizationInDim (hlu p hp)
  cell22 p hp := localUniformizationCell_of_localUniformizationInDim (hlu p hp)
  cell13 p hp := localUniformizationCell_of_localUniformizationInDim (hlu p hp)
  patch := hpatch

/-- **`T0KernelsFour` gives the kernels in dimension 4 for each prime `p`.** The cell `(r, 4 - r)` with `1 ≤ r ≤ 4` is one of the four cells of `T0KernelsFour`. -/
theorem toInDim (h : T0KernelsFour.{u}) (p : ℕ) (hp : p.Prime) : T0KernelsInDim.{u} p 4 where
  two k K _ _ _ _ hK htr V _ _ := h.twoDim k K hK htr V
  three := h.threeDim p hp
  rankOne m h4 hm := by
    obtain rfl : m = 4 := by omega
    exact h.rankOne p hp
  cell m h4 hm r s hrs hr := by
    obtain rfl : m = 4 := by omega
    obtain rfl : s = 4 - r := by omega
    have hr4 : r ≤ 4 := by omega
    interval_cases r
    · exact h.cell13 p hp
    · exact h.cell22 p hp
    · exact h.cell31 p hp
    · exact h.cell40 p hp
  patch := h.patch p hp

end T0KernelsFour

/-- **`T0KernelsFour` is the two layers with the cited theorems in transcendence degree 2 and 3** (box B0 of #702). The structure holds if and only if `LocalUniformizationTrdegTwo`, `localUniformization_three`, `LocalUniformizationFour` and `resolution_of_localUniformization_four` hold. -/
theorem t0KernelsFour_iff :
    T0KernelsFour.{u} ↔ LocalUniformizationTrdegTwo.{u} ∧ localUniformization_three.{u} ∧
      LocalUniformizationFour.{u} ∧ resolution_of_localUniformization_four.{u} :=
  ⟨fun h => ⟨h.twoDim, h.threeDim, h.localUniformizationFour, h.patch⟩,
    fun ⟨h2, h3, h4, hp⟩ => T0KernelsFour.of_layers h2 h3 h4 hp⟩

/-- **Local uniformization in each transcendence degree up to `n` gives the kernels in dimension `n`** (box B0 of #702, for each `n`). Local uniformization in the transcendence degrees 2 and 3 and in each transcendence degree `m` with `4 ≤ m ≤ n`, with the patching statement in dimension `n`, gives `T0KernelsInDim p n`. So the structure is not stronger than local uniformization and the patching. -/
theorem T0KernelsInDim.of_layers {p n : ℕ} (h2 : LocalUniformizationInDim.{u} p 2)
    (h3 : LocalUniformizationInDim.{u} p 3)
    (hlu : ∀ m, 4 ≤ m → m ≤ n → LocalUniformizationInDim.{u} p m)
    (hpatch : PatchInDim.{u} p n) : T0KernelsInDim.{u} p n where
  two := h2
  three := h3
  rankOne m h4 hm _ := hlu m h4 hm
  cell m h4 hm r s hrs _ := by
    subst hrs
    exact localUniformizationCell_of_localUniformizationInDim (hlu _ h4 hm)
  patch := hpatch

end Singularity.T0Statements
