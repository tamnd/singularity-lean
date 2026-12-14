/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G3Known.KnownInputs
import Singularity.General.G4LayerI.Kernels
import Singularity.Valuation.T7Proof

/-!
# The degree p step in the model form gives Layer I

This file is issue G5-1 (#1305) of milestone "G5. The degree p step". It proves the arrows between the target `Singularity.General.G5` (the ascent along one purely inseparable step of degree `p` in the model form, `Singularity.RegularCenterPthRootStep p m`) and Layer I (`Singularity.General.G4`, the kernel K3 and the cells with `s ≥ 2`). G5 and G4 are open for each `m ≥ 4`. This file proves neither of them.

* Target: G5, G2.3.
* Handbook: the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Section 5.1 (the tower equivalence), Theorem 5.1.11, parts 3 and 4.
* Status: the arrows are proved. Their open hypotheses are G5 (or G4) and G7; the cited hypotheses are the theorem of Temkin and local uniformization in transcendence degree 2 and 3.
* Source: notes 20 (Section 6) and 36 (Section 4.3) of the target tree; tracking issue #1236.

## Why the model form

The model form `Singularity.RegularCenterPthRootStep p m` moves a regular center that contains a finite set `s` up one step `K ⊆ K(a ^ (1/p))`. With the theorem of Temkin (`Singularity.localUniformization_inseparable`, the field `inseparable` of `Singularity.General.KnownInputs`) it gives local uniformization of each pair of the class `C(m, k)`: the tower of Temkin starts at a field `K₀` with one regular center that contains `s ^ q`, and the step moves this center up to the top field (`Singularity.hasLocalUniformization_of_regularCenterPthRootStep`). The function field form `Singularity.LocalUniformizationPthRootStep p m` needs local uniformization on `K₀`, and the theorem of Temkin gives only one regular center there, because its field depends on `s` (gap G1, note 36). So this file uses only the model form.

## Main results

* `localUniformizationCellAlgClosed_of_regularCenterPthRootStep`: the theorem of Temkin and G5 at `p` in transcendence degree `r + s` give the cell `(r, s)` over the algebraically closed fields.
* `cellsTwoLeInDim_of_regularCenterPthRootStep`, `kernelThreeInDim_of_regularCenterPthRootStep` and `kernelThreeEveryDim_of_G5`: the same for the cells with `s ≥ 2` and for K3. The complete case [KK09, Theorem 1.5] is not used.
* `regularCenterPthRootStep_of_algClosedInDim` and `G5_of_G4`: local uniformization over the algebraically closed fields gives the model form. No hypothesis is used (handbook Theorem 5.1.11, part 3).
* `localUniformizationInDim_of_regularCenterPthRootStep`: for one prime `p`, the theorem of Temkin, local uniformization in transcendence degree 2 and 3, G7 at `p` and G5 at `p` give local uniformization in each transcendence degree over each field of characteristic `p`.
* `G4_of_G5`, `G4_of_G3_G5_G7` and `G4_iff_G5`: G5 with G3 and G7 gives G4, and then G4 is equivalent to G5.
* `KnownInputs.resolutionInDim_of_regularCenterPthRootStep`: the assembly G2.1 in dimension `n` with G5 in place of the cells, for `4 ≤ m ≤ n` only.
* `G0_of_G3_G5_G7_G8`: G3, G5, G7 and G8 give G0.

## What is not proved

G5 is open for each prime `p` and each `m ≥ 4` (the cell 5 of T7), and G7 and G8 are open for each dimension at least 4. The theorem of Temkin [Tem13, Theorem 1.3.2] and the theorems in transcendence degree 2 and 3 are cited, not proved. So the theorems of this file do not prove G4 or G0.

## References

* The archived Volume 10 (handbook tag archive/vol10-2026-12-07), Section 5.1, the tower equivalence (Definition 5.1.5, Theorem 5.1.11, Proposition 5.1.12); Volume 9, Theorem 11.1.8.
* [Tem13] M. Temkin, *Inseparable local uniformization*, J. Algebra 373 (2013), arXiv:0804.1554.
* [KK09] H. Knaf and F.-V. Kuhlmann, *Every place admits local uniformization in a finite extension of the function field*, Adv. Math. 221 (2009), Theorem 1.5.
-/

universe u

namespace Singularity.General

open T0Statements T0OpenInDim

variable {p m n : ℕ}

section Cells

/-- **G5 at one transcendence degree gives the cell `(r, s)`, with the theorem of Temkin** (the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Theorem 5.1.11 (the tower equivalence), part 4). Let `p` be a prime. Assume the theorem of Temkin (`Singularity.localUniformization_inseparable`, cited) and the model form `Singularity.RegularCenterPthRootStep p (r + s)`. Then local uniformization holds in the cell `(r, s)` over the algebraically closed fields of characteristic `p`. A valuation of the cell has residue field `k`, so its pair is in the class `C(r + s, k)`, and `Singularity.hasLocalUniformization_of_regularCenterPthRootStep` applies. -/
theorem localUniformizationCellAlgClosed_of_regularCenterPthRootStep (hp : p.Prime)
    (htem : localUniformization_inseparable.{u}) {r s : ℕ}
    (h5 : RegularCenterPthRootStep.{u} p (r + s)) : LocalUniformizationCellAlgClosed.{u} p r s := by
  have : Fact p.Prime := ⟨hp⟩
  intro k K _ _ _ _ _ hK htr V _ _ hV h0 _
  exact hasLocalUniformization_of_regularCenterPthRootStep htem h5
    ⟨hK, htr, hV, (surjective_algebraMap_residueField_iff V).2 h0⟩

/-- **G5 at one transcendence degree gives the cells with `s ≥ 2`, with the theorem of Temkin.** Let `p` be a prime. The theorem of Temkin (cited) and `Singularity.RegularCenterPthRootStep p m` give `CellsTwoLeInDim p m`. The complete case [KK09, Theorem 1.5] is not used. -/
theorem cellsTwoLeInDim_of_regularCenterPthRootStep (hp : p.Prime)
    (htem : localUniformization_inseparable.{u}) (h5 : RegularCenterPthRootStep.{u} p m) :
    CellsTwoLeInDim.{u} p m := by
  intro r s hrs _ _
  subst hrs
  exact localUniformizationCellAlgClosed_of_regularCenterPthRootStep hp htem h5

/-- **G5 at one transcendence degree gives K3, with the theorem of Temkin.** Let `p` be a prime. The theorem of Temkin (cited) and `Singularity.RegularCenterPthRootStep p m` give `KernelThreeInDim p m`. -/
theorem kernelThreeInDim_of_regularCenterPthRootStep (hp : p.Prime)
    (htem : localUniformization_inseparable.{u}) (h5 : RegularCenterPthRootStep.{u} p m) :
    KernelThreeInDim.{u} p m :=
  .of_cellsTwoLeInDim (cellsTwoLeInDim_of_regularCenterPthRootStep hp htem h5)

/-- **G5 gives K3 in every dimension, with the theorem of Temkin.** The theorem of Temkin (cited) and `Singularity.General.G5` give `KernelThreeEveryDim`. G7 and the complete case are not used. -/
theorem kernelThreeEveryDim_of_G5 (htem : localUniformization_inseparable.{u}) (h5 : G5.{u}) :
    KernelThreeEveryDim.{u} :=
  fun p hp m _ => kernelThreeInDim_of_regularCenterPthRootStep hp htem (h5 p m hp)

end Cells

section Converse

/-- **Local uniformization over the algebraically closed fields gives the model form** (the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Theorem 5.1.11 (the tower equivalence), part 3; Volume 9, Theorem 11.1.8, part 2). Let `p` be a prime. `Singularity.LocalUniformizationAlgClosedInDim p n` gives `Singularity.RegularCenterPthRootStep p n`. The field `L = K(a ^ (1/p))` is a function field of transcendence degree `n` over `k` (`Singularity.T7Assembly.hasLocalUniformization_of_step`), so `w` has local uniformization, and it gives a regular center that contains the image of `s` (`Singularity.T7Proof.hasRegularCenter_image_of_hasLocalUniformization`). -/
theorem regularCenterPthRootStep_of_algClosedInDim (hp : p.Prime)
    (h : LocalUniformizationAlgClosedInDim.{u} p n) : RegularCenterPthRootStep.{u} p n := by
  have : Fact p.Prime := ⟨hp⟩
  unfold RegularCenterPthRootStep
  intro k K _ _ _ _ _ hK htr V _ _ hV hres a _ L _ _ _ _ z hz hL W hW s hs
  refine T7Proof.hasRegularCenter_image_of_hasLocalUniformization hW ?_ hs
  exact T7Assembly.hasLocalUniformization_of_step hK htr V hV hres hz hL W hW
    fun hL' htrL _ _ _ _ => h k L hL' htrL W

/-- **G4 gives G5.** `Singularity.General.G4` gives `Singularity.General.G5`, with no hypothesis (`regularCenterPthRootStep_of_algClosedInDim`). -/
theorem G5_of_G4 (h4 : G4.{u}) : G5.{u} :=
  fun p m hp => regularCenterPthRootStep_of_algClosedInDim hp (h4 p m hp)

end Converse

section LayerI

/-- **Local uniformization in each transcendence degree from G5 at one prime.** Let `p` be a prime. Assume local uniformization in transcendence degree 2 and 3 over the fields of characteristic `p` (cited), the theorem of Temkin (cited), the change of the ground field in each transcendence degree `m ≥ 4` (G7 at `p`, open) and the model form `Singularity.RegularCenterPthRootStep p m` for each `m ≥ 4` (G5 at `p`, open). Then local uniformization holds in each transcendence degree over each field of characteristic `p`. The proof is a strong induction on `m`, as in `Singularity.General.localUniformizationInDim_of_kernelThree`, with the cells from `cellsTwoLeInDim_of_regularCenterPthRootStep`. -/
theorem localUniformizationInDim_of_regularCenterPthRootStep (hp : p.Prime)
    (h2 : LocalUniformizationInDim.{u} p 2) (h3 : LocalUniformizationInDim.{u} p 3)
    (htem : localUniformization_inseparable.{u})
    (hg : ∀ m, 4 ≤ m → LocalUniformizationAlgClosedInDim.{u} p m → LocalUniformizationInDim.{u} p m)
    (h5 : ∀ m, 4 ≤ m → RegularCenterPthRootStep.{u} p m) :
    ∀ m, LocalUniformizationInDim.{u} p m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h4 : m < 4
    · exact T0Induction.localUniformizationInDim_lt_four_of h2 h3 m h4
    · have h4m : 4 ≤ m := Nat.le_of_not_lt h4
      exact hg m h4m (localUniformizationAlgClosedInDim_of_lt_of_cells_two_le hp ih
        (cellsTwoLeInDim_of_regularCenterPthRootStep hp htem (h5 m h4m)))

/-- **G5 gives G4, with the cited theorems and G7** (the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Theorem 5.1.11 (the tower equivalence), part 4, in every dimension). Assume local uniformization in transcendence degree 2 and 3 for each prime `p` (cited: Lipman, Cossart and Piltant), the theorem of Temkin (cited) and `Singularity.General.G7` (open for `m ≥ 4`). Then `Singularity.General.G5` gives `Singularity.General.G4`. The complete case [KK09, Theorem 1.5] is not used. -/
theorem G4_of_G5 (h2 : ∀ p : ℕ, p.Prime → LocalUniformizationInDim.{u} p 2)
    (h3 : ∀ p : ℕ, p.Prime → LocalUniformizationInDim.{u} p 3)
    (htem : localUniformization_inseparable.{u}) (h7 : G7.{u}) (h5 : G5.{u}) : G4.{u} :=
  fun p m hp => .of_localUniformizationInDim (localUniformizationInDim_of_regularCenterPthRootStep hp
    (h2 p hp) (h3 p hp) htem (fun m _ => h7 p m hp) (fun m _ => h5 p m hp) m)

/-- **G3, G5 and G7 give G4.** The known inputs `Singularity.General.G3` give local uniformization in transcendence degree 2 and 3 (fields `luTwo` and `luThree`) and the theorem of Temkin (field `inseparable`). With `Singularity.General.G5` and `Singularity.General.G7` they give `Singularity.General.G4` (`G4_of_G5`). No other field of `KnownInputs` is used. -/
theorem G4_of_G3_G5_G7 (h3 : G3.{u}) (h5 : G5.{u}) (h7 : G7.{u}) : G4.{u} := by
  obtain ⟨K⟩ := h3
  exact G4_of_G5 (fun p _ => K.localUniformizationInDim_two p)
    (fun _ hp => K.localUniformizationInDim_three hp) K.inseparable h7 h5

/-- **G4 is G5, given G3 and G7** (the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Theorem 5.1.11 (the tower equivalence), parts 3 and 4, in every dimension). Assume `Singularity.General.G3` (cited) and `Singularity.General.G7` (open for `m ≥ 4`). Then `Singularity.General.G4` holds if and only if `Singularity.General.G5` holds. The direction from G4 to G5 needs no hypothesis (`G5_of_G4`). -/
theorem G4_iff_G5 (h3 : G3.{u}) (h7 : G7.{u}) : G4.{u} ↔ G5.{u} :=
  ⟨G5_of_G4, fun h5 => G4_of_G3_G5_G7 h3 h5 h7⟩

end LayerI

section Resolution

/-- **The assembly in dimension `n` with G5 in place of the cells** (G2.1). Let `p` be a prime. The known inputs, the model form `Singularity.RegularCenterPthRootStep p m` for each `m` with `4 ≤ m ≤ n` (open), the change of the ground field for each such `m` (open) and the patching statement in dimension `n` (open) give `ResolutionInDim p n`. The field `cell` of `Singularity.T0OpenInDim.T0OpenKernelsInDim p n` comes from `cellsTwoLeInDim_of_regularCenterPthRootStep` with the field `inseparable`. -/
theorem KnownInputs.resolutionInDim_of_regularCenterPthRootStep (K : KnownInputs.{u})
    (hp : p.Prime) (h5 : ∀ m, 4 ≤ m → m ≤ n → RegularCenterPthRootStep.{u} p m)
    (ground : ∀ m, 4 ≤ m → m ≤ n →
      LocalUniformizationAlgClosedInDim.{u} p m → LocalUniformizationInDim.{u} p m)
    (patch : PatchInDim.{u} p n) : ResolutionInDim.{u} p n :=
  resolutionInDim_of_openKernelsInDim hp (K.toOpenKernelsInDim hp
    (fun m h4 hmn => cellsTwoLeInDim_of_regularCenterPthRootStep hp K.inseparable (h5 m h4 hmn))
    ground patch)

/-- **G3, G5, G7 and G8 give G0.** G3, G5 and G7 give G4 (`G4_of_G3_G5_G7`), and G4, G7 and G8 give G0 (`Singularity.General.G0_of_G4_G7_G8`). G5 and G7 are open for `m ≥ 4`, and G8 is open for `n ≥ 4`. -/
theorem G0_of_G3_G5_G7_G8 (h3 : G3.{u}) (h5 : G5.{u}) (h7 : G7.{u}) (h8 : G8.{u}) : G0.{u} :=
  G0_of_G4_G7_G8 (G4_of_G3_G5_G7 h3 h5 h7) h7 h8

end Resolution

end Singularity.General
