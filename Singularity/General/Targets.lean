/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Main
import Singularity.Valuation.T6Statements
import Singularity.Valuation.T0Statements
import Singularity.Valuation.T7Tower

/-!
# The targets G0 to G12

This file is the index of the target tree for resolution of singularities in characteristic `p` in every dimension. It states the top target `Singularity.General.G0` and each top level target `Singularity.General.Gk` whose ingredients exist in Lean. Each statement is a definition of a proposition, not an axiom. This file proves none of them.

* Target: G0, G1.1.
* Handbook: Volume 10, Chapter 0.
* Status: G0 is open for every prime `p` and every `n ≥ 4`, and known for `n ≤ 3`.
* Source: the target tree, tracking issue #1227.

## The index

* G0. Resolution in every dimension. `G0`: for each prime `p` and each `n`, `ResolutionInDim p n`. Open for `n ≥ 4`.
* G1. Faithful statements and infrastructure. Statement: not yet. It will state the bridges G1.3.1 to G1.3.6 as one proposition. Partly in Lean.
* G2. Reductions. Statement: not yet. It will be the conjunction of the arrows G2.1 to G2.8. The arrow G2.1 is in Lean: `Singularity.T0OpenInDim.resolutionInDim_of_openKernelsInDim`.
* G3. Known inputs. `Singularity.General.G3` in `G3Known/KnownInputs.lean`: the structure `KnownInputs` of the cited theorems G3.1 to G3.13 has an element. Known (cited).
* G4. Layer I. `G4`: for each prime `p` and each `m`, local uniformization in transcendence degree `m` over the algebraically closed fields of characteristic `p`. Open for `m ≥ 4`. The kernels K2 and K3 in every dimension are `Singularity.General.KernelTwoInDim` and `Singularity.General.KernelThreeInDim` in `G4LayerI/Kernels.lean`. The parts of the cells are in `G4LayerI/Parts.lean`.
* G5. The degree p step. `G5`: for each prime `p` and each `m`, the ascent along one purely inseparable step of degree `p` in the model form (`Singularity.RegularCenterPthRootStep p m`). Open for `m ≥ 4`. Issue G5-1 states it. `Singularity/General/G5DegreeP/Model.lean` proves that G4 gives G5, and that G5 with G3 and G7 gives G4.
* G6. Defect. Statement: not yet. It will be local uniformization across the immediate steps of degree `p` with defect in the cells with `s ≥ 2`. Open. The parts G6.1 to G6.4 and the two gaps of note 33 are stated in `G6Defect/Statements.lean`; G6.1(c) and Gap 1 are false in general (note 38).
* G7. Ground field. `G7`: for each prime `p` and each `m`, local uniformization in transcendence degree `m` over the algebraically closed fields gives it over each field of characteristic `p`. Open for `m ≥ 4`. `Singularity.General.GroundFieldInDim` and its forms are in `G7GroundField/Statements.lean`.
* G8. Patching. `G8`: for each prime `p` and each `n`, `Singularity.T0Statements.PatchInDim p n`. Open for `n ≥ 4`. The step form `Singularity.General.G8Patching.PatchStepInDim` is in `G8Patching/PatchStep.lean`. With the cited resolution in dimension 3, G8 is equivalent to the step form in each dimension `n ≥ 4` (`Singularity.General.KnownInputs.g8_iff_patchStep`).
* G9. Descent and alterations. Statement: not yet. It will be resolution through regular alterations and descent along the steps of order `p`. Open.
* G10. Invariants. `Singularity.General.G10` in `G10Invariants/Statements.lean`: for each prime `p` and each `n`, each reduced hypersurface in a regular variety of dimension at most `n` over a perfect field has a resolving invariant. Open. Cossart's problem `IB_n` (G10.1), the monomial case (G10.5) and the degree `p` covers (G10.9) are in the same file.
* G11. Arcs. `Singularity.General.G11` in `G11Arcs/PthPower.lean` is the present form: the statement G11.3(a) for the arcs of `z ^ p = f`. This form is proved (`Singularity.General.G11Arcs.g11`). The later sub-targets of G11 are open.
* G12. Other approaches. Reserved.

## Main definitions

* `G0`: resolution of singularities in characteristic `p` in every dimension.
* `G4`: Layer I, local uniformization over the algebraically closed fields in every transcendence degree.
* `G5`: the degree `p` step in the model form, in every transcendence degree.
* `G7`: the change of the ground field in every transcendence degree.
* `G8`: the patching statement in every dimension.

## Main results

* `G0_of_G4_G7_G8`: G4, G7 and G8 give G0. This is the definition of `PatchInDim` applied. The assembly `Singularity.T0OpenInDim.resolutionInDim_of_openKernelsInDim` (G2.1) gives `ResolutionInDim p n` from weaker hypotheses: the cells with `s ≥ 2` in place of G4, and G7 only for `4 ≤ m ≤ n`.
-/

universe u

namespace Singularity.General

/-- **G0. Resolution in every dimension.** For each prime `p` and each `n`, each variety of dimension at most `n` over a field of characteristic `p` has a resolution (`Singularity.ResolutionInDim p n`). This is open for each `n ≥ 4`. It is known for `n ≤ 3` (Abhyankar, Lipman, Cossart and Piltant). -/
def G0 : Prop :=
  ∀ p n : ℕ, p.Prime → ResolutionInDim.{u} p n

/-- **G4. Layer I.** For each prime `p` and each `m`, local uniformization holds in transcendence degree `m` over the algebraically closed fields of characteristic `p` (`Singularity.LocalUniformizationAlgClosedInDim p m`). This is open for each `m ≥ 4`. G4 gives the kernel `K3_m(p)` for each `m ≥ 4` with no hypothesis. The converse needs local uniformization in transcendence degree 2 and 3 (cited), the complete case [KK09, Theorem 1.5] (cited) and G7 (`Singularity.General.G4_iff_kernelThreeEveryDim`). Volume 10, Theorem 0.1.4 of the handbook names G4 as `K3_m(p)` for each `m ≥ 4`, and this equivalence connects the two forms. -/
def G4 : Prop :=
  ∀ p m : ℕ, p.Prime → LocalUniformizationAlgClosedInDim.{u} p m

/-- **G5. The degree p step.** For each prime `p` and each `m`, the ascent along one purely inseparable step of degree `p` holds in the model form (`Singularity.RegularCenterPthRootStep p m`, the statement T7^rc; handbook Volume 10, Definition 5.1.5, part 1, the ascent `Asc`). Let `k` be an algebraically closed field of characteristic `p`, let `K/k` be a function field of transcendence degree `m`, let `ν` be a valuation of `K/k` of rank 1 with residue field `k`, let `a ∈ K` not be a `p`-th power, and let `L = K(a ^ (1/p))` with the extension `w` of `ν`. If `ν` has a regular center on an affine model of `K/k` that contains a finite set `s`, then `w` has a regular center on an affine model of `L/k` that contains `s`. This is open for each `m ≥ 4`, where its open part is the cell 5 of T7 (the cells 2, 3 and 4 are proved in Lean). It is known for `m ≤ 3`.

The function field form (`Singularity.LocalUniformizationPthRootStep p m`, the statement T7: if `ν` has local uniformization, then `w` has local uniformization) is not used. The model form gives it (`Singularity.localUniformizationPthRootStep_of_regularCenterPthRootStep`; handbook Volume 10, Proposition 5.1.12, part 2). But the function field form and the theorem of Temkin are not known to give local uniformization, because the purely inseparable extension of Temkin depends on the finite set `s` (gap G1; handbook Volume 10, Proposition 5.1.12, part 4; note 36 of the target tree). The model form and the theorem of Temkin give local uniformization (handbook Volume 10, Theorem 5.1.11, part 4; `Singularity.hasLocalUniformization_of_regularCenterPthRootStep`). So `Singularity.General.G5_of_G4` and `Singularity.General.G4_of_G3_G5_G7` relate G5 to G4.

A proof of G5 must start from the given model of `K`. It may prepare this model only by operations that keep it inside the new model: blowups along the valuation, or the monomialization of finitely many elements of its regular local ring. A proof that first chooses a model of `K` by local uniformization of `K` proves only the function field form. This is a definition of a proposition, not an axiom. -/
def G5 : Prop :=
  ∀ p m : ℕ, p.Prime → RegularCenterPthRootStep.{u} p m

/-- **G7. Ground field.** For each prime `p` and each `m`, local uniformization in transcendence degree `m` over the algebraically closed fields of characteristic `p` gives local uniformization in transcendence degree `m` over each field of characteristic `p`. This is the statement `GF_m(p)`, the field `ground` of `Singularity.T0OpenInDim.T0OpenKernelsInDim`. It is known for `m ≤ 3` and open for each `m ≥ 4`. Volume 10, Theorem 0.1.4 of the handbook states G7 only for `m ≥ 4`. With the cited theorems in transcendence degree 2 and 3, the two forms are equivalent (`Singularity.General.G7GroundField.g7_iff_ground`). -/
def G7 : Prop :=
  ∀ p m : ℕ, p.Prime →
    LocalUniformizationAlgClosedInDim.{u} p m → LocalUniformizationInDim.{u} p m

/-- **G8. Patching.** For each prime `p` and each `n`, the patching statement in dimension `n` holds (`Singularity.T0Statements.PatchInDim p n`): local uniformization in each transcendence degree `m ≤ n` over the fields of characteristic `p` gives `ResolutionInDim p n`. This is known for `n ≤ 3` and open for each `n ≥ 4`. -/
def G8 : Prop :=
  ∀ p n : ℕ, p.Prime → T0Statements.PatchInDim.{u} p n

/-- **G4, G7 and G8 give G0.** For a prime `p`, G4 and G7 give local uniformization in each transcendence degree over each field of characteristic `p`, and G8 gives `ResolutionInDim p n`. -/
theorem G0_of_G4_G7_G8 (h4 : G4.{u}) (h7 : G7.{u}) (h8 : G8.{u}) : G0.{u} :=
  fun p n hp => h8 p n hp fun m _ => h7 p m hp (h4 p m hp)

end Singularity.General
