/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Main
import Singularity.Valuation.T6Statements
import Singularity.Valuation.T0Statements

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
* G3. Known inputs. Statement: issue G3-1 (the structure `KnownInputs` of the cited theorems G3.1 to G3.13). Known (cited).
* G4. Layer I. `G4`: for each prime `p` and each `m`, local uniformization in transcendence degree `m` over the algebraically closed fields of characteristic `p`. Open for `m ≥ 4`. Issue G4-1 adds the kernels K2 and K3 in every dimension.
* G5. The degree p step. Statement: issue G5-1 (the ascent along one purely inseparable step of degree `p`). Open for `m ≥ 4`.
* G6. Defect. Statement: not yet. It will be local uniformization across the immediate steps of degree `p` with defect in the cells with `s ≥ 2`. Open.
* G7. Ground field. `G7`: for each prime `p` and each `m`, local uniformization in transcendence degree `m` over the algebraically closed fields gives it over each field of characteristic `p`. Open for `m ≥ 4`. Issue G7-1 adds `GroundFieldInDim` and its forms.
* G8. Patching. `G8`: for each prime `p` and each `n`, `Singularity.T0Statements.PatchInDim p n`. Open for `n ≥ 4`.
* G9. Descent and alterations. Statement: not yet. It will be resolution through regular alterations and descent along the steps of order `p`. Open.
* G10. Invariants. Statement: not yet. Its form is not fixed. Open.
* G11. Arcs. Statement: issue G11.3-1 (the arcs of `z ^ p = f`). Open.
* G12. Other approaches. Reserved.

## Main definitions

* `G0`: resolution of singularities in characteristic `p` in every dimension.
* `G4`: Layer I, local uniformization over the algebraically closed fields in every transcendence degree.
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

/-- **G4. Layer I.** For each prime `p` and each `m`, local uniformization holds in transcendence degree `m` over the algebraically closed fields of characteristic `p` (`Singularity.LocalUniformizationAlgClosedInDim p m`). This is open for each `m ≥ 4`. Given the reductions of G2.2 and the proved cells with `s ≤ 1` (G4.1), it is the same as the kernel `K3_m(p)` for each `m ≥ 4`. -/
def G4 : Prop :=
  ∀ p m : ℕ, p.Prime → LocalUniformizationAlgClosedInDim.{u} p m

/-- **G7. Ground field.** For each prime `p` and each `m`, local uniformization in transcendence degree `m` over the algebraically closed fields of characteristic `p` gives local uniformization in transcendence degree `m` over each field of characteristic `p`. This is the statement `GF_m(p)`, the field `ground` of `Singularity.T0OpenInDim.T0OpenKernelsInDim`. It is known for `m ≤ 3` and open for each `m ≥ 4`. -/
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
