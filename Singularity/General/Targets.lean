/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Main
import Singularity.Valuation.T6Statements
import Singularity.Valuation.T0Statements
import Singularity.Valuation.T7Statements
import Singularity.Valuation.T0OpenInDim
import Singularity.General.G9Descent.Statements
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# The targets G0 to G12

This file is the index of the target tree for resolution of singularities in characteristic `p` in every dimension. It states the top target `Singularity.General.G0` and each top level target `Singularity.General.Gk` whose ingredients exist in Lean. Each statement is a definition of a proposition, not an axiom. This file proves none of them.

* Target: G0, G1, G2, G4, G5, G7, G8 and G9.
* Handbook: Volume 10, Chapter 0.
* Status: G0 is open for every prime `p` and every `n ≥ 4`, and known for `n ≤ 3`. G1 is proved on paper and not in Lean. G2 is proved in Lean (`Singularity.General.G2_holds`). G4, G5, G7, G8 and G9 are open.
* Source: the target tree, tracking issue #1227.

## The index

* G0. Resolution in every dimension. `G0`: for each prime `p` and each `n`, `ResolutionInDim p n`. Open for `n ≥ 4`.
* G1. Faithful statements and infrastructure. `G1`: G1.1 (G0 is the statement for `n ≥ 4`) and the bridges B3 (G1.3.3), B4 (G1.3.4) and B6 (G1.3.6). Proved on paper. Not proved in Lean. The bridges B1 (G1.3.1), B2 (G1.3.2) and B5 (G1.3.5) have no Lean form here. B1 and B2 need models that are schemes and the center of a valuation on a scheme, which Mathlib does not have (G1.5). B5 is a family of small lemmas on the form of the statements, not one statement.
* G2. Reductions. `G2`: the arrows of G2 that have a Lean form. These are G2.1 (the assembly), G2.2 (the reduction to rank 1), two arrows of G2.3 (the model form of the degree `p` step gives the cells with the theorem of Temkin, and Layer I gives the model form) and G2.6 (the discriminant of the Artin-Schreier core). Proved in Lean: `Singularity.General.G2_holds` in `G2Reductions/Arrows.lean`. The arrows G2.4, G2.5, G2.7 and G2.8 have no Lean form yet. They need alterations, quotients, quasi-excellent schemes or spreading out.
* G3. Known inputs. `Singularity.General.G3` in `G3Known/KnownInputs.lean`: the structure `KnownInputs` of the cited theorems G3.1 to G3.13 has an element. Known (cited).
* G4. Layer I. `G4`: for each prime `p` and each `m`, local uniformization in transcendence degree `m` over the algebraically closed fields of characteristic `p`. Open for `m ≥ 4`. The kernels K2 and K3 in every dimension are `Singularity.General.KernelTwoInDim` and `Singularity.General.KernelThreeInDim` in `G4LayerI/Kernels.lean`. The parts of the cells are in `G4LayerI/Parts.lean`.
* G5. The degree p step. `G5`: for each prime `p` and each `m`, the ascent along one purely inseparable step of degree `p` in the model form (`Singularity.RegularCenterPthRootStep p m`). Open for `m ≥ 4`. Issue G5-1 states it. `Singularity/General/G5DegreeP/Model.lean` proves that G4 gives G5, and that G5 with G3 and G7 gives G4.
* G6. Defect. `Singularity.General.G6` in `G6Defect/Statements.lean`: for each prime `p` and each `m`, local uniformization of the valuations of the open class `K3_m` over an algebraically closed field at a step of degree `p` (`Singularity.General.G6Defect.DegreePStepLocalUniformization p m`). It is not in this file, because `G6Defect/Statements.lean` imports this file. Open. G4 gives G6 (`Singularity.General.G6Defect.G6_of_G4`). The parts G6.1 to G6.4 and the two gaps of note 33 are stated in `G6Defect/Statements.lean`; G6.1(c) and Gap 1 are false in general (note 38).
* G7. Ground field. `G7`: for each prime `p` and each `m`, local uniformization in transcendence degree `m` over the algebraically closed fields gives it over each field of characteristic `p`. Open for `m ≥ 4`. `Singularity.General.GroundFieldInDim` and its forms are in `G7GroundField/Statements.lean`.
* G8. Patching. `G8`: for each prime `p` and each `n`, `Singularity.T0Statements.PatchInDim p n`. Open for `n ≥ 4`. The step form `Singularity.General.G8Patching.PatchStepInDim` is in `G8Patching/PatchStep.lean`. With the cited resolution in dimension 3, G8 is equivalent to the step form in each dimension `n ≥ 4` (`Singularity.General.KnownInputs.g8_iff_patchStep`).
* G9. Descent and alterations. `G9`: for each prime `p` and each `n`, the order `p` reduction core G9.5(a)' for `ℤ/p` in valuative local form (`Singularity.General.G9Descent.ZModPReductionInDim p n`): at the center of a `σ`-stable valuation, some `σ`-stable affine model with a regular center is in state (E1) or in Totaro's state (T). Open. The rest of G9 (the quotient resolution QRes, the normal `p`-Sylow statement NpS, the wild quotient statement FWQ and the descent) needs stacks and equivariant blowups. It has no Lean form yet.
* G10. Invariants. `Singularity.General.G10` in `G10Invariants/Statements.lean`: for each prime `p` and each `n`, each reduced hypersurface in a regular variety of dimension at most `n` over a perfect field has a resolving invariant. Open. Cossart's problem `IB_n` (G10.1), the monomial case (G10.5) and the degree `p` covers (G10.9) are in the same file.
* G11. Arcs. `Singularity.General.G11` in `G11Arcs/PthPower.lean` is the present form: the statement G11.3(a) for the arcs of `z ^ p = f`. This form is proved (`Singularity.General.G11Arcs.g11`). The later sub-targets of G11 are open.
* G12. Other approaches. Reserved.

## Main definitions

* `G0`: resolution of singularities in characteristic `p` in every dimension.
* `ResolutionIntegralInDim p n`: resolution of the integral varieties of dimension at most `n`.
* `G1`: G1.1 and the bridges B3, B4 and B6.
* `G2`: the arrows of G2 that have a Lean form.
* `G4`: Layer I, local uniformization over the algebraically closed fields in every transcendence degree.
* `G5`: the degree `p` step in the model form, in every transcendence degree.
* `G7`: the change of the ground field in every transcendence degree.
* `G8`: the patching statement in every dimension.
* `G9`: the order `p` reduction core G9.5(a)' in every dimension.

## Main results

* `G0_of_G4_G7_G8`: G4, G7 and G8 give G0. This is the definition of `PatchInDim` applied. The assembly `Singularity.T0OpenInDim.resolutionInDim_of_openKernelsInDim` (G2.1) gives `ResolutionInDim p n` from weaker hypotheses: the cells with `s ≥ 2` in place of G4, and G7 only for `4 ≤ m ≤ n`.
-/

universe u

open AlgebraicGeometry CategoryTheory

namespace Singularity.General

/-- **G0. Resolution in every dimension.** For each prime `p` and each `n`, each variety of dimension at most `n` over a field of characteristic `p` has a resolution (`Singularity.ResolutionInDim p n`). This is open for each `n ≥ 4`. It is known for `n ≤ 3` (Abhyankar, Lipman, Cossart and Piltant). -/
def G0 : Prop :=
  ∀ p n : ℕ, p.Prime → ResolutionInDim.{u} p n

/-- **Resolution of the integral varieties in dimension `n`.** Let `k` be a field with `CharP k p`. Each integral variety `X` over `k` of dimension at most `n` has a resolution. This is `Singularity.ResolutionInDim p n` for the varieties that are integral. Bridge B6 (`G1`) says that it gives `ResolutionInDim p n`. -/
def ResolutionIntegralInDim (p n : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f]
    [IsIntegral X], topologicalKrullDim X ≤ n → ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsResolution π

/-- **G1. Faithful statements and infrastructure** (note 20, G1.1 and G1.3). The conjunction of four statements.

1. G1.1: G0 holds if and only if `ResolutionInDim p n` holds for each prime `p` and each `n ≥ 4`. This follows from the definition, because `ResolutionInDim p n` is a statement on the varieties of dimension at most `n`.
2. Bridge B3 (G1.3.3; handbook Volume 9, Proposition 14.2.4 for `n = 4`): `ResolutionInDim p n` gives `LocalUniformizationInDim p m` for each `m ≤ n`. Proof on paper: let `s` be a finite subset of `V`. Choose a model of `K/k` that contains `s` and on which `V` has a center, resolve a projective closure, and take an affine open neighbourhood of the center of `V` on the resolution.
3. Bridge B4 (G1.3.4; handbook Volume 9, Proposition 14.7.6): for `n ≥ 3`, `ResolutionInDim p n` gives `Singularity.T0OpenInDim.T0OpenKernelsInDim p n`. This is the converse of the assembly G2.1. It shows that the hypotheses of the assembly are not stronger than its conclusion. The fields `two` and `three` need local uniformization in transcendence degree 2 and 3, so the statement asks `n ≥ 3`.
4. Bridge B6 (G1.3.6; handbook Volume 9, Proposition 14.2.2): resolution of the integral varieties (`ResolutionIntegralInDim p n`) gives resolution of all varieties. Proof on paper: take the disjoint union of the resolutions of the irreducible components.

Each part is proved on paper. Parts 2, 3 and 4 are not proved in Lean. The bridges B1, B2 and B5 have no Lean form here. This is a definition of a proposition, not an axiom. -/
def G1 : Prop :=
  (G0.{u} ↔ ∀ p n : ℕ, p.Prime → 4 ≤ n → ResolutionInDim.{u} p n) ∧
    (∀ p n : ℕ, p.Prime → ResolutionInDim.{u} p n → ∀ m ≤ n, LocalUniformizationInDim.{u} p m) ∧
    (∀ p n : ℕ, p.Prime → 3 ≤ n → ResolutionInDim.{u} p n →
      T0OpenInDim.T0OpenKernelsInDim.{u} p n) ∧
    (∀ p n : ℕ, p.Prime → ResolutionIntegralInDim.{u} p n → ResolutionInDim.{u} p n)

/-- **G2. Reductions** (note 20, G2). The conjunction of the arrows of G2 that have a Lean form. These arrows prove no open case. They fix the shape of the problem.

1. G2.1, the assembly: for a prime `p`, the open kernels `Singularity.T0OpenInDim.T0OpenKernelsInDim p n` give `ResolutionInDim p n`.
2. G2.2, the reduction to rank 1: local uniformization of the valuations of rank 1 in each transcendence degree `m ≤ n` gives `LocalUniformizationInDim p n` (`Singularity.RankOneReductionInDim p n`).
3. G2.3, part of (ii) gives (i): with the theorem of Temkin, the model form of the degree `p` step in transcendence degree `r + s` gives the cell `(r, s)` over the algebraically closed fields.
4. G2.3, (i) gives (ii): local uniformization over the algebraically closed fields in transcendence degree `m` gives the model form of the degree `p` step in transcendence degree `m`.
5. G2.6: in a commutative ring of characteristic `p`, the discriminant of `t ^ p + a t + b` is `(-1) ^ (p (p - 1) / 2) a ^ p`.

The arrows G2.4, G2.5, G2.7 and G2.8 have no Lean form yet. This is a definition of a proposition, not an axiom. `Singularity.General.G2_holds` proves it. -/
def G2 : Prop :=
  (∀ p n : ℕ, p.Prime → T0OpenInDim.T0OpenKernelsInDim.{u} p n → ResolutionInDim.{u} p n) ∧
    (∀ p n : ℕ, RankOneReductionInDim.{u} p n) ∧
    (∀ p r s : ℕ, p.Prime → localUniformization_inseparable.{u} →
      RegularCenterPthRootStep.{u} p (r + s) → LocalUniformizationCellAlgClosed.{u} p r s) ∧
    (∀ p m : ℕ, p.Prime → LocalUniformizationAlgClosedInDim.{u} p m →
      RegularCenterPthRootStep.{u} p m) ∧
    (∀ p : ℕ, p.Prime → ∀ (R : Type u) [CommRing R] [CharP R p] (a b : R),
      (Polynomial.X ^ p + Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial R).discr =
        (-1) ^ (p * (p - 1) / 2) * a ^ p)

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

/-- **G9. Descent and alterations: the order `p` reduction core** (note 20, G9.5(a)'; note 41, Section 6). For each prime `p` and each `n`, `Singularity.General.G9Descent.ZModPReductionInDim p n`. Let `k` be a perfect field of characteristic `p`, let `K/k` be a function field of transcendence degree `n`, let `σ` be a `k`-automorphism of `K` of order `p`, and let `V` be a valuation subring of `K` with `σ(V) = V`. Each `σ`-stable affine model `A₀ ⊆ V` with a regular center is contained in a `σ`-stable affine model `A ⊆ V` with a regular center, at which the automorphism that `σ` induces on the local ring is in state (E1) (the ideal of the fixed point scheme is principal) or in Totaro's state (T). At such a point the quotient is regular or a quotient singularity by `μ_p` (Totaro, arXiv 2407.02608 v2, Theorem 2.2).

This is the valuative local form of G9.5(a)'. The global form (after equivariant blowups each fixed point is in state (E1) or (T)) gives it, and it needs equivariant blowups, which Mathlib does not have. The earlier form with state (E1) only is false for `n = 2` and `p ≥ 5` (note 41, Theorem 2.10). G9.5(a)' is a conjecture [Q] for each `n ≥ 2`. The rest of G9 needs stacks and has no Lean form yet. This is a definition of a proposition, not an axiom. -/
def G9 : Prop :=
  ∀ p n : ℕ, p.Prime → G9Descent.ZModPReductionInDim.{u} p n

/-- **G4, G7 and G8 give G0.** For a prime `p`, G4 and G7 give local uniformization in each transcendence degree over each field of characteristic `p`, and G8 gives `ResolutionInDim p n`. -/
theorem G0_of_G4_G7_G8 (h4 : G4.{u}) (h7 : G7.{u}) (h8 : G8.{u}) : G0.{u} :=
  fun p n hp => h8 p n hp fun m _ => h7 p m hp (h4 p m hp)

end Singularity.General
