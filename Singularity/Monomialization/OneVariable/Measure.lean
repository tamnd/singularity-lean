/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.Disc
import Singularity.Monomialization.Valuation.Extension

/-!
# Potential, root degree sum and measure

Definition 15.1.2 of Volume 10 of the handbook. For a state `(l, U)` and a non-zero `ψ ∈ l[Y]`, the potential `pot(l, U, ψ)` counts the zeros of `ψ` in the disc `B_l(U)` with multiplicity, the root degree sum `rds(l, ψ)` adds the degrees `[l^h(τ) : l^h]` over all zeros `τ` of `ψ` in `Ω` with multiplicity, and the measure is `μ(l, U, ψ) = (2 pot(l, U, ψ) + [|U| = 1], rds(l, ψ))`, ordered lexicographically.

The zeros of `ψ` in `Ω` with multiplicity are the multiset `Polynomial.roots` of the image of `ψ` in `Ω[Y]`. The henselization `l^h` is `henselizationIn l`, the field `Singularity.Monomialization.henselization` of `Valuation/Extension.lean` (Definition 4.5.1) for the valuation ring of the absolute value of `Ω`, read as a subfield over `k`, and `[l^h(τ) : l^h]` is the degree of the minimal polynomial of `τ` over `l^h`, the full degree with its inseparable part.

## Main definitions

* `henselizationIn l`: the henselization `l^h` of `l` inside `Ω`, as a subfield over `k`.
* `pot F U ψ`: Definition 15.1.2, the potential, the number of zeros of `ψ` in `B_F(U)`.
* `rootDegreeSum l ψ`: Definition 15.1.2, the root degree sum `rds(l, ψ)`.
* `measure l U ψ`: Definition 15.1.2, the measure `μ(l, U, ψ)` in `ℕ ×ₗ ℕ`.
-/

universe u

namespace Singularity.Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The henselization `l^h` of the subfield `l` inside `Ω` (Definition 4.5.1), for the valuation ring of the absolute value of `Ω`, as a subfield of `Ω` over `k`. -/
noncomputable def henselizationIn (l : IntermediateField k (HahnSeries ℝ κ)) :
    IntermediateField k (HahnSeries ℝ κ) :=
  (henselization l Charts.absVal.valuationSubring).restrictScalars k

open scoped Classical in
/-- Definition 15.1.2, the potential `pot(F, U, ψ)`: the number of zeros of `ψ` in the disc `B_F(U)`, counted with multiplicity. -/
noncomputable def pot (F : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ)
    (ψ : Polynomial F) : ℕ :=
  Multiset.card (((ψ.map (algebraMap F (HahnSeries ℝ κ))).roots).filter (· ∈ disc F U))

/-- Definition 15.1.2, the root degree sum `rds(l, ψ) = ∑_τ [l^h(τ) : l^h]` over the zeros `τ` of `ψ` in `Ω`, counted with multiplicity, where the degree includes the inseparable degree. -/
noncomputable def rootDegreeSum (l : IntermediateField k (HahnSeries ℝ κ)) (ψ : Polynomial l) :
    ℕ :=
  (((ψ.map (algebraMap l (HahnSeries ℝ κ))).roots).map fun τ =>
    (minpoly (henselizationIn l) τ).natDegree).sum

open scoped Classical in
/-- Definition 15.1.2, the measure `μ(l, U, ψ) = (2 pot(l, U, ψ) + [|U| = 1], rds(l, ψ))`, ordered lexicographically. The first entry is the first measure entry. -/
noncomputable def measure (l : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ)
    (ψ : Polynomial l) : ℕ ×ₗ ℕ :=
  toLex (2 * pot l U ψ + if Charts.absVal U = 1 then 1 else 0, rootDegreeSum l ψ)

end Singularity.Monomialization
