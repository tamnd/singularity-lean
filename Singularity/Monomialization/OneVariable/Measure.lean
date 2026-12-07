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
* `HenselizationInClosure l`: the inclusion of Proposition 13.3.2 (H1), `l^h` lies in the closure of `l` in `Ω`.

## Main results

* `distance_henselizationIn`: Lemma 15.1.3(b), `dist(U, l^h) = dist(U, l)`.
* `IsState.disc_henselizationIn`: Lemma 15.1.3(c), `B_l(U) = B_{l^h}(U)`.
* `measure_wellFounded`: Lemma 15.1.4, `ℕ ×ₗ ℕ` is well ordered, so the measure cannot decrease forever.

## What is not proved

Proposition 13.3.2 (H1) is not proved. Lemma 15.1.3(b) and (c) take its inclusion `HenselizationInClosure l` as a named hypothesis.
-/

universe u

namespace Singularity.Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The henselization `l^h` of the subfield `l` inside `Ω` (Definition 4.5.1), for the valuation ring of the absolute value of `Ω`, as a subfield of `Ω` over `k`. -/
noncomputable def henselizationIn (l : IntermediateField k (HahnSeries ℝ κ)) :
    IntermediateField k (HahnSeries ℝ κ) :=
  (henselization l Charts.absVal.valuationSubring).restrictScalars k

/-- The inclusion of Proposition 13.3.2 (H1) for `l`: every element of the henselization `l^h` is a limit of elements of `l`. It is not proved here, and results that use it take it as a hypothesis. -/
def HenselizationInClosure (l : IntermediateField k (HahnSeries ℝ κ)) : Prop :=
  ∀ c ∈ henselizationIn l, ∀ ε : NNReal, 0 < ε → ∃ c' ∈ l, Charts.absVal (c - c') < ε

/-- The subfield `l` lies in its henselization `l^h`. -/
theorem le_henselizationIn (l : IntermediateField k (HahnSeries ℝ κ)) : l ≤ henselizationIn l :=
  fun x hx => IntermediateField.algebraMap_mem (henselization l Charts.absVal.valuationSubring)
    (⟨x, hx⟩ : l)

/-- An element of `Ω` transcendental over `l` does not lie in `l^h`, which is separable algebraic over `l`. -/
theorem not_mem_henselizationIn {l : IntermediateField k (HahnSeries ℝ κ)} {U : HahnSeries ℝ κ}
    (hU : Transcendental l U) : U ∉ henselizationIn l := by
  intro h
  obtain ⟨x, -, rfl⟩ := (IntermediateField.mem_map _).1
    ((IntermediateField.mem_restrictScalars k).1 h)
  exact hU (mem_separableClosure_iff.1 x.2).isIntegral.isAlgebraic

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

variable {l : IntermediateField k (HahnSeries ℝ κ)} {U : HahnSeries ℝ κ}

/-- Lemma 15.1.3(b), with (H1): `dist(U, l^h) = dist(U, l)`, so no `c ∈ l^h` has `|U - c| < δ`. The book states it for a state `(l, U)`; it holds for every `U ∈ Ω`. -/
theorem distance_henselizationIn (hcl : HenselizationInClosure l) :
    distance (henselizationIn l) U = distance l U :=
  distance_eq_of_isDense (le_henselizationIn l) hcl

/-- Lemma 15.1.3(c), for a state `(l, U)` with (H1): `B_l(U) = B_{l^h}(U)`. -/
theorem IsState.disc_henselizationIn (h : IsState l U) (hcl : HenselizationInClosure l) :
    disc l U = disc (henselizationIn l) U :=
  disc_eq_of_isDense (le_henselizationIn l) hcl (not_mem_henselizationIn h.transcendental)

/-- Lemma 15.1.4, the lexicographic order on `ℕ²`, where the measure takes its values, is well founded. -/
theorem measure_wellFounded : WellFounded (α := ℕ ×ₗ ℕ) (· < ·) :=
  wellFounded_lt

end Singularity.Monomialization
