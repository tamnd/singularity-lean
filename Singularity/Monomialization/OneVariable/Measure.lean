/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.Disc
import Singularity.Monomialization.Valuation.Henselization
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Potential, root degree sum and measure

Definition 15.1.2 of Volume 10 of the handbook. For a state `(l, U)` and a non-zero `ψ ∈ l[Y]`, the potential `pot(l, U, ψ)` counts the zeros of `ψ` in the disc `B_l(U)` with multiplicity, the root degree sum `rds(l, ψ)` adds the degrees `[l^h(τ) : l^h]` over all zeros `τ` of `ψ` in `Ω` with multiplicity, and the measure is `μ(l, U, ψ) = (2 pot(l, U, ψ) + [|U| = 1], rds(l, ψ))`, ordered lexicographically.

The zeros of `ψ` in `Ω` with multiplicity are the multiset `Polynomial.roots` of the image of `ψ` in `Ω[Y]`. The henselization `l^h` is `henselizationIn l`, the field `Singularity.Monomialization.henselization` of `Valuation/Extension.lean` (Definition 4.5.1) for the valuation ring of the absolute value of `Ω`, read as a subfield over `k`, and `[l^h(τ) : l^h]` is the degree of the minimal polynomial of `τ` over `l^h`, the full degree with its inseparable part.

## Main definitions

* `henselizationIn l`: the henselization `l^h` of `l` inside `Ω`, as a subfield over `k`.
* `pot F U ψ`: Definition 15.1.2, the potential, the number of zeros of `ψ` in `B_F(U)`.
* `rootDegreeSum l ψ`: Definition 15.1.2, the root degree sum `rds(l, ψ)`.
* `measure l U ψ`: Definition 15.1.2, the measure `μ(l, U, ψ)` in `ℕ ×ₗ ℕ`.
* `HenselizationInClosure k κ`: the inclusion of Proposition 13.3.2 (H1) when `κ`, and so `Ω`, is algebraically closed, `l^h` lies in the closure of `l` in `Ω` for every subfield `l`.

## Main results

* `henselizationIn_mono`: Proposition 13.3.2, `F ⊆ F'` gives `F^h ⊆ F'^h`.
* `distance_henselizationIn`: Lemma 15.1.3(b), `dist(U, l^h) = dist(U, l)`.
* `IsState.disc_henselizationIn`: Lemma 15.1.3(c), `B_l(U) = B_{l^h}(U)`.
* `measure_wellFounded`: Lemma 15.1.4, `ℕ ×ₗ ℕ` is well ordered, so the measure cannot decrease forever.

## What is not proved

Proposition 13.3.2 (H1) is not proved. Lemma 15.1.3(b) and (c) take its inclusion `HenselizationInClosure k κ` as a named hypothesis, for `κ` algebraically closed.

## Choices

The book takes `Ω` algebraically closed (Proposition 14.1.1(a)), and (H1) needs this. For an arbitrary `κ` the inclusion fails: for `k = κ = ℚ` and `l = ℚ(t)`, the only cube root of unity in `Ω` is `1`, so every `l`-automorphism of the separable closure of `l` in `Ω` fixes `t^{1/3}`, which therefore lies in `henselizationIn l`, while `|t^{1/3} - c| ≥ e^{-1/3}` for every `c ∈ l`. So the lemmas that use (H1) ask that `κ` be algebraically closed. Then `Ω` is algebraically closed (Proposition 14.1.1(a), the instance `Singularity.T5HahnAlgClosed.instIsAlgClosedHahnSeries`), which makes the separable closure of `l` in `Ω` a Galois extension of `l` and `henselizationIn l` the henselization of the book.
-/

universe u

namespace Singularity.Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The henselization `l^h` of the subfield `l` inside `Ω` (Definition 4.5.1), for the valuation ring of the absolute value of `Ω`, as a subfield of `Ω` over `k`. -/
noncomputable def henselizationIn (l : IntermediateField k (HahnSeries ℝ κ)) :
    IntermediateField k (HahnSeries ℝ κ) :=
  (henselization l Charts.absVal.valuationSubring).restrictScalars k

variable (k κ) in
/-- The inclusion of Proposition 13.3.2 (H1): if `κ` is algebraically closed, so that `Ω` is algebraically closed, then for every subfield `l` every element of the henselization `l^h` is a limit of elements of `l`. It is not proved here, and results that use it take it as a hypothesis. Without it the inclusion can fail (see the module docstring). -/
def HenselizationInClosure : Prop :=
  IsAlgClosed κ → ∀ l : IntermediateField k (HahnSeries ℝ κ),
    ∀ c ∈ henselizationIn l, ∀ ε : NNReal, 0 < ε →
      ∃ c' ∈ l, Charts.absVal (c - c') < ε

/-- The subfield `l` lies in its henselization `l^h`. -/
theorem le_henselizationIn (l : IntermediateField k (HahnSeries ℝ κ)) : l ≤ henselizationIn l :=
  fun x hx => IntermediateField.algebraMap_mem (henselization l Charts.absVal.valuationSubring)
    (⟨x, hx⟩ : l)

/-- Proposition 13.3.2, for subfields `F ⊆ F'` of `Ω`: `F^h ⊆ F'^h`. -/
theorem henselizationIn_mono {F F' : IntermediateField k (HahnSeries ℝ κ)} (h : F ≤ F') :
    henselizationIn F ≤ henselizationIn F' :=
  henselization_mono _ h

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

/-- Lemma 15.1.3(b), for `κ` algebraically closed, with (H1): `dist(U, l^h) = dist(U, l)`, so no `c ∈ l^h` has `|U - c| < δ`. The book states it for a state `(l, U)`; it holds for every `U ∈ Ω`. -/
theorem distance_henselizationIn [IsAlgClosed κ]
    (hcl : HenselizationInClosure k κ) : distance (henselizationIn l) U = distance l U :=
  distance_eq_of_isDense (le_henselizationIn l) (hcl inferInstance l)

/-- Lemma 15.1.3(c), for a state `(l, U)` and `κ` algebraically closed, with (H1): `B_l(U) = B_{l^h}(U)`. -/
theorem IsState.disc_henselizationIn [IsAlgClosed κ] (h : IsState l U)
    (hcl : HenselizationInClosure k κ) : disc l U = disc (henselizationIn l) U :=
  disc_eq_of_isDense (le_henselizationIn l) (hcl inferInstance l)
    (not_mem_henselizationIn h.transcendental)

/-- Lemma 15.1.4, the lexicographic order on `ℕ²`, where the measure takes its values, is well founded. -/
theorem measure_wellFounded : WellFounded (α := ℕ ×ₗ ℕ) (· < ·) :=
  wellFounded_lt

end Singularity.Monomialization
