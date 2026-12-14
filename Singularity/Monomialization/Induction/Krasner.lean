/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.Henselian
import Singularity.Valuation.T1HenselExtension

/-!
# Krasner's lemma

Item (H4) of Proposition 14.1.4 of Volume 10 of the handbook. Let `E ⊆ Ω` be a subfield, `α ∈ Ω` separable algebraic over `E` with `E`-conjugates `α = α_1, ..., α_m`, and `β ∈ Ω` with `|β - α| < |α - α_i|` for `2 ≤ i ≤ m`. Then `α ∈ E(β)^h`. If `E` is henselian and `β` is algebraic over `E`, then `α ∈ E(β)`.

## Main results

* `mem_of_absVal_sub_lt`: for every henselian `H ⊆ Ω` that contains `E` and `β`, `α ∈ H`.
* `mem_henselizationIn_of_absVal_sub_lt`: `α ∈ E(β)^h`.
* `mem_sup_adjoin_of_absVal_sub_lt`: if `E` is henselian and `β` is algebraic over `E`, then `α ∈ E(β)`.

## Choices

The `E`-conjugates of `α` are the roots in `Ω` of the minimal polynomial of `α` over `E`. The field `E(β)` is `E ⊔ k⟮β⟯`, and `E(β)^h` is `henselizationIn (E ⊔ k⟮β⟯)`. A subfield `H` is henselian in the sense of `Singularity.IsHenselianIn` for the absolute value of `Ω`. As in `Singularity/Monomialization/OneVariable/Conjugates.lean`, `Ω` is assumed algebraically closed (Proposition 14.1.1(a)). The book assumes `E` henselian in both statements; the first holds without it.

## The proof

The proof is the book's. Let `H` be henselian with `E ⊆ H` and `β ∈ H`, and suppose `α ∉ H`. Then the minimal polynomial of `α` over `H` has degree at least `2` and distinct roots, so `α` has an `H`-conjugate `α' ≠ α`. It is an `E`-conjugate. Conjugates over a henselian field have the same values (Proposition 13.3.2 (H3), `Singularity.valuation_aeval_eq_of_isConjRoot`), so `|β - α'| = |β - α|`. Then `|α - α'| ≤ max(|α - β|, |β - α'|) = |β - α| < |α - α'|`, a contradiction. The henselization `E(β)^h` is henselian (`isHenselianIn_henselizationIn`), and so is `E(β)` when `E` is henselian and `β` is algebraic over `E` (`Singularity.isHenselianIn_sup_adjoin`).
-/

open Polynomial NNReal IntermediateField

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **Proposition 14.1.4 (H4)**, Krasner's lemma over a henselian field. Let `E ⊆ H ⊆ Ω` with `H` henselian, let `α ∈ Ω` be separable over `E`, and let `β ∈ H` with `|β - α| < |α - α'|` for every `E`-conjugate `α' ≠ α` of `α`. Then `α ∈ H`. -/
theorem mem_of_absVal_sub_lt [IsAlgClosed (HahnSeries ℝ κ)]
    {E H : IntermediateField k (HahnSeries ℝ κ)} (hH : IsHenselianIn absVal H) (hEH : E ≤ H)
    {α β : HahnSeries ℝ κ} (hβ : β ∈ H) (hα : IsSeparable E α)
    (h : ∀ α', aeval α' (minpoly E α) = 0 → α' ≠ α → absVal (β - α) < absVal (α - α')) :
    α ∈ H := by
  classical
  let : Algebra E H := (inclusion hEH).toAlgebra
  have : IsScalarTower E H (HahnSeries ℝ κ) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : HenselianLocalRing
      (absVal.valuationSubring.comap (algebraMap H (HahnSeries ℝ κ))) := hH
  have hsep : IsSeparable H α := hα.tower_top H
  by_contra hαH
  set q := minpoly H α
  have hq1 : q.natDegree ≠ 1 := fun h1 => by
    obtain ⟨y, hy⟩ := minpoly.natDegree_eq_one_iff.1 h1
    exact hαH (hy ▸ y.2)
  have hq0 : q.natDegree ≠ 0 := (minpoly.natDegree_pos hsep.isIntegral).ne'
  set s := (q.map (algebraMap H (HahnSeries ℝ κ))).roots
  have hcard : s.toFinset.card = q.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots (Separable.map hsep)),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]
  obtain ⟨α', hα's, hne⟩ := Finset.exists_mem_ne (s := s.toFinset) (by omega) α
  have hroot : aeval α' q = 0 := by
    rw [aeval_def]
    exact (mem_roots_map (minpoly.ne_zero hsep.isIntegral)).1 (Multiset.mem_toFinset.1 hα's)
  have hE : aeval α' (minpoly E α) = 0 := by
    obtain ⟨r, hr⟩ := minpoly.dvd_map_of_isScalarTower E H α
    rw [← aeval_map_algebraMap H, hr, map_mul, hroot, zero_mul]
  have hconj : IsConjRoot H α α' := isConjRoot_of_aeval_eq_zero hsep.isIntegral hroot
  have hiso := valuation_aeval_eq_of_isConjRoot absVal hsep (IsAlgClosed.splits _) hconj
    (X - C ⟨β, hβ⟩)
  simp only [map_sub, aeval_X, aeval_C, IntermediateField.algebraMap_apply] at hiso
  have hle : absVal (α - α') ≤ max (absVal (α - β)) (absVal (β - α')) := by
    have := Valuation.map_add absVal (α - β) (β - α')
    rwa [sub_add_sub_cancel] at this
  rw [Valuation.map_sub_swap absVal β α', hiso, Valuation.map_sub_swap absVal α β,
    max_self] at hle
  exact (h α' hE hne).not_ge hle

/-- **Proposition 14.1.4 (H4)**, Krasner's lemma. Let `E ⊆ Ω`, let `α ∈ Ω` be separable over `E`, and let `β ∈ Ω` with `|β - α| < |α - α'|` for every `E`-conjugate `α' ≠ α` of `α`. Then `α ∈ E(β)^h`. -/
theorem mem_henselizationIn_of_absVal_sub_lt [IsAlgClosed (HahnSeries ℝ κ)]
    (E : IntermediateField k (HahnSeries ℝ κ)) {α β : HahnSeries ℝ κ} (hα : IsSeparable E α)
    (h : ∀ α', aeval α' (minpoly E α) = 0 → α' ≠ α → absVal (β - α) < absVal (α - α')) :
    α ∈ henselizationIn (E ⊔ k⟮β⟯) :=
  mem_of_absVal_sub_lt (isHenselianIn_henselizationIn (E ⊔ k⟮β⟯))
    (le_sup_left.trans (le_henselizationIn _))
    (le_henselizationIn _ ((le_sup_right : k⟮β⟯ ≤ E ⊔ k⟮β⟯) (mem_adjoin_simple_self k β))) hα h

/-- **Proposition 14.1.4 (H4)**, Krasner's lemma for `β` algebraic. Let `E ⊆ Ω` be henselian, let `α ∈ Ω` be separable over `E`, and let `β ∈ Ω` be algebraic over `E` with `|β - α| < |α - α'|` for every `E`-conjugate `α' ≠ α` of `α`. Then `α ∈ E(β)`. -/
theorem mem_sup_adjoin_of_absVal_sub_lt [IsAlgClosed (HahnSeries ℝ κ)]
    {E : IntermediateField k (HahnSeries ℝ κ)} (hE : IsHenselianIn absVal E)
    {α β : HahnSeries ℝ κ} (hα : IsSeparable E α) (hβ : IsAlgebraic E β)
    (h : ∀ α', aeval α' (minpoly E α) = 0 → α' ≠ α → absVal (β - α) < absVal (α - α')) :
    α ∈ E ⊔ k⟮β⟯ :=
  mem_of_absVal_sub_lt (isHenselianIn_sup_adjoin absVal hE hβ) le_sup_left
    ((le_sup_right : k⟮β⟯ ≤ E ⊔ k⟮β⟯) (mem_adjoin_simple_self k β)) hα h

end Singularity.Monomialization
