/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Abhyankar.Inequality
import Singularity.Monomialization.Main.ZeroDistance

/-!
# A finite set that determines the ranks

A step of the route from Statement F to Statement T (Question 25.2.2 of Volume 10 of the handbook, Section 19.3): the coefficient field `l` of the slice is to have the rational rank and the residue transcendence degree of the function field `L`. Both are controlled by finitely many elements of `L`.

For a subfield `L` of `Ω` finitely generated over `k`, take nonzero elements of `L` whose values are `ℚ`-independent and span the values of `L` up to torsion, and elements of `L` with `|f| ≤ 1` whose residues form a transcendence basis of the residue field of `L`. There are finitely many by Abhyankar's inequality. An element `t` with `|t - s| < |s|` has the value of `s`, and the residue of `s` when `|s| ≤ 1`. So a subfield `l` with such an approximation of each of these elements has `rr(l) ≥ rr(L)` and `s(l) ≥ s(L)`. If moreover every element of `l` is a limit of elements of `L`, as for `l ⊆ L^h`, the reverse inequalities hold as well.

## Main results

* `cardinalMk_le_ratRank`: a `ℚ`-independent set of values of nonzero elements of `l` has at most `rr(l)` elements.
* `cardinalMk_le_residueTrdeg`: an algebraically independent family of residues of elements of `l` has at most `s(l)` members.
* `exists_finset_determining_ranks_of_fg`: for `L` finitely generated over `k`, a finite set `S` of nonzero elements of `L` such that every subfield `l` whose elements are limits of elements of `L`, and which approximates each element of `S`, has `rr(l) = rr(L)` and `s(l) = s(L)`.
* `exists_finset_determining_ranks`: the same for a function field `L` in `Ω` and the function fields `l ⊆ L^h`, item T7 of the plan.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Cardinal
open scoped NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- A `ℚ`-independent set `B` of values of nonzero elements of `l` has at most `rr(l)` elements. -/
theorem cardinalMk_le_ratRank {l : IntermediateField k (HahnSeries ℝ κ)} {B : Set ℝ}
    (hB : LinearIndependent ℚ ((↑) : B → ℝ)) (hBl : ∀ γ ∈ B, ∃ f ∈ l, f ≠ 0 ∧ f.order = γ) :
    #B ≤ ratRank l := by
  rw [← rank_span_set hB]
  exact Submodule.rank_mono (Submodule.span_mono hBl)

/-- An algebraically independent family `w` of residues of elements `f` of `l` with `|f| ≤ 1` has at most `s(l)` members. -/
theorem cardinalMk_le_residueTrdeg {l : IntermediateField k (HahnSeries ℝ κ)} {T : Type u}
    {w : T → κ} (hw : AlgebraicIndependent k w) (hwl : ∀ t, w t ∈ residueSet l) :
    #T ≤ residueTrdeg l :=
  (AlgebraicIndependent.of_comp (x := fun t => (⟨w t, IntermediateField.subset_adjoin k _ (hwl t)⟩ :
    IntermediateField.adjoin k (residueSet l))) (IntermediateField.adjoin k (residueSet l)).val
    hw).cardinalMk_le_trdeg

/-- An element `t` with `|t - s| < |s|` has the absolute value of `s`. -/
theorem absVal_eq_of_absVal_sub_lt {s t : HahnSeries ℝ κ} (h : absVal (t - s) < absVal s) :
    absVal t = absVal s := by
  rw [Valuation.map_sub_swap] at h
  have := Valuation.map_sub_eq_of_lt_left absVal h
  rwa [sub_sub_cancel] at this

/-- For a subfield `L` of `Ω` finitely generated over `k` there is a finite set `S` of nonzero elements of `L` with the following property. Let `l` be a subfield of `Ω` whose elements are limits of elements of `L`, and which has, for each `s ∈ S`, an element `t` with `|t - s| < |s|`. Then `rr(l) = rr(L)` and `s(l) = s(L)`. -/
theorem exists_finset_determining_ranks_of_fg {L : IntermediateField k (HahnSeries ℝ κ)}
    (hL : L.FG) :
    ∃ S : Finset L, 0 ∉ S ∧ ∀ l : IntermediateField k (HahnSeries ℝ κ),
      (∀ z ∈ l, ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ L, absVal (z - c) < ε) →
      (∀ s ∈ S, ∃ t ∈ l, absVal (t - (s : HahnSeries ℝ κ)) < absVal (s : HahnSeries ℝ κ)) →
      ratRank l = ratRank L ∧ residueTrdeg l = residueTrdeg L := by
  obtain ⟨hr, hs, -⟩ := ratRank_add_residueTrdeg_le hL
  obtain ⟨B, hBL, hBi, hB⟩ := exists_linearIndependent_ratRank L
  obtain ⟨T, w, hwL, hwi, hT⟩ := exists_algebraicIndependent_residueTrdeg L
  have : Finite B := lt_aleph0_iff_finite.1 (hB ▸ hr)
  have : Finite T := lt_aleph0_iff_finite.1 (hT ▸ hs)
  choose x hxL hx0 hxo using fun γ : B => hBL γ γ.2
  choose W hW hWw using hwL
  have hW0 (t : T) : W t ≠ 0 := fun h => hwi.ne_zero t (by simp [← hWw t, h, residue])
  set S : Set L := Set.range (fun γ => (⟨x γ, hxL γ⟩ : L)) ∪
    Set.range (fun t => (⟨W t, (hW t).1⟩ : L)) with hSdef
  have hSf : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  refine ⟨hSf.toFinset, ?_, fun l hlL hlS => ?_⟩
  · rw [Set.Finite.mem_toFinset]
    rintro (⟨γ, hγ⟩ | ⟨t, ht⟩)
    · exact hx0 γ (by simpa using congrArg Subtype.val hγ)
    · exact hW0 t (by simpa using congrArg Subtype.val ht)
  have happrox (s : L) (hs : s ∈ S) :
      ∃ t ∈ l, absVal (t - (s : HahnSeries ℝ κ)) < absVal (s : HahnSeries ℝ κ) :=
    hlS s (hSf.mem_toFinset.2 hs)
  refine ⟨le_antisymm (ratRank_le_of_forall_exists_absVal_sub_lt hlL) ?_,
    le_antisymm (residueTrdeg_le_of_forall_exists_absVal_sub_lt hlL) ?_⟩
  · rw [hB]
    refine cardinalMk_le_ratRank hBi fun γ hγ => ?_
    obtain ⟨t, htl, hlt⟩ := happrox _ (Or.inl ⟨⟨γ, hγ⟩, rfl⟩)
    have hteq : absVal t = absVal (x ⟨γ, hγ⟩) := absVal_eq_of_absVal_sub_lt hlt
    have ht0 : t ≠ 0 := fun h0 => hx0 ⟨γ, hγ⟩ ((Valuation.zero_iff _).1 (by rw [← hteq, h0,
      Valuation.map_zero]))
    exact ⟨t, htl, ht0, (order_eq_of_absVal_eq ht0 (hx0 _) hteq).trans (hxo _)⟩
  · rw [hT]
    refine cardinalMk_le_residueTrdeg hwi fun t => ?_
    obtain ⟨u, hul, hlt⟩ := happrox _ (Or.inr ⟨t, rfl⟩)
    have hlt1 : absVal (u - W t) < 1 := hlt.trans_le (hW t).2
    refine ⟨u, ⟨hul, ?_⟩, (residue_eq_of_absVal_sub_lt_one hlt1).trans (hWw t)⟩
    calc absVal u = absVal (W t + (u - W t)) := by rw [add_sub_cancel]
      _ ≤ max (absVal (W t)) (absVal (u - W t)) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le (hW t).2 hlt1.le

/-- **Item T7 of the route from Statement F to Statement T.** For a function field `L` in `Ω` there is a finite set `S` of nonzero elements of `L` such that every function field `l ⊆ L^h` in `Ω` that has, for each `s ∈ S`, an element `t` with `|t - s| < |s|`, has `rr(l) = rr(L)` and `s(l) = s(L)`. -/
theorem exists_finset_determining_ranks {L : IntermediateField k (HahnSeries ℝ κ)}
    (hL : IsFunctionFieldIn L) :
    ∃ S : Finset L, 0 ∉ S ∧ ∀ l : IntermediateField k (HahnSeries ℝ κ), IsFunctionFieldIn l →
      (l : Set (HahnSeries ℝ κ)) ⊆ Charts.henselization L →
      (∀ s ∈ S, ∃ t ∈ l, absVal (t - (s : HahnSeries ℝ κ)) < absVal (s : HahnSeries ℝ κ)) →
      ratRank l = ratRank L ∧ residueTrdeg l = residueTrdeg L := by
  obtain ⟨S, hS0, hS⟩ := exists_finset_determining_ranks_of_fg hL.1
  exact ⟨S, hS0, fun l _ hlL => hS l fun z hz => (hlL hz).2⟩

end Singularity.Monomialization
