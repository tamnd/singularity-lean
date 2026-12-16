/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic
import Singularity.Monomialization.OneVariable.Cases
import Singularity.Monomialization.Valuation.MaximalImmediate

/-!
# Krasner pairs and values

Proposition 15.4.7 of Volume 10 of the handbook. Let `(l, U)` be a state and `(a, j)` a Krasner pair. If `l(U) / l` is immediate, then `|U| < 1`. In case T, `a ∉ l^h`. In case W-out, `l(a)(U) / l(a)` is not immediate, so in a wild step with `l(a)(U) / l(a)` immediate the pair is in case W-in.

## Main results

* `exists_absVal_sub_lt_of_isImmediate`: Theorem 4.6.4(a) in `Ω`, if `F(U) / F` is immediate and `U ∉ F`, every `|U - c|`, `c ∈ F`, is beaten by some `|U - c'|`, `c' ∈ F`.
* `isImmediate_of_forall_exists_absVal_sub_lt`: the converse, if every non-zero `y ∈ L` has some `c ∈ F` with `|y - c| < |y|`, then `L / F` is immediate.
* `IsState.absVal_lt_one_of_isImmediate`: Proposition 15.4.7(a), if `l(U) / l` is immediate, then `|U| < 1`.
* `IsKrasnerPair.not_mem_henselizationIn`: Proposition 15.4.7(b), for `Ω` algebraically closed, in case T, `a ∉ l^h`.
* `IsKrasnerPair.not_isImmediate_of_isCaseWOut`: Proposition 15.4.7(c), in case W-out, `l(a)(U) / l(a)` is not immediate.
* `IsKrasnerPair.isCaseWIn_of_isImmediate`: Proposition 15.4.7(c), a Krasner pair with `j ≥ 1` and `l(a)(U) / l(a)` immediate is in case W-in.

## Choices

As in `OneVariable/Defect.lean`, the valuation of a subfield of `Ω` is the restriction of the valuation ring of the absolute value of `Ω`, and `F(U) / F` is immediate when `IsImmediate`, Definition 4.4.2, holds for the restriction to `F(U)`. Case T is the Krasner pair `(a, 0)`. The book proves (a) from Proposition 15.4.6, `Ū ∉ κ_l`; the proof here uses Theorem 4.6.4(a) and the state condition `|U - c| ≥ 1` for `c ∈ l` when `|U| = 1` directly, which is the same argument.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {l F : IntermediateField k (HahnSeries ℝ κ)} {U a : HahnSeries ℝ κ} {p j : ℕ}

/-- Theorem 4.6.4(a) in `Ω`: let `F(U) / F` be immediate for the restriction of the absolute value of `Ω`, and `U ∉ F`. Then for every `c ∈ F` some `c' ∈ F` has `|U - c'| < |U - c|`. -/
theorem exists_absVal_sub_lt_of_isImmediate
    (hI : IsImmediate F
      (absVal.valuationSubring.comap (IntermediateField.adjoin F {U}).val.toRingHom))
    (hU : U ∉ F) {c : HahnSeries ℝ κ} (hc : c ∈ F) :
    ∃ c' ∈ F, absVal (U - c') < absVal (U - c) := by
  set L := IntermediateField.adjoin F {U}
  have hUL : U ∈ L := IntermediateField.subset_adjoin F {U} rfl
  have hx : (⟨U, hUL⟩ : L) ∉ Set.range (algebraMap F L) := fun ⟨d, hd⟩ => hU (by
    have hd' : (d : HahnSeries ℝ κ) = U := congrArg Subtype.val hd
    exact hd' ▸ d.2)
  obtain ⟨c', hc'⟩ := exists_valuation_sub_lt hI hx ⟨c, hc⟩
  set b : L := ⟨U, hUL⟩ - algebraMap F L ⟨c, hc⟩
  have hb0 : b ≠ 0 := sub_ne_zero.2 fun h => hx ⟨⟨c, hc⟩, h.symm⟩
  have hUc : U - c ≠ 0 := sub_ne_zero.2 fun h => hU (h ▸ hc)
  have hlt := ((Singularity.valuation_comap_lt_one_iff absVal.valuationSubring L.val.toRingHom
    ((⟨U, hUL⟩ - algebraMap F L c') / b)).trans
      (Valuation.isEquiv_valuation_valuationSubring absVal).lt_one_iff_lt_one.symm).1 (by
      rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb0))]
      exact hc')
  rw [show L.val.toRingHom ((⟨U, hUL⟩ - algebraMap F L c') / b) = (U - c') / (U - c) from rfl,
    map_div₀, div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hUc))] at hlt
  exact ⟨c', c'.2, hlt⟩


/-- Theorem 4.6.4(a) in `Ω`, the converse: if every non-zero `y ∈ L` has some `c ∈ F` with `|y - c| < |y|`, then `L / F` is immediate for the restriction of the absolute value of `Ω`. -/
theorem isImmediate_of_forall_exists_absVal_sub_lt {L : IntermediateField F (HahnSeries ℝ κ)}
    (h : ∀ y ∈ L, y ≠ 0 → ∃ c ∈ F, absVal (y - c) < absVal y) :
    IsImmediate F (absVal.valuationSubring.comap L.val.toRingHom) := by
  refine isImmediate_iff.2 fun y hy => ?_
  have hy0 : (y : HahnSeries ℝ κ) ≠ 0 := fun h0 => hy (Subtype.ext h0)
  obtain ⟨c, hc, hlt⟩ := h y y.2 hy0
  refine ⟨⟨c, hc⟩, ?_⟩
  have h1 := (Singularity.valuation_comap_lt_one_iff absVal.valuationSubring L.val.toRingHom
    ((y - algebraMap F L ⟨c, hc⟩) / y)).2
    ((Valuation.isEquiv_valuation_valuationSubring absVal).lt_one_iff_lt_one.1 (by
      rw [show L.val.toRingHom ((y - algebraMap F L ⟨c, hc⟩) / y) =
          ((y : HahnSeries ℝ κ) - c) / y from rfl, map_div₀,
        div_lt_one₀ (absVal.pos_iff.2 hy0)]
      exact hlt))
  rwa [map_div₀, div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))] at h1

/-- **Proposition 15.4.7(a).** Let `(l, U)` be a state. If `l(U) / l` is immediate, then `|U| < 1`. If `|U| = 1`, the state condition gives `|U - c| ≥ 1` for every `c ∈ l`, while Theorem 4.6.4(a) gives `c ∈ l` with `|U - c| < |U - 0| = 1`. -/
theorem IsState.absVal_lt_one_of_isImmediate (hs : IsState l U)
    (hI : IsImmediate l
      (absVal.valuationSubring.comap (IntermediateField.adjoin l {U}).val.toRingHom)) :
    absVal U < 1 := by
  rcases hs.absVal_lt_or with h | ⟨h1, h⟩
  · exact h
  obtain ⟨c, hc, hlt⟩ := exists_absVal_sub_lt_of_isImmediate hI
    (fun hU => hs.transcendental (isAlgebraic_algebraMap (⟨U, hU⟩ : l))) (zero_mem l)
  rw [sub_zero] at hlt
  exact ((h c hc).not_gt (hlt.trans_eq h1)).elim

/-- **Proposition 15.4.7(b).** Let `Ω` be algebraically closed and `(a, 0)` a Krasner pair for `(l, U)`, that is, a pair in case T. Then `a ∉ l^h`: by (K3), `|U - a| < δ`, and by Lemma 15.1.3(b) no element of `l^h` is that close to `U`. -/
theorem IsKrasnerPair.not_mem_henselizationIn [IsAlgClosed (HahnSeries ℝ κ)]
    (hK : IsKrasnerPair p l U a 0) : a ∉ henselizationIn l := fun ha =>
  (distance_le ha).not_gt (by rw [distance_henselizationIn]; exact hK.absVal_sub_lt)

/-- **Proposition 15.4.7(c).** In case W-out, the extension `l(a)(U) / l(a)` is not immediate. Some `c ∈ l(a)` has `|U - c| ∉ |l(a)^×|`. If the extension were immediate, Theorem 4.6.4(a) would give `c' ∈ l(a)` with `|U - c'| < |U - c|`, and then `|c' - c| = |U - c|` would lie in `|l(a)^×|`. -/
theorem IsKrasnerPair.not_isImmediate_of_isCaseWOut (hK : IsKrasnerPair p l U a j)
    (hW : IsCaseWOut l U a j) :
    ¬ IsImmediate (adjoinOne l a)
      (absVal.valuationSubring.comap (IntermediateField.adjoin (adjoinOne l a) {U}).val.toRingHom) :=
    fun hI => by
  obtain ⟨-, c, hc, hv⟩ := hW
  have hU : U ∉ adjoinOne l a := fun h => transcendental_adjoinOne hK.isState.transcendental
    hK.isSeparable.isIntegral.isAlgebraic (isAlgebraic_algebraMap (⟨U, h⟩ : adjoinOne l a))
  obtain ⟨c', hc', hlt⟩ := exists_absVal_sub_lt_of_isImmediate hI hU hc
  refine hv ⟨c' - c, sub_mem hc' hc, fun h0 => ?_, ?_⟩
  · rw [sub_eq_zero.1 h0] at hlt
    exact hlt.false
  · rw [show c' - c = (U - c) - (U - c') by ring, Valuation.map_sub_eq_of_lt_left _ hlt]

/-- **Proposition 15.4.7(c)**, the consequence: a Krasner pair `(a, j)` with `j ≥ 1` for which `l(a)(U) / l(a)` is immediate is in case W-in. -/
theorem IsKrasnerPair.isCaseWIn_of_isImmediate (hK : IsKrasnerPair p l U a j) (hj : 1 ≤ j)
    (hI : IsImmediate (adjoinOne l a)
      (absVal.valuationSubring.comap (IntermediateField.adjoin (adjoinOne l a) {U}).val.toRingHom)) :
    IsCaseWIn l U a j :=
  ⟨hj, fun c hc => by_contra fun hv => hK.not_isImmediate_of_isCaseWOut ⟨hj, c, hc, hv⟩ hI⟩

end Singularity.Monomialization
