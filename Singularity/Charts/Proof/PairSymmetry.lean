/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.GaussTower
import Singularity.Charts.Rescaled
import Singularity.Charts.Proof.ColumnRank
import Singularity.Monomialization.Chart.Gauss
import Singularity.Monomialization.Induction.GaussNorm

/-!
# Witness `0` for a pair of axes is symmetric

Item R1(c) of the discharge of the witness hypothesis (H0) in the tight block of Lemma AB, in the
proof of Statement C (Volume 10, Section 21.3, issue #1435). Say that `y` has witness `0` over a
subfield `B` of `Ω` if `0` is a closest point of `B^alg` to `y`: `|y| ≤ |y - c|` for all
`c ∈ B^alg`. If `y` has witness `0` over `G` and `w` has witness `0` over `G(y)`, then `y` has
witness `0` over `G(w)`. So re-centring one tight axis keeps the witness `0` of the others.

## Main results

* `Charts.isGaussTuple_algHull_of_witness_zero`: witness `0` over `B` makes `y` a Gauss element
  of radius `|y|` over `B^alg`.
* `Charts.absVal_le_absVal_sub_of_isGaussTuple`: a Gauss element `y` of radius `|y|` over `K` has
  witness `0` over `K`.
* `Charts.IsGaussTuple.sumElim_swap`: a Gauss tuple `(a, b)` gives the Gauss tuple `(b, a)`.
* `Charts.absVal_le_absVal_sub_of_witness_zero_pair`: R1(c) for a pair.
* `Charts.absVal_le_absVal_sub_of_witness_zero_update`: R1(c) for axes `z` with `z_j` replaced.

## The proofs

Split a non-zero polynomial `p` over `B^alg` in `Ω`: `p(y) = a ∏ (y - r)` with every root `r` in
`B^alg`. Witness `0` gives `|y - r| = max(|y|, |r|)`, and `a ∏ (X - r)` has Gauss norm
`|a| ∏ max(|y|, |r|)` at radius `|y|`, so `|p(y)|` is the Gauss norm of `p`. Conversely, if
`|p(y)|` is the Gauss norm for a polynomial `p` over `K` vanishing at `c ∈ K^alg`, then the
termwise bounds `|y - r| ≤ max(|y|, |r|)` have equal positive products, so
`|y - c| = max(|y|, |c|) ≥ |y|`. For the pair, the Gauss tuple `(y, w)` over `G` is built in
one order and read off in the other. The radius `0` needs no splitting: a Gauss element of
radius `0` is `0`, and `|P(0)| = |P_0|`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Split

variable [IsAlgClosed κ] {F : IntermediateField k (HahnSeries ℝ κ)} {p : F[X]}

/-- A non-zero polynomial over `F`, split in `Ω`: `|p(z)| = |a| ∏ |z - r|` over its roots `r`. -/
private theorem absVal_aeval_eq_prod (z : HahnSeries ℝ κ) :
    absVal (aeval z p) = absVal (p.map (algebraMap F (HahnSeries ℝ κ))).leadingCoeff *
      ((p.map (algebraMap F (HahnSeries ℝ κ))).roots.map fun r => absVal (z - r)).prod := by
  have h := congrArg (eval z) (C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := p.map (algebraMap F (HahnSeries ℝ κ)))))
  rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map] at h
  rw [aeval_def, ← eval_map, ← h]
  simp [map_multiset_prod, Multiset.map_map]

/-- The Gauss norm of a split polynomial at a radius `s > 0`: `|a| ∏ max(s, |r|)`. -/
private theorem gaussNorm_map_eq_prod (hp : p ≠ 0) {s : ℝ≥0} (hs : 0 < s) :
    Monomialization.gaussNorm absVal s (p.map (algebraMap F (HahnSeries ℝ κ))) =
      absVal (p.map (algebraMap F (HahnSeries ℝ κ))).leadingCoeff *
        ((p.map (algebraMap F (HahnSeries ℝ κ))).roots.map fun r => max s (absVal r)).prod := by
  have hp' := (Polynomial.map_ne_zero_iff (algebraMap F (HahnSeries ℝ κ)).injective).2 hp
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := p.map (algebraMap F (HahnSeries ℝ κ))))]
  exact Monomialization.gaussNorm_C_mul_prod hs (leadingCoeff_ne_zero.2 hp') _

end Split

/-- **Witness `0` over an algebraic hull gives a Gauss element.** If `0` is a closest point of
`B^alg` to `y`, then `y` is a Gauss element of radius `|y|` over `B^alg`. -/
theorem isGaussTuple_algHull_of_witness_zero [IsAlgClosed κ]
    {B : IntermediateField k (HahnSeries ℝ κ)} {y : HahnSeries ℝ κ}
    (hy : ∀ c ∈ algHull B, absVal y ≤ absVal (y - c)) :
    IsGaussTuple (algHull B) (fun _ : Unit => y) fun _ => absVal y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · have h0 : ∀ p : (algHull B)[X],
        aeval (0 : HahnSeries ℝ κ) p = ((p.coeff 0 : algHull B) : HahnSeries ℝ κ) := by
      intro p
      rw [show (0 : HahnSeries ℝ κ) = algebraMap (algHull B) _ 0 from (map_zero _).symm,
        aeval_algebraMap_apply, coe_aeval_eq_eval, ← coeff_zero_eq_eval_zero]
      rfl
    refine isGaussTuple_of_forall (fun p i => ?_) fun p _ => ⟨0, by simp [h0]⟩
    rcases i with _ | i
    · simp [h0]
    · simp
  have hs : 0 < absVal y := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hy0)
  -- `|p(y)|` is the Gauss norm of `p` at radius `|y|`.
  have key : ∀ p : (algHull B)[X], absVal (aeval y p) = Monomialization.gaussNorm absVal
      (absVal y) (p.map (algebraMap (algHull B) (HahnSeries ℝ κ))) := by
    intro p
    rcases eq_or_ne p 0 with rfl | hp
    · simp [Monomialization.gaussNorm]
    rw [absVal_aeval_eq_prod, gaussNorm_map_eq_prod hp hs]
    congr 1
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun r hr => ?_)
    have hr' : r ∈ algHull B := mem_algHull_of_isAlgebraic ⟨p, hp, by
      rw [aeval_def, ← eval_map]
      exact (mem_roots ((Polynomial.map_ne_zero_iff
        (algebraMap (algHull B) (HahnSeries ℝ κ)).injective).2 hp)).1 hr⟩
    refine le_antisymm (Valuation.map_sub _ _ _) (max_le (hy r hr') ?_)
    calc absVal r = absVal (y - (y - r)) := by rw [sub_sub_cancel]
      _ ≤ max (absVal y) (absVal (y - r)) := Valuation.map_sub _ _ _
      _ = absVal (y - r) := max_eq_right (hy r hr')
  refine isGaussTuple_of_forall (fun p i => ?_) fun p _ => ?_
  · rw [key]
    simpa using Monomialization.le_gaussNorm (v := absVal) (r := absVal y)
      (p.map (algebraMap (algHull B) (HahnSeries ℝ κ))) i
  · obtain ⟨i, hi⟩ := Monomialization.exists_eq_gaussNorm (v := absVal) (r := absVal y)
      (p.map (algebraMap (algHull B) (HahnSeries ℝ κ)))
    exact ⟨i, by rw [key, ← hi, coeff_map]; rfl⟩

/-- **A Gauss element has witness `0` over the algebraic hull.** If `y` is a Gauss element of
radius `|y|` over `K`, then `0` is a closest point of `K^alg` to `y`. -/
theorem absVal_le_absVal_sub_of_isGaussTuple [IsAlgClosed κ]
    {K : IntermediateField k (HahnSeries ℝ κ)} {y : HahnSeries ℝ κ}
    (hy : IsGaussTuple K (fun _ : Unit => y) fun _ => absVal y)
    {c : HahnSeries ℝ κ} (hc : c ∈ algHull K) :
    absVal y ≤ absVal (y - c) := by
  classical
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have hs : 0 < absVal y := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hy0)
  obtain ⟨p, hp, hpc⟩ := mem_algHull.1 hc
  set q := p.map (algebraMap K (HahnSeries ℝ κ)) with hq
  have hq0 : q ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap K _).injective).2 hp
  -- `|p(y)|` is the Gauss norm of `p` at radius `|y|`.
  have hgn : absVal (aeval y p) = Monomialization.gaussNorm absVal (absVal y) q := by
    obtain ⟨i, -, hi⟩ := exists_absVal_aeval_eq_of_isGaussTuple hy hp
    refine (Monomialization.gaussNorm_eq_of (a := i) (fun j => ?_) ?_).symm
    · rw [hq, coeff_map]
      exact absVal_coeff_mul_le_of_isGaussTuple hy p j
    · rw [hq, coeff_map, hi]
      rfl
  rw [absVal_aeval_eq_prod, gaussNorm_map_eq_prod hp hs] at hgn
  have hlc : absVal q.leadingCoeff ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (leadingCoeff_ne_zero.2 hq0)
  have hcr : c ∈ q.roots := by
    rw [mem_roots hq0, IsRoot, hq, eval_map, ← aeval_def]
    exact hpc
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hcr
  rw [← hq, ht, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons] at hgn
  have hle : (t.map fun r => absVal (y - r)).prod ≤ (t.map fun r => max (absVal y) (absVal r)).prod :=
    Multiset.prod_map_le_prod_map _ _ fun r _ => Valuation.map_sub _ _ _
  have hpos : 0 < (t.map fun r => max (absVal y) (absVal r)).prod :=
    Multiset.prod_pos fun x hx => by
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hx
      exact hs.trans_le (le_max_left _ _)
  have h1 := mul_left_cancel₀ hlc hgn
  have h2 : max (absVal y) (absVal c) * (t.map fun r => max (absVal y) (absVal r)).prod ≤
      absVal (y - c) * (t.map fun r => max (absVal y) (absVal r)).prod :=
    h1 ▸ mul_le_mul' le_rfl hle
  exact (le_max_left _ _).trans (le_of_mul_le_mul_right h2 hpos)

/-- **Valuation independence of a pair is symmetric.** A Gauss tuple `(a, b)` over `G` gives the
Gauss tuple `(b, a)` over `G`. -/
theorem IsGaussTuple.sumElim_swap {G : IntermediateField k (HahnSeries ℝ κ)} {ι ι' : Type*}
    {a : ι → HahnSeries ℝ κ} {b : ι' → HahnSeries ℝ κ} {c : ι → ℝ≥0} {c' : ι' → ℝ≥0}
    (h : IsGaussTuple G (Sum.elim a b) (Sum.elim c c')) :
    IsGaussTuple G (Sum.elim b a) (Sum.elim c' c) := by
  have h' := h.comp (f := Sum.swap) Sum.swap_leftInverse.injective
  rwa [Sum.elim_swap, Sum.elim_swap] at h'

/-- **R1(c), the pair form.** If `y` has witness `0` over `G` and `w` has witness `0` over
`G(y)`, then `y` has witness `0` over `G(w)`. -/
theorem absVal_le_absVal_sub_of_witness_zero_pair [IsAlgClosed κ]
    {G : IntermediateField k (HahnSeries ℝ κ)} {y w : HahnSeries ℝ κ}
    (hy : ∀ c ∈ algHull G, absVal y ≤ absVal (y - c))
    (hw : ∀ c ∈ algHull (adjoinOne G y), absVal w ≤ absVal (w - c))
    {c : HahnSeries ℝ κ} (hc : c ∈ algHull (adjoinOne G w)) :
    absVal y ≤ absVal (y - c) := by
  have hyG := (isGaussTuple_algHull_of_witness_zero hy).mono (le_algHull G)
  have hwG := (isGaussTuple_algHull_of_witness_zero hw).mono (le_algHull (adjoinOne G y))
  have hpair := (hyG.sumElim hwG).sumElim_swap
  exact absVal_le_absVal_sub_of_isGaussTuple hpair.of_sumElim hc

/-- **R1(c) in axis form.** For axes `z` over `E` and `i ≠ j`: if `z i` has witness `0` over
`E(z_l : l ≠ i, j)` and the new axis `w'` has witness `0` over `E(z_l : l ≠ j)`, then `z i` keeps
witness `0` over `E(z'_l : l ≠ i)`, where `z'` is `z` with `z j` replaced by `w'`. -/
theorem absVal_le_absVal_sub_of_witness_zero_update [IsAlgClosed κ]
    {E : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ} {z : Fin e → HahnSeries ℝ κ}
    {i j : Fin e} (hij : i ≠ j) {w' : HahnSeries ℝ κ}
    (hy : ∀ c ∈ algHull (adjoinTuple E fun l : {l : Fin e // l ≠ i ∧ l ≠ j} => z l),
      absVal (z i) ≤ absVal (z i - c))
    (hw : ∀ c ∈ algHull (adjoinTuple E fun l : {l : Fin e // l ≠ j} => z l),
      absVal w' ≤ absVal (w' - c))
    {c : HahnSeries ℝ κ}
    (hc : c ∈ algHull (adjoinTuple E fun l : {l : Fin e // l ≠ i} => Function.update z j w' l)) :
    absVal (z i) ≤ absVal (z i - c) := by
  set G := adjoinTuple E fun l : {l : Fin e // l ≠ i ∧ l ≠ j} => z l
  have hEG : E ≤ G := fun _ hx => IntermediateField.subset_adjoin k _ (Or.inl hx)
  have h1 : adjoinOne G (z i) ≤ adjoinTuple E fun l : {l : Fin e // l ≠ j} => z l :=
    adjoinOne_le (IntermediateField.adjoin_le_iff.2 (Set.union_subset
      (fun _ hx => IntermediateField.subset_adjoin k _ (Or.inl hx))
      (Set.range_subset_iff.2 fun l =>
        IntermediateField.subset_adjoin k _ (Or.inr ⟨⟨l.1, l.2.2⟩, rfl⟩))))
      (IntermediateField.subset_adjoin k _ (Or.inr ⟨⟨i, hij⟩, rfl⟩))
  have h2 : (adjoinTuple E fun l : {l : Fin e // l ≠ i} => Function.update z j w' l) ≤
      adjoinOne G w' := by
    refine IntermediateField.adjoin_le_iff.2 (Set.union_subset
      (fun _ hx => le_adjoinOne G w' (hEG hx)) (Set.range_subset_iff.2 fun l => ?_))
    rcases eq_or_ne l.1 j with hl | hl
    · rw [hl, Function.update_self]
      exact mem_adjoinOne_self
    · rw [Function.update_of_ne hl]
      exact le_adjoinOne G w' (IntermediateField.subset_adjoin k _ (Or.inr ⟨⟨l.1, l.2, hl⟩, rfl⟩))
  exact absVal_le_absVal_sub_of_witness_zero_pair hy (fun c hc => hw c (algHull_mono h1 hc))
    (algHull_mono h2 hc)

end Singularity.Charts
