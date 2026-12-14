/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.SwapFrame

/-!
# The other axes of the Krasner swap frame

The axes `i ∉ {n, j}` of the swap frame `z'' = swapFrame z' n j y ω` in the tight block of
Lemma AB, in the proof of Statement C (Volume 10, Section 21.3, issue #1435). Here `z'` is hull
independent and `w = z' j` has witness `0`, the frame has the algebraic hull of `z'`, and `ω` has
witness `0` in it.

## Main results

* `Charts.isNonTightAxis_swapFrame_other`: S3c, a non-tight axis `z' i` stays non-tight if
  `x = z' n` is non-tight over `E(z'_l : l ≠ i, n, j)^alg`.
* `Charts.axisHull_swapFrame_of_pairLocal`: S3d, if `E(y, ω)^alg = E(x, w)^alg`, every other
  axis keeps its field `F_i`.

## The proofs

S3c counts `δ` (`Charts.delta_add`) along two towers from `H = E(z'_l : l ≠ i, n, j)` to
`E(z)^alg`. Through `x, w, z' i` the steps are `0 + 1 + 0`. Through `ω, y, z' i` the step of
`ω` is `1`, so a tight `z' i` would make the total `2`. S3d writes both fields `F_i` as
`H(a, b)^alg` and compares the pairs.
-/

open Cardinal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
variable {E : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}

/-- `E(z_l : l ≠ i, n, j)`, the field of the axes outside `i`, `n` and `j`. -/
noncomputable def adjoinOthers (E : IntermediateField k (HahnSeries ℝ κ))
    (z : Fin e → HahnSeries ℝ κ) (i n j : Fin e) : IntermediateField k (HahnSeries ℝ κ) :=
  adjoinTuple E fun l : {l : Fin e // l ≠ i ∧ l ≠ n ∧ l ≠ j} => z l

/-- For `i`, `n`, `j` distinct, `E(z_l : l ≠ i) = H(z n)(z j)` with `H = E(z_l : l ≠ i, n, j)`. -/
theorem adjoinTuple_ne_eq_adjoinOne_adjoinOne {z : Fin e → HahnSeries ℝ κ} {i n j : Fin e}
    (hin : i ≠ n) (hij : i ≠ j) (hnj : n ≠ j) :
    (adjoinTuple E fun l : {l : Fin e // l ≠ i} => z l) =
      adjoinOne (adjoinOne (adjoinOthers E z i n j) (z n)) (z j) := by
  have h1 : (adjoinTuple E fun l : {l : Fin e // l ≠ i} => z l) =
      adjoinOne (adjoinTuple E fun l : {l : Fin e // l ≠ i ∧ l ≠ j} => z l) (z j) :=
    adjoinTuple_subtype_eq_adjoinOne (by grind) z
  rw [h1, adjoinTuple_subtype_eq_adjoinOne (p := fun l => l ≠ i ∧ l ≠ n ∧ l ≠ j)
    (q := fun l => l ≠ i ∧ l ≠ j) (a := n) (by grind) z]
  rfl

theorem adjoinOthers_swapFrame (z' : Fin e → HahnSeries ℝ κ) {i n j : Fin e}
    (y ω : HahnSeries ℝ κ) :
    adjoinOthers E (swapFrame z' n j y ω) i n j = adjoinOthers E z' i n j :=
  congrArg (adjoinTuple E) (funext fun l => swapFrame_apply_of_ne z' l.2.2.1 l.2.2.2 y ω)

variable [IsAlgClosed κ]

private theorem one_lt_one_add_one : (1 : Cardinal) < 1 + 1 := by
  rw [one_add_one_eq_two]
  exact one_lt_two

/-- **S3c, the other non-tight axes stay non-tight**, if `x = z' n` is non-tight over `H^alg`,
`H = E(z'_l : l ≠ i, n, j)`. Over `H` the steps of `x, w, z' i` are `0 + 1 + 0`; the step of
`ω` is `1`, so `z' i` is not tight over `H(ω, y)^alg`. -/
theorem isNonTightAxis_swapFrame_other (hE : Algebra.trdeg k E < ℵ₀)
    {z' : Fin e → HahnSeries ℝ κ} {n j : Fin e} (hnj : n ≠ j) (hz' : IsHullIndependent E z')
    (hj' : IsWitnessZeroAxis E z' j) {y ω : HahnSeries ℝ κ}
    (hN : algHull (adjoinTuple E (swapFrame z' n j y ω)) = algHull (adjoinTuple E z'))
    (hω : IsWitnessZeroAxis E (swapFrame z' n j y ω) j) {i : Fin e} (hin : i ≠ n) (hij : i ≠ j)
    (hi : IsNonTightAxis E z' i)
    (hdrop : ∀ c ∈ algHull (adjoinOthers E z' i n j),
      distance (algHull (adjoinOthers E z' i n j)) (z' n) < absVal (z' n - c)) :
    IsNonTightAxis E (swapFrame z' n j y ω) i := by
  have hzi := isHullIndependent_of_algHull_eq hE hz' hN i
  have hωG := isHullIndependent_of_algHull_eq hE hz' hN j
  have hw := hz' j
  have h' := adjoinTuple_ne_eq_adjoinOne_adjoinOne (E := E) (z := z') hin hij hnj
  have h'' := adjoinTuple_ne_eq_adjoinOne_adjoinOne (E := E) (z := swapFrame z' n j y ω) hin hij hnj
  rw [adjoinOthers_swapFrame, swapFrame_apply_left z' hnj, swapFrame_apply_right,
    adjoinOne_comm (U := y) (a := ω)] at h''
  have hxj : algHull (adjoinOne (adjoinOthers E z' i n j) (z' n)) ≤ axisHull E z' j :=
    algHull_mono (adjoinOne_le (adjoinTuple_le_of_forall_mem
      (x := fun l : {l : Fin e // l ≠ i ∧ l ≠ n ∧ l ≠ j} => z' l) fun l =>
        mem_adjoinTuple E (fun l : {l : Fin e // l ≠ j} => z' l) ⟨l.1, l.2.2.2⟩)
      (mem_adjoinTuple E (fun l : {l : Fin e // l ≠ j} => z' l) ⟨n, hnj⟩))
  have hHj : algHull (adjoinOthers E z' i n j) ≤ axisHull E (swapFrame z' n j y ω) j := by
    rw [(swapFrame_eq_adjoinOne_pair z' hnj y ω).2.1]
    exact algHull_mono ((adjoinTuple_le_of_forall_mem
      (x := fun l : {l : Fin e // l ≠ i ∧ l ≠ n ∧ l ≠ j} => z' l) fun l => mem_adjoinTuple E
        (fun l : {l : Fin e // l ≠ n ∧ l ≠ j} => z' l) ⟨l.1, l.2.2⟩).trans (le_adjoinOne _ _))
  have hH : Algebra.trdeg k (adjoinOthers E z' i n j) < ℵ₀ :=
    (trdeg_adjoinTuple_le _).trans_lt (add_lt_aleph0 hE (natCast_lt_aleph0))
  unfold IsNonTightAxis at hi ⊢
  unfold IsWitnessZeroAxis at hω hj'
  rw [axisHull, h'] at hi
  rw [axisHull, h'', swapFrame_apply_of_ne z' hin hij] at hzi ⊢
  rw [swapFrame_apply_right] at hω hωG
  set H := adjoinOthers E z' i n j
  have hHx := trdeg_adjoinOne_lt_aleph0 hH (z' n)
  have t2 := delta_algHull_adjoinOne_add hHx (algHull_mono (le_adjoinOne H (z' n))) (z' j)
  have t3 := delta_algHull_adjoinOne_add (trdeg_adjoinOne_lt_aleph0 hHx (z' j))
    ((algHull_mono (le_adjoinOne H (z' n))).trans (algHull_mono (le_adjoinOne _ (z' j)))) (z' i)
  rw [delta_algHull_adjoinOne_eq_zero_of_forall hdrop,
    delta_algHull_adjoinOne_eq_one_of_witness_zero hHx (fun c hc => hj' c (hxj hc))
      (fun h => hw (hxj h)), zero_add] at t2
  rw [t2, delta_algHull_adjoinOne_eq_zero_of_forall hi, add_zero, ← h',
    ← adjoinTuple_eq_adjoinOne_ne z' i, ← hN, adjoinTuple_eq_adjoinOne_ne (swapFrame z' n j y ω) i,
    h'', swapFrame_apply_of_ne z' hin hij] at t3
  by_contra hna
  have hHω := trdeg_adjoinOne_lt_aleph0 hH ω
  have s2 := delta_algHull_adjoinOne_add hHω (algHull_mono (le_adjoinOne H ω)) y
  have s3 := delta_algHull_adjoinOne_add (trdeg_adjoinOne_lt_aleph0 hHω y)
    ((algHull_mono (le_adjoinOne H ω)).trans (algHull_mono (le_adjoinOne _ y))) (z' i)
  rw [delta_algHull_adjoinOne_eq_one_of_witness_zero hH (fun c hc => hω c (hHj hc))
    (fun h => hωG (hHj h))] at s2
  rw [s2, delta_algHull_adjoinOne_eq_one_of_not_forall (trdeg_adjoinOne_lt_aleph0 hHω y) hzi hna,
    t3] at s3
  refine (one_lt_one_add_one.trans_le ?_).ne s3
  gcongr
  exact le_self_add

omit [IsAlgClosed κ] in
/-- **S3d, pair-local swaps keep the other axis fields.** If `E(y, ω)^alg = E(z' n, z' j)^alg`,
then `F_i'' = F_i` for every `i ∉ {n, j}`. -/
theorem axisHull_swapFrame_of_pairLocal {z' : Fin e → HahnSeries ℝ κ} {n j : Fin e} (hnj : n ≠ j)
    {y ω : HahnSeries ℝ κ}
    (hloc : algHull (adjoinTuple E ![y, ω]) = algHull (adjoinTuple E ![z' n, z' j]))
    {i : Fin e} (hin : i ≠ n) (hij : i ≠ j) :
    axisHull E (swapFrame z' n j y ω) i = axisHull E z' i := by
  have key : ∀ {a b c d : HahnSeries ℝ κ},
      algHull (adjoinTuple E ![a, b]) = algHull (adjoinTuple E ![c, d]) →
      algHull (adjoinOne (adjoinOne (adjoinOthers E z' i n j) a) b) ≤
        algHull (adjoinOne (adjoinOne (adjoinOthers E z' i n j) c) d) := by
    intro a b c d h
    have hle : adjoinTuple E ![c, d] ≤ adjoinOne (adjoinOne (adjoinOthers E z' i n j) c) d :=
      IntermediateField.adjoin_le_iff.2 (Set.union_subset
        (fun _ hx => le_adjoinOne _ _ (le_adjoinOne _ _ (le_adjoinTuple E _ hx)))
        (Set.range_subset_iff.2 (Fin.forall_fin_two.2
          ⟨le_adjoinOne _ _ mem_adjoinOne_self, mem_adjoinOne_self⟩)))
    have hab : ∀ t ∈ adjoinTuple E ![a, b], t ∈ algHull (adjoinOne (adjoinOne _ c) d) :=
      fun t ht => algHull_mono hle (h ▸ le_algHull _ ht)
    refine (algHull_mono (adjoinOne_le (adjoinOne_le ?_ (hab a (mem_adjoinTuple E ![a, b] 0)))
      (hab b (mem_adjoinTuple E ![a, b] 1)))).trans (algHull_algHull _).le
    exact (le_adjoinOne _ c).trans ((le_adjoinOne _ d).trans (le_algHull _))
  rw [axisHull, axisHull, adjoinTuple_ne_eq_adjoinOne_adjoinOne hin hij hnj,
    adjoinTuple_ne_eq_adjoinOne_adjoinOne hin hij hnj, adjoinOthers_swapFrame,
    swapFrame_apply_left z' hnj, swapFrame_apply_right]
  exact le_antisymm (key hloc) (key hloc.symm)

end Singularity.Charts
