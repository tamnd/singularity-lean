/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.SwapKrasner

/-!
# The frame change of the Krasner swap

The axes of the swap frame `z'' = swapFrame z' n j y ω` in the tight block of Lemma AB, in the
proof of Statement C (Volume 10, Section 21.3, issue #1435). Here `z'` is hull independent,
`x = z' n` is non-tight and `w = z' j` has witness `0`. If the frame has the algebraic hull of
`z'` and `ω` has witness `0` in it, then the frame is hull independent and `y` is non-tight,
both in the frame and over the axes outside `n` and `j`.

## Main results

* `Charts.isHullIndependent_of_algHull_eq`: S3a, a tuple with the algebraic hull of a hull
  independent tuple is hull independent.
* `Charts.isNonTightAxis_swapFrame_self`: S3b, the axis `y` of the frame is non-tight.
* `Charts.forall_distance_lt_of_swapFrame`: S3e, `y` is non-tight over `E(z'_l : l ≠ n, j)^alg`.

## The proofs

S3a counts transcendence degrees: `trdeg_k E(z) = trdeg_k E + e` for hull independent `z`,
while `trdeg_k E(z'') ≤ trdeg_k E + (e - 1)` if some `z'' i` is algebraic over the other axes.
S3b and S3e count `δ` (`Charts.delta_add`) along two towers from a common base to
`E(z)^alg`. An axis of witness `0` over a field has witness `0` over every subfield, so its step
has `δ = 1`, and a non-tight step has `δ = 0`. Through the axes of `z'` the total is `1`, and
through those of `z''` a tight step for the axis in question would make it `2`.
-/

open Cardinal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
variable {E : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}

/-- `E(z_l : l ≠ n, j)`, the field of the axes outside `n` and `j`. -/
noncomputable def adjoinRest (E : IntermediateField k (HahnSeries ℝ κ))
    (z : Fin e → HahnSeries ℝ κ) (n j : Fin e) : IntermediateField k (HahnSeries ℝ κ) :=
  adjoinTuple E fun l : {l : Fin e // l ≠ n ∧ l ≠ j} => z l

/-- `E(z_l : q l) = E(z_l : p l)(z a)` when `q l ↔ l = a ∨ p l`. -/
theorem adjoinTuple_subtype_eq_adjoinOne {p q : Fin e → Prop} {a : Fin e}
    (h : ∀ l, q l ↔ l = a ∨ p l) (z : Fin e → HahnSeries ℝ κ) :
    (adjoinTuple E fun l : {l : Fin e // q l} => z l) =
      adjoinOne (adjoinTuple E fun l : {l : Fin e // p l} => z l) (z a) := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 (Set.union_subset
      (fun _ hx => le_adjoinOne _ _ (le_adjoinTuple E _ hx))
      (Set.range_subset_iff.2 fun ⟨l, hl⟩ => ?_)))
    (adjoinOne_le (adjoinTuple_le_of_forall_mem fun l =>
      mem_adjoinTuple E (fun l : {l : Fin e // q l} => z l) ⟨l.1, (h l.1).2 (Or.inr l.2)⟩)
      (mem_adjoinTuple E (fun l : {l : Fin e // q l} => z l) ⟨a, (h a).2 (Or.inl rfl)⟩))
  rcases (h l).1 hl with rfl | hl
  · exact mem_adjoinOne_self
  · exact le_adjoinOne _ _ (mem_adjoinTuple E (fun l : {l : Fin e // p l} => z l) ⟨l, hl⟩)

/-- `trdeg_k E(x) ≤ trdeg_k E + |ι|` for a finite tuple `x`. -/
theorem trdeg_adjoinTuple_le {ι : Type*} [Finite ι] (x : ι → HahnSeries ℝ κ) :
    Algebra.trdeg k (adjoinTuple E x) ≤ Algebra.trdeg k E + Nat.card ι := by
  induction ι using Finite.induction_empty_option with
  | @of_equiv ι₁ ι₂ σ ih =>
    have h := ih (x ∘ σ)
    rwa [Nat.card_congr σ, show adjoinTuple E (x ∘ σ) = adjoinTuple E x by
      simp only [adjoinTuple, σ.surjective.range_comp]] at h
  | h_empty => rw [adjoinTuple_of_isEmpty, Nat.card_of_isEmpty, Nat.cast_zero, add_zero]
  | @h_option ι _ ih =>
    rw [adjoinTuple_option, Finite.card_option, Nat.cast_add, Nat.cast_one, ← add_assoc]
    by_cases hx : IsAlgebraic (adjoinTuple E (x ∘ some)) (x none)
    · rw [trdeg_adjoinOne_of_isAlgebraic hx]
      exact (ih _).trans le_self_add
    · rw [trdeg_adjoinOne_of_transcendental hx]
      gcongr
      exact ih _

/-- `trdeg_k E + |ι| ≤ trdeg_k E(x)` for a finite hull independent tuple `x`. -/
theorem le_trdeg_adjoinTuple {ι : Type*} [Finite ι] {x : ι → HahnSeries ℝ κ}
    (hx : ∀ i, x i ∉ algHull (adjoinTuple E fun l : {l : ι // l ≠ i} => x l)) :
    Algebra.trdeg k E + Nat.card ι ≤ Algebra.trdeg k (adjoinTuple E x) := by
  induction ι using Finite.induction_empty_option with
  | @of_equiv ι₁ ι₂ σ ih =>
    have hx' : ∀ i, (x ∘ σ) i ∉ algHull (adjoinTuple E fun l : {l : ι₁ // l ≠ i} => (x ∘ σ) l) := by
      intro i hi
      have hle : (adjoinTuple E fun l : {l : ι₁ // l ≠ i} => (x ∘ σ) l) ≤
          adjoinTuple E fun l : {l : ι₂ // l ≠ σ i} => x l :=
        adjoinTuple_le_of_forall_mem (x := fun l : {l : ι₁ // l ≠ i} => (x ∘ σ) l) fun l =>
          mem_adjoinTuple E (fun l : {l : ι₂ // l ≠ σ i} => x l) ⟨σ l.1, σ.injective.ne l.2⟩
      exact hx (σ i) (algHull_mono hle hi)
    have h := ih hx'
    rwa [Nat.card_congr σ, show adjoinTuple E (x ∘ σ) = adjoinTuple E x by
      simp only [adjoinTuple, σ.surjective.range_comp]] at h
  | h_empty => rw [adjoinTuple_of_isEmpty, Nat.card_of_isEmpty, Nat.cast_zero, add_zero]
  | @h_option ι _ ih =>
    have hx' : ∀ i, (x ∘ some) i ∉
        algHull (adjoinTuple E fun l : {l : ι // l ≠ i} => (x ∘ some) l) := by
      intro i hi
      have hle : (adjoinTuple E fun l : {l : ι // l ≠ i} => (x ∘ some) l) ≤
          adjoinTuple E fun l : {l : Option ι // l ≠ some i} => x l :=
        adjoinTuple_le_of_forall_mem (x := fun l : {l : ι // l ≠ i} => (x ∘ some) l) fun l =>
          mem_adjoinTuple E (fun l : {l : Option ι // l ≠ some i} => x l)
            ⟨some l.1, fun h => l.2 (Option.some_injective _ h)⟩
      exact hx (some i) (algHull_mono hle hi)
    have h := ih hx'
    have hle : adjoinTuple E (x ∘ some) ≤
        adjoinTuple E fun l : {l : Option ι // l ≠ none} => x l :=
      adjoinTuple_le_of_forall_mem (x := x ∘ some) fun l =>
        mem_adjoinTuple E (fun l : {l : Option ι // l ≠ none} => x l)
          ⟨some l, Option.some_ne_none l⟩
    have hn : Transcendental (adjoinTuple E (x ∘ some)) (x none) := fun ha =>
      hx none (algHull_mono hle (mem_algHull.2 ha))
    rw [adjoinTuple_option, trdeg_adjoinOne_of_transcendental hn, Finite.card_option, Nat.cast_add,
      Nat.cast_one, ← add_assoc]
    gcongr

/-- **S3a, hull independence from the hull.** A tuple with the same algebraic hull as a hull
independent tuple is hull independent. -/
theorem isHullIndependent_of_algHull_eq (hE : Algebra.trdeg k E < ℵ₀)
    {z' z'' : Fin e → HahnSeries ℝ κ} (hz' : IsHullIndependent E z')
    (hN : algHull (adjoinTuple E z'') = algHull (adjoinTuple E z')) :
    IsHullIndependent E z'' := by
  intro i hi
  have hT : ∀ z : Fin e → HahnSeries ℝ κ,
      Algebra.trdeg k (algHull (adjoinTuple E z)) = Algebra.trdeg k (adjoinTuple E z) :=
    fun z => trdeg_eq_of_isAlgebraic (le_algHull _) fun _ hy => mem_algHull.1 hy
  have h1 := le_trdeg_adjoinTuple (E := E) hz'
  rw [← hT z', ← hN, hT z'', adjoinTuple_eq_adjoinOne_ne z'' i,
    trdeg_adjoinOne_of_isAlgebraic (mem_algHull.1 hi), Nat.card_eq_fintype_card,
    Fintype.card_fin] at h1
  have hc : Nat.card {l : Fin e // l ≠ i} < e := by
    have := Finite.card_subtype_lt (p := fun l : Fin e => l ≠ i) (x := i) (not_not.2 rfl)
    rwa [Nat.card_eq_fintype_card (α := Fin e), Fintype.card_fin] at this
  have h := h1.trans (trdeg_adjoinTuple_le fun l : {l : Fin e // l ≠ i} => z'' l)
  obtain ⟨m, hm⟩ := lt_aleph0.1 hE
  rw [hm] at h
  have h' : m + e ≤ m + Nat.card {l : Fin e // l ≠ i} := by exact_mod_cast h
  omega

/-- For `n ≠ j` and `G = E(z_l : l ≠ n, j)`: `F_n = G(z j)^alg`, `F_j = G(z n)^alg` and
`E(z) = G(z j)(z n)`. -/
theorem adjoinTuple_eq_adjoinOne_pair {z : Fin e → HahnSeries ℝ κ} {n j : Fin e} (hnj : n ≠ j) :
    axisHull E z n = algHull (adjoinOne (adjoinRest E z n j) (z j)) ∧
      axisHull E z j = algHull (adjoinOne (adjoinRest E z n j) (z n)) ∧
      adjoinTuple E z = adjoinOne (adjoinOne (adjoinRest E z n j) (z j)) (z n) := by
  have hn : (adjoinTuple E fun l : {l : Fin e // l ≠ n} => z l) =
      adjoinOne (adjoinRest E z n j) (z j) := adjoinTuple_subtype_eq_adjoinOne (by grind) z
  have hj : (adjoinTuple E fun l : {l : Fin e // l ≠ j} => z l) =
      adjoinOne (adjoinRest E z n j) (z n) := adjoinTuple_subtype_eq_adjoinOne (by grind) z
  exact ⟨by rw [axisHull, hn], by rw [axisHull, hj], by rw [adjoinTuple_eq_adjoinOne_ne z n, hn]⟩

theorem adjoinRest_swapFrame (z' : Fin e → HahnSeries ℝ κ) {n j : Fin e} (y ω : HahnSeries ℝ κ) :
    adjoinRest E (swapFrame z' n j y ω) n j = adjoinRest E z' n j :=
  congrArg (adjoinTuple E) (funext fun l => swapFrame_apply_of_ne z' l.2.1 l.2.2 y ω)

/-- The swap frame in pair form: with `G = E(z'_l : l ≠ n, j)`, `F_n'' = G(ω)^alg`,
`F_j'' = G(y)^alg` and `E(z'') = G(ω)(y)`. -/
theorem swapFrame_eq_adjoinOne_pair (z' : Fin e → HahnSeries ℝ κ) {n j : Fin e} (hnj : n ≠ j)
    (y ω : HahnSeries ℝ κ) :
    axisHull E (swapFrame z' n j y ω) n = algHull (adjoinOne (adjoinRest E z' n j) ω) ∧
      axisHull E (swapFrame z' n j y ω) j = algHull (adjoinOne (adjoinRest E z' n j) y) ∧
      adjoinTuple E (swapFrame z' n j y ω) = adjoinOne (adjoinOne (adjoinRest E z' n j) ω) y := by
  have h := adjoinTuple_eq_adjoinOne_pair (E := E) (z := swapFrame z' n j y ω) hnj
  rwa [adjoinRest_swapFrame, swapFrame_apply_right, swapFrame_apply_left z' hnj] at h

variable [IsAlgClosed κ]

/-- A step of witness `0`: `δ(G(w)^alg / G^alg) = 1` if `w ∉ G^alg` has witness `0` over
`G^alg`. -/
theorem delta_algHull_adjoinOne_eq_one_of_witness_zero {G : IntermediateField k (HahnSeries ℝ κ)}
    (hG : Algebra.trdeg k G < ℵ₀) {w : HahnSeries ℝ κ}
    (hw : ∀ c ∈ algHull G, absVal w ≤ absVal (w - c)) (hwG : w ∉ algHull G) :
    delta (algHull G) (algHull (adjoinOne G w)) = 1 := by
  rw [← algHull_adjoinOne_algHull G w]
  exact delta_algHull_adjoinOne_eq_one_of_isClosest hG (zero_mem _)
    (fun c hc => by rw [sub_zero]; exact hw c hc) hwG

/-- A non-tight step: `δ(G(x)^alg / G^alg) = 0` if `x` is non-tight over `G^alg`. -/
theorem delta_algHull_adjoinOne_eq_zero_of_forall {G : IntermediateField k (HahnSeries ℝ κ)}
    {x : HahnSeries ℝ κ} (hx : ∀ c ∈ algHull G, distance (algHull G) x < absVal (x - c)) :
    delta (algHull G) (algHull (adjoinOne G x)) = 0 := by
  rw [← algHull_adjoinOne_algHull G x]
  exact delta_algHull_adjoinOne_eq_zero_of_not_attained hx

/-- A tight step: `δ(G(x)^alg / G^alg) = 1` if `x ∉ G^alg` is not non-tight over `G^alg`. -/
theorem delta_algHull_adjoinOne_eq_one_of_not_forall {G : IntermediateField k (HahnSeries ℝ κ)}
    (hG : Algebra.trdeg k G < ℵ₀) {x : HahnSeries ℝ κ} (hx : x ∉ algHull G)
    (hna : ¬ ∀ c ∈ algHull G, distance (algHull G) x < absVal (x - c)) :
    delta (algHull G) (algHull (adjoinOne G x)) = 1 := by
  obtain ⟨b, hb, hxb⟩ := exists_isClosest_of_not_forall_distance_lt hna
  rw [← algHull_adjoinOne_algHull G x]
  exact delta_algHull_adjoinOne_eq_one_of_isClosest hG hb hxb hx

omit [IsAlgClosed κ] in
/-- `δ(G(u)^alg / F) = δ(G^alg / F) + δ(G(u)^alg / G^alg)` for `F ⊆ G^alg`. -/
theorem delta_algHull_adjoinOne_add {G F : IntermediateField k (HahnSeries ℝ κ)}
    (hG : Algebra.trdeg k G < ℵ₀) (hFG : F ≤ algHull G) (u : HahnSeries ℝ κ) :
    delta F (algHull (adjoinOne G u)) =
      delta F (algHull G) + delta (algHull G) (algHull (adjoinOne G u)) :=
  (delta_add hFG (algHull_mono (le_adjoinOne G u))
    (trdeg_algHull_lt_aleph0 (trdeg_adjoinOne_lt_aleph0 hG u))).symm

private theorem one_lt_one_add_one : (1 : Cardinal) < 1 + 1 := by
  rw [one_add_one_eq_two]
  exact one_lt_two

/-- Two steps of total `δ = 1`: if `a ∉ G^alg`, `b ∉ G(a)^alg` and `δ(G(a)(b)^alg / G^alg) = 1`,
then `b` is non-tight over `G(a)^alg` when `a` has witness `0` over `G^alg`, and `a` is non-tight
over `G^alg` when `b` has witness `0` over `G(a)^alg`. -/
theorem forall_distance_lt_of_delta_eq_one {G : IntermediateField k (HahnSeries ℝ κ)}
    (hG : Algebra.trdeg k G < ℵ₀) {a b : HahnSeries ℝ κ} (ha : a ∉ algHull G)
    (hb : b ∉ algHull (adjoinOne G a))
    (h1 : delta (algHull G) (algHull (adjoinOne (adjoinOne G a) b)) = 1) :
    ((∀ c ∈ algHull G, absVal a ≤ absVal (a - c)) →
      ∀ c ∈ algHull (adjoinOne G a), distance (algHull (adjoinOne G a)) b < absVal (b - c)) ∧
    ((∀ c ∈ algHull (adjoinOne G a), absVal b ≤ absVal (b - c)) →
      ∀ c ∈ algHull G, distance (algHull G) a < absVal (a - c)) := by
  have hGa := trdeg_adjoinOne_lt_aleph0 hG a
  have h2 := delta_algHull_adjoinOne_add hGa (algHull_mono (le_adjoinOne G a)) b
  rw [h1] at h2
  refine ⟨fun hw => Classical.byContradiction fun hna => ?_,
    fun hw => Classical.byContradiction fun hna => ?_⟩
  · rw [delta_algHull_adjoinOne_eq_one_of_witness_zero hG hw ha,
      delta_algHull_adjoinOne_eq_one_of_not_forall hGa hb hna] at h2
    exact one_lt_one_add_one.ne h2
  · rw [delta_algHull_adjoinOne_eq_one_of_not_forall hG ha hna,
      delta_algHull_adjoinOne_eq_one_of_witness_zero hGa hw hb] at h2
    exact one_lt_one_add_one.ne h2

/-- The count shared by S3b and S3e, over `G = E(z'_l : l ≠ n, j)`: through `w, x` the steps are
`1 + 0`, so `δ(G(ω)(y)^alg / G^alg) = 1`. -/
private theorem swapFrame_tower (hE : Algebra.trdeg k E < ℵ₀) {z' : Fin e → HahnSeries ℝ κ}
    {n j : Fin e} (hnj : n ≠ j) (hz' : IsHullIndependent E z') (hn' : IsNonTightAxis E z' n)
    (hj' : IsWitnessZeroAxis E z' j) {y ω : HahnSeries ℝ κ}
    (hN : algHull (adjoinTuple E (swapFrame z' n j y ω)) = algHull (adjoinTuple E z'))
    (hω : IsWitnessZeroAxis E (swapFrame z' n j y ω) j) :
    Algebra.trdeg k (adjoinRest E z' n j) < ℵ₀ ∧ y ∉ algHull (adjoinOne (adjoinRest E z' n j) ω) ∧
      ω ∉ algHull (adjoinOne (adjoinRest E z' n j) y) ∧
      (∀ c ∈ algHull (adjoinOne (adjoinRest E z' n j) y), absVal ω ≤ absVal (ω - c)) ∧
      delta (algHull (adjoinRest E z' n j))
        (algHull (adjoinOne (adjoinOne (adjoinRest E z' n j) ω) y)) = 1 := by
  obtain ⟨hn₁, hj₁, h₁⟩ := adjoinTuple_eq_adjoinOne_pair (E := E) (z := z') hnj
  obtain ⟨hn₂, hj₂, h₂⟩ := swapFrame_eq_adjoinOne_pair (E := E) z' hnj y ω
  have hy := isHullIndependent_of_algHull_eq hE hz' hN n
  have hωG := isHullIndependent_of_algHull_eq hE hz' hN j
  have hw := hz' j
  unfold IsNonTightAxis at hn'
  unfold IsWitnessZeroAxis at hj' hω
  rw [hn₂, swapFrame_apply_left z' hnj] at hy
  rw [hj₂, swapFrame_apply_right] at hω hωG
  rw [hn₁] at hn'
  rw [hj₁] at hj' hw
  have hG : Algebra.trdeg k (adjoinRest E z' n j) < ℵ₀ :=
    (trdeg_adjoinTuple_le _).trans_lt (add_lt_aleph0 hE (natCast_lt_aleph0))
  have h := delta_algHull_adjoinOne_add (trdeg_adjoinOne_lt_aleph0 hG (z' j))
    (algHull_mono (le_adjoinOne _ (z' j))) (z' n)
  rw [delta_algHull_adjoinOne_eq_one_of_witness_zero hG
      (fun c hc => hj' c (algHull_mono (le_adjoinOne _ _) hc))
      (fun h => hw (algHull_mono (le_adjoinOne _ _) h)),
    delta_algHull_adjoinOne_eq_zero_of_forall hn', add_zero, ← h₁, ← hN, h₂] at h
  exact ⟨hG, hy, hωG, hω, h⟩

/-- **S3b, the new axis is non-tight.** If `z'` is hull independent, `x = z' n` is non-tight,
`w = z' j` has witness `0`, the frame has the hull of `z'`, and `ω` has witness `0` in the
frame, then `y` is non-tight in the frame. Over `G = E(z'_l : l ≠ n, j)` the steps of `w, x`
are `1 + 0`. The step of `ω` is `1`, so the step of `y` over `G(ω)^alg` is `0`. -/
theorem isNonTightAxis_swapFrame_self (hE : Algebra.trdeg k E < ℵ₀)
    {z' : Fin e → HahnSeries ℝ κ} {n j : Fin e} (hnj : n ≠ j) (hz' : IsHullIndependent E z')
    (hn' : IsNonTightAxis E z' n) (hj' : IsWitnessZeroAxis E z' j) {y ω : HahnSeries ℝ κ}
    (hN : algHull (adjoinTuple E (swapFrame z' n j y ω)) = algHull (adjoinTuple E z'))
    (hω : IsWitnessZeroAxis E (swapFrame z' n j y ω) j) :
    IsNonTightAxis E (swapFrame z' n j y ω) n := by
  obtain ⟨hG, hy, hωG, hω, h1⟩ := swapFrame_tower hE hnj hz' hn' hj' hN hω
  unfold IsNonTightAxis
  rw [(swapFrame_eq_adjoinOne_pair z' hnj y ω).1, swapFrame_apply_left z' hnj]
  exact (forall_distance_lt_of_delta_eq_one hG (fun h => hωG (algHull_mono (le_adjoinOne _ _) h))
    hy h1).1 fun c hc => hω c (algHull_mono (le_adjoinOne _ _) hc)

/-- **S3e, `y` over the base.** Under the hypotheses of S3b, `y` is non-tight over `G^alg`,
`G = E(z'_l : l ≠ n, j)`: in the order `y, ω` a tight `y` would give the steps `1 + 1`. -/
theorem forall_distance_lt_of_swapFrame (hE : Algebra.trdeg k E < ℵ₀)
    {z' : Fin e → HahnSeries ℝ κ} {n j : Fin e} (hnj : n ≠ j) (hz' : IsHullIndependent E z')
    (hn' : IsNonTightAxis E z' n) (hj' : IsWitnessZeroAxis E z' j) {y ω : HahnSeries ℝ κ}
    (hN : algHull (adjoinTuple E (swapFrame z' n j y ω)) = algHull (adjoinTuple E z'))
    (hω : IsWitnessZeroAxis E (swapFrame z' n j y ω) j) :
    ∀ c ∈ algHull (adjoinRest E z' n j),
      distance (algHull (adjoinRest E z' n j)) y < absVal (y - c) := by
  obtain ⟨hG, hy, hωG, hω, h1⟩ := swapFrame_tower hE hnj hz' hn' hj' hN hω
  rw [adjoinOne_comm (U := ω) (a := y)] at h1
  exact (forall_distance_lt_of_delta_eq_one hG (fun h => hy (algHull_mono (le_adjoinOne _ _) h))
    hωG h1).2 hω

end Singularity.Charts
