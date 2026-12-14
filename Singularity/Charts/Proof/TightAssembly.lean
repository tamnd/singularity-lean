/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.TightPair

/-!
# Re-centring the tight axes

Items R1(a) to (d) of the discharge of the witness hypothesis (H0) in the tight block of Lemma AB,
in the proof of Statement C (Volume 10, Section 21.3, issue #1435). For axes `z : Fin e → Ω` over
`E`, the axis `z i` is measured over `F_i = E(z_l : l ≠ i)^alg`. It is non-tight if its distance
from `F_i` is not attained, and has witness `0` if `0` is a closest point of `F_i` to `z i`.

## Main results

* `Charts.axisHull_eq_algHull_adjoinOne`: for `i ≠ j`, `F_i` of `z` with `z j` replaced by `w` is
  `G(w)^alg`, with `G = E(z_l : l ≠ i, j)`.
* `Charts.algHull_adjoinTuple_update_sub`: replacing `z j` by `z j - b` with `b ∈ F_j` keeps
  `E(z)^alg`.
* `Charts.recentre_step`: one re-centring step. If `b ∈ F_j` is a closest point of `F_j` to
  `z j`, then `z j - b` has witness `0`, the axes stay independent, and every other axis that is
  non-tight or has witness `0` keeps that property.
* `Charts.exists_recentred_axes`: independent axes can be re-centred, one tight axis at a time,
  so that every axis is non-tight or has witness `0`, without changing `E(z)^alg` or any
  non-tight axis.

## The proofs

For `i ≠ j` put `G = E(z_l : l ≠ i, j)`, `x = z i` and `w = z j`, so that `F_i = G(w)^alg` and
`F_j = G(x)^alg`. A non-tight `x` is non-tight over `G^alg` by R0(a), hence over `G(w - b)^alg` by
R1(b); witness `0` passes by the pair symmetry R1(c). The induction runs on the number of axes
that are neither non-tight nor of witness `0`; each such axis is tight, and one step at it lowers
the number. Nothing is claimed for the other tight axes (R1(d)).
-/

open Cardinal

universe u

namespace Singularity.Charts

open Monomialization
open scoped NNReal

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
variable {E : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}

/-- `F_i = E(z_l : l ≠ i)^alg`, the field over which the axis `z i` is measured. -/
noncomputable def axisHull (E : IntermediateField k (HahnSeries ℝ κ)) {e : ℕ}
    (z : Fin e → HahnSeries ℝ κ) (i : Fin e) : IntermediateField k (HahnSeries ℝ κ) :=
  algHull (adjoinTuple E fun l : {l : Fin e // l ≠ i} => z l)

/-- The axis `z i` is non-tight: its distance from `F_i` is not attained. -/
def IsNonTightAxis (E : IntermediateField k (HahnSeries ℝ κ)) {e : ℕ}
    (z : Fin e → HahnSeries ℝ κ) (i : Fin e) : Prop :=
  ∀ c ∈ axisHull E z i, distance (axisHull E z i) (z i) < absVal (z i - c)

/-- The axis `z i` has witness `0`: `0` is a closest point of `F_i` to `z i`. -/
def IsWitnessZeroAxis (E : IntermediateField k (HahnSeries ℝ κ)) {e : ℕ}
    (z : Fin e → HahnSeries ℝ κ) (i : Fin e) : Prop :=
  ∀ c ∈ axisHull E z i, absVal (z i) ≤ absVal (z i - c)

/-- The axes are independent in hull form: no `z i` is algebraic over the others. -/
def IsHullIndependent (E : IntermediateField k (HahnSeries ℝ κ)) {e : ℕ}
    (z : Fin e → HahnSeries ℝ κ) : Prop :=
  ∀ i, z i ∉ axisHull E z i

private theorem adjoinTuple_subtype_congr {p q : Fin e → Prop} (h : ∀ l, p l ↔ q l)
    (z : Fin e → HahnSeries ℝ κ) :
    (adjoinTuple E fun l : {l : Fin e // p l} => z l) =
      adjoinTuple E fun l : {l : Fin e // q l} => z l := by
  obtain rfl : p = q := funext fun l => propext (h l)
  rfl

private theorem trdeg_adjoinTuple_lt_aleph0 (hE : Algebra.trdeg k E < ℵ₀) {ι : Type*} [Finite ι]
    (x : ι → HahnSeries ℝ κ) : Algebra.trdeg k (adjoinTuple E x) < ℵ₀ := by
  have h := trdeg_algHull_adjoinTuple_lt_aleph0 hE x
  rwa [trdeg_eq_of_isAlgebraic (le_algHull _) fun _ hy => mem_algHull.1 hy] at h

/-- `E(z) = E(z_l : l ≠ j)(z j)`. -/
theorem adjoinTuple_eq_adjoinOne_ne (z : Fin e → HahnSeries ℝ κ) (j : Fin e) :
    adjoinTuple E z = adjoinOne (adjoinTuple E fun l : {l : Fin e // l ≠ j} => z l) (z j) := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 (Set.union_subset
      (fun _ hx => le_adjoinOne _ _ (IntermediateField.subset_adjoin k _ (Or.inl hx)))
      (Set.range_subset_iff.2 fun l => ?_)))
    (adjoinOne_le (IntermediateField.adjoin_le_iff.2 (Set.union_subset
      (fun _ hx => IntermediateField.subset_adjoin k _ (Or.inl hx))
      (Set.range_subset_iff.2 fun l => IntermediateField.subset_adjoin k _ (Or.inr ⟨l.1, rfl⟩))))
      (IntermediateField.subset_adjoin k _ (Or.inr ⟨j, rfl⟩)))
  rcases eq_or_ne l j with rfl | hl
  · exact mem_adjoinOne_self
  · exact le_adjoinOne _ _ (IntermediateField.subset_adjoin k _ (Or.inr ⟨⟨l, hl⟩, rfl⟩))

/-- For `i ≠ j`, `E(z'_l : l ≠ i) = G(w)` with `G = E(z_l : l ≠ i, j)`, where `z'` is `z` with
`z j` replaced by `w`. -/
theorem adjoinTuple_update_eq_adjoinOne {z : Fin e → HahnSeries ℝ κ} {i j : Fin e} (hij : i ≠ j)
    (w : HahnSeries ℝ κ) :
    (adjoinTuple E fun l : {l : Fin e // l ≠ i} => Function.update z j w l) =
      adjoinOne (adjoinTuple E fun l : {l : Fin e // l ≠ i ∧ l ≠ j} => z l) w := by
  have hEG : E ≤ adjoinTuple E fun l : {l : Fin e // l ≠ i ∧ l ≠ j} => z l :=
    fun _ hx => IntermediateField.subset_adjoin k _ (Or.inl hx)
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 (Set.union_subset
      (fun _ hx => le_adjoinOne _ w (hEG hx)) (Set.range_subset_iff.2 fun l => ?_)))
    (adjoinOne_le (IntermediateField.adjoin_le_iff.2 (Set.union_subset
      (fun _ hx => IntermediateField.subset_adjoin k _ (Or.inl hx))
      (Set.range_subset_iff.2 fun l => IntermediateField.subset_adjoin k _
        (Or.inr ⟨⟨l.1, l.2.1⟩, Function.update_of_ne l.2.2 _ _⟩))))
      (IntermediateField.subset_adjoin k _ (Or.inr ⟨⟨j, hij.symm⟩, Function.update_self _ _ _⟩)))
  rcases eq_or_ne l.1 j with hl | hl
  · rw [hl, Function.update_self]
    exact mem_adjoinOne_self
  · rw [Function.update_of_ne hl]
    exact le_adjoinOne _ w (IntermediateField.subset_adjoin k _ (Or.inr ⟨⟨l.1, l.2, hl⟩, rfl⟩))

/-- **A1, the pair fields.** For `i ≠ j`, `F_i` of `z` with `z j` replaced by `w` is `G(w)^alg`,
with `G = E(z_l : l ≠ i, j)`. -/
theorem axisHull_eq_algHull_adjoinOne {z : Fin e → HahnSeries ℝ κ} {i j : Fin e} (hij : i ≠ j)
    (w : HahnSeries ℝ κ) :
    axisHull E (Function.update z j w) i =
      algHull (adjoinOne (adjoinTuple E fun l : {l : Fin e // l ≠ i ∧ l ≠ j} => z l) w) := by
  rw [axisHull, adjoinTuple_update_eq_adjoinOne hij]

/-- Replacing `z j` does not change `F_j`. -/
theorem axisHull_update_self (z : Fin e → HahnSeries ℝ κ) (j : Fin e) (v : HahnSeries ℝ κ) :
    axisHull E (Function.update z j v) j = axisHull E z j := by
  unfold axisHull
  rw [show (fun l : {l : Fin e // l ≠ j} => Function.update z j v l) =
      fun l : {l : Fin e // l ≠ j} => z l from funext fun l => Function.update_of_ne l.2 _ _]

/-- For `i ≠ j`, `F_i = G(z j)^alg` and `F_j = G(z i)^alg`, with `G = E(z_l : l ≠ i, j)`. -/
private theorem axisHull_pair {z : Fin e → HahnSeries ℝ κ} {i j : Fin e} (hij : i ≠ j) :
    axisHull E z i =
        algHull (adjoinOne (adjoinTuple E fun l : {l : Fin e // l ≠ i ∧ l ≠ j} => z l) (z j)) ∧
      axisHull E z j =
        algHull (adjoinOne (adjoinTuple E fun l : {l : Fin e // l ≠ i ∧ l ≠ j} => z l) (z i)) := by
  have h1 := axisHull_eq_algHull_adjoinOne (E := E) (z := z) hij (z j)
  have h2 := axisHull_eq_algHull_adjoinOne (E := E) (z := z) hij.symm (z i)
  have hc : (adjoinTuple E fun l : {l : Fin e // l ≠ j ∧ l ≠ i} => z l) =
      adjoinTuple E fun l : {l : Fin e // l ≠ i ∧ l ≠ j} => z l :=
    adjoinTuple_subtype_congr (fun _ => and_comm) z
  rw [Function.update_eq_self] at h1 h2
  exact ⟨h1, h2.trans (by rw [hc])⟩

/-- **A2. Re-centring at a point of `F_j` keeps the hull.** -/
theorem algHull_adjoinTuple_update_sub {z : Fin e → HahnSeries ℝ κ} {j : Fin e}
    {b : HahnSeries ℝ κ} (hb : b ∈ axisHull E z j) :
    algHull (adjoinTuple E (Function.update z j (z j - b))) = algHull (adjoinTuple E z) := by
  have hb' : b ∈ algHull (adjoinTuple E fun l : {l : Fin e // l ≠ j} => z l) := hb
  have hne : (fun l : {l : Fin e // l ≠ j} => Function.update z j (z j - b) l) =
      fun l : {l : Fin e // l ≠ j} => z l := funext fun l => Function.update_of_ne l.2 _ _
  rw [adjoinTuple_eq_adjoinOne_ne (Function.update z j (z j - b)) j, hne, Function.update_self,
    adjoinTuple_eq_adjoinOne_ne z j, ← algHull_adjoinOne_algHull _ (z j - b),
    adjoinOne_sub_eq hb', algHull_adjoinOne_algHull]

/-- R1(a): after re-centring at a closest point `b ∈ F_j`, the axis `z j - b` has witness `0`. -/
theorem isWitnessZeroAxis_update_sub_self {z : Fin e → HahnSeries ℝ κ} {j : Fin e}
    {b : HahnSeries ℝ κ} (hb : b ∈ axisHull E z j)
    (hwb : ∀ c ∈ axisHull E z j, absVal (z j - b) ≤ absVal (z j - c)) :
    IsWitnessZeroAxis E (Function.update z j (z j - b)) j := by
  intro c hc
  rw [axisHull_update_self] at hc
  rw [Function.update_self, sub_sub]
  exact hwb _ (add_mem hb hc)

/-- Re-centring at a point of `F_j` keeps the axes independent, by the exchange of two
elements. -/
theorem isHullIndependent_update_sub (hE : Algebra.trdeg k E < ℵ₀) {z : Fin e → HahnSeries ℝ κ}
    (hz : IsHullIndependent E z) {j : Fin e} {b : HahnSeries ℝ κ} (hb : b ∈ axisHull E z j) :
    IsHullIndependent E (Function.update z j (z j - b)) := by
  have hj : z j - b ∉ axisHull E z j := fun h => hz j (by simpa using add_mem h hb)
  intro i
  rcases eq_or_ne i j with rfl | hij
  · rwa [axisHull_update_self, Function.update_self]
  obtain ⟨hi, hj'⟩ := axisHull_pair (E := E) (z := z) hij
  rw [axisHull_eq_algHull_adjoinOne hij, Function.update_of_ne hij]
  refine not_mem_algHull_adjoinOne_comm (trdeg_adjoinTuple_lt_aleph0 hE _) (fun h => hz i ?_) ?_
  · rw [hi]
    exact algHull_mono (le_adjoinOne _ _) h
  · rw [← hj']
    exact hj

/-- R1(b) in axis form: re-centring `z j` at a closest point `b ∈ F_j` keeps every other
non-tight axis non-tight. -/
theorem isNonTightAxis_update_sub [IsAlgClosed κ] (hE : Algebra.trdeg k E < ℵ₀)
    {z : Fin e → HahnSeries ℝ κ} (hz : IsHullIndependent E z) {j : Fin e} {b : HahnSeries ℝ κ}
    (hb : b ∈ axisHull E z j) (hwb : ∀ c ∈ axisHull E z j, absVal (z j - b) ≤ absVal (z j - c))
    {i : Fin e} (hij : i ≠ j) (hi : IsNonTightAxis E z i) :
    IsNonTightAxis E (Function.update z j (z j - b)) i := by
  have hxw := isHullIndependent_update_sub hE hz hb i
  rw [axisHull_eq_algHull_adjoinOne hij, Function.update_of_ne hij] at hxw
  obtain ⟨hFi, hFj⟩ := axisHull_pair (E := E) (z := z) hij
  have hG := trdeg_adjoinTuple_lt_aleph0 hE fun l : {l : Fin e // l ≠ i ∧ l ≠ j} => z l
  have hwx := hz j
  unfold IsNonTightAxis at hi ⊢
  rw [hFi] at hi
  rw [hFj] at hb hwb hwx
  have hw : ∀ c ∈ algHull (adjoinTuple E fun l : {l : Fin e // l ≠ i ∧ l ≠ j} => z l),
      absVal (z j - b) ≤ absVal (z j - b - c) := fun c hc => by
    rw [sub_sub]
    exact hwb _ (add_mem hb (algHull_mono (le_adjoinOne _ _) hc))
  have hw0 : z j - b ≠ 0 := fun h => hwx (by rw [sub_eq_zero.1 h]; exact hb)
  rw [axisHull_eq_algHull_adjoinOne hij, Function.update_of_ne hij]
  exact forall_distance_lt_adjoinOne_of_witness_zero hG
    (forall_distance_lt_of_pair hG hi hb hwb hwx) hw hw0 hxw

/-- R1(c) in axis form: re-centring `z j` at a closest point `b ∈ F_j` keeps witness `0` for
every other axis. -/
theorem isWitnessZeroAxis_update_sub [IsAlgClosed κ] {z : Fin e → HahnSeries ℝ κ} {j : Fin e}
    {b : HahnSeries ℝ κ} (hb : b ∈ axisHull E z j)
    (hwb : ∀ c ∈ axisHull E z j, absVal (z j - b) ≤ absVal (z j - c))
    {i : Fin e} (hij : i ≠ j) (hi : IsWitnessZeroAxis E z i) :
    IsWitnessZeroAxis E (Function.update z j (z j - b)) i := by
  obtain ⟨hFi, -⟩ := axisHull_pair (E := E) (z := z) hij
  intro c hc
  rw [Function.update_of_ne hij]
  refine absVal_le_absVal_sub_of_witness_zero_update hij (fun c hc => hi c ?_)
    (fun c hc => ?_) hc
  · rw [hFi]
    exact algHull_mono (le_adjoinOne _ _) hc
  · rw [sub_sub]
    exact hwb _ (add_mem hb hc)

/-- **One re-centring step, R1(a) to (d).** If `b ∈ F_j` is a closest point of `F_j` to `z j`,
then replacing `z j` by `z j - b` keeps the axes independent and `E(z)^alg`, gives the new axis
witness `0`, and keeps every other axis non-tight or of witness `0` if it was. -/
theorem recentre_step [IsAlgClosed κ] (hE : Algebra.trdeg k E < ℵ₀)
    {z : Fin e → HahnSeries ℝ κ} (hz : IsHullIndependent E z) {j : Fin e}
    {b : HahnSeries ℝ κ} (hb : b ∈ axisHull E z j)
    (hwb : ∀ c ∈ axisHull E z j, absVal (z j - b) ≤ absVal (z j - c)) :
    IsHullIndependent E (Function.update z j (z j - b)) ∧
      algHull (adjoinTuple E (Function.update z j (z j - b))) = algHull (adjoinTuple E z) ∧
      IsWitnessZeroAxis E (Function.update z j (z j - b)) j ∧
      (∀ i, i ≠ j → IsNonTightAxis E z i →
        IsNonTightAxis E (Function.update z j (z j - b)) i) ∧
      (∀ i, i ≠ j → IsWitnessZeroAxis E z i →
        IsWitnessZeroAxis E (Function.update z j (z j - b)) i) :=
  ⟨isHullIndependent_update_sub hE hz hb, algHull_adjoinTuple_update_sub hb,
    isWitnessZeroAxis_update_sub_self hb hwb,
    fun _ hij hi => isNonTightAxis_update_sub hE hz hb hwb hij hi,
    fun _ hij hi => isWitnessZeroAxis_update_sub hb hwb hij hi⟩

open Classical in
/-- The axes that are neither non-tight nor of witness `0`. -/
private noncomputable def badAxes (E : IntermediateField k (HahnSeries ℝ κ))
    (z : Fin e → HahnSeries ℝ κ) : Finset (Fin e) :=
  Finset.univ.filter fun i => ¬ IsNonTightAxis E z i ∧ ¬ IsWitnessZeroAxis E z i

private theorem mem_badAxes {z : Fin e → HahnSeries ℝ κ} {i : Fin e} :
    i ∈ badAxes E z ↔ ¬ IsNonTightAxis E z i ∧ ¬ IsWitnessZeroAxis E z i := by
  simp [badAxes]

/-- **Discharge of (H0) by re-centring.** Independent axes over `E` of finite transcendence
degree can be re-centred, one tight axis at a time, so that every axis is non-tight or has
witness `0`, without changing `E(z)^alg` or any non-tight axis. -/
theorem exists_recentred_axes [IsAlgClosed κ] (hE : Algebra.trdeg k E < ℵ₀)
    {z : Fin e → HahnSeries ℝ κ} (hz : IsHullIndependent E z) :
    ∃ z' : Fin e → HahnSeries ℝ κ, IsHullIndependent E z' ∧
      algHull (adjoinTuple E z') = algHull (adjoinTuple E z) ∧
      (∀ i, IsNonTightAxis E z i → z' i = z i ∧ IsNonTightAxis E z' i) ∧
      ∀ i, IsNonTightAxis E z' i ∨ IsWitnessZeroAxis E z' i := by
  obtain ⟨n, hn⟩ : ∃ n, (badAxes E z).card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing z with
  | _ n ih =>
  by_cases hbad : ∃ j, ¬ IsNonTightAxis E z j ∧ ¬ IsWitnessZeroAxis E z j
  swap
  · push Not at hbad
    exact ⟨z, hz, rfl, fun i hi => ⟨rfl, hi⟩, fun i => or_iff_not_imp_left.2 (hbad i)⟩
  obtain ⟨j, hj1, hj2⟩ := hbad
  obtain ⟨b, hb, hwb⟩ := exists_isClosest_of_not_forall_distance_lt hj1
  obtain ⟨h1, h2, h3, h4, h5⟩ := recentre_step hE hz hb hwb
  have hsub : badAxes E (Function.update z j (z j - b)) ⊂ badAxes E z := by
    refine (Finset.ssubset_iff_of_subset fun i hi => ?_).2 ⟨j, mem_badAxes.2 ⟨hj1, hj2⟩,
      fun hj => (mem_badAxes.1 hj).2 h3⟩
    rw [mem_badAxes] at hi ⊢
    rcases eq_or_ne i j with rfl | hij
    · exact absurd h3 hi.2
    exact ⟨fun hn => hi.1 (h4 i hij hn), fun hw => hi.2 (h5 i hij hw)⟩
  obtain ⟨z', hz', hh, hnt, hall⟩ := ih _ ((Finset.card_lt_card hsub).trans_eq hn) h1 rfl
  refine ⟨z', hz', hh.trans h2, fun i hi => ?_, hall⟩
  have hij : i ≠ j := fun hij => hj1 (hij ▸ hi)
  obtain ⟨e1, e2⟩ := hnt i (h4 i hij hi)
  exact ⟨e1.trans (Function.update_of_ne hij _ _), e2⟩

end Singularity.Charts
