/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.SwapFrameOther

/-!
# The Hensel frame of a single Krasner swap

The assembly of the Krasner swap in the tight block of Lemma AB (Volume 10, Section 21.3,
issue #1435). A Hensel frame for the axes `z` is a hull independent tuple `z''` with the
algebraic hull and the henselization of `z` in which every axis is non-tight or of witness `0`.
Two cases give one. In case (C1) a re-centring `z'`
(`Charts.exists_recentred_axes_sep`) already has the henselization of `z`. In case (C2), a
single Krasner swap, `j` is the only tight axis, and the twisted swap frame puts
`y = a z_n + b z_j` (`a, b ∈ E`, `b ≠ 0`) into the slot of the old axis `x = z n` and a value
`ω ∈ E(z)` of witness `0` into slot `j`. If `x` is a simple root of a relation over the frame
field whose other roots are farther from `x` than `E` is, the frame is a Hensel frame. The plain
swap is `a = 0`, `b = 1`. Every other `z` is left to a named hypothesis,
`Charts.HenselFrameResidual`.

## Main results

* `Charts.IsRecentredOutput`, `Charts.exists_isRecentredOutput`: the output clauses of
  `Charts.exists_recentred_axes_sep`.
* `Charts.IsHenselFrame`: a Hensel frame, and `Charts.IsHenselFrame.isSeparable_ne`: every
  original axis is separable over `E(z''_l : l ≠ n)(z'' n)` for every `n`.
* `Charts.SingleSwapData`: the data of case (C2).
* `Charts.swap_isHenselFrame`: a single Krasner swap gives a Hensel frame.
* `Charts.SingleSwapData.isNonTightAxis`: every non-tight axis of `z` is a non-tight axis of the
  twisted swap frame, in the same slot.
* `Charts.HenselFrameResidual`: every hull independent `z` with a non-tight axis that is in
  neither case (C1) nor case (C2) has a Hensel frame.
* `Charts.exists_isHenselFrame`: under `Charts.HenselFrameResidual`, every hull independent `z`
  with a non-tight axis has a Hensel frame.

## The proofs

In case (C2), S1a (`Charts.mem_henselization_of_simple_root`) puts `x` into `E(z'')^h`, and
then `z j = b⁻¹ (y - a x)` lies there too. The other axes of the frame are axes of `z`, so
`E(z) ⊆ E(z'')^h`. Every frame axis lies in `E(z)`, so the two fields have the same
henselization (`Charts.henselization_eq_of_le`) and the same algebraic hull, the hull of `z'`.
Then S3a gives hull independence, S3b keeps slot `n` non-tight, S3c keeps the other non-tight
axes, and slot `j` has witness `0` by hypothesis.
-/

open Cardinal Polynomial

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
variable {E : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}

/-- The output clauses of `Charts.exists_recentred_axes_sep`. -/
structure IsRecentredOutput (E : IntermediateField k (HahnSeries ℝ κ))
    (z z' : Fin e → HahnSeries ℝ κ) : Prop where
  hullIndependent : IsHullIndependent E z'
  algHull_eq : algHull (adjoinTuple E z') = algHull (adjoinTuple E z)
  nonTight : ∀ i, IsNonTightAxis E z i → z' i = z i ∧ IsNonTightAxis E z' i
  nonTight_or_witnessZero : ∀ i, IsNonTightAxis E z' i ∨ IsWitnessZeroAxis E z' i
  isSeparable : ∀ i, IsSeparable (adjoinTuple E z') (z i)
  isSeparable_ne : ∀ n, IsNonTightAxis E z n → ∀ i,
    IsSeparable (adjoinOne (adjoinTuple E fun l : {l : Fin e // l ≠ n} => z' l) (z n)) (z i)

/-- A hull independent `z` with a non-tight axis has a re-centring. -/
theorem exists_isRecentredOutput [IsAlgClosed κ] (hE : Algebra.trdeg k E < ℵ₀)
    {z : Fin e → HahnSeries ℝ κ} (hz : IsHullIndependent E z) {m : Fin e}
    (hm : IsNonTightAxis E z m) : ∃ z', IsRecentredOutput E z z' := by
  obtain ⟨z', h1, h2, h3, h4, h5, h6⟩ := exists_recentred_axes_sep hE hz hm
  exact ⟨z', ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- A Hensel frame `z''` for `z`: hull independent, with the algebraic hull of `z`, with every
axis non-tight or of witness `0`, every original axis in `E(z'')^h` and every frame axis in
`E(z)^h`. It does not ask that each non-tight axis of `z` stays non-tight in its own slot; the
twisted swap frame has that property as well (`Charts.SingleSwapData.isNonTightAxis`). -/
structure IsHenselFrame (E : IntermediateField k (HahnSeries ℝ κ))
    (z z'' : Fin e → HahnSeries ℝ κ) : Prop where
  hullIndependent : IsHullIndependent E z''
  algHull_eq : algHull (adjoinTuple E z'') = algHull (adjoinTuple E z)
  H0 : ∀ i, IsNonTightAxis E z'' i ∨ IsWitnessZeroAxis E z'' i
  sepH : ∀ i, z i ∈ henselization (adjoinTuple E z'')
  frame_mem : ∀ i, z'' i ∈ henselization (adjoinTuple E z)

/-- In a Hensel frame every original axis is separable over `E(z''_l : l ≠ n)(z'' n)`, for every
`n`. This is the separability clause of a re-centring, posed at the frame axis `z'' n`. -/
theorem IsHenselFrame.isSeparable_ne {z z'' : Fin e → HahnSeries ℝ κ} (h : IsHenselFrame E z z'')
    (n i : Fin e) :
    IsSeparable (adjoinOne (adjoinTuple E fun l : {l : Fin e // l ≠ n} => z'' l) (z'' n)) (z i) := by
  rw [← adjoinTuple_eq_adjoinOne_ne]
  exact (h.sepH i).1

/-- An axis of witness `0` is not non-tight. -/
theorem not_isNonTightAxis_of_isWitnessZeroAxis {z : Fin e → HahnSeries ℝ κ} {j : Fin e}
    (hj : IsWitnessZeroAxis E z j) : ¬ IsNonTightAxis E z j := fun hn => by
  obtain ⟨c, hc, hlt⟩ := exists_lt_of_distance_lt (by simpa using hn 0 (zero_mem _))
  exact absurd hlt (not_lt.2 (hj c hc))

/-- The henselization lies in the algebraic hull. -/
theorem henselizationField_le_algHull (F : IntermediateField k (HahnSeries ℝ κ)) :
    henselizationField F ≤ algHull F :=
  fun _ hf => mem_algHull.2 (mem_henselizationField.1 hf).1.isIntegral.isAlgebraic

/-- If `F' ⊆ F` and `F ⊆ F'^h`, then `F` and `F'` have the same algebraic hull. -/
theorem algHull_eq_of_le_henselizationField {F F' : IntermediateField k (HahnSeries ℝ κ)}
    (h : F' ≤ F) (h' : F ≤ henselizationField F') : algHull F' = algHull F :=
  le_antisymm (algHull_mono h)
    ((algHull_mono (h'.trans (henselizationField_le_algHull F'))).trans (algHull_algHull F').le)

/-- The data of a single Krasner swap, case (C2): a re-centring `z'` of `z` in which `j` is the
only tight axis, `z' j` has witness `0` and `x = z n` is non-tight; coefficients `a, b ∈ E` with
`b ≠ 0`; a value `ω ∈ E(z)` of witness `0` in the frame `z'' = swapFrame z' n j y ω`,
`y = a x + b z_j`; a relation `Q` over `E(z'')` with `x` a simple root and every other root
farther from `x` than `E` is; and, for every other axis `i`, `z' n` non-tight over
`E(z'_l : l ≠ i, n, j)^alg`. -/
structure SingleSwapData (E : IntermediateField k (HahnSeries ℝ κ))
    (z z' : Fin e → HahnSeries ℝ κ) (n j : Fin e) (a b ω : HahnSeries ℝ κ) : Prop where
  recentred : IsRecentredOutput E z z'
  ne : n ≠ j
  nonTight_n : IsNonTightAxis E z n
  witnessZero_j : IsWitnessZeroAxis E z' j
  card_T : ∀ l, l ≠ j → IsNonTightAxis E z l
  mem_a : a ∈ E
  mem_b : b ∈ E
  b_ne : b ≠ 0
  mem_L : ω ∈ adjoinTuple E z
  H0_ω : IsWitnessZeroAxis E (swapFrame z' n j (a * z n + b * z j) ω) j
  krasner : ∃ Q : (adjoinTuple E (swapFrame z' n j (a * z n + b * z j) ω))[X],
    aeval (z n) Q = 0 ∧ aeval (z n) (derivative Q) ≠ 0 ∧
      ∀ y, aeval y Q = 0 → y ≠ z n → distance E (z n) < absVal (z n - y)
  drop : ∀ i, i ≠ n → i ≠ j → ∀ c ∈ algHull (adjoinOthers E z' i n j),
    distance (algHull (adjoinOthers E z' i n j)) (z' n) < absVal (z' n - c)

variable [IsAlgClosed κ]

/-- **(Sep_h) in the twisted swap frame.** Every original axis lies in `E(z'')^h`: `z n` by S1a,
`z j = b⁻¹ (y - a z_n)`, and the other axes are axes of the frame. -/
theorem SingleSwapData.sepH {z z' : Fin e → HahnSeries ℝ κ} {n j : Fin e} {a b ω : HahnSeries ℝ κ}
    (hs : SingleSwapData E z z' n j a b ω) (i : Fin e) :
    z i ∈ henselization (adjoinTuple E (swapFrame z' n j (a * z n + b * z j) ω)) := by
  set F := adjoinTuple E (swapFrame z' n j (a * z n + b * z j) ω)
  have hEF : E ≤ henselizationField F := (le_adjoinTuple E _).trans (le_henselizationField F)
  obtain ⟨Q, hQ, hQ', hspread⟩ := hs.krasner
  have hx : z n ∈ henselizationField F := by
    rw [← SetLike.mem_coe, coe_henselizationField]
    exact mem_henselization_of_simple_root (le_adjoinTuple E _) hQ hQ' hspread
  have hy : a * z n + b * z j ∈ henselizationField F := by
    have h := mem_adjoinTuple E (swapFrame z' n j (a * z n + b * z j) ω) n
    rw [swapFrame_apply_left z' hs.ne] at h
    exact le_henselizationField F h
  rw [← coe_henselizationField, SetLike.mem_coe]
  rcases eq_or_ne i n with hin | hin
  · rw [hin]
    exact hx
  rcases eq_or_ne i j with hij | hij
  · rw [hij, show z j = b⁻¹ * ((a * z n + b * z j) - a * z n) by
      rw [add_sub_cancel_left, inv_mul_cancel_left₀ hs.b_ne]]
    exact mul_mem (inv_mem (hEF hs.mem_b)) (sub_mem hy (mul_mem (hEF hs.mem_a) hx))
  · refine le_henselizationField F ?_
    rw [← swapFrame_apply_eq (fun l h => (hs.recentred.nonTight l h).1) hs.card_T hin hij
      (a * z n + b * z j) ω]
    exact mem_adjoinTuple E _ i

omit [IsAlgClosed κ] in
/-- Every axis of the twisted swap frame lies in `E(z)`. -/
theorem SingleSwapData.frame_mem_adjoinTuple {z z' : Fin e → HahnSeries ℝ κ} {n j : Fin e}
    {a b ω : HahnSeries ℝ κ} (hs : SingleSwapData E z z' n j a b ω) (i : Fin e) :
    swapFrame z' n j (a * z n + b * z j) ω i ∈ adjoinTuple E z := by
  have hE := le_adjoinTuple E z
  rcases eq_or_ne i j with hij | hij
  · rw [hij, swapFrame_apply_right]
    exact hs.mem_L
  rcases eq_or_ne i n with hin | hin
  · rw [hin, swapFrame_apply_left z' hs.ne]
    exact add_mem (mul_mem (hE hs.mem_a) (mem_adjoinTuple E z n))
      (mul_mem (hE hs.mem_b) (mem_adjoinTuple E z j))
  · rw [swapFrame_apply_eq (fun l h => (hs.recentred.nonTight l h).1) hs.card_T hin hij]
    exact mem_adjoinTuple E z i

/-- The twisted swap frame has the algebraic hull of `z`: every frame axis lies in `E(z)` and
every original axis in `E(z'')^h`. -/
theorem SingleSwapData.algHull_eq {z z' : Fin e → HahnSeries ℝ κ} {n j : Fin e}
    {a b ω : HahnSeries ℝ κ} (hs : SingleSwapData E z z' n j a b ω) :
    algHull (adjoinTuple E (swapFrame z' n j (a * z n + b * z j) ω)) =
      algHull (adjoinTuple E z) :=
  algHull_eq_of_le_henselizationField
    (adjoinTuple_le_of_forall_mem (x := swapFrame z' n j (a * z n + b * z j) ω)
      hs.frame_mem_adjoinTuple)
    (IntermediateField.adjoin_le_iff.2 (Set.union_subset
      (fun _ hc => le_henselizationField _ (le_adjoinTuple E _ hc))
      (Set.range_subset_iff.2 fun i => by
        rw [coe_henselizationField]
        exact hs.sepH i)))

/-- **S3b and S3c in the twisted swap frame.** Every non-tight axis of `z` is a non-tight axis
of the frame: slot `n` by S3b, the axes outside `n` and `j` by S3c, and `z j` is not non-tight,
since `z' j` has witness `0`. -/
theorem SingleSwapData.isNonTightAxis (hE : Algebra.trdeg k E < ℵ₀)
    {z z' : Fin e → HahnSeries ℝ κ} {n j : Fin e} {a b ω : HahnSeries ℝ κ}
    (hs : SingleSwapData E z z' n j a b ω) {i : Fin e} (hi : IsNonTightAxis E z i) :
    IsNonTightAxis E (swapFrame z' n j (a * z n + b * z j) ω) i := by
  have hN := hs.algHull_eq.trans hs.recentred.algHull_eq.symm
  have hz' := hs.recentred.hullIndependent
  rcases eq_or_ne i n with hin | hin
  · rw [hin]
    exact isNonTightAxis_swapFrame_self hE hs.ne hz' (hs.recentred.nonTight n hs.nonTight_n).2
      hs.witnessZero_j hN hs.H0_ω
  rcases eq_or_ne i j with hij | hij
  · rw [hij] at hi
    exact absurd (hs.recentred.nonTight j hi).2
      (not_isNonTightAxis_of_isWitnessZeroAxis hs.witnessZero_j)
  · exact isNonTightAxis_swapFrame_other hE hs.ne hz' hs.witnessZero_j hN hs.H0_ω hin hij
      (hs.recentred.nonTight i hi).2 (hs.drop i hin hij)

/-- **S3, the frame change.** A single Krasner swap gives a Hensel frame: the twisted swap frame
has the henselization and the algebraic hull of `z`, so it is hull independent (S3a), slot `n`
and the other axes outside `j` are non-tight (S3b, S3c) and slot `j` has witness `0`. -/
theorem swap_isHenselFrame (hE : Algebra.trdeg k E < ℵ₀) {z z' : Fin e → HahnSeries ℝ κ}
    {n j : Fin e} {a b ω : HahnSeries ℝ κ} (hs : SingleSwapData E z z' n j a b ω) :
    IsHenselFrame E z (swapFrame z' n j (a * z n + b * z j) ω) := by
  refine ⟨isHullIndependent_of_algHull_eq hE hs.recentred.hullIndependent
    (hs.algHull_eq.trans hs.recentred.algHull_eq.symm), hs.algHull_eq, fun i => ?_, hs.sepH,
    fun i => ?_⟩
  · rcases eq_or_ne i j with hij | hij
    · rw [hij]
      exact Or.inr hs.H0_ω
    · exact Or.inl (hs.isNonTightAxis hE (hs.card_T i hij))
  · rw [← coe_henselizationField]
    exact le_henselizationField _ (hs.frame_mem_adjoinTuple i)

/-- **The named residual.** Every hull independent `z` with a non-tight axis that is covered
neither by a re-centring with the same henselization (case (C1)) nor by a single Krasner swap
(case (C2), `Charts.SingleSwapData`) has a Hensel frame. -/
def HenselFrameResidual (E : IntermediateField k (HahnSeries ℝ κ)) : Prop :=
  ∀ {e : ℕ} (z : Fin e → HahnSeries ℝ κ), IsHullIndependent E z → (∃ m, IsNonTightAxis E z m) →
    (¬ ∃ z', IsRecentredOutput E z z' ∧ (∀ i, z i ∈ henselization (adjoinTuple E z')) ∧
      ∀ i, z' i ∈ henselization (adjoinTuple E z)) →
    (¬ ∃ z' n j a b ω, SingleSwapData E z z' n j a b ω) →
    ∃ z'', IsHenselFrame E z z''

/-- **Assembly.** Under `Charts.HenselFrameResidual`, every hull independent `z` with a
non-tight axis has a Hensel frame: in case (C1) the re-centring itself, in case (C2) the twisted
swap frame (`Charts.swap_isHenselFrame`). -/
theorem exists_isHenselFrame (hE : Algebra.trdeg k E < ℵ₀) (hres : HenselFrameResidual E)
    {z : Fin e → HahnSeries ℝ κ} (hz : IsHullIndependent E z) (hm : ∃ m, IsNonTightAxis E z m) :
    ∃ z'', IsHenselFrame E z z'' := by
  by_cases h1 : ∃ z', IsRecentredOutput E z z' ∧ (∀ i, z i ∈ henselization (adjoinTuple E z')) ∧
      ∀ i, z' i ∈ henselization (adjoinTuple E z)
  · obtain ⟨z', hr, hsep, hmem⟩ := h1
    exact ⟨z', hr.hullIndependent, hr.algHull_eq, hr.nonTight_or_witnessZero, hsep, hmem⟩
  by_cases h2 : ∃ z' n j a b ω, SingleSwapData E z z' n j a b ω
  · obtain ⟨z', n, j, a, b, ω, hs⟩ := h2
    exact ⟨_, swap_isHenselFrame hE hs⟩
  exact hres z hz hm h1 h2

end Singularity.Charts
