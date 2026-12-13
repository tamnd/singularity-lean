/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Ascent
import Singularity.Charts.GaussFlow
import Singularity.Charts.Proof.TightSeparable
import Singularity.Monomialization.Induction.Krasner
import Singularity.Monomialization.OneVariable.Measure

/-!
# The Krasner swap

The swap of an old non-tight axis against a tight axis, in the tight block of Lemma AB, in the
proof of Statement C (Volume 10, Section 21.3, issue #1435). Let `z'` be a re-centring of the
axes `z` (`Charts.exists_recentred_axes_sep`), with `x = z n` non-tight and `z' j` of witness
`0`. The swap frame puts `z j` into slot `n` and the key polynomial value `ω` into slot `j`. If
`x` is a simple root of a relation `Q` over the frame field whose other roots are farther from
`x` than `E` is, then `x` lies in the henselization of the frame field (Krasner), so every
original axis does when `z j` is the only tight axis ((Sep_h)). If moreover `ω ∈ E(z)`, the
frame and the chart field have the same henselization, and every letter that keeps the
henselization of a field `L` between them maps the frame axes into `C(z'')^h` ((Col-h)).

## Main results

* `Charts.mem_henselization_of_simple_root`: S1a, the Krasner swap. If `E ⊆ F`, `x` is a simple
  root of `Q ∈ F[X]` and `dist(x, E) < |x - y|` for every other root `y` of `Q`, then
  `x ∈ F^h`.
* `Charts.mem_of_aeval_eq_zero_of_natDegree_eq_one`: S1b, a root of a relation of degree one
  over `F` lies in `F`.
* `Charts.swapFrame`: the swap frame `z''`, `z'` with `y` in slot `n` and `ω` in slot `j`.
* `Charts.sepH_swapFrame`: S1c, (Sep_h) in the swap frame when `j` is the only tight axis.
* `Charts.swapFrame_mem_adjoinTuple`: S1d, the frame axes lie in `E(z)` when `ω` does.
* `Charts.henselization_adjoinTuple_swapFrame`: S1d, then `E(z'')^h = E(z)^h`.
* `Charts.colH_of_sepH`: S1e, (Col-h) from (Sep_h).

## The proofs

S1a: since `x` is a simple root of `Q`, the minimal polynomial `μ` of `x` over `F` divides `Q`
and `μ'(x) ≠ 0`, so `x` is separable over `F`, and every `F`-conjugate of `x` is a root of `Q`.
There are finitely many, so some `c ∈ E ⊆ F` is closer to `x` than all of them, and Krasner's
lemma (`Monomialization.mem_of_absVal_sub_lt`) puts `x` into `henselizationIn F`, which is
`F^h` (`Charts.henselization_eq_henselizationIn`).

S1e: a letter `g` maps `L^h` onto itself. If `L ⊆ E(z'')^h`, then
`L^h ⊆ (E(z'')^h)^h = E(z'')^h ⊆ C(z'')^h` for `E ⊆ C` (`Charts.henselization_eq_of_le`).
-/

open Cardinal Polynomial

universe u

namespace Singularity.Charts

open Monomialization
open scoped NNReal

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
variable {E : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}

/-- **S1a, the Krasner swap.** Let `E ⊆ F` and let `x` be a simple root of `Q ∈ F[X]` whose
distance from `E` is below its spread: `dist(x, E) < |x - y|` for every other root `y` of `Q`.
Then `x ∈ F^h`. In the swap frame `F = G(w, ω)` and `Q(Y) = Π(w; Y) - ω/π`. -/
theorem mem_henselization_of_simple_root [IsAlgClosed κ]
    {F : IntermediateField k (HahnSeries ℝ κ)} (hEF : E ≤ F) {Q : F[X]} {x : HahnSeries ℝ κ}
    (hQ : aeval x Q = 0) (hQ' : aeval x (derivative Q) ≠ 0)
    (hspread : ∀ y, aeval y Q = 0 → y ≠ x → distance E x < absVal (x - y)) :
    x ∈ henselization F := by
  classical
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    simp at hQ'
  have halg : IsAlgebraic F x := ⟨Q, hQ0, hQ⟩
  have hint : IsIntegral F x := halg.isIntegral
  obtain ⟨R, hR⟩ := minpoly.dvd F x hQ
  have hsep : IsSeparable F x := by
    have hd : derivative (minpoly F x) ≠ 0 := fun h => hQ' (by
      rw [hR, derivative_mul, h, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul])
    exact (separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 hd
  have hroot : ∀ y : HahnSeries ℝ κ, aeval y (minpoly F x) = 0 → aeval y Q = 0 := fun y hy => by
    rw [hR, map_mul, hy, zero_mul]
  set s := ((minpoly F x).map (algebraMap F (HahnSeries ℝ κ))).roots.toFinset.filter (· ≠ x)
  have hmem : ∀ y : HahnSeries ℝ κ, aeval y (minpoly F x) = 0 → y ≠ x → y ∈ s := fun y hy hne => by
    refine Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 ?_, hne⟩
    exact (mem_roots_map (minpoly.ne_zero hint)).2 (by rwa [aeval_def] at hy)
  obtain ⟨c, hcE, hc⟩ : ∃ c ∈ E, ∀ y : HahnSeries ℝ κ, aeval y (minpoly F x) = 0 → y ≠ x →
      absVal (c - x) < absVal (x - y) := by
    rcases s.eq_empty_or_nonempty with hs | hs
    · refine ⟨0, zero_mem E, fun y hy hne => ?_⟩
      have := hmem y hy hne
      simp [hs] at this
    obtain ⟨y₀, hy₀, hmin⟩ := s.exists_min_image (fun y => absVal (x - y)) hs
    have hy₀' := Finset.mem_filter.1 hy₀
    have hy₀Q : aeval y₀ (minpoly F x) = 0 := by
      rw [aeval_def]
      exact (mem_roots_map (minpoly.ne_zero hint)).1 (Multiset.mem_toFinset.1 hy₀'.1)
    obtain ⟨c, hcE, hc⟩ := exists_lt_of_distance_lt (hspread y₀ (hroot y₀ hy₀Q) hy₀'.2)
    refine ⟨c, hcE, fun y hy hne => ?_⟩
    rw [Valuation.map_sub_swap]
    exact hc.trans_le (hmin y (hmem y hy hne))
  have hx : x ∈ henselizationIn F :=
    mem_of_absVal_sub_lt (isHenselianIn_henselizationIn F) (le_henselizationIn F)
      (le_henselizationIn F (hEF hcE)) hsep hc
  rw [henselization_eq_henselizationIn]
  exact hx

/-- **S1b, the Moebius case.** A root of a relation of degree one over `F` lies in `F`. -/
theorem mem_of_aeval_eq_zero_of_natDegree_eq_one
    {F : IntermediateField k (HahnSeries ℝ κ)} {Q : F[X]} {x : HahnSeries ℝ κ}
    (hQ : aeval x Q = 0) (hdeg : Q.natDegree = 1) : x ∈ F := by
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    simp at hdeg
  have halg : IsAlgebraic F x := ⟨Q, hQ0, hQ⟩
  have hint : IsIntegral F x := halg.isIntegral
  have hle := natDegree_le_of_dvd (minpoly.dvd F x hQ) hQ0
  obtain ⟨y, hy⟩ := minpoly.natDegree_eq_one_iff.1
    (le_antisymm (hdeg ▸ hle) (minpoly.natDegree_pos hint))
  exact hy ▸ y.2

/-- The swap frame: `z'` with `y` in slot `n` and `ω` in slot `j`. -/
def swapFrame (z' : Fin e → HahnSeries ℝ κ) (n j : Fin e) (y ω : HahnSeries ℝ κ) :
    Fin e → HahnSeries ℝ κ :=
  Function.update (Function.update z' n y) j ω

theorem swapFrame_apply_right (z' : Fin e → HahnSeries ℝ κ) (n j : Fin e)
    (y ω : HahnSeries ℝ κ) : swapFrame z' n j y ω j = ω :=
  Function.update_self _ _ _

theorem swapFrame_apply_left (z' : Fin e → HahnSeries ℝ κ) {n j : Fin e} (hnj : n ≠ j)
    (y ω : HahnSeries ℝ κ) : swapFrame z' n j y ω n = y := by
  rw [swapFrame, Function.update_of_ne hnj, Function.update_self]

theorem swapFrame_apply_of_ne (z' : Fin e → HahnSeries ℝ κ) {n j i : Fin e} (hin : i ≠ n)
    (hij : i ≠ j) (y ω : HahnSeries ℝ κ) : swapFrame z' n j y ω i = z' i := by
  rw [swapFrame, Function.update_of_ne hij, Function.update_of_ne hin]

/-- With `j` the only tight axis and the non-tight axes fixed by the re-centring, every axis
`i ∉ {n, j}` of the swap frame is the original axis `z i`. -/
theorem swapFrame_apply_eq {z z' : Fin e → HahnSeries ℝ κ} {n j i : Fin e}
    (hfix : ∀ i, IsNonTightAxis E z i → z' i = z i) (hT : ∀ l, l ≠ j → IsNonTightAxis E z l)
    (hin : i ≠ n) (hij : i ≠ j) (y ω : HahnSeries ℝ κ) : swapFrame z' n j y ω i = z i := by
  rw [swapFrame_apply_of_ne z' hin hij, hfix i (hT i hij)]

/-- **S1c, (Sep_h) in the swap frame, `|T| = 1`.** If every axis but `j` is non-tight, the
re-centring fixes them, and the old axis `z n` lies in `E(z'')^h` (S1a), then every original
axis lies in `E(z'')^h`, for `z'' = swapFrame z' n j (z j) ω`. -/
theorem sepH_swapFrame {z z' : Fin e → HahnSeries ℝ κ} {n j : Fin e} (hnj : n ≠ j)
    (hfix : ∀ i, IsNonTightAxis E z i → z' i = z i) (hT : ∀ l, l ≠ j → IsNonTightAxis E z l)
    {ω : HahnSeries ℝ κ} (hx : z n ∈ henselization (adjoinTuple E (swapFrame z' n j (z j) ω))) :
    ∀ i, z i ∈ henselization (adjoinTuple E (swapFrame z' n j (z j) ω)) := by
  intro i
  rcases eq_or_ne i n with rfl | hin
  · exact hx
  rw [← coe_henselizationField]
  refine le_henselizationField _ ?_
  rcases eq_or_ne i j with rfl | hij
  · simpa only [swapFrame_apply_left z' hnj] using mem_adjoinTuple E (swapFrame z' n i (z i) ω) n
  · rw [← swapFrame_apply_eq hfix hT hin hij (z j) ω]
    exact mem_adjoinTuple E _ i

/-- **S1d, the intersection step, `|T| = 1`.** If every axis but `j` is non-tight, the
re-centring fixes them, and `ω ∈ E(z)`, then every axis of the swap frame lies in `E(z)`. -/
theorem swapFrame_mem_adjoinTuple {z z' : Fin e → HahnSeries ℝ κ} {n j : Fin e}
    (hfix : ∀ i, IsNonTightAxis E z i → z' i = z i) (hT : ∀ l, l ≠ j → IsNonTightAxis E z l)
    {ω : HahnSeries ℝ κ} (hωL : ω ∈ adjoinTuple E z) :
    ∀ i, swapFrame z' n j (z j) ω i ∈ adjoinTuple E z := by
  intro i
  rcases eq_or_ne i j with rfl | hij
  · rw [swapFrame_apply_right]
    exact hωL
  rcases eq_or_ne i n with rfl | hin
  · rw [swapFrame_apply_left z' hij]
    exact mem_adjoinTuple E z j
  · rw [swapFrame_apply_eq hfix hT hin hij]
    exact mem_adjoinTuple E z i

/-- `E(x) ⊆ E(x')` when every `x i` lies in `E(x')`. -/
theorem adjoinTuple_le_of_forall_mem {ι ι' : Type*} {x : ι → HahnSeries ℝ κ}
    {x' : ι' → HahnSeries ℝ κ} (h : ∀ i, x i ∈ adjoinTuple E x') :
    adjoinTuple E x ≤ adjoinTuple E x' :=
  IntermediateField.adjoin_le_iff.2
    (Set.union_subset (le_adjoinTuple E x') (Set.range_subset_iff.2 h))

/-- **S1d, the henselizations agree.** Under (Sep_h) and the intersection step, the swap frame
and the chart field `E(z)` have the same henselization. -/
theorem henselization_adjoinTuple_swapFrame {z z' : Fin e → HahnSeries ℝ κ} {n j : Fin e}
    (hfix : ∀ i, IsNonTightAxis E z i → z' i = z i) (hT : ∀ l, l ≠ j → IsNonTightAxis E z l)
    {ω : HahnSeries ℝ κ} (hωL : ω ∈ adjoinTuple E z)
    (hsep : ∀ i, z i ∈ henselization (adjoinTuple E (swapFrame z' n j (z j) ω))) :
    henselization (adjoinTuple E (swapFrame z' n j (z j) ω)) = henselization (adjoinTuple E z) :=
  (henselization_eq_of_le (adjoinTuple_le_of_forall_mem (swapFrame_mem_adjoinTuple hfix hT hωL))
    (IntermediateField.adjoin_le_iff.2 (Set.union_subset
      (fun _ hc => le_henselizationField _ (le_adjoinTuple E _ hc))
      (Set.range_subset_iff.2 fun i => by
        have h := hsep i
        rw [← coe_henselizationField] at h
        exact h)))).symm

/-- The henselization is monotone. -/
theorem henselization_mono {F F' : IntermediateField k (HahnSeries ℝ κ)} (h : F ≤ F') :
    henselization F ⊆ henselization F' := by
  rw [← coe_henselizationField, ← coe_henselizationField]
  exact henselizationField_mono h

/-- **S1e, (Col-h).** Let `L ⊆ E(z'')^h` ((Sep_h)), let every frame axis lie in `L^h` (S1d), let
`E ⊆ C` (`C = C_α`), and let `g` map `L^h` onto itself (a letter, as in the third clause of
`IsGenericFlow`). Then `g(z''_i) ∈ C(z'')^h` for every `i`. -/
theorem colH_of_sepH {L C : IntermediateField k (HahnSeries ℝ κ)} {z'' : Fin e → HahnSeries ℝ κ}
    (hEC : E ≤ C) (hLF : L ≤ henselizationField (adjoinTuple E z''))
    (hFL : ∀ i, z'' i ∈ henselization L)
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : g '' henselization L = henselization L) :
    ∀ i, g (z'' i) ∈ henselization (adjoinTuple C z'') := by
  intro i
  have hgi : g (z'' i) ∈ henselization L := hg ▸ Set.mem_image_of_mem g (hFL i)
  have h1 := henselization_mono hLF hgi
  rw [henselization_eq_of_le (le_henselizationField _) le_rfl] at h1
  have hEC' : adjoinTuple E z'' ≤ adjoinTuple C z'' :=
    IntermediateField.adjoin_le_iff.2 (Set.union_subset
      (fun _ hc => le_adjoinTuple C z'' (hEC hc)) (Set.range_subset_iff.2 (mem_adjoinTuple C z'')))
  exact henselization_mono hEC' h1

end Singularity.Charts
