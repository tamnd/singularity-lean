/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.SwapAssembly

/-!
# The Cremona criterion for a Hensel frame

Two axes `z = (x, w)` over `E` in the tight block of Lemma AB (Volume 10, Section 21.3,
issue #1435), with `x` non-tight. An element `t` has transcendental type over `E` if `t ∉ E^alg`
and `t` has witness `0` over `E^alg`; for an element of finite distance this is reached by
subtracting a closest point of `E`. If `E(v, t) = E(z)` for such a `t`, then `(v, t)` is a Hensel
frame of `z`. So for two axes a Hensel frame exists as soon as the field `E(z)` has a generating
pair one member of which has transcendental type: no density estimate is needed.

## Main results

* `Charts.witness_zero_of_delta_eq_zero`: witness `0` over `G^alg` persists over `F^alg` when
  `δ(F^alg / G^alg) = 0`.
* `Charts.isHenselFrame_of_adjoin_eq`: Lemma Cr, the Cremona criterion.

## The proofs

The helper counts `δ`. If `|t - c| < |t|` for some `c ∈ F^alg` outside `G^alg`, then the step of
`c` over `G^alg` has `δ = 0`, so `c` is non-tight over `G^alg`. Non-tightness at `0` gives
`c'' ∈ G^alg` with `|c - c''| < |c| = |t|`, hence `|t - c''| < |t|`, against witness `0`.

For Lemma Cr, put `A = E^alg`. Through `z` the steps of `w, x` give `δ(E(z)^alg / A) ≤ 1 + 0`.
Through `(v, t)` the step of `t` has `δ = 1` (witness `0`), so the step of `v` over `E(t)^alg`
has `δ = 0`: slot `0` is non-tight. For slot `1`: if `v` is tight over `A`, its step has
`δ = 1` and the step of `t` over `E(v)^alg` has `δ = 0`, so `t` is non-tight there. If `v` is
non-tight over `A`, its step has `δ = 0` and the helper makes `t` of witness `0` over
`E(v)^alg`. Hull independence follows from the algebraic hull (S3a), and the henselization
clauses are immediate from `E(v, t) = E(z)`.
-/

open Cardinal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
variable {E : IntermediateField k (HahnSeries ℝ κ)}

/-- For two axes, `F_0 = E(z 1)^alg`, `F_1 = E(z 0)^alg` and `E(z) = E(z 1)(z 0)`. -/
theorem axisHull_fin_two (z : Fin 2 → HahnSeries ℝ κ) :
    axisHull E z 0 = algHull (adjoinOne E (z 1)) ∧
      axisHull E z 1 = algHull (adjoinOne E (z 0)) ∧
      adjoinTuple E z = adjoinOne (adjoinOne E (z 1)) (z 0) := by
  have hR : adjoinRest E z 0 1 = E := by
    have : IsEmpty {l : Fin 2 // l ≠ 0 ∧ l ≠ 1} :=
      ⟨fun ⟨l, h0, h1⟩ => by fin_cases l <;> simp_all⟩
    exact adjoinTuple_of_isEmpty E _
  have h := adjoinTuple_eq_adjoinOne_pair (E := E) (z := z) (n := 0) (j := 1) (by decide)
  rwa [hR] at h

variable [IsAlgClosed κ]

/-- **Witness `0` survives a `δ = 0` extension.** If `G ≤ F` have finite transcendence degree,
`δ(F^alg / G^alg) = 0` and `t` has witness `0` over `G^alg`, then `t` has witness `0` over
`F^alg`. -/
theorem witness_zero_of_delta_eq_zero {G F : IntermediateField k (HahnSeries ℝ κ)}
    (hG : Algebra.trdeg k G < ℵ₀) (hF : Algebra.trdeg k F < ℵ₀) (hGF : G ≤ F)
    (h0 : delta (algHull G) (algHull F) = 0) {t : HahnSeries ℝ κ}
    (ht : ∀ c ∈ algHull G, absVal t ≤ absVal (t - c)) :
    ∀ c ∈ algHull F, absVal t ≤ absVal (t - c) := by
  intro c hc
  by_contra hlt
  rw [not_le] at hlt
  by_cases hcA : c ∈ algHull G
  · exact not_le.2 hlt (ht c hcA)
  have hle : algHull (adjoinOne G c) ≤ algHull F := by
    rw [← algHull_algHull F]
    exact algHull_mono (adjoinOne_le (hGF.trans (le_algHull F)) hc)
  have hc0 : delta (algHull G) (algHull (adjoinOne G c)) = 0 := nonpos_iff_eq_zero.1
    ((delta_mono (algHull_mono (le_adjoinOne G c)) hle (trdeg_algHull_lt_aleph0 hF)).trans_eq h0)
  have hna : ∀ c' ∈ algHull G, distance (algHull G) c < absVal (c - c') := by
    by_contra hna
    rw [delta_algHull_adjoinOne_eq_one_of_not_forall hG hcA hna] at hc0
    exact one_ne_zero hc0
  obtain ⟨c'', hc'', hlt'⟩ := exists_lt_of_distance_lt (by simpa using hna 0 (zero_mem _))
  have hct : absVal c = absVal t :=
    Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
  refine not_le.2 ?_ (ht c'' hc'')
  rw [← sub_add_sub_cancel t c c'']
  exact (Valuation.map_add _ _ _).trans_lt (max_lt hlt (hlt'.trans_eq hct))

/-- **Lemma Cr, the Cremona criterion.** Let `z = (x, w)` be hull independent over `E` with `x`
non-tight. Let `t` have transcendental type over `E`: `t ∉ E^alg` and `t` has witness `0` over
`E^alg` (the caller subtracts a closest point of `E` first, which does not change `E(v, t)`).
If `E(v, t) = E(z)`, then `(v, t)` is a Hensel frame of `z`. -/
theorem isHenselFrame_of_adjoin_eq (hE : Algebra.trdeg k E < ℵ₀) {z : Fin 2 → HahnSeries ℝ κ}
    (hz : IsHullIndependent E z) (hx : IsNonTightAxis E z 0) {v t : HahnSeries ℝ κ}
    (hL : adjoinTuple E ![v, t] = adjoinTuple E z) (ht : t ∉ algHull E)
    (htw : ∀ c ∈ algHull E, absVal t ≤ absVal (t - c)) :
    IsHenselFrame E z ![v, t] := by
  have hN : algHull (adjoinTuple E ![v, t]) = algHull (adjoinTuple E z) := by rw [hL]
  have hz'' := isHullIndependent_of_algHull_eq hE hz hN
  obtain ⟨h0, h1, hT⟩ := axisHull_fin_two (E := E) ![v, t]
  obtain ⟨g0, -, gT⟩ := axisHull_fin_two (E := E) z
  have hv : v ∉ algHull (adjoinOne E t) := by
    have := hz'' 0
    rwa [h0] at this
  have ht' : t ∉ algHull (adjoinOne E v) := by
    have := hz'' 1
    rwa [h1] at this
  change adjoinTuple E ![v, t] = adjoinOne (adjoinOne E t) v at hT
  have hvA : v ∉ algHull E := fun h => hv (algHull_mono (le_adjoinOne E t) h)
  have hEt := trdeg_adjoinOne_lt_aleph0 hE t
  have hEv := trdeg_adjoinOne_lt_aleph0 hE v
  -- through `z`: `δ(E(z)^alg / E^alg) ≤ 1 + 0`
  unfold IsNonTightAxis at hx
  rw [g0] at hx
  have hle : delta (algHull E) (algHull (adjoinTuple E z)) ≤ 1 := by
    rw [gT, delta_algHull_adjoinOne_add (trdeg_adjoinOne_lt_aleph0 hE (z 1))
      (algHull_mono (le_adjoinOne E (z 1))) (z 0), delta_algHull_adjoinOne_eq_zero_of_forall hx,
      add_zero]
    simpa only [algHull_adjoinOne_algHull] using delta_algHull_adjoinOne_le_one hE (z 1)
  have hfalse : delta (algHull E) (algHull (adjoinTuple E z)) ≠ 1 + 1 := fun h => by
    rw [h, one_add_one_eq_two] at hle
    exact not_le.2 Cardinal.one_lt_two hle
  -- slot `0`: through `t`, `v` is non-tight over `E(t)^alg`
  have hv0 : ∀ c ∈ algHull (adjoinOne E t),
      distance (algHull (adjoinOne E t)) v < absVal (v - c) := by
    by_contra hna
    have h2 := delta_algHull_adjoinOne_add hEt (algHull_mono (le_adjoinOne E t)) v
    rw [delta_algHull_adjoinOne_eq_one_of_witness_zero hE htw ht,
      delta_algHull_adjoinOne_eq_one_of_not_forall hEt hv hna, ← hT, hN] at h2
    exact hfalse h2
  refine ⟨hz'', hN, Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun i => ?_, fun i => ?_⟩
  · left
    unfold IsNonTightAxis
    rw [h0]
    exact hv0
  · by_cases hvn : ∀ c ∈ algHull E, distance (algHull E) v < absVal (v - c)
    · right
      unfold IsWitnessZeroAxis
      rw [h1]
      exact witness_zero_of_delta_eq_zero hE hEv (le_adjoinOne E v)
        (delta_algHull_adjoinOne_eq_zero_of_forall hvn) htw
    · left
      unfold IsNonTightAxis
      rw [h1]
      change ∀ c ∈ algHull (adjoinOne E v),
        distance (algHull (adjoinOne E v)) t < absVal (t - c)
      by_contra hna
      have h2 := delta_algHull_adjoinOne_add hEv (algHull_mono (le_adjoinOne E v)) t
      rw [delta_algHull_adjoinOne_eq_one_of_not_forall hE hvA hvn,
        delta_algHull_adjoinOne_eq_one_of_not_forall hEv ht' hna, adjoinOne_comm, ← hT,
        hN] at h2
      exact hfalse h2
  · rw [hL, ← coe_henselizationField]
    exact le_henselizationField _ (mem_adjoinTuple E z i)
  · rw [← hL, ← coe_henselizationField]
    exact le_henselizationField _ (mem_adjoinTuple E _ i)

end Singularity.Charts
