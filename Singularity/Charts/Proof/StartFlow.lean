/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.StartStrict
import Singularity.Charts.ModelLarge

/-!
# The start flow on the closed ball of the radius

Item J of block B1 of route R1 of Statement C, step (e), the automorphism `φ_s` of the start family for every parameter `s` with `|s| ≤ r(F)`. Let `F` be a formal flow of `L` that is a coordinate translation of a regular local chart of `L`, with ring `R`, and not tight at its radius `r(F)`, and let `w` be a finite Gauss tuple of positive radii over `L`. For `|s| ≤ r(F)` the realization `Q_s` extends to a ring map of `L` that moves each non-zero element by less than its absolute value (`Charts/Proof/StartStrict.lean`), and keeps `w` Gauss over its image. Since `Ω` is large, there is an isometric automorphism `φ_s` of `Ω` that is `Q_s` on `L` and fixes `w` (Proposition 20.2.4(c)). Then `φ_s`:

* fixes `k` and is the realization of `F` at `s` on `R`;
* moves each non-zero element `x` of `L(w)` by less than `|x|`: write `x = P(w) / Q(w)`, and use `|P^{Q_s}(w) - P(w)| < ‖P‖ = |P(w)|`;
* moves each non-zero element `x` of the henselization of `L(w)` by less than `|x|`: take `c ∈ L(w)` with `|x - c| < |x|`, so `|c| = |x|`; `φ_s` is isometric, so it moves `x - c` by at most `|x - c|`, and it moves `c` by less than `|c|`.

## Main statements

* `Charts.absVal_sub_lt_of_mem_adjoinTuple`: the bound on `L(w)`, for any ring map that extends a ring map of `L` moving each non-zero element by less than its absolute value and fixes `w`.
* `Charts.absVal_sub_lt_of_mem_henselization`: an isometric automorphism that moves each non-zero element of a field `M` by less than its absolute value does the same on the henselization of `M`.
* `Charts.FormalFlow.realizeField_eq_realize`: the extension is the realization wherever the latter converges.
* `Charts.FormalFlow.eq_realizeField_of_eq_realize`: a ring map of `Ω` that is the realization on the ring of the chart is the extension on `L`.
* `Charts.FormalFlow.absVal_sub_lt_of_eq_realize`: an isometric automorphism that is the realization on the ring of the chart and fixes `w` moves each non-zero element of the henselization of `L(w)` by less than its absolute value.
* `Charts.FormalFlow.exists_startFlow`: the automorphism `φ_s`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

local notation "Ω" => HahnSeries ℝ κ

/-- Let `σ` be a ring map of `L` that moves each non-zero element by less than its absolute value,
`w` a Gauss tuple of positive radii over `L`, and `j` a ring map of `Ω` that is `σ` on `L` and fixes
`w`. Then `j` moves each non-zero element `x` of `L(w)` by less than `|x|`. -/
theorem absVal_sub_lt_of_mem_adjoinTuple {σ : L →+* Ω}
    (hσ : ∀ x : L, x ≠ 0 → absVal (σ x - (x : Ω)) < absVal (x : Ω)) {ι : Type*} {w : ι → Ω}
    {c : ι → ℝ≥0} (hw : IsGaussTuple L w c) (hc : ∀ i, 0 < c i) (j : Ω →+* Ω)
    (hjσ : ∀ f : L, j f = σ f) (hjw : ∀ i, j (w i) = w i) {x : Ω} (hx : x ∈ adjoinTuple L w)
    (hx0 : x ≠ 0) : absVal (j x - x) < absVal x := by
  have hjc : j.comp (algebraMap L Ω) = σ := RingHom.ext hjσ
  have hjw' : j ∘ w = w := funext hjw
  have key : ∀ R : MvPolynomial ι L, MvPolynomial.aeval w R ≠ 0 →
      absVal (j (MvPolynomial.aeval w R) - MvPolynomial.aeval w R) <
        absVal (MvPolynomial.aeval w R) := fun R hR => by
    have hR0 : R ≠ 0 := fun h0 => hR (by rw [h0, map_zero])
    have hRw : absVal (MvPolynomial.aeval w R) = gaussNorm R c := hw R
    rw [hRw, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, hjc, hjw',
      ← MvPolynomial.aeval_def]
    exact absVal_eval₂_sub_aeval_lt σ hσ hw hc hR0
  obtain ⟨P, Q, hQ, rfl⟩ := exists_eq_div_of_mem_adjoinTuple hx
  have hP : MvPolynomial.aeval w P ≠ 0 := fun h0 => hx0 (by rw [h0, zero_div])
  rw [map_div₀]
  exact absVal_div_sub_lt (key P hP) (key Q hQ)

/-- An isometric automorphism `j` that moves each non-zero element of a field `M` by less than its
absolute value does the same on the henselization of `M`. -/
theorem absVal_sub_lt_of_mem_henselization {M : IntermediateField k Ω} {j : Ω ≃+* Ω}
    (hj : IsIsometric j) (hM : ∀ x ∈ M, x ≠ 0 → absVal (j x - x) < absVal x) {f : Ω}
    (hf : f ∈ henselization M) (hf0 : f ≠ 0) : absVal (j f - f) < absVal f := by
  have hpos : 0 < absVal f := pos_iff_ne_zero.2 ((map_ne_zero absVal).2 hf0)
  obtain ⟨c, hc, hfc⟩ := hf.2 _ hpos
  have hcf : absVal c = absVal f :=
    absVal_eq_of_absVal_sub_lt (by rwa [Valuation.map_sub_swap])
  have hc0 : c ≠ 0 := fun h0 => hpos.ne' (by rw [← hcf, h0, map_zero])
  have hsplit : j f - f = (j (f - c) - (f - c)) + (j c - c) := by rw [map_sub]; ring
  rw [hsplit]
  refine Valuation.map_add_lt _ ?_ ((hM c hc hc0).trans_eq hcf)
  refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ hfc)
  rw [hj]
  exact hfc

namespace FormalFlow

variable {F : FormalFlow L} {C : Chart k κ} {l : C.Idx}
  (hC : IsRegularLocalChart L C) (h : IsCoordinateTranslation L C l F.toAlgHom)
  (ht : ¬ IsTightAt L F.toAlgHom F.radius) {s : HahnSeries ℝ κ} (hs : absVal s ≤ F.radius)

/-- Where the realization of `F` at `s` converges on `L`, the extension `realizeField` is that
realization. -/
theorem realizeField_eq_realize {x : L} (hx : AbsValTendsToZero (F.realizeTerm s x)) :
    realizeField hC h ht hs x = F.realize s x := by
  let this := (IsRegularLocalChart.ringToField hC).toRingHom.toAlgebra
  have : IsFractionRing C.ring L := IsRegularLocalChart.isFractionRing hC
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C.ring) x
  have hb0 : algebraMap C.ring L b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hconv : ∀ y : C.ring, AbsValTendsToZero (F.realizeTerm s (algebraMap C.ring L y)) :=
    fun y => absValTendsToZero_of_mem_ring hC h (hs.trans_lt F.radius_lt_one) y.2
  have hR : ∀ y : C.ring, realizeField hC h ht hs (algebraMap C.ring L y) =
      F.realize s (algebraMap C.ring L y) := realizeField_ringToField hC h ht hs
  have hmul : F.realize s (algebraMap C.ring L a) =
      F.realize s (algebraMap C.ring L a / algebraMap C.ring L b) *
        F.realize s (algebraMap C.ring L b) := by
    rw [← F.realize_mul_of hx (hconv b) (by rw [div_mul_cancel₀ _ hb0]; exact hconv a),
      div_mul_cancel₀ _ hb0]
  have hne : F.realize s (algebraMap C.ring L b) ≠ 0 := by
    rw [← hR]
    exact (map_ne_zero _).2 hb0
  rw [map_div₀, hR, hR, hmul, mul_div_cancel_right₀ _ hne]

/-- A ring map of `Ω` that is the realization of `F` at `s` on the ring of the chart is the extension
`realizeField` on `L`. -/
theorem eq_realizeField_of_eq_realize (j : Ω →+* Ω)
    (hj : ∀ f ∈ C.ring, j f = F.realize s (ofAmbient L f)) (x : L) :
    j x = realizeField hC h ht hs x := by
  let this := (IsRegularLocalChart.ringToField hC).toRingHom.toAlgebra
  have : IsFractionRing C.ring L := IsRegularLocalChart.isFractionRing hC
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := C.ring) x
  have hR : ∀ y : C.ring, j (algebraMap C.ring L y : Ω) =
      realizeField hC h ht hs (algebraMap C.ring L y) := fun y => by
    have e : ofAmbient L (y : Ω) = IsRegularLocalChart.ringToField hC y := ofAmbient_of_mem _
    exact (hj y y.2).trans ((congrArg _ e).trans (realizeField_ringToField hC h ht hs y).symm)
  rw [IntermediateField.coe_div, map_div₀, map_div₀, hR, hR]

include hC h ht hs in
/-- An isometric automorphism of `Ω` that is the realization of `F` at `s` on the ring of the chart
and fixes a Gauss tuple `w` of positive radii over `L` moves each non-zero element `x` of the
henselization of `L(w)` by less than `|x|`. -/
theorem absVal_sub_lt_of_eq_realize {j : Ω ≃+* Ω} (hj : IsIsometric j)
    (hjR : ∀ f ∈ C.ring, j f = F.realize s (ofAmbient L f)) {ι : Type*} {w : ι → Ω}
    {c : ι → ℝ≥0} (hw : IsGaussTuple L w c) (hc : ∀ i, 0 < c i) (hjw : ∀ i, j (w i) = w i)
    {x : Ω} (hx : x ∈ henselization (adjoinTuple L w)) (hx0 : x ≠ 0) :
    absVal (j x - x) < absVal x :=
  absVal_sub_lt_of_mem_henselization hj (fun _ hy hy0 => absVal_sub_lt_of_mem_adjoinTuple
    (fun _ hz => absVal_realizeField_sub_lt hC h ht hs hz) hw hc j.toRingHom
    (eq_realizeField_of_eq_realize hC h ht hs j.toRingHom hjR) hjw hy hy0) hx hx0

include hC h ht hs in
/-- **Step (e), the start flow.** Let `F` be a coordinate translation of a regular local chart of `L`,
not tight at its radius, `w` a finite Gauss tuple of positive radii over `L`, and `|s| ≤ r(F)`. Then
some isometric automorphism `φ_s` of `Ω` fixes `k` and `w`, is the realization of `F` at `s` on the
ring of the chart, and moves each non-zero element `x` of the henselization of `L(w)` by less than
`|x|`. -/
theorem exists_startFlow {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    (hL : Algebra.trdeg k L ≤ ℵ₀) {ι : Type*} [Finite ι] {w : ι → Ω}
    {c : ι → ℝ≥0} (hw : IsGaussTuple L w c) (hc : ∀ i, 0 < c i) :
    ∃ j : Ω ≃+* Ω, IsIsometric j ∧ FixesGround k j ∧
      (∀ f ∈ C.ring, j f = F.realize s (ofAmbient L f)) ∧ (∀ i, j (w i) = w i) ∧
      ∀ x ∈ henselization (adjoinTuple L w), x ≠ 0 → absVal (j x - x) < absVal x := by
  obtain ⟨j, hj, hjσ, hjw⟩ := exists_isIsometric_of_isGaussTuple h0 h1 hL hw hc
    (absVal_eval₂_eq_gaussNorm_of_absVal_sub_lt _
      (fun _ hx => absVal_realizeField_sub_lt hC h ht hs hx) hw hc)
  have hjR : ∀ f ∈ C.ring, j f = F.realize s (ofAmbient L f) := fun f hf => by
    have e : ((ofAmbient L f : L) : Ω) = f := by
      rw [ofAmbient_of_mem (hC.model.localRing_subset hf)]
    calc j f = j (ofAmbient L f : Ω) := by rw [e]
      _ = realizeField hC h ht hs (ofAmbient L f) := hjσ _
      _ = F.realize s (ofAmbient L f) := realizeField_of_mem_ring hC h ht hs hf
  refine ⟨j, hj, fun y => ?_, hjR, hjw, fun x hx hx0 =>
    absVal_sub_lt_of_eq_realize hC h ht hs hj hjR hw hc hjw hx hx0⟩
  have e := hjσ (algebraMap k L y)
  rw [realizeField_algebraMap] at e
  exact e

end FormalFlow

end Singularity.Charts
