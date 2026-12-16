/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.BoundaryTranslation
import Singularity.Charts.Proof.ChartNormal

/-!
# The realization of a coordinate translation on the closed ball of its radius

Item J of block B1 of route R1 of Statement C, steps (a) to (d), the start family for every parameter `s` with `|s| ≤ r(F)`. Let `F` be a formal flow of `L` that is a coordinate translation of a regular local chart `σ` of `L`, with ring `R`, and not tight at its radius `r(F)`. For `|s| ≤ r(F)`:

* (a) the realization `Q_s(f) = Σ_e coeff_e α(f) s^e` converges on `R` and is a ring map `R → Ω`, since the coefficients of `α` stay in `R` and so in the unit ball (`Charts.FormalFlow.realizeRing`);
* (b) it moves each non-zero `f ∈ R` by less than `|f|`: each term of degree `e ≥ 1` has `|coeff_e α(f)| |s|^e ≤ |coeff_e α(f)| r(F)^e < |f|`, because `F` is not tight at `r(F)` (`Charts.FormalFlow.absVal_realize_sub_lt_of_mem_ring`);
* (c) it extends to the field of fractions `L` of `R`, still moving each non-zero element by less than its absolute value, so it is isometric and fixes `k` (`Charts.FormalFlow.realizeField`);
* (d) a ring map of `L` that moves each non-zero element by less than its absolute value moves the value of a polynomial at a Gauss tuple over `L` by less than its Gauss norm, so it keeps every Gauss tuple over `L` Gauss over the image, with the same radii (`Charts.absVal_eval₂_sub_aeval_lt`, `Charts.absVal_eval₂_eq_gaussNorm_of_absVal_sub_lt`).

The parameter `s` may lie on the boundary `|s| = r(F)`. There the bound `|Q_s(f) - f| ≤ (|s| / t) |f|` for a radius `t > |s|` of norm non-increase is not available, and the strict inequality comes from the slack at the radius instead.

## Main definitions

* `Charts.FormalFlow.realizeRing`: the realization `Q_s` on the ring of the chart, for `|s| < 1`.
* `Charts.FormalFlow.realizeField`: its extension to `L`, for `|s| ≤ r(F)`.

## Main statements

* `Charts.FormalFlow.absVal_realize_sub_lt_of_mem_ring`: step (b).
* `Charts.FormalFlow.absVal_realizeField_sub_lt`, `Charts.FormalFlow.absVal_realizeField`: step (c).
* `Charts.absVal_eval₂_sub_aeval_lt`, `Charts.absVal_eval₂_eq_gaussNorm_of_absVal_sub_lt`: step (d).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

local notation "Ω" => HahnSeries ℝ κ

/-- **Step (d), the difference.** A ring map `σ` of `L` that moves each non-zero element by less
than its absolute value moves the value at a Gauss tuple `w` of positive radii `c` over `L` of a
non-zero polynomial `P` by less than `‖P‖_c`: `|P^σ(w) - P(w)| < ‖P‖_c`. -/
theorem absVal_eval₂_sub_aeval_lt (σ : L →+* Ω)
    (hσ : ∀ x : L, x ≠ 0 → absVal (σ x - (x : Ω)) < absVal (x : Ω)) {ι : Type*} {w : ι → Ω}
    {c : ι → ℝ≥0} (hw : IsGaussTuple L w c) (hc : ∀ i, 0 < c i) {P : MvPolynomial ι L}
    (hP0 : P ≠ 0) :
    absVal (MvPolynomial.eval₂ σ w P - MvPolynomial.aeval w P) < gaussNorm P c := by
  classical
  have hpr : ∀ d : ι →₀ ℕ, 0 < d.prod fun i e => c i ^ e :=
    fun d => Finset.prod_pos fun i _ => pow_pos (hc i) _
  have hpos : 0 < gaussNorm P c := by
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hP0
    have hcd : 0 < absVal (P.coeff d : Ω) :=
      pos_iff_ne_zero.2 ((map_ne_zero absVal).2 (by simpa using hd))
    exact lt_of_lt_of_le (mul_pos hcd (hpr d)) (coeff_mul_le_gaussNorm P c d)
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq,
    ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ hpos.ne' fun d hd => ?_
  rw [← sub_mul, map_mul, map_prod]
  have hprod : ∏ i ∈ d.support, absVal (w i ^ d i) = d.prod fun i e => c i ^ e := by
    rw [Finsupp.prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, hw.absVal_eq i]
  rw [hprod]
  calc _ < absVal (P.coeff d : Ω) * d.prod fun i e => c i ^ e :=
        mul_lt_mul_of_pos_right (hσ _ (MvPolynomial.mem_support_iff.1 hd)) (hpr d)
    _ ≤ gaussNorm P c := coeff_mul_le_gaussNorm P c d

/-- **Step (d).** A ring map `σ` of `L` that moves each non-zero element by less than its absolute
value keeps a Gauss tuple `w` of positive radii `c` over `L` Gauss over `σ(L)`:
`|P^σ(w)| = ‖P‖_c` for every polynomial `P` over `L`. -/
theorem absVal_eval₂_eq_gaussNorm_of_absVal_sub_lt (σ : L →+* Ω)
    (hσ : ∀ x : L, x ≠ 0 → absVal (σ x - (x : Ω)) < absVal (x : Ω)) {ι : Type*} {w : ι → Ω}
    {c : ι → ℝ≥0} (hw : IsGaussTuple L w c) (hc : ∀ i, 0 < c i) (P : MvPolynomial ι L) :
    absVal (MvPolynomial.eval₂ σ w P) = gaussNorm P c := by
  have hP : absVal (MvPolynomial.aeval w P) = gaussNorm P c := hw P
  rcases eq_or_ne P 0 with rfl | hP0
  · simp [gaussNorm]
  have hsplit : MvPolynomial.eval₂ σ w P =
      MvPolynomial.aeval w P + (MvPolynomial.eval₂ σ w P - MvPolynomial.aeval w P) := by ring
  rw [hsplit, Valuation.map_add_eq_of_lt_left, hP]
  rw [hP]
  exact absVal_eval₂_sub_aeval_lt σ hσ hw hc hP0

namespace FormalFlow

variable {F : FormalFlow L} {C : Chart k κ} {l : C.Idx}
  (hC : IsRegularLocalChart L C) (h : IsCoordinateTranslation L C l F.toAlgHom)

include hC h in
/-- On the ring of the chart the coefficients of a coordinate translation lie in the unit ball. -/
theorem absVal_coeff_le_one_of_mem_ring {x : L} (hx : (x : Ω) ∈ C.ring) (e : ℕ) :
    absVal ((PowerSeries.coeff e (F.toAlgHom x) : L) : Ω) ≤ 1 := by
  have h' := hC.model.absVal_le_one (IsCoordinateTranslation.seriesCoeff_mem_ring hC h hx e)
  rwa [seriesCoeff, ofAmbient_coe] at h'

include hC h in
/-- For `|s| < 1` the realization converges on the ring of the chart. -/
theorem absValTendsToZero_of_mem_ring {s : Ω} (hs : absVal s < 1) {x : L} (hx : (x : Ω) ∈ C.ring) :
    AbsValTendsToZero (F.realizeTerm s x) :=
  F.absValTendsToZero_realizeTerm_of_le_one le_rfl hs (absVal_coeff_le_one_of_mem_ring hC h hx)

/-- **Step (a).** For `|s| < 1`, the realization `Q_s` of a coordinate translation is a ring map on
the ring of the chart. -/
noncomputable def realizeRing {s : Ω} (hs : absVal s < 1) : C.ring →+* Ω where
  toFun f := F.realize s (IsRegularLocalChart.ringToField hC f)
  map_one' := by
    show F.realize s (IsRegularLocalChart.ringToField hC 1) = 1
    rw [map_one, realize_one]
  map_mul' f g := by
    show F.realize s (IsRegularLocalChart.ringToField hC (f * g)) =
      F.realize s (IsRegularLocalChart.ringToField hC f) *
        F.realize s (IsRegularLocalChart.ringToField hC g)
    rw [map_mul]
    exact F.realize_mul_of (absValTendsToZero_of_mem_ring hC h hs f.2)
      (absValTendsToZero_of_mem_ring hC h hs g.2) (absValTendsToZero_of_mem_ring hC h hs (f * g).2)
  map_zero' := by
    show F.realize s (IsRegularLocalChart.ringToField hC 0) = 0
    rw [map_zero, realize_zero]
  map_add' f g := by
    show F.realize s (IsRegularLocalChart.ringToField hC (f + g)) =
      F.realize s (IsRegularLocalChart.ringToField hC f) +
        F.realize s (IsRegularLocalChart.ringToField hC g)
    rw [map_add]
    exact F.realize_add_of (absValTendsToZero_of_mem_ring hC h hs f.2)
      (absValTendsToZero_of_mem_ring hC h hs g.2) (absValTendsToZero_of_mem_ring hC h hs (f + g).2)

theorem realizeRing_apply {s : Ω} (hs : absVal s < 1) (f : C.ring) :
    realizeRing hC h hs f = F.realize s (IsRegularLocalChart.ringToField hC f) :=
  rfl

include hC h in
/-- **Step (b).** Let `F` be not tight at its radius and `|s| ≤ r(F)`. Then `Q_s` moves each non-zero
element `f` of the ring of the chart by less than `|f|`. -/
theorem absVal_realize_sub_lt_of_mem_ring (ht : ¬ IsTightAt L F.toAlgHom F.radius) {s : Ω}
    (hs : absVal s ≤ F.radius) {x : L} (hx : (x : Ω) ∈ C.ring) (hx0 : x ≠ 0) :
    absVal (F.realize s x - (x : Ω)) < absVal (x : Ω) := by
  classical
  have hs1 : absVal s < 1 := hs.trans_lt F.radius_lt_one
  have hf := absValTendsToZero_of_mem_ring hC h hs1 hx
  have hsub : F.realize s x - (x : Ω) =
      (hf.family - HahnSeries.SummableFamily.single 0 (x : Ω)).hsum := by
    rw [HahnSeries.SummableFamily.hsum_sub, HahnSeries.SummableFamily.hsum_single, realize_eq hf]
  have hpos : 0 < absVal (x : Ω) := pos_iff_ne_zero.2 ((map_ne_zero absVal).2 (by simpa using hx0))
  rw [hsub]
  refine absVal_hsum_lt _ hpos fun e => ?_
  rw [HahnSeries.SummableFamily.sub_apply, AbsValTendsToZero.family_apply,
    HahnSeries.SummableFamily.single_toFun]
  rcases eq_or_ne e 0 with rfl | he
  · rw [Pi.single_eq_same, realizeTerm_zero, sub_self, map_zero]
    exact hpos
  · rw [Pi.single_eq_of_ne he, sub_zero, realizeTerm, map_mul, map_pow]
    calc _ ≤ absVal ((PowerSeries.coeff e (F.toAlgHom x) : L) : Ω) * F.radius ^ e :=
          mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hs e)
      _ < absVal (x : Ω) := absVal_coeff_mul_radius_lt ht hx0 (Nat.one_le_iff_ne_zero.2 he)

/-- Under the hypotheses of step (b), `Q_s` is injective on the ring of the chart. -/
theorem realizeRing_injective (ht : ¬ IsTightAt L F.toAlgHom F.radius) {s : Ω}
    (hs : absVal s ≤ F.radius) :
    Function.Injective (realizeRing hC h (hs.trans_lt F.radius_lt_one)) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  by_contra hf0
  have hx0 : IsRegularLocalChart.ringToField hC f ≠ 0 := fun h0 =>
    hf0 (IsRegularLocalChart.ringToField_injective hC (h0.trans (map_zero _).symm))
  have := absVal_realize_sub_lt_of_mem_ring hC h ht hs
    (x := IsRegularLocalChart.ringToField hC f) f.2 hx0
  rw [show F.realize s (IsRegularLocalChart.ringToField hC f) = 0 from hf, zero_sub,
    Valuation.map_neg] at this
  exact lt_irrefl _ this

/-- **Step (c).** Let `F` be not tight at its radius and `|s| ≤ r(F)`. The realization `Q_s` on the
ring of the chart extends to a ring map `L → Ω`, through the field of fractions. -/
noncomputable def realizeField (ht : ¬ IsTightAt L F.toAlgHom F.radius) {s : Ω}
    (hs : absVal s ≤ F.radius) : L →+* Ω :=
  letI := (IsRegularLocalChart.ringToField hC).toRingHom.toAlgebra
  haveI : IsFractionRing C.ring L := IsRegularLocalChart.isFractionRing hC
  IsFractionRing.lift (realizeRing_injective hC h ht hs)

/-- On the ring of the chart, the extension is the realization. -/
theorem realizeField_ringToField (ht : ¬ IsTightAt L F.toAlgHom F.radius) {s : Ω}
    (hs : absVal s ≤ F.radius) (f : C.ring) :
    realizeField hC h ht hs (IsRegularLocalChart.ringToField hC f) =
      F.realize s (IsRegularLocalChart.ringToField hC f) := by
  let this := (IsRegularLocalChart.ringToField hC).toRingHom.toAlgebra
  have : IsFractionRing C.ring L := IsRegularLocalChart.isFractionRing hC
  exact IsFractionRing.lift_algebraMap (realizeRing_injective hC h ht hs) f

/-- On the ring of the chart, the extension is the realization, in the form of
`Charts.IsStartFamily.act`. -/
theorem realizeField_of_mem_ring (ht : ¬ IsTightAt L F.toAlgHom F.radius) {s : Ω}
    (hs : absVal s ≤ F.radius) {f : Ω} (hf : f ∈ C.ring) :
    realizeField hC h ht hs (ofAmbient L f) = F.realize s (ofAmbient L f) := by
  have e : ofAmbient L f = IsRegularLocalChart.ringToField hC ⟨f, hf⟩ :=
    ofAmbient_of_mem (hC.model.localRing_subset hf)
  rw [e, realizeField_ringToField]

/-- **Step (c), the strict bound.** The extension moves each non-zero element `x` of `L` by less
than `|x|`. -/
theorem absVal_realizeField_sub_lt (ht : ¬ IsTightAt L F.toAlgHom F.radius) {s : Ω}
    (hs : absVal s ≤ F.radius) {x : L} (hx0 : x ≠ 0) :
    absVal (realizeField hC h ht hs x - (x : Ω)) < absVal (x : Ω) := by
  let this := (IsRegularLocalChart.ringToField hC).toRingHom.toAlgebra
  have : IsFractionRing C.ring L := IsRegularLocalChart.isFractionRing hC
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C.ring) x
  have hb0 : algebraMap C.ring L b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have ha0 : algebraMap C.ring L a ≠ 0 := fun ha => hx0 (by rw [ha, zero_div])
  have key : ∀ y : C.ring, algebraMap C.ring L y ≠ 0 →
      absVal (realizeField hC h ht hs (algebraMap C.ring L y) - (algebraMap C.ring L y : Ω)) <
        absVal (algebraMap C.ring L y : Ω) := fun y hy => by
    rw [show realizeField hC h ht hs (algebraMap C.ring L y) =
        F.realize s (IsRegularLocalChart.ringToField hC y) from realizeField_ringToField hC h ht hs y]
    exact absVal_realize_sub_lt_of_mem_ring hC h ht hs (x := IsRegularLocalChart.ringToField hC y)
      y.2 hy
  rw [map_div₀, IntermediateField.coe_div]
  exact absVal_div_sub_lt (key a ha0) (key b hb0)

/-- **Step (c), isometry.** The extension is isometric on `L`. -/
theorem absVal_realizeField (ht : ¬ IsTightAt L F.toAlgHom F.radius) {s : Ω}
    (hs : absVal s ≤ F.radius) (x : L) : absVal (realizeField hC h ht hs x) = absVal (x : Ω) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  exact absVal_eq_of_absVal_sub_lt (absVal_realizeField_sub_lt hC h ht hs hx0)

/-- **Step (c), the ground field.** The extension fixes `k`. -/
theorem realizeField_algebraMap (ht : ¬ IsTightAt L F.toAlgHom F.radius) {s : Ω}
    (hs : absVal s ≤ F.radius) (c : k) :
    realizeField hC h ht hs (algebraMap k L c) = algebraMap k Ω c := by
  have e : algebraMap k L c = IsRegularLocalChart.ringToField hC (algebraMap k C.ring c) :=
    ((IsRegularLocalChart.ringToField hC).commutes c).symm
  rw [e, realizeField_ringToField, ← e, realize_algebraMap]

end FormalFlow

end Singularity.Charts
