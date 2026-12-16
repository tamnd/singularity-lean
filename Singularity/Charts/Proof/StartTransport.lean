/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.BoundaryTranslation
import Singularity.Charts.Proof.ChartNormal
import Singularity.Charts.Proof.MoveGraded

/-!
# The realization of a coordinate translation, transported along an isometric embedding

Item S0b of block B1 of route R1 of Statement C, step 1: the base of the start letter. Let `F` be a formal flow of `L` that is a coordinate translation of a regular local chart of `L`, with ring `R`, and let `σ : L → Ω` be an isometric ring map. The realization of `F` at `b`, read through `σ`, is `Q^σ_b(f) = Σ_e σ(coeff_e α(f)) b^e`. For `σ` the inclusion it is the realization `Q_b` (`Charts.FormalFlow.realizeVia_val`).

* For `|b| < 1` the series converges on `R`, since the coefficients of `α` stay in `R` and `σ` is isometric, and `Q^σ_b` is a ring map `R → Ω` (`Charts.FormalFlow.realizeRingVia`).
* If `F` is not tight at its radius `r(F)` and `|b| ≤ r(F)`, then `|Q^σ_b(f) - σ(f)| < |σ(f)|` for every non-zero `f ∈ R` (`Charts.FormalFlow.absVal_realizeVia_sub_lt_of_mem_ring`).
* Then `Q^σ_b` extends to `L`, the field of fractions of `R`, with the same bound, so the extension has the leading terms of `σ` (`Charts.FormalFlow.realizeFieldVia`, `Charts.FormalFlow.hasSameLeadingTerms_realizeFieldVia`).
* Two ring maps of `L` that differ on each non-zero `x` by less than `|x|` take values at a tuple of absolute values `c` that differ by less than the Gauss norm `‖P‖_c` (`Charts.absVal_eval₂_sub_eval₂_lt`).

## Main definitions

* `Charts.FormalFlow.realizeVia`: the realization read through `σ`.
* `Charts.FormalFlow.realizeRingVia`: the ring map on the ring of the chart, for `|b| < 1`.
* `Charts.FormalFlow.realizeFieldVia`: its extension to `L`, for `|b| ≤ r(F)`.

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

/-- Two ring maps `σ₁` and `σ₂` of `L` with `|σ₁ x - σ₂ x| < |x|` for every non-zero `x` take values
at a tuple `v` with `|v_i| = c_i > 0` that differ by less than the Gauss norm:
`|P^σ₁(v) - P^σ₂(v)| < ‖P‖_c` for every non-zero polynomial `P` over `L`. -/
theorem absVal_eval₂_sub_eval₂_lt (σ₁ σ₂ : L →+* HahnSeries ℝ κ)
    (h : ∀ x : L, x ≠ 0 → absVal (σ₁ x - σ₂ x) < absVal (x : HahnSeries ℝ κ)) {ι : Type*}
    {v : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0} (hv : ∀ i, absVal (v i) = c i) (hc : ∀ i, 0 < c i)
    {P : MvPolynomial ι L} (hP0 : P ≠ 0) :
    absVal (MvPolynomial.eval₂ σ₁ v P - MvPolynomial.eval₂ σ₂ v P) < gaussNorm P c := by
  classical
  have hpr : ∀ d : ι →₀ ℕ, 0 < d.prod fun i e => c i ^ e :=
    fun d => Finset.prod_pos fun i _ => pow_pos (hc i) _
  have hpos : 0 < gaussNorm P c := by
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hP0
    have hcd : 0 < absVal (P.coeff d : HahnSeries ℝ κ) :=
      pos_iff_ne_zero.2 ((map_ne_zero absVal).2 (by simpa using hd))
    exact lt_of_lt_of_le (mul_pos hcd (hpr d)) (coeff_mul_le_gaussNorm P c d)
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ hpos.ne' fun d hd => ?_
  rw [← sub_mul, map_mul, map_prod]
  have hprod : ∏ i ∈ d.support, absVal (v i ^ d i) = d.prod fun i e => c i ^ e := by
    rw [Finsupp.prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, hv i]
  rw [hprod]
  calc _ < absVal (P.coeff d : HahnSeries ℝ κ) * d.prod fun i e => c i ^ e :=
        mul_lt_mul_of_pos_right (h _ (MvPolynomial.mem_support_iff.1 hd)) (hpr d)
    _ ≤ gaussNorm P c := coeff_mul_le_gaussNorm P c d

namespace FormalFlow

variable (F : FormalFlow L) (σ : L →+* HahnSeries ℝ κ)

/-- The terms `σ(coeff_e α(f)) b^e` of the realization of the formal flow at `b`, read through `σ`. -/
noncomputable def realizeTermVia (b : HahnSeries ℝ κ) (f : L) (e : ℕ) : HahnSeries ℝ κ :=
  σ (PowerSeries.coeff e (F.toAlgHom f)) * b ^ e

open Classical in
/-- The realization of the formal flow at `b`, read through `σ`: `Q^σ_b(f) = Σ_e σ(coeff_e α(f)) b^e`, the sum of the summable family of its terms when their absolute values tend to `0`, and `0` otherwise. -/
noncomputable def realizeVia (b : HahnSeries ℝ κ) (f : L) : HahnSeries ℝ κ :=
  if h : AbsValTendsToZero (F.realizeTermVia σ b f) then h.family.hsum else 0

variable {F σ}

theorem realizeVia_eq {b : HahnSeries ℝ κ} {f : L} (h : AbsValTendsToZero (F.realizeTermVia σ b f)) :
    F.realizeVia σ b f = h.family.hsum :=
  dite_eq_left h

variable (F σ)

/-- The term of index `0` is `σ(f)`. -/
theorem realizeTermVia_zero (b : HahnSeries ℝ κ) (f : L) : F.realizeTermVia σ b f 0 = σ f := by
  rw [realizeTermVia, pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    F.constantCoeff_eq]

/-- Read through the inclusion, the realization is the realization of the flow. -/
theorem realizeVia_val : F.realizeVia (algebraMap L (HahnSeries ℝ κ)) = F.realize :=
  rfl

/-- If `α(f) = f`, then `Q^σ_b(f) = σ(f)`. -/
theorem realizeVia_of_map_eq_C (b : HahnSeries ℝ κ) {f : L}
    (hf : F.toAlgHom f = PowerSeries.C f) : F.realizeVia σ b f = σ f := by
  classical
  have hterm : F.realizeTermVia σ b f = Pi.single 0 (σ f) := by
    funext e
    rcases eq_or_ne e 0 with rfl | he
    · rw [realizeTermVia_zero, Pi.single_eq_same]
    · rw [realizeTermVia, hf, PowerSeries.coeff_C, ite_eq_right he, Pi.single_eq_of_ne he]
      simp
  have h : AbsValTendsToZero (F.realizeTermVia σ b f) := fun ε hε =>
    ⟨1, fun e he => by
      rw [hterm, Pi.single_eq_of_ne (by omega), map_zero]
      exact hε⟩
  rw [realizeVia_eq h, ← HahnSeries.SummableFamily.hsum_single (0 : ℕ) (σ f)]
  congr 1
  ext e : 1
  rw [AbsValTendsToZero.family_apply, hterm, HahnSeries.SummableFamily.single_toFun]

variable {F σ}

/-- Additivity when the three series converge. -/
theorem realizeVia_add_of {b : HahnSeries ℝ κ} {f g : L}
    (hf : AbsValTendsToZero (F.realizeTermVia σ b f)) (hg : AbsValTendsToZero (F.realizeTermVia σ b g))
    (hfg : AbsValTendsToZero (F.realizeTermVia σ b (f + g))) :
    F.realizeVia σ b (f + g) = F.realizeVia σ b f + F.realizeVia σ b g := by
  rw [realizeVia_eq hf, realizeVia_eq hg, realizeVia_eq hfg, ← HahnSeries.SummableFamily.hsum_add]
  congr 1
  ext e : 1
  simp only [AbsValTendsToZero.family_apply, HahnSeries.SummableFamily.add_apply, realizeTermVia,
    map_add, add_mul]

/-- Multiplicativity when the three series converge: the Cauchy product. -/
theorem realizeVia_mul_of {b : HahnSeries ℝ κ} {f g : L}
    (hf : AbsValTendsToZero (F.realizeTermVia σ b f)) (hg : AbsValTendsToZero (F.realizeTermVia σ b g))
    (hfg : AbsValTendsToZero (F.realizeTermVia σ b (f * g))) :
    F.realizeVia σ b (f * g) = F.realizeVia σ b f * F.realizeVia σ b g := by
  rw [realizeVia_eq hf, realizeVia_eq hg, realizeVia_eq hfg, ← HahnSeries.SummableFamily.hsum_mul]
  refine hsum_eq_of_antidiagonal _ _ fun e => ?_
  rw [AbsValTendsToZero.family_apply, realizeTermVia, map_mul, PowerSeries.coeff_mul, map_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  show _ = F.realizeTermVia σ b f p.1 * F.realizeTermVia σ b g p.2
  rw [realizeTermVia, realizeTermVia, map_mul,
    ← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]
  ring

variable {C : Chart k κ} {l : C.Idx} (hC : IsRegularLocalChart L C)
  (h : IsCoordinateTranslation L C l F.toAlgHom)
  (hσ : ∀ x : L, absVal (σ x) = absVal (x : HahnSeries ℝ κ))

include hC h hσ in
/-- For `|b| < 1` the transported realization converges on the ring of the chart. -/
theorem absValTendsToZero_realizeTermVia_of_mem_ring {b : HahnSeries ℝ κ} (hb : absVal b < 1)
    {x : L} (hx : (x : HahnSeries ℝ κ) ∈ C.ring) : AbsValTendsToZero (F.realizeTermVia σ b x) := by
  refine absValTendsToZero_of_le (C := 1) hb fun e => ?_
  have h1 := hC.model.absVal_le_one (IsCoordinateTranslation.seriesCoeff_mem_ring hC h hx e)
  rw [seriesCoeff, ofAmbient_coe] at h1
  rw [realizeTermVia, map_mul, map_pow, one_mul, hσ]
  exact (mul_le_mul_of_nonneg_right h1 zero_le).trans_eq (one_mul _)

/-- **Item 1.** For `|b| < 1`, the transported realization `Q^σ_b` is a ring map on the ring of the
chart. -/
noncomputable def realizeRingVia {b : HahnSeries ℝ κ} (hb : absVal b < 1) :
    C.ring →+* HahnSeries ℝ κ where
  toFun f := F.realizeVia σ b (IsRegularLocalChart.ringToField hC f)
  map_one' := by
    show F.realizeVia σ b (IsRegularLocalChart.ringToField hC 1) = 1
    rw [map_one, F.realizeVia_of_map_eq_C σ b (by rw [map_one, map_one]), map_one]
  map_mul' f g := by
    show F.realizeVia σ b (IsRegularLocalChart.ringToField hC (f * g)) =
      F.realizeVia σ b (IsRegularLocalChart.ringToField hC f) *
        F.realizeVia σ b (IsRegularLocalChart.ringToField hC g)
    rw [map_mul]
    exact realizeVia_mul_of (absValTendsToZero_realizeTermVia_of_mem_ring hC h hσ hb f.2)
      (absValTendsToZero_realizeTermVia_of_mem_ring hC h hσ hb g.2)
      (absValTendsToZero_realizeTermVia_of_mem_ring hC h hσ hb (f * g).2)
  map_zero' := by
    show F.realizeVia σ b (IsRegularLocalChart.ringToField hC 0) = 0
    rw [map_zero, F.realizeVia_of_map_eq_C σ b (by rw [map_zero, map_zero]), map_zero]
  map_add' f g := by
    show F.realizeVia σ b (IsRegularLocalChart.ringToField hC (f + g)) =
      F.realizeVia σ b (IsRegularLocalChart.ringToField hC f) +
        F.realizeVia σ b (IsRegularLocalChart.ringToField hC g)
    rw [map_add]
    exact realizeVia_add_of (absValTendsToZero_realizeTermVia_of_mem_ring hC h hσ hb f.2)
      (absValTendsToZero_realizeTermVia_of_mem_ring hC h hσ hb g.2)
      (absValTendsToZero_realizeTermVia_of_mem_ring hC h hσ hb (f + g).2)

theorem realizeRingVia_apply {b : HahnSeries ℝ κ} (hb : absVal b < 1) (f : C.ring) :
    realizeRingVia hC h hσ hb f = F.realizeVia σ b (IsRegularLocalChart.ringToField hC f) :=
  rfl

include hC h hσ in
/-- **Item 2.** Let `F` be not tight at its radius and `|b| ≤ r(F)`. Then `Q^σ_b` moves `σ(f)`, for
each non-zero `f` of the ring of the chart, by less than `|σ(f)|`. -/
theorem absVal_realizeVia_sub_lt_of_mem_ring (ht : ¬ IsTightAt L F.toAlgHom F.radius)
    {b : HahnSeries ℝ κ} (hb : absVal b ≤ F.radius) {x : L} (hx : (x : HahnSeries ℝ κ) ∈ C.ring)
    (hx0 : x ≠ 0) : absVal (F.realizeVia σ b x - σ x) < absVal (σ x) := by
  classical
  have hf := absValTendsToZero_realizeTermVia_of_mem_ring hC h hσ (hb.trans_lt F.radius_lt_one) hx
  have hsub : F.realizeVia σ b x - σ x =
      (hf.family - HahnSeries.SummableFamily.single 0 (σ x)).hsum := by
    rw [HahnSeries.SummableFamily.hsum_sub, HahnSeries.SummableFamily.hsum_single, realizeVia_eq hf]
  have hpos : 0 < absVal (σ x) := by
    rw [hσ]
    exact pos_iff_ne_zero.2 ((map_ne_zero absVal).2 (by simpa using hx0))
  rw [hsub]
  refine absVal_hsum_lt _ hpos fun e => ?_
  rw [HahnSeries.SummableFamily.sub_apply, AbsValTendsToZero.family_apply,
    HahnSeries.SummableFamily.single_toFun]
  rcases eq_or_ne e 0 with rfl | he
  · rw [Pi.single_eq_same, realizeTermVia_zero, sub_self, map_zero]
    exact hpos
  · rw [Pi.single_eq_of_ne he, sub_zero, realizeTermVia, map_mul, map_pow, hσ, hσ]
    calc _ ≤ absVal ((PowerSeries.coeff e (F.toAlgHom x) : L) : HahnSeries ℝ κ) * F.radius ^ e :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hb e) zero_le
      _ < absVal (x : HahnSeries ℝ κ) :=
          absVal_coeff_mul_radius_lt ht hx0 (Nat.one_le_iff_ne_zero.2 he)

/-- Under the hypotheses of item 2, `Q^σ_b` is injective on the ring of the chart. -/
theorem realizeRingVia_injective (ht : ¬ IsTightAt L F.toAlgHom F.radius) {b : HahnSeries ℝ κ}
    (hb : absVal b ≤ F.radius) :
    Function.Injective (realizeRingVia hC h hσ (hb.trans_lt F.radius_lt_one)) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  by_contra hf0
  have hx0 : IsRegularLocalChart.ringToField hC f ≠ 0 := fun h0 =>
    hf0 (IsRegularLocalChart.ringToField_injective hC (h0.trans (map_zero _).symm))
  have := absVal_realizeVia_sub_lt_of_mem_ring hC h hσ ht hb
    (x := IsRegularLocalChart.ringToField hC f) f.2 hx0
  rw [show F.realizeVia σ b (IsRegularLocalChart.ringToField hC f) = 0 from hf, zero_sub,
    Valuation.map_neg] at this
  exact lt_irrefl _ this

/-- **Item 3.** Let `F` be not tight at its radius and `|b| ≤ r(F)`. The transported realization on
the ring of the chart extends to a ring map `L → Ω`, through the field of fractions. -/
noncomputable def realizeFieldVia (ht : ¬ IsTightAt L F.toAlgHom F.radius) {b : HahnSeries ℝ κ}
    (hb : absVal b ≤ F.radius) : L →+* HahnSeries ℝ κ :=
  letI := (IsRegularLocalChart.ringToField hC).toRingHom.toAlgebra
  haveI : IsFractionRing C.ring L := IsRegularLocalChart.isFractionRing hC
  IsFractionRing.lift (realizeRingVia_injective hC h hσ ht hb)

/-- On the ring of the chart, the extension is the transported realization. -/
theorem realizeFieldVia_ringToField (ht : ¬ IsTightAt L F.toAlgHom F.radius) {b : HahnSeries ℝ κ}
    (hb : absVal b ≤ F.radius) (f : C.ring) :
    realizeFieldVia hC h hσ ht hb (IsRegularLocalChart.ringToField hC f) =
      F.realizeVia σ b (IsRegularLocalChart.ringToField hC f) := by
  letI := (IsRegularLocalChart.ringToField hC).toRingHom.toAlgebra
  haveI : IsFractionRing C.ring L := IsRegularLocalChart.isFractionRing hC
  exact IsFractionRing.lift_algebraMap (realizeRingVia_injective hC h hσ ht hb) f

/-- **Item 3, the strict bound.** The extension has the leading terms of `σ`: it moves `σ(x)`, for
each non-zero `x ∈ L`, by less than `|σ(x)|`. -/
theorem hasSameLeadingTerms_realizeFieldVia (ht : ¬ IsTightAt L F.toAlgHom F.radius)
    {b : HahnSeries ℝ κ} (hb : absVal b ≤ F.radius) :
    HasSameLeadingTerms L σ (realizeFieldVia hC h hσ ht hb) := by
  letI := (IsRegularLocalChart.ringToField hC).toRingHom.toAlgebra
  haveI : IsFractionRing C.ring L := IsRegularLocalChart.isFractionRing hC
  intro x hx0
  obtain ⟨a, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := C.ring) x
  have hd0 : algebraMap C.ring L d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
  have ha0 : algebraMap C.ring L a ≠ 0 := fun ha => hx0 (by rw [ha, zero_div])
  have key : ∀ y : C.ring, algebraMap C.ring L y ≠ 0 →
      absVal (realizeFieldVia hC h hσ ht hb (algebraMap C.ring L y) - σ (algebraMap C.ring L y)) <
        absVal (σ (algebraMap C.ring L y)) := fun y hy => by
    rw [show realizeFieldVia hC h hσ ht hb (algebraMap C.ring L y) =
        F.realizeVia σ b (IsRegularLocalChart.ringToField hC y) from
          realizeFieldVia_ringToField hC h hσ ht hb y]
    exact absVal_realizeVia_sub_lt_of_mem_ring hC h hσ ht hb
      (x := IsRegularLocalChart.ringToField hC y) y.2 hy
  rw [map_div₀, map_div₀]
  exact absVal_div_sub_lt (key a ha0) (key d hd0)

/-- **Item 3, isometry.** The extension is isometric on `L`. -/
theorem absVal_realizeFieldVia (ht : ¬ IsTightAt L F.toAlgHom F.radius) {b : HahnSeries ℝ κ}
    (hb : absVal b ≤ F.radius) (x : L) :
    absVal (realizeFieldVia hC h hσ ht hb x) = absVal (x : HahnSeries ℝ κ) :=
  ((hasSameLeadingTerms_realizeFieldVia hC h hσ ht hb).absVal_eq x).trans (hσ x)

/-- **Item 3, the ground field.** If `σ` fixes `k`, so does the extension. -/
theorem realizeFieldVia_algebraMap (ht : ¬ IsTightAt L F.toAlgHom F.radius) {b : HahnSeries ℝ κ}
    (hb : absVal b ≤ F.radius) (hσk : ∀ c : k, σ (algebraMap k L c) = algebraMap k _ c) (c : k) :
    realizeFieldVia hC h hσ ht hb (algebraMap k L c) = algebraMap k (HahnSeries ℝ κ) c := by
  have e : algebraMap k L c = IsRegularLocalChart.ringToField hC (algebraMap k C.ring c) :=
    ((IsRegularLocalChart.ringToField hC).commutes c).symm
  rw [e, realizeFieldVia_ringToField, ← e,
    F.realizeVia_of_map_eq_C σ b (by rw [AlgHom.commutes, PowerSeries.algebraMap_apply]), hσk]

end FormalFlow

end Singularity.Charts
