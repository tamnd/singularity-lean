/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.RecentreChain

/-!
# Recentring bounded series

Part of item R-W of the plan for Statement F (issue #1434, Handbook Section 19.3), toward
`Singularity.Model.ArtinSchreierUniversal`. The universal Artin-Schreier solution is built from
a series `g` that is bounded but not integral, so the recentred series `f_c = f(c + T) - f(c)`
(`Singularity.Polydisc.recentreTail`) is needed beyond integral series. This file shows that
recentring at a point of the open unit disc is additive on bounded series, commutes with constant
factors and fixes `T`, that it is multiplicative on integral series, that in characteristic `p` it
commutes with `f ↦ f^p - a f`, and that the chain rule `(A(B))_c = A_(B(c))(B_c)` holds for `A`
bounded.

## Main results

* `Singularity.Polydisc.IsUnitBounded.exists_C_mul_hasIntegralCoeffs`: a bounded series has an
  integral nonzero multiple.
* `Singularity.Polydisc.recentreTail_C_mul`, `Singularity.Polydisc.recentreTail_add`,
  `Singularity.Polydisc.recentreTail_X`: recentring is linear on bounded series and fixes `T`.
* `Singularity.Polydisc.recentre_mul`, `Singularity.Polydisc.recentre_pow`: recentring is
  multiplicative on integral series.
* `Singularity.Polydisc.recentreTail_pow_sub_C_mul`: `(f^p - a f)_c = (f_c)^p - a f_c`.
* `Singularity.Polydisc.recentreTail_powerSeriesSubst_of_isUnitBounded`: the chain rule for `A`
  bounded.

## Proof

The terms `binom(l + m, m) H_(l+m) c^l` of the coefficients of `H(c + T)` are at most a bound of
`H` times `|c|^l`, so for `H` bounded their sums exist and add. A constant factor passes through
these sums. For integral series, recentring is a translate, which is a ring map. In characteristic
`p` the Frobenius map is additive, which removes the constant term. A bounded series is a constant
times an integral one, which reduces the chain rule to the integral case.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026).
See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

section RecentreBounded

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- A bounded series in one variable has a nonzero multiple with integral coefficients. -/
theorem IsUnitBounded.exists_C_mul_hasIntegralCoeffs {A : PowerSeries P}
    (hA : IsUnitBounded w A) :
    ∃ a : P, a ≠ 0 ∧ HasIntegralCoeffs w (PowerSeries.C a * A) := by
  obtain ⟨M, hM⟩ := hA.exists_le
  by_cases h : ∃ x : P, 1 < w x
  · obtain ⟨x, hx⟩ := h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    refine ⟨(x ^ n)⁻¹, inv_ne_zero (pow_ne_zero n hx0), fun u => ?_⟩
    rw [PowerSeries.C_apply, coeff_C_mul, map_mul, map_inv₀, map_pow]
    exact (inv_mul_le_one₀ (pow_pos (zero_lt_one.trans hx) n)).2 ((hM u).trans hn.le)
  · refine ⟨1, one_ne_zero, fun u => ?_⟩
    rw [map_one, one_mul]
    exact not_lt.1 fun hu => h ⟨_, hu⟩

/-- A sum of a family times a constant is the constant times the sum. -/
theorem valuedSum_mul_left {ι : Type*} (a : P) (g : ι → P) :
    valuedSum w (fun i => a * g i) = a * valuedSum w g := by
  by_cases h : ∃ y, HasValuedSum w g y
  · obtain ⟨y, hy⟩ := h
    rw [(hy.mul_left a).valuedSum_eq, hy.valuedSum_eq]
  by_cases ha : a = 0
  · subst ha
    simp only [zero_mul]
    exact (hasValuedSum_of_support_subset (w := w) (g := fun _ : ι => (0 : P)) ∅
      fun _ _ => rfl).valuedSum_eq.trans Finset.sum_empty
  have h' : ¬∃ y, HasValuedSum w (fun i => a * g i) y := fun ⟨y, hy⟩ =>
    h ⟨a⁻¹ * y, (hy.mul_left a⁻¹).congr fun i => by
      rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]⟩
  simp [valuedSum, h, h']

/-- `(a H)(c + T)` is `a H(c + T)`. -/
theorem recentre_C_mul (a c : P) (H : PowerSeries P) :
    recentre w c (PowerSeries.C a * H) = PowerSeries.C a * recentre w c H := by
  ext m
  rw [PowerSeries.coeff_C_mul, recentre, recentre, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    ← valuedSum_mul_left]
  congr 1
  funext l
  rw [PowerSeries.coeff_C_mul]
  ring

/-- `(a H)_c` is `a H_c`. -/
theorem recentreTail_C_mul (a c : P) (H : PowerSeries P) :
    recentreTail w c (PowerSeries.C a * H) = PowerSeries.C a * recentreTail w c H := by
  rw [recentreTail, recentreTail, recentre_C_mul, map_mul, PowerSeries.constantCoeff_C, map_mul,
    mul_sub]

/-- The terms of the coefficients of `H(c + T)` are at most a bound of `H` times `|c|^l`. -/
theorem valuation_recentre_term_le_of_le {H : PowerSeries P} {M : ℝ≥0}
    (hM : ∀ u, w (coeff u H) ≤ M) (c : P) (l m : ℕ) :
    w (((l + m).choose m : P) * PowerSeries.coeff (l + m) H * c ^ l) ≤ M * w c ^ l := by
  rw [map_mul, map_mul, map_pow]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left zero_le
    (Arc.valuation_natCast_le_one _)).trans (hM (Finsupp.single () (l + m)))) zero_le

/-- For `H` bounded and `|c| < 1`, the coefficients of `H(c + T)` are the sums
`∑_l binom(l + m, m) H_(l+m) c^l`. -/
theorem hasValuedSum_coeff_recentre_of_isUnitBounded (hsc : IsSphericallyComplete w)
    {H : PowerSeries P} (hH : IsUnitBounded w H) {c : P} (hc : w c < 1) (m : ℕ) :
    HasValuedSum w (fun l : ℕ => ((l + m).choose m : P) * PowerSeries.coeff (l + m) H * c ^ l)
      (PowerSeries.coeff m (recentre w c H)) := by
  obtain ⟨M, hM⟩ := hH.exists_le
  obtain ⟨y, hy⟩ := TendsToZero.exists_hasValuedSum hsc (tendsToZero_of_le_pow (w := w)
    (fun l : ℕ => l) (fun N => Set.finite_Iic N) hc fun l =>
      valuation_recentre_term_le_of_le hM c l m)
  rw [recentre, PowerSeries.coeff_mk, hy.valuedSum_eq]
  exact hy

/-- `H(c + T)` is bounded for `H` bounded and `|c| < 1`. -/
theorem isUnitBounded_recentre (hsc : IsSphericallyComplete w) {H : PowerSeries P}
    (hH : IsUnitBounded w H) {c : P} (hc : w c < 1) : IsUnitBounded w (recentre w c H) := by
  obtain ⟨M, hM⟩ := hH.exists_le
  refine isUnitBounded_of_le (C := M) fun u => ?_
  have := (hasValuedSum_coeff_recentre_of_isUnitBounded hsc hH hc (u ())).valuation_le (C := M)
    fun l => (valuation_recentre_term_le_of_le hM c l _).trans
      (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hc.le))
  rwa [PowerSeries.coeff_def (s := u) rfl] at this

/-- `H_c` is bounded for `H` bounded and `|c| < 1`. -/
theorem isUnitBounded_recentreTail (hsc : IsSphericallyComplete w) {H : PowerSeries P}
    (hH : IsUnitBounded w H) {c : P} (hc : w c < 1) : IsUnitBounded w (recentreTail w c H) := by
  obtain ⟨M, hM⟩ := (isUnitBounded_recentre hsc hH hc).exists_le
  refine isUnitBounded_of_le (C := M) fun u => ?_
  rw [recentreTail, map_sub]
  refine w.map_sub_le (hM u) ?_
  rw [PowerSeries.C_apply, coeff_C]
  split_ifs
  · exact hM 0
  · simp

/-- Recentring adds on bounded series. -/
theorem recentre_add (hsc : IsSphericallyComplete w) {H H' : PowerSeries P}
    (hH : IsUnitBounded w H) (hH' : IsUnitBounded w H') {c : P} (hc : w c < 1) :
    recentre w c (H + H') = recentre w c H + recentre w c H' := by
  obtain ⟨M, hM⟩ := hH.exists_le
  obtain ⟨M', hM'⟩ := hH'.exists_le
  have hS : IsUnitBounded w (H + H') := isUnitBounded_of_le (C := max M M') fun u => by
    rw [map_add]
    exact w.map_add_le ((hM u).trans (le_max_left _ _)) ((hM' u).trans (le_max_right _ _))
  ext m
  rw [map_add]
  refine (hasValuedSum_coeff_recentre_of_isUnitBounded hsc hS hc m).unique ?_
  refine ((hasValuedSum_coeff_recentre_of_isUnitBounded hsc hH hc m).add
    (hasValuedSum_coeff_recentre_of_isUnitBounded hsc hH' hc m)).congr fun l => ?_
  rw [map_add]
  ring

/-- `(H + H')_c` is `H_c + H'_c` for bounded series. -/
theorem recentreTail_add (hsc : IsSphericallyComplete w) {H H' : PowerSeries P}
    (hH : IsUnitBounded w H) (hH' : IsUnitBounded w H') {c : P} (hc : w c < 1) :
    recentreTail w c (H + H') = recentreTail w c H + recentreTail w c H' := by
  rw [recentreTail, recentreTail, recentreTail, recentre_add hsc hH hH' hc, map_add, map_add]
  ring

/-- `T(c + T)` is `c + T`. -/
theorem recentre_X (hsc : IsSphericallyComplete w) {c : P} (hc : w c < 1) :
    recentre w c PowerSeries.X = PowerSeries.C c + PowerSeries.X := by
  rw [recentre_eq_translate hsc (H := PowerSeries.X) (hasIntegralCoeffs_X w ()) hc]
  refine (translate_X _ ()).trans ?_
  show C (valueAt w (fun _ : Unit => c) (X ())) + X () = _
  rw [valueAt_X]
  rfl

/-- `T_c` is `T`. -/
theorem recentreTail_X (hsc : IsSphericallyComplete w) {c : P} (hc : w c < 1) :
    recentreTail w c PowerSeries.X = PowerSeries.X := by
  rw [recentreTail, recentre_X hsc hc, map_add, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_X, add_zero, add_sub_cancel_left]

/-- Recentring multiplies on integral series. -/
theorem recentre_mul (hsc : IsSphericallyComplete w) {H H' : PowerSeries P}
    (hH : HasIntegralCoeffs w H) (hH' : HasIntegralCoeffs w H') {c : P} (hc : w c < 1) :
    recentre w c (H * H') = recentre w c H * recentre w c H' := by
  rw [recentre_eq_translate hsc (hH.mul hH') hc, recentre_eq_translate hsc hH hc,
    recentre_eq_translate hsc hH' hc]
  exact map_mul (translate (Q := P) _) ⟨H, hH.isUnitBounded⟩ ⟨H', hH'.isUnitBounded⟩

/-- Recentring commutes with powers of integral series. -/
theorem recentre_pow (hsc : IsSphericallyComplete w) {H : PowerSeries P}
    (hH : HasIntegralCoeffs w H) {c : P} (hc : w c < 1) (n : ℕ) :
    recentre w c (H ^ n) = recentre w c H ^ n := by
  rw [recentre_eq_translate hsc (hH.pow n) hc, recentre_eq_translate hsc hH hc]
  exact map_pow (translate (Q := P) _) ⟨H, hH.isUnitBounded⟩ n

/-- A substitution of an integral series without constant term into a bounded series is
bounded. -/
theorem isUnitBounded_powerSeriesSubst {B : PowerSeries P}
    (hB : HasIntegralCoeffs w B ∧ constantCoeff B = 0) {A : PowerSeries P}
    (hA : IsUnitBounded w A) : IsUnitBounded w (PowerSeries.subst B A) := by
  obtain ⟨a, ha, hA'⟩ := hA.exists_C_mul_hasIntegralCoeffs
  have hsB := PowerSeries.HasSubst.of_constantCoeff_zero hB.2
  have hI : HasIntegralCoeffs w (PowerSeries.subst B (PowerSeries.C a * A)) :=
    hasIntegralCoeffs_subst (fun _ : Unit => hB) hA'
  rw [PowerSeries.subst_mul hsB, PowerSeries.subst_C] at hI
  have h : PowerSeries.subst B A = C a⁻¹ * (C a * PowerSeries.subst B A) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  rw [h]
  exact (isUnitBounded_C a⁻¹).mul hI.isUnitBounded

variable {p : ℕ} [Fact p.Prime] [CharP P p]

/-- **Recentring an Artin-Schreier expression.** In characteristic `p`, for `f` integral and
`|c| < 1`, `(f^p - a f)_c = (f_c)^p - a f_c`. -/
theorem recentreTail_pow_sub_C_mul (hsc : IsSphericallyComplete w) {f : PowerSeries P}
    (hf : HasIntegralCoeffs w f) {c : P} (hc : w c < 1) (a : P) :
    recentreTail w c (f ^ p - PowerSeries.C a * f) =
      recentreTail w c f ^ p - PowerSeries.C a * recentreTail w c f := by
  have : CharP (PowerSeries P) p := charP_of_injective_ringHom PowerSeries.C_injective p
  have hb : IsUnitBounded w (PowerSeries.C (-a) * f) := (isUnitBounded_C (-a)).mul hf.isUnitBounded
  have hR : recentre w c (f ^ p - PowerSeries.C a * f) =
      recentre w c f ^ p - PowerSeries.C a * recentre w c f := by
    rw [sub_eq_add_neg, ← neg_mul, ← map_neg, recentre_add hsc (hf.pow p).isUnitBounded hb hc,
      recentre_pow hsc hf hc, recentre_C_mul, map_neg, neg_mul, ← sub_eq_add_neg]
  rw [recentreTail, hR, recentreTail, sub_pow_char]
  simp only [map_sub, map_pow, map_mul, PowerSeries.constantCoeff_C]
  ring

variable [PerfectRing P p]

include p

/-- **Chain rule for bounded series.** Over a perfect field of characteristic `p`, for `B`
integral without constant term, `A` bounded and `|c| < 1`, `(A(B))_c = A_(B(c))(B_c)`. -/
theorem recentreTail_powerSeriesSubst_of_isUnitBounded (hsc : IsSphericallyComplete w)
    {B : PowerSeries P} (hB : HasIntegralCoeffs w B ∧ constantCoeff B = 0) {A : PowerSeries P}
    (hA : IsUnitBounded w A) {c : P} (hc : w c < 1) :
    recentreTail w c (PowerSeries.subst B A) =
      PowerSeries.subst (recentreTail w c B)
        (recentreTail w (valueAt w (fun _ : Unit => c) B) A) := by
  obtain ⟨a, ha, hA'⟩ := hA.exists_C_mul_hasIntegralCoeffs
  have hsB := PowerSeries.HasSubst.of_constantCoeff_zero hB.2
  have hsT := PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_recentreTail (w := w) c B)
  have hAeq : A = PowerSeries.C a⁻¹ * (PowerSeries.C a * A) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  rw [hAeq, recentreTail_C_mul, PowerSeries.subst_mul hsB, PowerSeries.subst_mul hsT,
    PowerSeries.subst_C, PowerSeries.subst_C, ← PowerSeries.C_apply, recentreTail_C_mul,
    recentreTail_powerSeriesSubst (p := p) hsc hB hA' hc]

end RecentreBounded

end Polydisc

end Singularity
