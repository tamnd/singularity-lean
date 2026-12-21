/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.ArtinSchreierCriteria
import Singularity.Flows.Proof.Wound.RecentreBounded

/-!
# Splitting radii after a reduction

Part of item R-W of the plan for Statement F (issue #1434, Handbook Section 19.3), toward
`Singularity.Model.ArtinSchreierUniversal`. Write `H = π^p (g^p - g + G)` with `g` and `G`
bounded. This file shows that `y^p - π^(p-1) y = H(c + T)` splits on a disc of radius `r < 1` if
and only if `Z^p - Z = G(c + T)` does, and computes the splitting radii at a point `c` where one
exponent `m` of `G` dominates: if `|G_n| |c|^n < M := |G_m| |c|^m` for all `n ≠ m` and `M` exceeds
a bound `B ≥ 1` of the coefficients `G_(pn)`, the splitting radii at `c` are the `r` with
`0 < r < |c| / M`.

## Main results

* `Singularity.Polydisc.recentre_pow_of_isUnitBounded`: recentring commutes with powers.
* `Singularity.Polydisc.artinSchreierSplitsAt_iff_of_eq`: the splitting of the equation for `H` is
  the splitting of `Z^p - Z = G(c + T)`.
* `Singularity.Polydisc.splittingRadii_eq_Ioo_of_dominant`: the radii at a dominant point.

## Proof

Recentring is a ring map on bounded series, so `H(c + T) = π^p (R^p - R + G(c + T))` with
`R = g(c + T)`. Put `y = π (Z + R)`: then `y^p - π^(p-1) y = π^p ((Z + R)^p - (Z + R))`, and in
characteristic `p` this is `π^p (Z^p - Z + R^p - R)`. The series `R` is bounded, so it converges
on every disc of radius `r < 1`, and `y` converges exactly when `Z` does.

At a dominant point, let `b = G(c + T)` and `s = |c|`. Every term `binom(l + n, n) G_(l+n) c^l`
of `b_n` is at most `|G_(l+n)| s^l ≤ M / s^n`, so `|b_n| s^n ≤ M`. In `b_1` the term
`m G_m c^(m-1)` is strictly largest, since `p ∤ m` gives `|m| = 1`; so `|b_1| s = M`. For
`r < s / M` every `|b_n| r^n ≤ M (r/s)^n` with `n ≥ 1` is below `1`, and the equation splits. For
`r ≥ s / M` the linear term `|b_1| r = M r / s ≥ 1` wins over `|b_(p^i)| r^(p^i) ≤ M (r/s)^(p^i)`,
since `M > 1`, and the equation does not split.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026).
See `NOTICE.md`.
-/

open Filter Topology NNReal

noncomputable section

namespace Singularity

namespace Polydisc

section Radii

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {p : ℕ} [hp : Fact p.Prime] [CharP P p]

/-- A series whose coefficients are at most those of two series converging on the disc of radius
`r` converges on that disc. -/
theorem tendsto_valuation_coeff_of_le_max {a b f : PowerSeries P} {r : ℝ≥0}
    (hf : ∀ m, w (PowerSeries.coeff m f) ≤ max (w (PowerSeries.coeff m a))
      (w (PowerSeries.coeff m b)))
    (ha : Tendsto (fun m => w (PowerSeries.coeff m a) * r ^ m) atTop (𝓝 0))
    (hb : Tendsto (fun m => w (PowerSeries.coeff m b) * r ^ m) atTop (𝓝 0)) :
    Tendsto (fun m => w (PowerSeries.coeff m f) * r ^ m) atTop (𝓝 0) := by
  have h := ha.add hb
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun m => ?_
  show w (PowerSeries.coeff m f) * r ^ m ≤
    w (PowerSeries.coeff m a) * r ^ m + w (PowerSeries.coeff m b) * r ^ m
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right ((hf m).trans (max_le_add_of_nonneg zero_le zero_le)) zero_le

/-- A constant multiple of a series converging on the disc of radius `r` converges on it. -/
theorem tendsto_valuation_coeff_C_mul (a : P) {f : PowerSeries P} {r : ℝ≥0}
    (hf : Tendsto (fun m => w (PowerSeries.coeff m f) * r ^ m) atTop (𝓝 0)) :
    Tendsto (fun m => w (PowerSeries.coeff m (PowerSeries.C a * f)) * r ^ m) atTop (𝓝 0) := by
  have h := hf.const_mul (w a)
  rw [mul_zero] at h
  refine h.congr fun m => ?_
  rw [PowerSeries.coeff_C_mul, map_mul, mul_assoc]

/-- A bounded series converges on every disc of radius `r < 1`. -/
theorem IsUnitBounded.tendsto_valuation_coeff {f : PowerSeries P} (hf : IsUnitBounded w f)
    {r : ℝ≥0} (hr : r < 1) : Tendsto (fun m => w (PowerSeries.coeff m f) * r ^ m) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hf.exists_le
  have h := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr).const_mul M
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun m => mul_le_mul_of_nonneg_right (hM (Finsupp.single () m)) zero_le

/-- **A strictly largest term.** A sum with one term strictly larger than all the others has the
absolute value of that term. -/
theorem HasValuedSum.valuation_eq_of_lt {ι : Type*} {g : ι → P} {y : P}
    (h : HasValuedSum w g y) {i₀ : ι} (h0 : 0 < w (g i₀)) (hi : ∀ i, i ≠ i₀ → w (g i) < w (g i₀)) :
    w y = w (g i₀) := by
  classical
  obtain ⟨S, hS⟩ := h _ h0
  have h1 := hS (insert i₀ S) (Finset.subset_insert _ _)
  have h2 : w (∑ i ∈ (insert i₀ S).erase i₀, g i) < w (g i₀) :=
    w.map_sum_lt h0.ne' fun i hi' => hi i (Finset.ne_of_mem_erase hi')
  have h3 : y = g i₀ + ((y - ∑ i ∈ insert i₀ S, g i) + ∑ i ∈ (insert i₀ S).erase i₀, g i) := by
    rw [← Finset.add_sum_erase _ g (Finset.mem_insert_self i₀ S)]
    ring
  rw [h3, w.map_add_eq_of_lt_left (w.map_add_lt h1 h2)]

/-- Recentring at a point of the open unit disc commutes with powers of bounded series. -/
theorem recentre_pow_of_isUnitBounded (hsc : IsSphericallyComplete w) {g : PowerSeries P}
    (hg : IsUnitBounded w g) {c : P} (hc : w c < 1) (n : ℕ) :
    recentre w c (g ^ n) = recentre w c g ^ n := by
  obtain ⟨a, ha, hi⟩ := hg.exists_C_mul_hasIntegralCoeffs
  have hag : PowerSeries.C a⁻¹ * (PowerSeries.C a * g) = g := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  calc recentre w c (g ^ n)
      = recentre w c (PowerSeries.C (a⁻¹ ^ n) * (PowerSeries.C a * g) ^ n) := by
        rw [map_pow, ← mul_pow, hag]
    _ = (PowerSeries.C a⁻¹ * recentre w c (PowerSeries.C a * g)) ^ n := by
        rw [recentre_C_mul (a⁻¹ ^ n), recentre_pow hsc hi hc, mul_pow, map_pow]
    _ = recentre w c g ^ n := by rw [← recentre_C_mul, hag]

omit [CharP P p] in
/-- `(π Y)^p - π^(p-1) (π Y) = π^p (Y^p - Y)`. -/
theorem pow_sub_C_mul_C_mul_eq (π : P) (Y : PowerSeries P) :
    (PowerSeries.C π * Y) ^ p - PowerSeries.C (π ^ (p - 1)) * (PowerSeries.C π * Y) =
      PowerSeries.C (π ^ p) * (Y ^ p - Y) := by
  have h : π ^ p = π ^ (p - 1) * π := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
  rw [mul_pow, ← map_pow, h, map_mul]
  ring

/-- **Transfer through a reduction.** Let `H = π^p (g^p - g + G)` with `g` and `G` bounded,
`π ≠ 0`, `|c| < 1` and `r < 1`. Then `y^p - π^(p-1) y = H(c + T)` splits on the disc of radius
`r` if and only if `Z^p - Z = G(c + T)` does. -/
theorem artinSchreierSplitsAt_iff_of_eq (hsc : IsSphericallyComplete w) {π c : P} (hπ : π ≠ 0)
    (hc : w c < 1) {H g G : PowerSeries P} (hg : IsUnitBounded w g) (hG : IsUnitBounded w G)
    (hH : H = PowerSeries.C (π ^ p) * (g ^ p - g + G)) {r : ℝ≥0} (hr : r < 1) :
    ArtinSchreierSplitsAt w p π c H r ↔ ∃ Z : PowerSeries P, Z ^ p - Z = recentre w c G ∧
      Tendsto (fun m => w (PowerSeries.coeff m Z) * r ^ m) atTop (𝓝 0) := by
  have : CharP (PowerSeries P) p := charP_of_injective_ringHom PowerSeries.C_injective p
  have hadd : ∀ f f' : PowerSeries P, IsUnitBounded w f → IsUnitBounded w f' →
      IsUnitBounded w (f + f') := fun f f' hf hf' => by
    obtain ⟨M, hM⟩ := hf.exists_le
    obtain ⟨M', hM'⟩ := hf'.exists_le
    exact isUnitBounded_of_le (C := max M M') fun u => by
      rw [map_add]
      exact w.map_add_le ((hM u).trans (le_max_left _ _)) ((hM' u).trans (le_max_right _ _))
  have hgp : ∀ n, IsUnitBounded w (g ^ n) := fun n => by
    induction n with
    | zero => simpa using (isUnitBounded_C 1 : IsUnitBounded w (MvPowerSeries.C (1 : P) :
        PowerSeries P))
    | succ n ih => rw [pow_succ]; exact ih.mul hg
  have hneg : IsUnitBounded w (PowerSeries.C (-1) * g) := (isUnitBounded_C (-1)).mul hg
  have hR : recentre w c H = PowerSeries.C (π ^ p) *
      (recentre w c g ^ p - recentre w c g + recentre w c G) := by
    have h1 : g ^ p - g + G = g ^ p + PowerSeries.C (-1) * g + G := by
      rw [map_neg, map_one]
      ring
    rw [hH, recentre_C_mul, h1, recentre_add hsc (hadd _ _ (hgp p) hneg) hG hc,
      recentre_add hsc (hgp p) hneg hc, recentre_C_mul, recentre_pow_of_isUnitBounded hsc hg hc,
      map_neg, map_one]
    ring
  have hRt := (isUnitBounded_recentre hsc hg hc).tendsto_valuation_coeff hr
  have hC0 : PowerSeries.C (π ^ p) ≠ 0 := fun h =>
    pow_ne_zero p hπ (PowerSeries.C_injective (by rw [h, map_zero]))
  constructor
  · rintro ⟨y, hy, ht⟩
    refine ⟨PowerSeries.C π⁻¹ * y - recentre w c g, ?_, tendsto_valuation_coeff_of_le_max
      (fun m => by rw [map_sub]; exact w.map_sub _ _) (tendsto_valuation_coeff_C_mul π⁻¹ ht) hRt⟩
    have hy' : y = PowerSeries.C π * (PowerSeries.C π⁻¹ * y) := by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hπ, map_one, one_mul]
    rw [hy', pow_sub_C_mul_C_mul_eq, hR] at hy
    rw [sub_pow_char]
    linear_combination mul_left_cancel₀ hC0 hy
  · rintro ⟨Z, hZ, ht⟩
    refine ⟨PowerSeries.C π * (Z + recentre w c g), ?_, tendsto_valuation_coeff_C_mul π
      (tendsto_valuation_coeff_of_le_max (fun m => by rw [map_add]; exact w.map_add _ _) ht hRt)⟩
    rw [pow_sub_C_mul_C_mul_eq, hR, add_pow_char, ← hZ]
    ring

/-- If `|G_n| |c|^n ≤ M` for all `n`, then `|b_n| |c|^n ≤ M` for the coefficients of
`b = G(c + T)`. -/
theorem valuation_coeff_recentre_mul_pow_le (hsc : IsSphericallyComplete w) {G : PowerSeries P}
    (hG : IsUnitBounded w G) {c : P} (hc0 : c ≠ 0) (hc : w c < 1) {M : ℝ≥0}
    (hM : ∀ n, w (PowerSeries.coeff n G) * w c ^ n ≤ M) (n : ℕ) :
    w (PowerSeries.coeff n (recentre w c G)) * w c ^ n ≤ M := by
  have hsn : 0 < w c ^ n := pow_pos (pos_iff_ne_zero.2 (w.ne_zero_iff.2 hc0)) n
  rw [← le_div_iff₀ hsn]
  refine (hasValuedSum_coeff_recentre_of_isUnitBounded hsc hG hc n).valuation_le fun l => ?_
  show w (((l + n).choose n : P) * PowerSeries.coeff (l + n) G * c ^ l) ≤ M / w c ^ n
  rw [le_div_iff₀ hsn, map_mul, map_mul, map_pow]
  calc w ((l + n).choose n : P) * w (PowerSeries.coeff (l + n) G) * w c ^ l * w c ^ n
      ≤ w (PowerSeries.coeff (l + n) G) * w c ^ l * w c ^ n := by
        gcongr
        exact mul_le_of_le_one_left zero_le (Arc.valuation_natCast_le_one _)
    _ = w (PowerSeries.coeff (l + n) G) * w c ^ (l + n) := by rw [pow_add, mul_assoc]
    _ ≤ M := hM (l + n)

/-- **The linear coefficient at a dominant point.** If the exponent `m`, prime to `p`, strictly
dominates `|G_n| |c|^n`, then `|b_1| |c| = |G_m| |c|^m` for `b = G(c + T)`. -/
theorem valuation_coeff_one_recentre_mul (hsc : IsSphericallyComplete w) {G : PowerSeries P}
    (hG : IsUnitBounded w G) {c : P} (hc : w c < 1) {m : ℕ} (hm : ¬ p ∣ m)
    (hdom : ∀ n, n ≠ m → w (PowerSeries.coeff n G) * w c ^ n <
      w (PowerSeries.coeff m G) * w c ^ m) :
    w (PowerSeries.coeff 1 (recentre w c G)) * w c = w (PowerSeries.coeff m G) * w c ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h => hm (h ▸ dvd_zero p)
  have hterm : w (((k + 1).choose 1 : P) * PowerSeries.coeff (k + 1) G * c ^ k) =
      w (PowerSeries.coeff (k + 1) G) * w c ^ k := by
    rw [Nat.choose_one_right, map_mul, map_mul, map_pow, LineFlows.valuation_natCast_eq_one w hm,
      one_mul]
  have h0 : 0 < w (PowerSeries.coeff (k + 1) G) * w c ^ (k + 1) :=
    lt_of_le_of_lt zero_le (hdom 0 (by omega))
  have hpos : 0 < w (PowerSeries.coeff (k + 1) G) * w c ^ k := by
    refine lt_of_mul_lt_mul_right (a := w c) ?_ zero_le
    rwa [zero_mul, mul_assoc, ← pow_succ]
  rw [(hasValuedSum_coeff_recentre_of_isUnitBounded hsc hG hc 1).valuation_eq_of_lt (i₀ := k)
    (hterm ▸ hpos) fun l hl => ?_, hterm, mul_assoc, ← pow_succ]
  calc w (((l + 1).choose 1 : P) * PowerSeries.coeff (l + 1) G * c ^ l)
      ≤ w (PowerSeries.coeff (l + 1) G) * w c ^ l := by
        rw [map_mul, map_mul, map_pow]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left zero_le (Arc.valuation_natCast_le_one _)) zero_le
    _ < w (PowerSeries.coeff (k + 1) G) * w c ^ k := by
        refine lt_of_mul_lt_mul_right (a := w c) ?_ zero_le
        rw [mul_assoc, mul_assoc, ← pow_succ, ← pow_succ]
        exact hdom (l + 1) (by omega)
    _ = _ := hterm.symm

variable [IsAlgClosed P]

/-- **Splitting radii at a dominant point.** Let `H = π^p (g^p - g + G)` with `g` and `G` bounded
and `|G_(pn)| ≤ B` for all `n`, where `B ≥ 1`. Let `0 < |c| < 1` and let the exponent `m`
strictly dominate `|G_n| |c|^n`, with `M = |G_m| |c|^m > B`. Then the splitting radii at `c` are
the `r` with `0 < r < |c| / M`. -/
theorem splittingRadii_eq_Ioo_of_dominant (hsc : IsSphericallyComplete w) {π c : P} (hπ : π ≠ 0)
    {H g G : PowerSeries P} (hg : IsUnitBounded w g) (hG : IsUnitBounded w G)
    (hH : H = PowerSeries.C (π ^ p) * (g ^ p - g + G)) {B : ℝ≥0} (hB : 1 ≤ B)
    (hGB : ∀ n, w (PowerSeries.coeff (p * n) G) ≤ B) (hc0 : c ≠ 0) (hc : w c < 1) {m : ℕ}
    (hdom : ∀ n, n ≠ m → w (PowerSeries.coeff n G) * w c ^ n <
      w (PowerSeries.coeff m G) * w c ^ m)
    (hBm : B < w (PowerSeries.coeff m G) * w c ^ m) :
    splittingRadii w p π c H =
      Set.Ioo 0 (w c / (w (PowerSeries.coeff m G) * w c ^ m)) := by
  have hm : ¬ p ∣ m := by
    rintro ⟨k, rfl⟩
    exact hBm.not_ge ((mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hc.le)).trans (hGB k))
  have hbound := valuation_coeff_recentre_mul_pow_le hsc hG hc0 hc fun n => by
    rcases eq_or_ne n m with h | h
    · rw [h]
    · exact (hdom n h).le
  have hb1 := valuation_coeff_one_recentre_mul hsc hG hc hm hdom
  set M := w (PowerSeries.coeff m G) * w c ^ m
  set s := w c
  have hs0 : 0 < s := pos_iff_ne_zero.2 (w.ne_zero_iff.2 hc0)
  have hM1 : 1 < M := hB.trans_lt hBm
  have hM0 : 0 < M := zero_lt_one.trans hM1
  ext r
  simp only [splittingRadii, Set.mem_ofPred_eq, Set.mem_Ioo]
  constructor
  · rintro ⟨hr0, hr1, hsplit⟩
    refine ⟨hr0, not_le.1 fun hle => ?_⟩
    rw [artinSchreierSplitsAt_iff_of_eq hsc hπ hc hg hG hH hr1] at hsplit
    have h1 : s ≤ r * M := (div_le_iff₀ hM0).1 hle
    refine not_exists_pow_sub_eq_of_one_le
      (le_of_mul_le_mul_right (a := s) ?_ hs0) (fun i hi => ?_) hsplit
    · rw [one_mul, mul_right_comm, hb1]
      exact h1.trans_eq (mul_comm _ _)
    · refine lt_of_mul_lt_mul_right (a := s ^ p ^ i) ?_ zero_le
      calc w (PowerSeries.coeff (p ^ i) (recentre w c G)) * r ^ p ^ i * s ^ p ^ i
          = w (PowerSeries.coeff (p ^ i) (recentre w c G)) * s ^ p ^ i * r ^ p ^ i :=
            mul_right_comm _ _ _
        _ ≤ M * r ^ p ^ i := mul_le_mul_of_nonneg_right (hbound _) zero_le
        _ < M ^ p ^ i * r ^ p ^ i := mul_lt_mul_of_pos_right
            (lt_self_pow₀ hM1 (Nat.one_lt_pow hi.ne' hp.out.one_lt)) (pow_pos hr0 _)
        _ = (w (PowerSeries.coeff 1 (recentre w c G)) * r) ^ p ^ i * s ^ p ^ i := by
            rw [← hb1]
            ring
  · rintro ⟨hr0, hrM⟩
    have hr1 : r < 1 := (hrM.trans_le (div_le_self zero_le hM1.le)).trans hc
    refine ⟨hr0, hr1, (artinSchreierSplitsAt_iff_of_eq hsc hπ hc hg hG hH hr1).2 ?_⟩
    refine exists_pow_sub_eq_of_valuation_lt_one
      ((isUnitBounded_recentre hsc hG hc).tendsto_valuation_coeff hr1) fun n hn => ?_
    have hrM' : r * M < s := (lt_div_iff₀ hM0).1 hrM
    refine lt_of_mul_lt_mul_right (a := s ^ n) ?_ zero_le
    calc w (PowerSeries.coeff n (recentre w c G)) * r ^ n * s ^ n
        = w (PowerSeries.coeff n (recentre w c G)) * s ^ n * r ^ n := mul_right_comm _ _ _
      _ ≤ M * r ^ n := mul_le_mul_of_nonneg_right (hbound n) zero_le
      _ ≤ M ^ n * r ^ n := mul_le_mul_of_nonneg_right (le_self_pow₀ hM1.le hn) zero_le
      _ = (r * M) ^ n := by ring
      _ < s ^ n := pow_lt_pow_left₀ hrM' zero_le hn
      _ = 1 * s ^ n := (one_mul _).symm

end Radii

end Polydisc

end Singularity
