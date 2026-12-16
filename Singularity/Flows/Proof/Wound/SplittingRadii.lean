/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.ArtinSchreierDisc

/-!
# Splitting radii of Artin-Schreier equations

This file is part (a) of item F35d of the plan for Statement F (issue #1434). It extends the splitting criterion and the obstruction of `Proof/Wound/ArtinSchreierDisc.lean` to an exact description of the radii on which `y^p - π^(p-1) y = F` has a convergent solution.

A series `F` is `p`-reduced (`Singularity.LineFlows.IsPReduced`) when its coefficients at the positive multiples of `p` vanish. Let `P` be an algebraically closed ultrametric normed field of characteristic `p`, `π ≠ 0` and `r ≥ 0`. For a `p`-reduced `F` the equation has a solution `y` with `|y_m| r^m → 0` exactly when `|F_n| r^n → 0` and `|F_n| r^n < |π|^p` for every `n ≥ 1` (`exists_pow_sub_C_mul_eq_iff_of_isPReduced`). The criterion of `ArtinSchreierDisc.lean` gives one direction. For the other, if `|y_d| r^d ≥ |π|` for some `d ≥ 1`, the vanishing of `F_(pd)` gives `y_d^p = π^(p-1) y_(pd)`, so `|y_(pd)| r^(pd) ≥ |π|`. Repeating along `d, pd, p^2 d, ...` contradicts `|y_m| r^m → 0`. So every term `|y_n| r^n` with `n ≥ 1` is below `|π|`. Since `p` does not divide the degrees of the nonzero coefficients of `F` above the constant, `F_n = -π^(p-1) y_n` there, and `|F_n| r^n < |π|^p`. This covers the boundary case `|F_m| r^m = |π|^p` that the obstruction of `ArtinSchreierDisc.lean` leaves open.

The substitution `y ↦ y + g`, for a series `g` with `|g_m| r^m → 0`, replaces `F` by `F - (g^p - π^(p-1) g)` and does not change the splitting on the disc of radius `r` (`exists_pow_sub_C_mul_eq_iff_sub`). So the criterion applies after any such reduction of `F` to a `p`-reduced series. Finally, the set of radii on which the equation splits is order connected (`ordConnected_setOf_artinSchreierSplitsOn`), because splitting passes to smaller discs.

## Main results

* `Singularity.LineFlows.IsPReduced`: the coefficients at the positive multiples of `p` vanish.
* `Singularity.LineFlows.norm_coeff_mul_pow_lt_of_isPReduced`: for `p`-reduced `F`, the terms of a convergent solution above the constant are below `|π|`.
* `Singularity.LineFlows.exists_pow_sub_C_mul_eq_iff_of_isPReduced`,
  `Singularity.LineFlows.artinSchreierSplitsOn_iff_of_isPReduced`: the exact splitting criterion for `p`-reduced series.
* `Singularity.LineFlows.exists_pow_sub_C_mul_eq_iff_sub`: splitting is unchanged by `y ↦ y + g`.
* `Singularity.LineFlows.ordConnected_setOf_artinSchreierSplitsOn`: the splitting radii form an interval.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open PowerSeries Filter Topology

namespace Singularity.LineFlows

section Reduced

variable {R : Type*} [CommRing R]

/-- The series `F` is `p`-reduced: its coefficients at the positive multiples of `p` vanish. -/
def IsPReduced (p : ℕ) (F : R⟦X⟧) : Prop :=
  ∀ n, n ≠ 0 → p ∣ n → coeff n F = 0

end Reduced

section Interval

variable {P : Type*} [NormedField P]

/-- The radii `r ≥ 0` on which the Artin-Schreier equation splits form an interval. -/
theorem ordConnected_setOf_artinSchreierSplitsOn {p : ℕ} {π : P} {H : P⟦X⟧} {e₀ : P} :
    Set.OrdConnected {r : ℝ | 0 ≤ r ∧ ArtinSchreierSplitsOn p π H e₀ r} :=
  ⟨fun _ ha _ hb _ hz => ⟨ha.1.trans hz.1, hb.2.mono (ha.1.trans hz.1) hz.2⟩⟩

end Interval

section Terms

variable {P : Type*} [NormedField P] {r : ℝ}

/-- The terms `|c_n| r^n` of a constant series `c` tend to `0`. -/
theorem tendsto_norm_coeff_C (c : P) : Tendsto (fun n => ‖coeff n (C c)‖ * r ^ n) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp [coeff_C, Nat.one_le_iff_ne_zero.1 hn]

/-- If the terms `|F_n| r^n` and `|G_n| r^n` tend to `0`, so do those of `F + G`. -/
theorem tendsto_norm_coeff_add (hr : 0 ≤ r) {F G : P⟦X⟧}
    (hF : Tendsto (fun n => ‖coeff n F‖ * r ^ n) atTop (𝓝 0))
    (hG : Tendsto (fun n => ‖coeff n G‖ * r ^ n) atTop (𝓝 0)) :
    Tendsto (fun n => ‖coeff n (F + G)‖ * r ^ n) atTop (𝓝 0) := by
  have h := hF.add hG
  rw [add_zero] at h
  refine squeeze_zero (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr n)) (fun n => ?_) h
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hr n)

/-- If the terms `|F_n| r^n` and `|G_n| r^n` tend to `0`, so do those of `F - G`. -/
theorem tendsto_norm_coeff_sub (hr : 0 ≤ r) {F G : P⟦X⟧}
    (hF : Tendsto (fun n => ‖coeff n F‖ * r ^ n) atTop (𝓝 0))
    (hG : Tendsto (fun n => ‖coeff n G‖ * r ^ n) atTop (𝓝 0)) :
    Tendsto (fun n => ‖coeff n (F - G)‖ * r ^ n) atTop (𝓝 0) := by
  have h := hF.add hG
  rw [add_zero] at h
  refine squeeze_zero (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr n)) (fun n => ?_) h
  rw [map_sub, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg hr n)

end Terms

section Radii

variable {P : Type*} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime] [CharP P p]
  {r : ℝ}

omit [IsUltrametricDist P] in
/-- In characteristic `p`, the coefficient of `y^p` at `T^(pd)` is `y_d^p`. -/
theorem coeff_mul_pow_char (y : P⟦X⟧) (d : ℕ) : coeff (p * d) (y ^ p) = coeff d y ^ p := by
  have hpow : y ^ p = map (frobenius P p) (expand p hp.out.ne_zero y) :=
    (map_frobenius_expand p hp.out.ne_zero).symm
  rw [hpow, coeff_map, coeff_expand_mul, frobenius_def]

omit [IsUltrametricDist P] in
/-- If `F` is `p`-reduced, `y^p - π^(p-1) y = F` and `|y_m| r^m → 0`, then every term
`|y_d| r^d` with `d ≥ 1` is less than `|π|`. -/
theorem norm_coeff_mul_pow_lt_of_isPReduced {π : P} (hπ : π ≠ 0) {F y : P⟦X⟧}
    (hF : IsPReduced p F) (hy : y ^ p - C (π ^ (p - 1)) * y = F)
    (hyt : Tendsto (fun m => ‖coeff m y‖ * r ^ m) atTop (𝓝 0)) {d : ℕ} (hd : d ≠ 0) :
    ‖coeff d y‖ * r ^ d < ‖π‖ := by
  have hp0 := hp.out.ne_zero
  have hπ0 : 0 < ‖π‖ := norm_pos_iff.2 hπ
  have hπ1 : 0 < ‖π‖ ^ (p - 1) := pow_pos hπ0 _
  -- a term at least `|π|` at `T^e` gives one at `T^(pe)`
  have step : ∀ e, e ≠ 0 → ‖π‖ ≤ ‖coeff e y‖ * r ^ e →
      ‖π‖ ≤ ‖coeff (p * e) y‖ * r ^ (p * e) := by
    intro e he hle
    have hpe : p * e ≠ 0 := Nat.mul_ne_zero hp0 he
    have e1 : coeff e y ^ p = π ^ (p - 1) * coeff (p * e) y := by
      have h := congrArg (coeff (p * e)) hy
      rw [map_sub, coeff_C_mul, coeff_mul_pow_char, hF _ hpe (dvd_mul_right p e)] at h
      exact sub_eq_zero.1 h
    have e2 : (‖coeff e y‖ * r ^ e) ^ p =
        ‖π‖ ^ (p - 1) * (‖coeff (p * e) y‖ * r ^ (p * e)) := by
      rw [mul_pow, ← norm_pow, e1, norm_mul, norm_pow, pow_mul']
      ring
    have h1 : ‖π‖ ^ (p - 1) * ‖π‖ ≤ ‖π‖ ^ (p - 1) * (‖coeff (p * e) y‖ * r ^ (p * e)) := by
      rw [← e2, pow_sub_one_mul hp0]
      exact pow_le_pow_left₀ (norm_nonneg π) hle p
    exact le_of_mul_le_mul_left h1 hπ1
  by_contra hc
  rw [not_lt] at hc
  have hk : ∀ k, ‖π‖ ≤ ‖coeff (p ^ k * d) y‖ * r ^ (p ^ k * d) := by
    intro k
    induction k with
    | zero => simpa using hc
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact step _ (Nat.mul_ne_zero (pow_ne_zero k hp0) hd) ih
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hyt).2 _ hπ0)
  have hNle : N ≤ p ^ N * d :=
    (Nat.lt_pow_self (n := N) hp.out.one_lt).le.trans (Nat.le_mul_of_pos_right _ (by omega))
  exact absurd (hk N) (not_le.2 (hN _ hNle))

/-- The exact splitting criterion for `p`-reduced series: if `P` is algebraically closed, `π ≠ 0`
and `F` is `p`-reduced, then `y^p - π^(p-1) y = F` has a solution with `|y_m| r^m → 0` if and
only if `|F_n| r^n → 0` and `|F_n| r^n < |π|^p` for every `n ≥ 1`. -/
theorem exists_pow_sub_C_mul_eq_iff_of_isPReduced [IsAlgClosed P] (hr : 0 ≤ r) {π : P}
    (hπ : π ≠ 0) {F : P⟦X⟧} (hF : IsPReduced p F) :
    (∃ y : P⟦X⟧, y ^ p - C (π ^ (p - 1)) * y = F ∧
        Tendsto (fun n => ‖coeff n y‖ * r ^ n) atTop (𝓝 0)) ↔
      Tendsto (fun n => ‖coeff n F‖ * r ^ n) atTop (𝓝 0) ∧
        ∀ n, n ≠ 0 → ‖coeff n F‖ * r ^ n < ‖π‖ ^ p := by
  refine ⟨fun ⟨y, hy, hyt⟩ => ⟨?_, fun n hn => ?_⟩,
    fun ⟨hFt, hlt⟩ => exists_pow_sub_C_mul_eq_of_lt hr hπ hFt hlt⟩
  · rw [← hy]
    exact tendsto_norm_coeff_sub hr (tendsto_norm_coeff_pow hr hyt p)
      (tendsto_norm_coeff_mul hr (tendsto_norm_coeff_C _) hyt)
  · have hπp : 0 < ‖π‖ ^ p := pow_pos (norm_pos_iff.2 hπ) p
    by_cases hdvd : p ∣ n
    · rw [hF n hn hdvd, norm_zero, zero_mul]
      exact hπp
    · have hpow : y ^ p = map (frobenius P p) (expand p hp.out.ne_zero y) :=
        (map_frobenius_expand p hp.out.ne_zero).symm
      have hFn : coeff n F = -(π ^ (p - 1) * coeff n y) := by
        rw [← hy, map_sub, coeff_C_mul, hpow, coeff_map,
          coeff_expand_of_not_dvd p hp.out.ne_zero y hdvd, map_zero, zero_sub]
      have hyn := norm_coeff_mul_pow_lt_of_isPReduced hπ hF hy hyt hn
      rw [hFn, norm_neg, norm_mul, norm_pow, mul_assoc, ← pow_sub_one_mul hp.out.ne_zero]
      exact mul_lt_mul_of_pos_left hyn (pow_pos (norm_pos_iff.2 hπ) _)

/-- The exact splitting criterion for the Taylor expansion of `H` at `e₀`, when it is
`p`-reduced. -/
theorem artinSchreierSplitsOn_iff_of_isPReduced [IsAlgClosed P] (hr : 0 ≤ r) {π : P}
    (hπ : π ≠ 0) {H : P⟦X⟧} {e₀ : P} (hF : IsPReduced p (taylorExpansionAt e₀ H)) :
    ArtinSchreierSplitsOn p π H e₀ r ↔
      Tendsto (fun n => ‖coeff n (taylorExpansionAt e₀ H)‖ * r ^ n) atTop (𝓝 0) ∧
        ∀ n, n ≠ 0 → ‖coeff n (taylorExpansionAt e₀ H)‖ * r ^ n < ‖π‖ ^ p :=
  exists_pow_sub_C_mul_eq_iff_of_isPReduced hr hπ hF

omit [IsUltrametricDist P] in
/-- The substitution `y ↦ y + g`, for `g` with `|g_m| r^m → 0`, does not change the splitting:
`y^p - π^(p-1) y = F` has a solution with `|y_m| r^m → 0` if and only if
`y^p - π^(p-1) y = F - (g^p - π^(p-1) g)` has one. -/
theorem exists_pow_sub_C_mul_eq_iff_sub (hr : 0 ≤ r) {π : P} {F g : P⟦X⟧}
    (hg : Tendsto (fun n => ‖coeff n g‖ * r ^ n) atTop (𝓝 0)) :
    (∃ y : P⟦X⟧, y ^ p - C (π ^ (p - 1)) * y = F ∧
        Tendsto (fun n => ‖coeff n y‖ * r ^ n) atTop (𝓝 0)) ↔
      ∃ y : P⟦X⟧, y ^ p - C (π ^ (p - 1)) * y = F - (g ^ p - C (π ^ (p - 1)) * g) ∧
        Tendsto (fun n => ‖coeff n y‖ * r ^ n) atTop (𝓝 0) := by
  have : CharP P⟦X⟧ p := charP_of_injective_ringHom (C_injective (R := P)) p
  constructor
  · rintro ⟨y, hy, hyt⟩
    refine ⟨y - g, ?_, tendsto_norm_coeff_sub hr hyt hg⟩
    rw [sub_pow_char]
    linear_combination hy
  · rintro ⟨y, hy, hyt⟩
    refine ⟨y + g, ?_, tendsto_norm_coeff_add hr hyt hg⟩
    rw [add_pow_char]
    linear_combination hy

end Radii

end Singularity.LineFlows
