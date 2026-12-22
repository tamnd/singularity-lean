/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.ArtinSchreierRadii

/-!
# Dominance of the linear coefficient

Part of item R-W of the plan for Statement F (issue #1434), toward
`Singularity.Model.ArtinSchreierUniversal`. Write `H = π^p (g^p - g + G)` with `g` and `G`
bounded and `|G_(pn)| ≤ B` for some `B ≥ 1`. If only finitely many sets of splitting radii occur
on the open unit disc, this file shows that `|G_n| ≤ max(|G_1|, B)` for every `n`, and that
`B < |G_1|` when the equation does not split at `0` on a disc of radius `r₀` with `B r₀ < 1`.

## Main results

* `Singularity.Polydisc.exists_dominant_Ioo`: for `b_n ≥ 0` bounded with `b_0 = 0` and some
  `b_(m₀) > max(b_1, B)`, an exponent `m ≥ 2` and an interval of radii `s < 1` on which
  `b_m s^m` is larger than `B` and than every other `b_n s^n`.
* `Singularity.Polydisc.valuation_coeff_le_max_of_finite`: `|G_n| ≤ max(|G_1|, B)`.
* `Singularity.Polydisc.lt_valuation_coeff_one_of_not_splitsAt`: `B < |G_1|`.
* `Singularity.Polydisc.dominant_linear_of_finite`: both together, `B < |G_1|` and
  `|G_n| ≤ |G_1|` for every `n`.

## Proof

For the interval, take `s₁ < 1` with `b_(m₀) s₁^(m₀) > max(b_1, B)`, and `s₁ < u₀ < 1`. The terms
`b_n s^n` with `n ≥ N` are below `A u₀^n`, which is small, so only finitely many exponents matter.
Let `m` be the largest of them at which `b_n s₁^n` is largest. For `s` slightly above `s₁` the
exponents `n < m` lose because `s / s₁ > 1`, and the finitely many `m < n < N` stay below by
continuity. The value at `m` is above `b_1 ≥ b_1 s₁` and above `b_0 = 0`, so `m ≥ 2`.

If some `|G_(m₀)|` is larger than `max(|G_1|, B)`, every `c` with `|c|` in that interval has the
splitting radii `(0, |c|^(1-m) / |G_m|)`, by `splittingRadii_eq_Ioo_of_dominant`. Since `m ≥ 2`
these sets are pairwise different, so there are infinitely many of them. If `|G_1| ≤ B` as well,
then `|G_n| r₀^n ≤ B r₀ < 1` for `n ≥ 1`, and the equation splits at `0` on the disc of radius
`r₀`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026).
See `NOTICE.md`.
-/

open Filter Topology NNReal

namespace Singularity

namespace Polydisc

/-- **A dominant exponent on an interval.** Let `b_n ≥ 0` be bounded with `b_0 = 0`, and let some
`b_(m₀)` be larger than `b_1` and `B`. Then for an exponent `m ≥ 2` and all `s` in an interval
`s₀ < s < u < 1`, the term `b_m s^m` is larger than `B` and than every other `b_n s^n`. -/
theorem exists_dominant_Ioo {b : ℕ → ℝ≥0} {A B : ℝ≥0} (hbA : ∀ n, b n ≤ A) (hb0 : b 0 = 0)
    {m₀ : ℕ} (hm₀ : max (b 1) B < b m₀) :
    ∃ (m : ℕ) (s₀ u : ℝ≥0), 2 ≤ m ∧ s₀ < u ∧ u < 1 ∧ ∀ s ∈ Set.Ioo s₀ u,
      (∀ n, n ≠ m → b n * s ^ n < b m * s ^ m) ∧ B < b m * s ^ m := by
  have hU : {s : ℝ≥0 | max (b 1) B < b m₀ * s ^ m₀} ∈ 𝓝 1 :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simpa using hm₀)
  obtain ⟨l, hl, hlU⟩ := exists_Ioc_subset_of_mem_nhds hU ⟨0, one_pos⟩
  obtain ⟨s₁, hls, hs1⟩ := exists_between hl
  have ht₁ : max (b 1) B < b m₀ * s₁ ^ m₀ := hlU ⟨hls, hs1.le⟩
  have ht0 : 0 < b m₀ * s₁ ^ m₀ := lt_of_le_of_lt zero_le ht₁
  have hs0 : 0 < s₁ := lt_of_le_of_lt zero_le hls
  obtain ⟨u₀, hsu, hu1⟩ := exists_between hs1
  have hev := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hu1).const_mul A
  rw [mul_zero] at hev
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev.eventually (gt_mem_nhds ht0))
  -- the largest exponent below `N + m₀ + 1` at which `b_n s₁^n` is largest
  set S := Finset.range (N + m₀ + 1)
  have hm₀S : m₀ ∈ S := Finset.mem_range.2 (by omega)
  obtain ⟨i, hiS, hi⟩ := Finset.exists_mem_eq_sup S ⟨m₀, hm₀S⟩ fun n => b n * s₁ ^ n
  set T := S.filter fun n => b n * s₁ ^ n = S.sup fun n => b n * s₁ ^ n
  have hT : T.Nonempty := ⟨i, Finset.mem_filter.2 ⟨hiS, hi.symm⟩⟩
  set m := T.max' hT
  obtain ⟨hmS, hmT⟩ := Finset.mem_filter.1 (T.max'_mem hT)
  have hle : ∀ n ∈ S, b n * s₁ ^ n ≤ b m * s₁ ^ m := fun n hn =>
    (Finset.le_sup (f := fun n => b n * s₁ ^ n) hn).trans_eq hmT.symm
  have hlt : ∀ n ∈ S, m < n → b n * s₁ ^ n < b m * s₁ ^ m := fun n hn hmn =>
    lt_of_le_of_ne (hle n hn) fun h =>
      (T.le_max' n (Finset.mem_filter.2 ⟨hn, h.trans hmT⟩)).not_gt hmn
  have hfm : b m₀ * s₁ ^ m₀ ≤ b m * s₁ ^ m := hle m₀ hm₀S
  have hm2 : 2 ≤ m := by
    rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with h | h | h
    · rw [h, hb0, zero_mul] at hfm
      exact absurd (ht0.trans_le hfm) (lt_irrefl 0)
    · rw [h, pow_one] at hfm
      exact absurd (ht₁.trans_le hfm)
        (not_lt.2 ((mul_le_of_le_one_right zero_le hs1.le).trans (le_max_left _ _)))
    · exact h
  -- the exponents `m < n < N + m₀ + 1` stay below on a right neighbourhood of `s₁`
  have hV : (⋂ n ∈ S.filter (m < ·), {s : ℝ≥0 | b n * s ^ n < b m * s ^ m}) ∈ 𝓝 s₁ :=
    (isOpen_biInter_finset fun n _ => isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds
      (Set.mem_iInter₂.2 fun n hn =>
        hlt n (Finset.mem_filter.1 hn).1 (Finset.mem_filter.1 hn).2)
  obtain ⟨u₁, hu₁, hVu⟩ := exists_Ico_subset_of_mem_nhds hV ⟨1, hs1⟩
  refine ⟨m, s₁, min u₁ u₀, hm2, lt_min hu₁ hsu, (min_le_right _ _).trans_lt hu1,
    fun s hs => ?_⟩
  have hsV := Set.mem_iInter₂.1 (hVu ⟨hs.1.le, hs.2.trans_le (min_le_left _ _)⟩)
  have hsu₀ : s ≤ u₀ := (hs.2.trans_le (min_le_right _ _)).le
  have hmono : b m₀ * s₁ ^ m₀ ≤ b m * s ^ m := hfm.trans (by gcongr; exact hs.1.le)
  refine ⟨fun n hn => ?_, (le_max_right _ _).trans_lt (ht₁.trans_le hmono)⟩
  rcases lt_trichotomy n m with h | h | h
  · have hq : 1 < s / s₁ := (one_lt_div hs0).2 hs.1
    have key : ∀ k, b k * s ^ k = b k * s₁ ^ k * (s / s₁) ^ k := fun k => by
      rw [mul_assoc, ← mul_pow, mul_div_cancel₀ s hs0.ne']
    rw [key n, key m]
    calc b n * s₁ ^ n * (s / s₁) ^ n ≤ b m * s₁ ^ m * (s / s₁) ^ n := by
          gcongr ?_ * _
          exact hle n (Finset.mem_range.2 (h.trans (Finset.mem_range.1 hmS)))
      _ < b m * s₁ ^ m * (s / s₁) ^ m :=
          mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hq h) (ht0.trans_le hfm)
  · exact absurd h hn
  · by_cases hnS : n < N + m₀ + 1
    · exact hsV n (Finset.mem_filter.2 ⟨Finset.mem_range.2 hnS, h⟩)
    · calc b n * s ^ n ≤ A * u₀ ^ n := by gcongr; exact hbA n
        _ < b m₀ * s₁ ^ m₀ := hN n (by omega)
        _ ≤ b m * s ^ m := hmono

section Dominance

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {p : ℕ} [hp : Fact p.Prime] [CharP P p]
  [IsAlgClosed P]

/-- **Bounded by the linear coefficient or by `B`.** Let `H = π^p (g^p - g + G)` with `g` and `G`
bounded, `G` without constant term and `|G_(pn)| ≤ B` for some `B ≥ 1`. If `w` takes every value
and only finitely many sets of splitting radii occur on the open unit disc, then
`|G_n| ≤ max(|G_1|, B)` for every `n`. -/
theorem valuation_coeff_le_max_of_finite (hsc : IsSphericallyComplete w)
    (hsurj : Function.Surjective w) {π : P} (hπ : π ≠ 0) {H g G : PowerSeries P}
    (hg : IsUnitBounded w g) (hG : IsUnitBounded w G) (hG0 : PowerSeries.constantCoeff G = 0)
    (hH : H = PowerSeries.C (π ^ p) * (g ^ p - g + G)) {B : ℝ≥0} (hB : 1 ≤ B)
    (hGB : ∀ n, w (PowerSeries.coeff (p * n) G) ≤ B)
    (hfin : {R : Set ℝ≥0 | ∃ c : P, w c < 1 ∧ R = splittingRadii w p π c H}.Finite) (n : ℕ) :
    w (PowerSeries.coeff n G) ≤ max (w (PowerSeries.coeff 1 G)) B := by
  by_contra hn
  obtain ⟨A, hA⟩ := hG.exists_le
  obtain ⟨m, s₀, u, hm, hsu, hu1, hdom⟩ :=
    exists_dominant_Ioo (b := fun n => w (PowerSeries.coeff n G)) (m₀ := n)
      (fun n => hA (Finsupp.single () n))
      (by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0, map_zero]) (not_le.1 hn)
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  set a := w (PowerSeries.coeff (k + 1) G)
  have hmaps : Set.MapsTo (fun s : ℝ≥0 => Set.Ioo 0 (s / (a * s ^ (k + 1)))) (Set.Ioo s₀ u)
      {R | ∃ c : P, w c < 1 ∧ R = splittingRadii w p π c H} := by
    intro s hs
    obtain ⟨c, rfl⟩ := hsurj s
    obtain ⟨hd, hBm⟩ := hdom _ hs
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_pow (by omega), mul_zero] at hBm
      exact not_lt.2 zero_le hBm
    exact ⟨c, hs.2.trans hu1,
      (splittingRadii_eq_Ioo_of_dominant hsc hπ hg hG hH hB hGB hc0 (hs.2.trans hu1) hd hBm).symm⟩
  obtain ⟨s, hs, s', hs', hne, heq⟩ := (Set.Ioo_infinite hsu).exists_ne_map_eq_of_mapsTo hmaps hfin
  have hIoo : ∀ x y : ℝ≥0, Set.Ioo 0 x = Set.Ioo 0 y → x ≤ y := fun x y h =>
    le_of_not_gt fun hyx => by
      obtain ⟨z, hyz, hzx⟩ := exists_between hyx
      have hz : z ∈ Set.Ioo (0 : ℝ≥0) x := ⟨zero_le.trans_lt hyz, hzx⟩
      rw [h] at hz
      exact lt_asymm hyz hz.2
  have hinv : ∀ t ∈ Set.Ioo s₀ u, t / (a * t ^ (k + 1)) = (a * t ^ k)⁻¹ := fun t ht => by
    rw [pow_succ, ← mul_assoc, div_mul_cancel_right₀ (lt_of_le_of_lt zero_le ht.1).ne']
  have ha : a ≠ 0 := fun h0 => by
    have h := (hdom s hs).2
    rw [h0, zero_mul] at h
    exact not_lt.2 zero_le h
  have hxy := le_antisymm (hIoo _ _ heq) (hIoo _ _ heq.symm)
  rw [hinv s hs, hinv s' hs', inv_inj] at hxy
  exact hne ((pow_left_inj₀ zero_le zero_le (by omega)).1 (mul_left_cancel₀ ha hxy))

/-- **The linear coefficient is large.** Let `H = π^p (g^p - g + G)` with `g` and `G` bounded,
`B ≥ 1` and `B r₀ < 1`. If `y^p - π^(p-1) y = H(T)` does not split on the disc of radius `r₀` and
every `|G_n|` is at most `max(|G_1|, B)`, then `B < |G_1|`. -/
theorem lt_valuation_coeff_one_of_not_splitsAt (hsc : IsSphericallyComplete w) {π : P}
    (hπ : π ≠ 0) {H g G : PowerSeries P} (hg : IsUnitBounded w g) (hG : IsUnitBounded w G)
    (hH : H = PowerSeries.C (π ^ p) * (g ^ p - g + G)) {B r₀ : ℝ≥0} (hB : 1 ≤ B)
    (hr₀ : B * r₀ < 1) (hns : ¬ ArtinSchreierSplitsAt w p π 0 H r₀)
    (hle : ∀ n, w (PowerSeries.coeff n G) ≤ max (w (PowerSeries.coeff 1 G)) B) :
    B < w (PowerSeries.coeff 1 G) := by
  by_contra h1
  have hr1 : r₀ < 1 := (le_mul_of_one_le_left zero_le hB).trans_lt hr₀
  refine hns ((artinSchreierSplitsAt_iff_of_eq hsc hπ (by rw [map_zero]; exact one_pos) hg hG hH
    hr1).2 ?_)
  rw [recentre_zero]
  refine exists_pow_sub_eq_of_valuation_lt_one (hG.tendsto_valuation_coeff hr1) fun n hn => ?_
  calc w (PowerSeries.coeff n G) * r₀ ^ n ≤ B * r₀ :=
        mul_le_mul' ((hle n).trans (max_le (not_lt.1 h1) le_rfl))
          (pow_le_of_le_one zero_le hr1.le hn)
    _ < 1 := hr₀

/-- **Dominance of the linear coefficient.** Let `H = π^p (g^p - g + G)` with `g` and `G`
bounded, `G` without constant term, `|G_(pn)| ≤ B` for some `B ≥ 1`, and `B r₀ < 1`. If `w`
takes every value, only finitely many sets of splitting radii occur on the open unit disc, and
`y^p - π^(p-1) y = H(T)` does not split on the disc of radius `r₀`, then `B < |G_1|` and
`|G_n| ≤ |G_1|` for every `n`. -/
theorem dominant_linear_of_finite (hsc : IsSphericallyComplete w)
    (hsurj : Function.Surjective w) {π : P} (hπ : π ≠ 0) {H g G : PowerSeries P}
    (hg : IsUnitBounded w g) (hG : IsUnitBounded w G) (hG0 : PowerSeries.constantCoeff G = 0)
    (hH : H = PowerSeries.C (π ^ p) * (g ^ p - g + G)) {B r₀ : ℝ≥0} (hB : 1 ≤ B)
    (hGB : ∀ n, w (PowerSeries.coeff (p * n) G) ≤ B) (hr₀ : B * r₀ < 1)
    (hns : ¬ ArtinSchreierSplitsAt w p π 0 H r₀)
    (hfin : {R : Set ℝ≥0 | ∃ c : P, w c < 1 ∧ R = splittingRadii w p π c H}.Finite) :
    B < w (PowerSeries.coeff 1 G) ∧ ∀ n, w (PowerSeries.coeff n G) ≤ w (PowerSeries.coeff 1 G) := by
  have hle := valuation_coeff_le_max_of_finite hsc hsurj hπ hg hG hG0 hH hB hGB hfin
  have h1 := lt_valuation_coeff_one_of_not_splitsAt hsc hπ hg hG hH hB hr₀ hns hle
  exact ⟨h1, fun n => (hle n).trans_eq (max_eq_left h1.le)⟩

end Dominance

end Polydisc

end Singularity
