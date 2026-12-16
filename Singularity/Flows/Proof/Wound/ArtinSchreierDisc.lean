/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Artin-Schreier equations on discs

This file is part (c) of item F35 of the plan for Statement F (issue #1434). Let `P` be a field of characteristic `p` with an ultrametric absolute value. For `π, e₀ ∈ P`, a series `H ∈ P⟦T⟧` and a radius `r ≥ 0`, the Artin-Schreier equation `y^p - π^(p-1) y = H(e₀ + T)` splits on the disc of radius `r` (`Singularity.LineFlows.ArtinSchreierSplitsOn`) if it has a solution `y ∈ P⟦T⟧` with `|y_m| r^m → 0`, that is a solution convergent on the closed disc of radius `r`. Here `H(e₀ + T)` is the Taylor expansion `taylorExpansionAt e₀ H`, whose coefficient at `T^m` is `∑_l C(l + m, m) H_(l+m) e₀^l`.

Splitting criterion (`exists_pow_sub_C_mul_eq_of_lt`, `artinSchreierSplitsOn_of_lt`): if `P` is algebraically closed, `|F_n| r^n → 0` and `|F_n| r^n < |π|^p` for every `n ≥ 1`, then `y^p - π^(p-1) y = F` has a solution with `|y_m| r^m → 0`. Putting `y = π z` reduces it to `z^p - z = F'` with `F' = π^(-p) F`. The constant term of `F'` has an Artin-Schreier root in `P`, and for the part `G` of `F'` without constant term the series `S = ∑_k G^(p^k)` (`artinSchreierSeries`), whose coefficient at `T^m` only involves `k ≤ m`, satisfies `S - S^p = G`. The terms `|G_n| r^n` are at most some `c < 1`, so those of `G^(p^k)` are at most `c^(p^k)`, which gives the convergence of `S`.

Obstruction (`not_exists_pow_sub_C_mul_eq`): if `p` does not divide `m`, `|F_m| r^m > |π|^p` and `|F_m| r^m` is the largest of the `|F_n| r^n` with `n ≥ 1`, there is no convergent solution. In characteristic `p` the coefficient of `y^p` at `T^n` is `y_(n/p)^p` when `p` divides `n` and `0` otherwise. So `|F_m| r^m = |π|^(p-1) |y_m| r^m` forces the largest term `Y = |y_d| r^d` of `y` above the constant to exceed `|π|`, and then `|F_(pd)| r^(pd) = Y^p > |π|^(p-1) Y ≥ |F_m| r^m`.

## Main results

* `Singularity.LineFlows.taylorExpansionAt`, `Singularity.LineFlows.ArtinSchreierSplitsOn`: the Taylor expansion at a point and the splitting of the Artin-Schreier equation on a disc.
* `Singularity.LineFlows.ArtinSchreierSplitsOn.mono`: splitting on a disc implies splitting on every smaller disc.
* `Singularity.LineFlows.artinSchreierSeries_sub_pow`: `S - S^p = G` for `G` without constant term.
* `Singularity.LineFlows.exists_pow_sub_eq_of_lt_one`: `z^p - z = F` has a convergent solution when `|F_n| r^n < 1` for `n ≥ 1`.
* `Singularity.LineFlows.exists_pow_sub_C_mul_eq_of_lt`, `Singularity.LineFlows.artinSchreierSplitsOn_of_lt`: the splitting criterion.
* `Singularity.LineFlows.not_exists_pow_sub_C_mul_eq`, `Singularity.LineFlows.not_artinSchreierSplitsOn`: the obstruction.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open PowerSeries Filter Topology

namespace Singularity.LineFlows

section Series

variable {R : Type*} [CommRing R] (p : ℕ)

/-- The series `∑_k G^(p^k)`: its coefficient at `T^m` is `∑_(k ≤ m) (G^(p^k))_m`, which is the
whole sum when `G` has no constant term. -/
noncomputable def artinSchreierSeries (G : R⟦X⟧) : R⟦X⟧ :=
  mk fun m => ∑ k ∈ Finset.range (m + 1), coeff m (G ^ p ^ k)

variable {p}

/-- A power `G^j` of a series without constant term has no coefficients below `T^j`. -/
theorem coeff_pow_eq_zero_of_lt {G : R⟦X⟧} (hG : constantCoeff G = 0) {j m : ℕ} (hm : m < j) :
    coeff m (G ^ j) = 0 :=
  X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (X_dvd_iff.2 hG) j) m hm

variable [hp : Fact p.Prime] [CharP R p]

/-- `S - S^p = G` for `S = ∑_k G^(p^k)` and `G` without constant term. -/
theorem artinSchreierSeries_sub_pow {G : R⟦X⟧} (hG : constantCoeff G = 0) :
    artinSchreierSeries p G - artinSchreierSeries p G ^ p = G := by
  have : CharP R⟦X⟧ p := charP_of_injective_ringHom (C_injective (R := R)) p
  ext m
  set S := artinSchreierSeries p G with hSdef
  set S' := ∑ k ∈ Finset.range (m + 1), G ^ p ^ k with hS'def
  have hS : ∀ j ≤ m, coeff j S = coeff j S' := fun j hj => by
    rw [hSdef, artinSchreierSeries, coeff_mk, hS'def, map_sum]
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_
    rw [Finset.mem_range, not_lt] at hk
    exact coeff_pow_eq_zero_of_lt hG
      (lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hk) (Nat.lt_pow_self hp.out.one_lt).le)
  have hd : X ^ (m + 1) ∣ S - S' := X_pow_dvd_iff.2 fun j hj => by
    rw [map_sub, hS j (by omega), sub_self]
  have hpow : coeff m (S ^ p) = coeff m (S' ^ p) := by
    have h1 : X ^ ((m + 1) * p) ∣ S ^ p - S' ^ p := by
      rw [← sub_pow_char, pow_mul]
      exact pow_dvd_pow_of_dvd hd p
    have h2 := X_pow_dvd_iff.1 h1 m (by nlinarith [hp.out.one_lt])
    rwa [map_sub, sub_eq_zero] at h2
  have htel := Finset.sum_range_sub' (fun k => coeff m (G ^ p ^ k)) (m + 1)
  rw [map_sub, hpow, hS m le_rfl, hS'def, sum_pow_char, map_sum, map_sum]
  simp only [← pow_mul, ← pow_succ]
  rw [← Finset.sum_sub_distrib, htel, pow_zero, pow_one,
    coeff_pow_eq_zero_of_lt hG (j := p ^ (m + 1)) (m := m)
      (by have := Nat.lt_pow_self (n := m + 1) hp.out.one_lt; omega), sub_zero]

end Series

section Bounds

variable {P : Type*} [NormedField P] [IsUltrametricDist P] {r : ℝ}

omit [IsUltrametricDist P] in
theorem norm_coeff_mul_pow_nonneg (hr : 0 ≤ r) (F : P⟦X⟧) (n : ℕ) : 0 ≤ ‖coeff n F‖ * r ^ n :=
  mul_nonneg (norm_nonneg _) (pow_nonneg hr n)

/-- `|(F F')_n| r^n ≤ c c'` when `|F_n| r^n ≤ c` and `|F'_n| r^n ≤ c'` for all `n`. -/
theorem norm_coeff_mul_le (hr : 0 ≤ r) {F F' : P⟦X⟧} {c c' : ℝ}
    (hF : ∀ n, ‖coeff n F‖ * r ^ n ≤ c) (hF' : ∀ n, ‖coeff n F'‖ * r ^ n ≤ c') (n : ℕ) :
    ‖coeff n (F * F')‖ * r ^ n ≤ c * c' := by
  rw [coeff_mul]
  obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (⟨(0, n), by simp⟩ : (Finset.antidiagonal n).Nonempty) fun x => coeff x.1 F * coeff x.2 F'
  have hx' : x.1 + x.2 = n := Finset.mem_antidiagonal.1 hx
  refine (mul_le_mul_of_nonneg_right hle (pow_nonneg hr n)).trans ?_
  rw [norm_mul, ← hx', pow_add]
  calc _ = (‖coeff x.1 F‖ * r ^ x.1) * (‖coeff x.2 F'‖ * r ^ x.2) := by ring
    _ ≤ c * c' := mul_le_mul (hF _) (hF' _) (norm_coeff_mul_pow_nonneg hr _ _)
        ((norm_coeff_mul_pow_nonneg hr _ _).trans (hF 0))

/-- `|(G^j)_n| r^n ≤ c^j` when `|G_n| r^n ≤ c` for all `n`. -/
theorem norm_coeff_pow_le (hr : 0 ≤ r) {G : P⟦X⟧} {c : ℝ} (hG : ∀ n, ‖coeff n G‖ * r ^ n ≤ c)
    (j n : ℕ) : ‖coeff n (G ^ j)‖ * r ^ n ≤ c ^ j := by
  induction j generalizing n with
  | zero => rcases n with _ | n <;> simp [coeff_one]
  | succ j ih =>
    rw [pow_succ]
    exact norm_coeff_mul_le hr ih hG n

/-- If the terms `|F_n| r^n` and `|F'_n| r^n` tend to `0`, so do those of `F F'`. -/
theorem tendsto_norm_coeff_mul (hr : 0 ≤ r) {F F' : P⟦X⟧}
    (hF : Tendsto (fun n => ‖coeff n F‖ * r ^ n) atTop (𝓝 0))
    (hF' : Tendsto (fun n => ‖coeff n F'‖ * r ^ n) atTop (𝓝 0)) :
    Tendsto (fun n => ‖coeff n (F * F')‖ * r ^ n) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hF.bddAbove_range
  obtain ⟨B', hB'⟩ := hF'.bddAbove_range
  have hb : ∀ n, ‖coeff n F‖ * r ^ n ≤ B := fun n => hB ⟨n, rfl⟩
  have hb' : ∀ n, ‖coeff n F'‖ * r ^ n ≤ B' := fun n => hB' ⟨n, rfl⟩
  have hB0 : 0 ≤ B := (norm_coeff_mul_pow_nonneg hr F 0).trans (hb 0)
  have hB0' : 0 ≤ B' := (norm_coeff_mul_pow_nonneg hr F' 0).trans (hb' 0)
  rw [Metric.tendsto_atTop] at hF hF' ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hF (ε / (B' + 1)) (by positivity)
  obtain ⟨N', hN'⟩ := hF' (ε / (B + 1)) (by positivity)
  refine ⟨N + N', fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_coeff_mul_pow_nonneg hr _ _), coeff_mul]
  obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (⟨(0, n), by simp⟩ : (Finset.antidiagonal n).Nonempty) fun x => coeff x.1 F * coeff x.2 F'
  have hx' : x.1 + x.2 = n := Finset.mem_antidiagonal.1 hx
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (pow_nonneg hr n)) ?_
  rw [norm_mul, ← hx', pow_add]
  have e : ‖coeff x.1 F‖ * ‖coeff x.2 F'‖ * (r ^ x.1 * r ^ x.2) =
      (‖coeff x.1 F‖ * r ^ x.1) * (‖coeff x.2 F'‖ * r ^ x.2) := by ring
  rw [e]
  by_cases h1 : N ≤ x.1
  · have a := hN x.1 h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_coeff_mul_pow_nonneg hr _ _)] at a
    calc _ ≤ ε / (B' + 1) * B' :=
          mul_le_mul a.le (hb' _) (norm_coeff_mul_pow_nonneg hr _ _) (by positivity)
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  · have h2 : N' ≤ x.2 := by omega
    have a := hN' x.2 h2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_coeff_mul_pow_nonneg hr _ _)] at a
    calc _ ≤ B * (ε / (B + 1)) := mul_le_mul (hb _) a.le (norm_coeff_mul_pow_nonneg hr _ _) hB0
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith

/-- If the terms `|G_n| r^n` tend to `0`, so do those of `G^j`. -/
theorem tendsto_norm_coeff_pow (hr : 0 ≤ r) {G : P⟦X⟧}
    (hG : Tendsto (fun n => ‖coeff n G‖ * r ^ n) atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun n => ‖coeff n (G ^ j)‖ * r ^ n) atTop (𝓝 0) := by
  induction j with
  | zero =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [coeff_one, Nat.one_le_iff_ne_zero.1 hn]
  | succ j ih => simpa only [pow_succ] using tendsto_norm_coeff_mul hr ih hG

omit [IsUltrametricDist P] in
/-- If `|F_n| r^n → 0` and `|F_n| r^n < 1` for `n ≥ 1`, these terms are at most some `c < 1`. -/
theorem exists_le_lt_one (hr : 0 ≤ r) {F : P⟦X⟧}
    (hF : Tendsto (fun n => ‖coeff n F‖ * r ^ n) atTop (𝓝 0))
    (hlt : ∀ n, n ≠ 0 → ‖coeff n F‖ * r ^ n < 1) :
    ∃ c, 0 ≤ c ∧ c < 1 ∧ ∀ n, n ≠ 0 → ‖coeff n F‖ * r ^ n ≤ c := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hF (1 / 2) (by norm_num)
  have hN' : ∀ n ≥ N, ‖coeff n F‖ * r ^ n < 1 / 2 := fun n hn => by
    have := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_coeff_mul_pow_nonneg hr _ _)] at this
  rcases (Finset.Ico 1 N).eq_empty_or_nonempty with he | hne
  · refine ⟨1 / 2, by norm_num, by norm_num, fun n hn => (hN' n ?_).le⟩
    by_contra h
    rw [not_le] at h
    have : n ∈ Finset.Ico 1 N := Finset.mem_Ico.2 ⟨Nat.one_le_iff_ne_zero.2 hn, h⟩
    simp [he] at this
  · obtain ⟨n₀, hn₀, hmax⟩ := Finset.exists_max_image _ (fun n => ‖coeff n F‖ * r ^ n) hne
    have hn₀' := (Finset.mem_Ico.1 hn₀).1
    refine ⟨max (1 / 2) (‖coeff n₀ F‖ * r ^ n₀), le_max_of_le_left (by norm_num),
      max_lt (by norm_num) (hlt n₀ (by omega)), fun n hn => ?_⟩
    by_cases h : N ≤ n
    · exact le_max_of_le_left (hN' n h).le
    · exact le_max_of_le_right (hmax n (Finset.mem_Ico.2 ⟨by omega, by omega⟩))

end Bounds

section Disc

variable {P : Type*} [NormedField P]

/-- The Taylor expansion `H(e₀ + T)` of `H` at `e₀`: its coefficient at `T^m` is
`∑_l C(l + m, m) H_(l+m) e₀^l`. -/
noncomputable def taylorExpansionAt (e₀ : P) (H : P⟦X⟧) : P⟦X⟧ :=
  mk fun m => ∑' l : ℕ, ((l + m).choose m : P) * coeff (l + m) H * e₀ ^ l

/-- The Artin-Schreier equation `y^p - π^(p-1) y = H(e₀ + T)` splits on the disc of radius `r`:
it has a solution `y` with `|y_m| r^m → 0`. -/
def ArtinSchreierSplitsOn (p : ℕ) (π : P) (H : P⟦X⟧) (e₀ : P) (r : ℝ) : Prop :=
  ∃ y : P⟦X⟧, y ^ p - C (π ^ (p - 1)) * y = taylorExpansionAt e₀ H ∧
    Tendsto (fun m => ‖coeff m y‖ * r ^ m) atTop (𝓝 0)

/-- Splitting on a disc implies splitting on every smaller disc. -/
theorem ArtinSchreierSplitsOn.mono {p : ℕ} {π : P} {H : P⟦X⟧} {e₀ : P} {r r' : ℝ}
    (h : ArtinSchreierSplitsOn p π H e₀ r) (hr' : 0 ≤ r') (hle : r' ≤ r) :
    ArtinSchreierSplitsOn p π H e₀ r' := by
  obtain ⟨y, hy, ht⟩ := h
  exact ⟨y, hy, squeeze_zero (fun m => mul_nonneg (norm_nonneg _) (pow_nonneg hr' m))
    (fun m => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr' hle m) (norm_nonneg _)) ht⟩

end Disc

section Splitting

variable {P : Type*} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime] [CharP P p]
  {r : ℝ}

omit [IsUltrametricDist P] [CharP P p] in
/-- Every Artin-Schreier equation `x^p - x = a` has a root in an algebraically closed field. -/
theorem exists_pow_sub_eq_of_isAlgClosed [IsAlgClosed P] (a : P) : ∃ x : P, x ^ p - x = a := by
  have hdeg : (Polynomial.X ^ p - (Polynomial.X + Polynomial.C a) : Polynomial P).degree ≠ 0 := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt] <;>
      rw [Polynomial.degree_X_pow]
    · exact_mod_cast hp.out.ne_zero
    · rw [Polynomial.degree_X_add_C]
      exact_mod_cast hp.out.one_lt
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
  refine ⟨x, ?_⟩
  simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_add, Polynomial.eval_C] at hx
  linear_combination hx

/-- If `|F_n| r^n → 0` and `|F_n| r^n < 1` for `n ≥ 1`, then `z^p - z = F` has a solution with
`|z_m| r^m → 0`. -/
theorem exists_pow_sub_eq_of_lt_one [IsAlgClosed P] (hr : 0 ≤ r) {F : P⟦X⟧}
    (hF : Tendsto (fun n => ‖coeff n F‖ * r ^ n) atTop (𝓝 0))
    (hlt : ∀ n, n ≠ 0 → ‖coeff n F‖ * r ^ n < 1) :
    ∃ z : P⟦X⟧, z ^ p - z = F ∧ Tendsto (fun n => ‖coeff n z‖ * r ^ n) atTop (𝓝 0) := by
  have : CharP P⟦X⟧ p := charP_of_injective_ringHom (C_injective (R := P)) p
  obtain ⟨c, hc0, hc1, hc⟩ := exists_le_lt_one hr hF hlt
  set G := F - C (constantCoeff F) with hGdef
  have hG0 : constantCoeff G = 0 := by simp [hGdef]
  have hGc : ∀ n, n ≠ 0 → coeff n G = coeff n F := fun n hn => by
    simp [hGdef, coeff_C, hn]
  have hGb : ∀ n, ‖coeff n G‖ * r ^ n ≤ c := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [hG0] using hc0
    · rw [hGc n hn]
      exact hc n hn
  have hGt : Tendsto (fun n => ‖coeff n G‖ * r ^ n) atTop (𝓝 0) := by
    refine hF.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hGc n (by omega)]
  obtain ⟨x, hx⟩ := exists_pow_sub_eq_of_isAlgClosed (p := p) (constantCoeff F)
  set S := artinSchreierSeries p G with hSdef
  refine ⟨C x - S, ?_, ?_⟩
  · rw [sub_pow_char, ← map_pow]
    have h := artinSchreierSeries_sub_pow hG0
    rw [← hSdef] at h
    calc C (x ^ p) - S ^ p - (C x - S) = C (x ^ p - x) + (S - S ^ p) := by rw [map_sub]; ring
      _ = F := by rw [hx, h, hGdef]; ring
  · have hS : Tendsto (fun n => ‖coeff n S‖ * r ^ n) atTop (𝓝 0) := by
      rw [tendsto_order]
      refine ⟨fun a ha => Eventually.of_forall fun n =>
        lt_of_lt_of_le ha (norm_coeff_mul_pow_nonneg hr _ _), fun ε hε => ?_⟩
      obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε hc1
      have hev : ∀ᶠ n in atTop, ∀ k ∈ Finset.range K, ‖coeff n (G ^ p ^ k)‖ * r ^ n < ε :=
        (eventually_all_finset _).2 fun k _ =>
          (tendsto_order.1 (tendsto_norm_coeff_pow hr hGt (p ^ k))).2 ε hε
      filter_upwards [hev] with n hn
      obtain ⟨k, -, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
        (⟨0, by simp⟩ : (Finset.range (n + 1)).Nonempty) fun k => coeff n (G ^ p ^ k)
      rw [hSdef, artinSchreierSeries, coeff_mk]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (pow_nonneg hr n)) ?_
      by_cases hk : k < K
      · exact hn k (Finset.mem_range.2 hk)
      · rw [not_lt] at hk
        calc _ ≤ c ^ p ^ k := norm_coeff_pow_le hr hGb _ n
          _ ≤ c ^ K := pow_le_pow_of_le_one hc0 hc1.le
              (hk.trans (Nat.lt_pow_self hp.out.one_lt).le)
          _ < ε := hK
    refine hS.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [coeff_C, show n ≠ 0 by omega]

/-- The splitting criterion: if `π ≠ 0`, `|F_n| r^n → 0` and `|F_n| r^n < |π|^p` for `n ≥ 1`,
then `y^p - π^(p-1) y = F` has a solution with `|y_m| r^m → 0`. -/
theorem exists_pow_sub_C_mul_eq_of_lt [IsAlgClosed P] (hr : 0 ≤ r) {π : P} (hπ : π ≠ 0)
    {F : P⟦X⟧} (hF : Tendsto (fun n => ‖coeff n F‖ * r ^ n) atTop (𝓝 0))
    (hlt : ∀ n, n ≠ 0 → ‖coeff n F‖ * r ^ n < ‖π‖ ^ p) :
    ∃ y : P⟦X⟧, y ^ p - C (π ^ (p - 1)) * y = F ∧
      Tendsto (fun n => ‖coeff n y‖ * r ^ n) atTop (𝓝 0) := by
  have : CharP P⟦X⟧ p := charP_of_injective_ringHom (C_injective (R := P)) p
  have hπp : 0 < ‖π‖ ^ p := pow_pos (norm_pos_iff.2 hπ) p
  have hterm : ∀ n, ‖coeff n (C (π ^ p)⁻¹ * F)‖ * r ^ n = ‖coeff n F‖ * r ^ n / ‖π‖ ^ p :=
    fun n => by
      rw [coeff_C_mul, norm_mul, norm_inv, norm_pow]
      ring
  obtain ⟨z, hz, hzt⟩ := exists_pow_sub_eq_of_lt_one (p := p) hr (F := C (π ^ p)⁻¹ * F)
    (by simpa only [hterm, zero_div] using hF.div_const (‖π‖ ^ p))
    (fun n hn => by rw [hterm, div_lt_one hπp]; exact hlt n hn)
  refine ⟨C π * z, ?_, ?_⟩
  · have hpp : π ^ (p - 1) * π = π ^ p := pow_sub_one_mul hp.out.ne_zero π
    calc (C π * z) ^ p - C (π ^ (p - 1)) * (C π * z) = C (π ^ p) * (z ^ p - z) := by
          rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul, hpp]
          ring
      _ = F := by
          rw [hz, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (pow_ne_zero p hπ), map_one, one_mul]
  · have := hzt.const_mul ‖π‖
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [coeff_C_mul, norm_mul]
    ring

/-- The obstruction: if `p ∤ m`, `|F_m| r^m > |π|^p` and `|F_m| r^m` is the largest of the terms
`|F_n| r^n` with `n ≥ 1`, then `y^p - π^(p-1) y = F` has no solution with `|y_m| r^m → 0`. -/
theorem not_exists_pow_sub_C_mul_eq (hr : 0 ≤ r) {π : P} {F : P⟦X⟧} {m : ℕ} (hm : ¬ p ∣ m)
    (hlt : ‖π‖ ^ p < ‖coeff m F‖ * r ^ m)
    (hmax : ∀ n, n ≠ 0 → ‖coeff n F‖ * r ^ n ≤ ‖coeff m F‖ * r ^ m) :
    ¬ ∃ y : P⟦X⟧, y ^ p - C (π ^ (p - 1)) * y = F ∧
      Tendsto (fun n => ‖coeff n y‖ * r ^ n) atTop (𝓝 0) := by
  rintro ⟨y, hy, hyt⟩
  have hp0 := hp.out.ne_zero
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  -- the coefficients of `y^p`
  have hpow : y ^ p = map (frobenius P p) (expand p hp0 y) := (map_frobenius_expand p hp0).symm
  have hcm : ∀ n, ¬ p ∣ n → coeff n (y ^ p) = 0 := fun n hn => by
    rw [hpow, coeff_map, coeff_expand_of_not_dvd p hp0 y hn, map_zero]
  have hcd : ∀ d, coeff (p * d) (y ^ p) = coeff d y ^ p := fun d => by
    rw [hpow, coeff_map, coeff_expand_mul, frobenius_def]
  have hF : ∀ n, coeff n F = coeff n (y ^ p) - π ^ (p - 1) * coeff n y := fun n => by
    rw [← hy, map_sub, coeff_C_mul]
  have hFm : ‖coeff m F‖ * r ^ m = ‖π‖ ^ (p - 1) * (‖coeff m y‖ * r ^ m) := by
    rw [hF, hcm m hm, zero_sub, norm_neg, norm_mul, norm_pow]
    ring
  have hπ1 : 0 ≤ ‖π‖ ^ (p - 1) := by positivity
  have hym : ‖π‖ < ‖coeff m y‖ * r ^ m := by
    by_contra hc
    rw [not_lt] at hc
    have : ‖coeff m F‖ * r ^ m ≤ ‖π‖ ^ p := by
      rw [hFm, ← pow_sub_one_mul hp0 ‖π‖]
      exact mul_le_mul_of_nonneg_left hc hπ1
    linarith
  -- the largest term `Y = |y_d| r^d` of `y` above the constant
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_order.1 hyt).2 _ ((norm_nonneg π).trans_lt hym))
  have hne : (Finset.Ico 1 (N + m + 1)).Nonempty := ⟨m, Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩
  obtain ⟨d, hd, hdmax⟩ := Finset.exists_max_image _ (fun n => ‖coeff n y‖ * r ^ n) hne
  have hd1 := (Finset.mem_Ico.1 hd).1
  have hdm : ‖coeff m y‖ * r ^ m ≤ ‖coeff d y‖ * r ^ d :=
    hdmax m (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
  have hY : ∀ n, n ≠ 0 → ‖coeff n y‖ * r ^ n ≤ ‖coeff d y‖ * r ^ d := fun n hn => by
    by_cases h : n < N + m + 1
    · exact hdmax n (Finset.mem_Ico.2 ⟨by omega, h⟩)
    · exact (hN n (by omega)).le.trans hdm
  have hπY : ‖π‖ < ‖coeff d y‖ * r ^ d := hym.trans_le hdm
  have hY0 : 0 < ‖coeff d y‖ * r ^ d := (norm_nonneg π).trans_lt hπY
  -- the coefficient at `T^(pd)`
  have hpd : p * d ≠ 0 := Nat.mul_ne_zero hp0 (by omega)
  have hA : ‖coeff d y ^ p‖ * r ^ (p * d) = (‖coeff d y‖ * r ^ d) ^ p := by
    rw [norm_pow, mul_pow, pow_mul']
  have hB : ‖π ^ (p - 1) * coeff (p * d) y‖ * r ^ (p * d) ≤
      ‖π‖ ^ (p - 1) * (‖coeff d y‖ * r ^ d) := by
    rw [norm_mul, norm_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hY _ hpd) hπ1
  have hlt2 : ‖π‖ ^ (p - 1) * (‖coeff d y‖ * r ^ d) < (‖coeff d y‖ * r ^ d) ^ p := by
    rw [← pow_sub_one_mul hp0 (‖coeff d y‖ * r ^ d)]
    exact mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ hπY (norm_nonneg _) (by have := hp.out.two_le; omega)) hY0
  have hult : ‖coeff d y ^ p‖ ≤ max ‖coeff (p * d) F‖ ‖π ^ (p - 1) * coeff (p * d) y‖ := by
    have e : coeff d y ^ p = coeff (p * d) F + π ^ (p - 1) * coeff (p * d) y := by
      rw [hF, hcd]
      ring
    rw [e]
    exact IsUltrametricDist.norm_add_le_max _ _
  have h3 := mul_le_mul_of_nonneg_right hult (pow_nonneg hr (p * d))
  rw [max_mul_of_nonneg _ _ (pow_nonneg hr _), hA] at h3
  have h4 : (‖coeff d y‖ * r ^ d) ^ p ≤ ‖coeff (p * d) F‖ * r ^ (p * d) := by
    rcases le_max_iff.1 h3 with h | h
    · exact h
    · exact absurd (h.trans hB) (not_le.2 hlt2)
  have h5 := hmax (p * d) hpd
  have h6 : ‖coeff m F‖ * r ^ m ≤ ‖π‖ ^ (p - 1) * (‖coeff d y‖ * r ^ d) := by
    rw [hFm]
    exact mul_le_mul_of_nonneg_left hdm hπ1
  linarith

/-- The splitting criterion for the Taylor expansion of `H` at `e₀`. -/
theorem artinSchreierSplitsOn_of_lt [IsAlgClosed P] (hr : 0 ≤ r) {π : P} (hπ : π ≠ 0)
    {H : P⟦X⟧} {e₀ : P}
    (hF : Tendsto (fun n => ‖coeff n (taylorExpansionAt e₀ H)‖ * r ^ n) atTop (𝓝 0))
    (hlt : ∀ n, n ≠ 0 → ‖coeff n (taylorExpansionAt e₀ H)‖ * r ^ n < ‖π‖ ^ p) :
    ArtinSchreierSplitsOn p π H e₀ r :=
  exists_pow_sub_C_mul_eq_of_lt hr hπ hF hlt

/-- The obstruction for the Taylor expansion of `H` at `e₀`. -/
theorem not_artinSchreierSplitsOn (hr : 0 ≤ r) {π : P} {H : P⟦X⟧} {e₀ : P} {m : ℕ}
    (hm : ¬ p ∣ m) (hlt : ‖π‖ ^ p < ‖coeff m (taylorExpansionAt e₀ H)‖ * r ^ m)
    (hmax : ∀ n, n ≠ 0 → ‖coeff n (taylorExpansionAt e₀ H)‖ * r ^ n ≤
      ‖coeff m (taylorExpansionAt e₀ H)‖ * r ^ m) :
    ¬ ArtinSchreierSplitsOn p π H e₀ r :=
  not_exists_pow_sub_C_mul_eq hr hm hlt hmax

end Splitting

end Singularity.LineFlows
