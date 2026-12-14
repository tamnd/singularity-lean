/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Expand
import Singularity.Charts.Proof.TwistBounds

/-!
# Pure terms of non-`p`-power degree through a strict axis

Item P3 of Lemma AB (Statement C, issue #1435), the input (Add-T) of the column law on the
non-tight block. Lemma B (`TwistBounds`) makes the pure term `D_{nε_a}(h)` of a strict axis `a`
strict when `n` is a unit of `κ`. In characteristic `p` this misses `n = 2p`, say. The Lucas form
covers every `n ≥ 1` that is not a power of `p`: with `q = p^j` at the lowest non-zero base `p`
digit of `n`, `C(n, q)` is that digit mod `p`, a unit, and `1 ≤ n - q`. So
`D_{qε_a} D_{(n-q)ε_a} = C(n, q) D_{nε_a}` reduces the pure term at `n` to a strict term at `q`
applied to a pure term at `n - q ≥ 1`. The pure terms at `n = p^j` are the additive part, the
entries of the column, and are not claimed strict.

The pure-term bound is asked only for degrees `n ≥ 1`. The quantitative form carries a gap
`θ`; with radii enlarged by a margin `1 + η` it needs `θ (1 + η)^(D + 1) < 1`, which stays an
explicit hypothesis.

## Main results

* `Charts.cast_choose_pow_mul`: `C(p^j m, p^j) = m` in characteristic `p`.
* `Charts.FormalAction.coeff_single_lt_of_strictAxis_hasse`: the strict form.
* `Charts.FormalAction.coeff_single_le_of_strictAxis_hasse`: the form with a gap `θ`.
* `Charts.FormalAction.coeff_single_lt_of_margin`: the form with a margin `1 + η`.
-/

open NNReal

universe u

namespace Singularity.Charts

/-- Lucas at the lowest digit: `C(p^j m, p^j) = m` in characteristic `p`. -/
theorem cast_choose_pow_mul (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
    (j m : ℕ) : (((p ^ j * m).choose (p ^ j) : ℕ) : R) = m := by
  have hq : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
  rw [← Polynomial.coeff_X_add_one_pow R, pow_mul, add_pow_char_pow, one_pow]
  have h : ((Polynomial.X : Polynomial R) ^ p ^ j + 1) ^ m =
      Polynomial.expand R (p ^ j) ((Polynomial.X + 1) ^ m) := by
    simp [Polynomial.expand_X]
  rw [h, Polynomial.coeff_expand hq]
  simp [Nat.div_self hq, Polynomial.coeff_X_add_one_pow]

/-- An `n ≥ 1` that is not a power of `p` has a split `n = q + (n - q)` with `1 ≤ q < n` and
`C(n, q)` non-zero in characteristic `p`: take `q = p^j` at the lowest non-zero digit. -/
theorem exists_choose_ne_zero (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
    {n : ℕ} (hn : 1 ≤ n) (hnp : ∀ j, n ≠ p ^ j) :
    ∃ q, 1 ≤ q ∧ q < n ∧ ((n.choose q : ℕ) : R) ≠ 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨j, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) p hp.ne_one
  have hm1 : m ≠ 1 := fun h => hnp j (by rw [h, mul_one])
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero p)
  refine ⟨p ^ j, Nat.succ_le_of_lt (pow_pos hp.pos j),
    lt_mul_of_one_lt_right (pow_pos hp.pos j) (by omega), ?_⟩
  rw [cast_choose_pow_mul p j m]
  exact fun h => hm ((CharP.cast_eq_zero_iff R p m).1 h)

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

namespace FormalAction

variable {L : IntermediateField k (HahnSeries ℝ κ)} {m : ℕ} (Θ : FormalAction L m)

/-- The pure term `D_{nε_a}(h)` has the absolute value of `D_{qε_a}(D_{(n-q)ε_a}(h))` when
`D_{qε_a} D_{(n-q)ε_a} = C(n, q) D_{nε_a}` and `C(n, q)` is non-zero in `κ`. -/
theorem absVal_coeff_single_eq_of_hasse {a : Fin m}
    (hhasse : ∀ (f : L) (q n : ℕ), q ≤ n →
      MvPowerSeries.coeff (Finsupp.single a q)
          (Θ.toAlgHom (MvPowerSeries.coeff (Finsupp.single a (n - q)) (Θ.toAlgHom f))) =
        n.choose q • MvPowerSeries.coeff (Finsupp.single a n) (Θ.toAlgHom f))
    (h : L) {q n : ℕ} (hq : q ≤ n) (hc : ((n.choose q : ℕ) : κ) ≠ 0) :
    absVal ((MvPowerSeries.coeff (Finsupp.single a n) (Θ.toAlgHom h) : L) : HahnSeries ℝ κ) =
      absVal ((MvPowerSeries.coeff (Finsupp.single a q) (Θ.toAlgHom
        (MvPowerSeries.coeff (Finsupp.single a (n - q)) (Θ.toAlgHom h))) : L) :
          HahnSeries ℝ κ) := by
  rw [hhasse h q n hq, nsmul_eq_mul]
  push_cast
  rw [map_mul, ← map_natCast (HahnSeries.C (Γ := ℝ) (R := κ)) (n.choose q), absVal_C hc, one_mul]

/-- **(Add-T), strict form.** If axis `a` is strict at `ρ`, the pure terms compose by
`D_{qε_a} D_{(n-q)ε_a} = C(n, q) D_{nε_a}` and the pure terms of `Θ(h)` of degree `n ≥ 1` along `a`
are at most `B > 0`, then `D_{nε_a}(h) ρ_a^n < B` for every `n ≥ 1` that is not a power of `p`. -/
theorem coeff_single_lt_of_strictAxis_hasse (p : ℕ) [Fact p.Prime] [CharP κ p]
    {ρ : Fin m → ℝ≥0} {a : Fin m}
    (hstrict : ∀ f : L, f ≠ 0 → ∀ n : ℕ, 1 ≤ n →
      absVal ((MvPowerSeries.coeff (Finsupp.single a n) (Θ.toAlgHom f) : L) : HahnSeries ℝ κ) *
        ρ a ^ n < absVal (f : HahnSeries ℝ κ))
    (hhasse : ∀ (f : L) (q n : ℕ), q ≤ n →
      MvPowerSeries.coeff (Finsupp.single a q)
          (Θ.toAlgHom (MvPowerSeries.coeff (Finsupp.single a (n - q)) (Θ.toAlgHom f))) =
        n.choose q • MvPowerSeries.coeff (Finsupp.single a n) (Θ.toAlgHom f))
    {h : L} {B : ℝ≥0} (hB : 0 < B)
    (hpure : ∀ n : ℕ, 1 ≤ n →
      absVal ((MvPowerSeries.coeff (Finsupp.single a n) (Θ.toAlgHom h) : L) : HahnSeries ℝ κ) *
        ρ a ^ n ≤ B)
    {n : ℕ} (hn : 1 ≤ n) (hnp : ∀ j, n ≠ p ^ j) :
    absVal ((MvPowerSeries.coeff (Finsupp.single a n) (Θ.toAlgHom h) : L) : HahnSeries ℝ κ) *
      ρ a ^ n < B := by
  obtain ⟨q, hq1, hqn, hc⟩ := exists_choose_ne_zero (R := κ) p hn hnp
  set u : L := MvPowerSeries.coeff (Finsupp.single a (n - q)) (Θ.toAlgHom h) with hu
  rw [Θ.absVal_coeff_single_eq_of_hasse hhasse h hqn.le hc, ← hu,
    show ρ a ^ n = ρ a ^ q * ρ a ^ (n - q) by rw [← pow_add, Nat.add_sub_cancel' hqn.le],
    ← mul_assoc]
  by_cases hu0 : u = 0
  · rw [hu0, absVal_coeff_zero, zero_mul, zero_mul]
    exact hB
  by_cases hρ : ρ a ^ (n - q) = 0
  · rw [hρ, mul_zero]
    exact hB
  calc absVal ((MvPowerSeries.coeff (Finsupp.single a q) (Θ.toAlgHom u) : L) :
          HahnSeries ℝ κ) * ρ a ^ q * ρ a ^ (n - q)
      < absVal (u : HahnSeries ℝ κ) * ρ a ^ (n - q) :=
        mul_lt_mul_of_pos_right (hstrict u hu0 q hq1) (pos_iff_ne_zero.2 hρ)
    _ ≤ B := hpure (n - q) (by omega)

/-- **(Add-T), with a gap.** If the pure terms of axis `a` are at most `θ` times the absolute value,
the pure terms compose by `D_{qε_a} D_{(n-q)ε_a} = C(n, q) D_{nε_a}` and the pure terms of `Θ(h)`
of degree `n ≥ 1` along `a` are at most `B`, then `D_{nε_a}(h) ρ_a^n ≤ θ B` for every `n ≥ 1` that
is not a power of `p`. -/
theorem coeff_single_le_of_strictAxis_hasse (p : ℕ) [Fact p.Prime] [CharP κ p]
    {ρ : Fin m → ℝ≥0} {a : Fin m} {θ : ℝ≥0}
    (hstrict : ∀ (f : L) (n : ℕ), 1 ≤ n →
      absVal ((MvPowerSeries.coeff (Finsupp.single a n) (Θ.toAlgHom f) : L) : HahnSeries ℝ κ) *
        ρ a ^ n ≤ θ * absVal (f : HahnSeries ℝ κ))
    (hhasse : ∀ (f : L) (q n : ℕ), q ≤ n →
      MvPowerSeries.coeff (Finsupp.single a q)
          (Θ.toAlgHom (MvPowerSeries.coeff (Finsupp.single a (n - q)) (Θ.toAlgHom f))) =
        n.choose q • MvPowerSeries.coeff (Finsupp.single a n) (Θ.toAlgHom f))
    {h : L} {B : ℝ≥0}
    (hpure : ∀ n : ℕ, 1 ≤ n →
      absVal ((MvPowerSeries.coeff (Finsupp.single a n) (Θ.toAlgHom h) : L) : HahnSeries ℝ κ) *
        ρ a ^ n ≤ B)
    {n : ℕ} (hn : 1 ≤ n) (hnp : ∀ j, n ≠ p ^ j) :
    absVal ((MvPowerSeries.coeff (Finsupp.single a n) (Θ.toAlgHom h) : L) : HahnSeries ℝ κ) *
      ρ a ^ n ≤ θ * B := by
  obtain ⟨q, hq1, hqn, hc⟩ := exists_choose_ne_zero (R := κ) p hn hnp
  set u : L := MvPowerSeries.coeff (Finsupp.single a (n - q)) (Θ.toAlgHom h) with hu
  rw [Θ.absVal_coeff_single_eq_of_hasse hhasse h hqn.le hc, ← hu,
    show ρ a ^ n = ρ a ^ q * ρ a ^ (n - q) by rw [← pow_add, Nat.add_sub_cancel' hqn.le],
    ← mul_assoc]
  calc absVal ((MvPowerSeries.coeff (Finsupp.single a q) (Θ.toAlgHom u) : L) :
          HahnSeries ℝ κ) * ρ a ^ q * ρ a ^ (n - q)
      ≤ θ * absVal (u : HahnSeries ℝ κ) * ρ a ^ (n - q) :=
        mul_le_mul_of_nonneg_right (hstrict u q hq1) (by positivity)
    _ = θ * (absVal (u : HahnSeries ℝ κ) * ρ a ^ (n - q)) := mul_assoc _ _ _
    _ ≤ θ * B := mul_le_mul_of_nonneg_left (hpure (n - q) (by omega)) (by positivity)

/-- **(Add-T), with a margin.** If the pure terms of `Θ(h)` of degree `n ≥ 1` are bounded by `B`
only up to the margin `(1 + η)^(D + 1)`, the gap `θ` of axis `a` still makes the pure terms of
non-`p`-power degree strictly below `B`, provided `θ (1 + η)^(D + 1) < 1`. The order of the
choices, `η` after `θ`, is left to the caller. -/
theorem coeff_single_lt_of_margin (p : ℕ) [Fact p.Prime] [CharP κ p]
    {ρ : Fin m → ℝ≥0} {a : Fin m} {θ η : ℝ≥0} {D : ℕ} (hθη : θ * (1 + η) ^ (D + 1) < 1)
    (hstrict : ∀ (f : L) (n : ℕ), 1 ≤ n →
      absVal ((MvPowerSeries.coeff (Finsupp.single a n) (Θ.toAlgHom f) : L) : HahnSeries ℝ κ) *
        ρ a ^ n ≤ θ * absVal (f : HahnSeries ℝ κ))
    (hhasse : ∀ (f : L) (q n : ℕ), q ≤ n →
      MvPowerSeries.coeff (Finsupp.single a q)
          (Θ.toAlgHom (MvPowerSeries.coeff (Finsupp.single a (n - q)) (Θ.toAlgHom f))) =
        n.choose q • MvPowerSeries.coeff (Finsupp.single a n) (Θ.toAlgHom f))
    {h : L} {B : ℝ≥0} (hB : 0 < B)
    (hpure : ∀ n : ℕ, 1 ≤ n →
      absVal ((MvPowerSeries.coeff (Finsupp.single a n) (Θ.toAlgHom h) : L) : HahnSeries ℝ κ) *
        ρ a ^ n ≤ B * (1 + η) ^ (D + 1))
    {n : ℕ} (hn : 1 ≤ n) (hnp : ∀ j, n ≠ p ^ j) :
    absVal ((MvPowerSeries.coeff (Finsupp.single a n) (Θ.toAlgHom h) : L) : HahnSeries ℝ κ) *
      ρ a ^ n < B :=
  calc _ ≤ θ * (B * (1 + η) ^ (D + 1)) :=
        Θ.coeff_single_le_of_strictAxis_hasse p hstrict hhasse hpure hn hnp
    _ = B * (θ * (1 + η) ^ (D + 1)) := by ring
    _ < B * 1 := mul_lt_mul_of_pos_left hθη hB
    _ = B := mul_one B

end FormalAction

end Singularity.Charts
