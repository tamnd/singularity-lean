/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.OrderPSlice

/-!
# Invariant series of an automorphism of order `p`

This file is step Q3 (first part) of Lemma Q of the plan for Statement F (issue #1434). Let `τ` be a unit polydisc automorphism over a spherically complete field `P` of characteristic `p`, with `τ^p = id`, let `D = (τ* - 1) / π` be its difference operator and let `h` be an integral slice, `D h = 1` and `h(0) = 0`. The rising factors `R_i = h (h + π) ⋯ (h + (i-1) π) / i!` satisfy `D R_(i+1) = τ* R_i` for `i + 1 < p`, and the operator `Π f = ∑_(i<p) (-1)^i R_i D^i f` sends integral series to integral series fixed by `τ`, with the same constant term. The inverse `(i ! : P)⁻¹` is used only for `i < p`, where `i !` is a unit of the prime field.

## Main definitions

* `Singularity.Polydisc.risingSlice`: the rising factor `R_i`.
* `Singularity.Polydisc.piOp`: the operator `Π`.

## Main results

* `Singularity.Polydisc.diffOp_risingSlice_succ`: `D R_(i+1) = τ* R_i` for `i + 1 < p`.
* `Singularity.Polydisc.diffOp_piOp`: `D (Π f) = 0` for integral `f`.
* `Singularity.Polydisc.HasIntegralCoeffs.piOp` and `Singularity.Polydisc.constantCoeff_piOp`: `Π f` is integral with constant term `f(0)`.

## Proof

Since `τ* h = h + π`, `τ* R_i = (h + π) ⋯ (h + i π) / i!`, and `R_(i+1)` and `τ* R_(i+1)` share the factors `h + k π` for `0 < k ≤ i`, so `τ* R_(i+1) - R_(i+1) = (i + 1) π τ* R_i / (i + 1) = π τ* R_i`. With the Leibniz rule `D (a b) = D a b + τ* a D b`, the sum `D (Π f)` telescopes to `± τ* R_(p-1) D^p f = 0`. The factors `1 / i!` lie in the prime field, so they have absolute value `1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- The rising factor `R_i = h (h + π) ⋯ (h + (i-1) π) / i!`. It is used only for `i < p` in
characteristic `p`, where `i !` is invertible. -/
def risingSlice (π : P) (h : MvPowerSeries (Fin j) P) (i : ℕ) : MvPowerSeries (Fin j) P :=
  C ((i.factorial : P)⁻¹) * ∏ k ∈ Finset.range i, (h + C π * (k : MvPowerSeries (Fin j) P))

variable (w) in
/-- The operator `Π f = ∑_(i<p) (-1)^i R_i D^i f`. -/
def piOp (τ : Fin j → MvPowerSeries (Fin j) P) (π : P) (h : MvPowerSeries (Fin j) P) (p : ℕ)
    (f : MvPowerSeries (Fin j) P) : MvPowerSeries (Fin j) P :=
  ∑ i ∈ Finset.range p, C ((-1 : P) ^ i) * risingSlice π h i * (diffOp w τ π)^[i] f

/-- In characteristic `p`, the inverse of a natural number has absolute value at most `1`. -/
theorem valuation_inv_natCast_le_one (p : ℕ) [Fact p.Prime] [CharP P p] (n : ℕ) :
    w ((n : P)⁻¹) ≤ 1 := by
  have h : ((n : P))⁻¹ = ZMod.castHom (dvd_refl p) P ((n : ZMod p)⁻¹) := by
    rw [map_inv₀, map_natCast]
  rw [h, ZMod.castHom_apply, ← ZMod.natCast_val]
  generalize ((n : ZMod p)⁻¹).val = m
  induction m with
  | zero => simp
  | succ m ih => simpa using (w.map_add _ _).trans (max_le ih (by simp))

/-- `R_0 = 1`. -/
@[simp]
theorem risingSlice_zero (π : P) (h : MvPowerSeries (Fin j) P) : risingSlice π h 0 = 1 := by
  simp [risingSlice]

/-- The rising factors of an integral series are integral. -/
theorem HasIntegralCoeffs.risingSlice (p : ℕ) [Fact p.Prime] [CharP P p] {π : P} (hπ : w π ≤ 1)
    {h : MvPowerSeries (Fin j) P} (hh : HasIntegralCoeffs w h) (i : ℕ) :
    HasIntegralCoeffs w (Polydisc.risingSlice π h i) :=
  (hasIntegralCoeffs_C (valuation_inv_natCast_le_one p _)).mul
    (HasIntegralCoeffs.prod _ fun k _ =>
      hh.add ((hasIntegralCoeffs_C hπ).mul (hasIntegralCoeffs_natCast k)))

/-- `R_(i+1)(0) = 0` when `h(0) = 0`. -/
theorem constantCoeff_risingSlice_succ {π : P} {h : MvPowerSeries (Fin j) P}
    (hh0 : constantCoeff h = 0) (i : ℕ) : constantCoeff (risingSlice π h (i + 1)) = 0 := by
  simp [risingSlice, Finset.prod_range_succ', hh0]

section Rising

variable {p : ℕ} [Fact p.Prime] [CharP P p] {τ : Fin j → MvPowerSeries (Fin j) P} {π : P}
  {h : MvPowerSeries (Fin j) P}

variable (hsc : IsSphericallyComplete w) (hτ : IsUnitPolydiscAutomorphism w τ) (hπ0 : π ≠ 0)
  (hπ : w π ≤ 1) (hh : HasIntegralCoeffs w h) (hDh : Polydisc.diffOp w τ π h = 1)
include hsc hτ hπ0 hπ hh hDh

/-- `τ* R_i = (h + π) ⋯ (h + i π) / i!`. -/
theorem comp_risingSlice (i : ℕ) :
    comp w τ (risingSlice π h i) = C ((i.factorial : P)⁻¹) *
      ∏ k ∈ Finset.range i, (h + C π * ((k + 1 : ℕ) : MvPowerSeries (Fin j) P)) := by
  have hF : ∀ k ∈ Finset.range i,
      HasIntegralCoeffs w (h + C π * (k : MvPowerSeries (Fin j) P)) := fun k _ =>
    hh.add ((hasIntegralCoeffs_C hπ).mul (hasIntegralCoeffs_natCast k))
  rw [risingSlice, comp_C_mul hsc hτ.1 hτ.2.1 (HasIntegralCoeffs.prod _ hF).isUnitBounded,
    comp_prod hsc hτ.1 hτ.2.1 _ hF]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  have hk : HasIntegralCoeffs w (C π * (k : MvPowerSeries (Fin j) P)) :=
    (hasIntegralCoeffs_C hπ).mul (hasIntegralCoeffs_natCast k)
  rw [comp_add hsc hτ.1 hτ.2.1 hh.isUnitBounded hk.isUnitBounded,
    ← map_natCast (C (σ := Fin j) (R := P)) k, ← map_mul, comp_C hsc hτ.1 hτ.2.1,
    comp_eq_add_diffOp hπ0, hDh, map_mul, map_natCast]
  push_cast
  ring

omit [Fact p.Prime] in
/-- `D R_(i+1) = τ* R_i` for `i + 1 < p`. -/
theorem diffOp_risingSlice_succ {i : ℕ} (hi : i + 1 < p) :
    diffOp w τ π (risingSlice π h (i + 1)) = comp w τ (risingSlice π h i) := by
  have hne : ((i + 1 : ℕ) : P) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff P p]
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) hi
  have key : ((i + 1).factorial : P)⁻¹ * ((i + 1 : ℕ) : P) = (i.factorial : P)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm ((i + 1 : ℕ) : P)⁻¹, mul_assoc,
      inv_mul_cancel₀ hne, mul_one]
  have hππ : C π⁻¹ * C π = (1 : MvPowerSeries (Fin j) P) := by
    rw [← map_mul, inv_mul_cancel₀ hπ0, map_one]
  rw [diffOp, comp_risingSlice hsc hτ hπ0 hπ hh hDh, comp_risingSlice hsc hτ hπ0 hπ hh hDh,
    risingSlice,
    Finset.prod_range_succ (fun k => h + C π * ((k + 1 : ℕ) : MvPowerSeries (Fin j) P)),
    Finset.prod_range_succ' (fun k => h + C π * (k : MvPowerSeries (Fin j) P)), ← key, map_mul,
    ← map_natCast (C (σ := Fin j) (R := P)) (i + 1)]
  simp only [Nat.cast_zero, mul_zero, add_zero]
  linear_combination (C ((i + 1).factorial : P)⁻¹ * C ((i + 1 : ℕ) : P) *
    ∏ k ∈ Finset.range i, (h + C π * ((k + 1 : ℕ) : MvPowerSeries (Fin j) P))) * hππ

omit hπ hh hDh in
/-- The Leibniz rule in the form `D (a b) = D a b + τ* a D b`. -/
theorem diffOp_mul_comp {f g : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f)
    (hg : IsUnitBounded w g) :
    diffOp w τ π (f * g) = diffOp w τ π f * g + comp w τ f * diffOp w τ π g := by
  rw [diffOp_mul hsc hτ hπ0 hf hg, comp_eq_add_diffOp hπ0 f]
  ring

/-- The partial sums of `D (Π f)` telescope. -/
theorem diffOp_sum_piTerm (hdisp : displacementNorm w τ ≤ w π) {f : MvPowerSeries (Fin j) P}
    (hf : HasIntegralCoeffs w f) {n : ℕ} (hn : n < p) :
    diffOp w τ π (∑ i ∈ Finset.range (n + 1),
      C ((-1 : P) ^ i) * risingSlice π h i * (diffOp w τ π)^[i] f) =
      C ((-1 : P) ^ n) * (comp w τ (risingSlice π h n) * (diffOp w τ π)^[n + 1] f) := by
  have hT : ∀ i, HasIntegralCoeffs w
      (C ((-1 : P) ^ i) * risingSlice π h i * (diffOp w τ π)^[i] f) := fun i =>
    ((hasIntegralCoeffs_C (by simp)).mul (hh.risingSlice p hπ i)).mul
      (hf.diffOp_iterate hsc hτ hπ0 hdisp i)
  have hD : ∀ i, diffOp w τ π (C ((-1 : P) ^ i) * risingSlice π h i * (diffOp w τ π)^[i] f) =
      C ((-1 : P) ^ i) * (diffOp w τ π (risingSlice π h i) * (diffOp w τ π)^[i] f +
        comp w τ (risingSlice π h i) * (diffOp w τ π)^[i + 1] f) := fun i => by
    rw [mul_assoc, diffOp_C_mul hsc hτ ((hh.risingSlice p hπ i).mul
        (hf.diffOp_iterate hsc hτ hπ0 hdisp i)).isUnitBounded,
      diffOp_mul_comp hsc hτ hπ0 (hh.risingSlice p hπ i).isUnitBounded
        (hf.diffOp_iterate hsc hτ hπ0 hdisp i).isUnitBounded, Function.iterate_succ_apply']
  induction n with
  | zero =>
    rw [Finset.sum_range_one, hD, risingSlice_zero, diffOp, comp_one, sub_self, mul_zero,
      zero_mul, zero_add]
  | succ n ih =>
    have hS : HasIntegralCoeffs w (∑ i ∈ Finset.range (n + 1),
        C ((-1 : P) ^ i) * risingSlice π h i * (diffOp w τ π)^[i] f) :=
      Finset.sum_induction _ (HasIntegralCoeffs w) (fun _ _ ha hb => ha.add hb)
        (fun u => by simp) fun i _ => hT i
    rw [Finset.sum_range_succ, diffOp_add hsc hτ hS.isUnitBounded (hT _).isUnitBounded,
      ih (by omega), hD, diffOp_risingSlice_succ hsc hτ hπ0 hπ hh hDh hn, pow_succ, map_mul,
      map_neg, map_one]
    ring

/-- **Invariance.** If `τ^p = id`, then `D (Π f) = 0` for integral `f`, so `τ* (Π f) = Π f`. -/
theorem diffOp_piOp (hdisp : displacementNorm w τ ≤ w π)
    (hp : (compFamily w τ)^[p] (fun m => X m) = fun m => X m) {f : MvPowerSeries (Fin j) P}
    (hf : HasIntegralCoeffs w f) : diffOp w τ π (piOp w τ π h p f) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := (Fact.out : p.Prime).pos; omega⟩
  have hD := diffOp_iterate_eq_zero hsc hτ hp π hf.isUnitBounded
  rw [hn] at hD
  rw [piOp, hn, diffOp_sum_piTerm hsc hτ hπ0 hπ hh hDh hdisp hf (by omega), hD, mul_zero,
    mul_zero]

omit hDh in
/-- `Π f` is integral for integral `f`. -/
theorem HasIntegralCoeffs.piOp (hdisp : displacementNorm w τ ≤ w π) {f : MvPowerSeries (Fin j) P}
    (hf : HasIntegralCoeffs w f) : HasIntegralCoeffs w (Polydisc.piOp w τ π h p f) :=
  Finset.sum_induction _ (HasIntegralCoeffs w) (fun _ _ ha hb => ha.add hb) (fun u => by simp)
    fun i _ => ((hasIntegralCoeffs_C (by simp)).mul (hh.risingSlice p hπ i)).mul
      (hf.diffOp_iterate hsc hτ hπ0 hdisp i)

end Rising

/-- `(Π f)(0) = f(0)` when `h(0) = 0`. -/
theorem constantCoeff_piOp {p : ℕ} [Fact p.Prime] {τ : Fin j → MvPowerSeries (Fin j) P} {π : P}
    {h : MvPowerSeries (Fin j) P} (hh0 : constantCoeff h = 0) (f : MvPowerSeries (Fin j) P) :
    constantCoeff (piOp w τ π h p f) = constantCoeff f := by
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := (Fact.out : p.Prime).pos; omega⟩
  rw [piOp, hn, Finset.sum_range_succ', map_add, map_sum]
  simp [constantCoeff_risingSlice_succ hh0]

end Polydisc

end Singularity
