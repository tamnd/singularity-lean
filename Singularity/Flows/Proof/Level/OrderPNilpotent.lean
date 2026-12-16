/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.OrderPOperator

/-!
# The difference operator of an automorphism of order `p` is nilpotent

This file is step Q1 (second part) of Lemma Q of the plan for Statement F (issue #1434). Let `τ` be a unit polydisc automorphism over a spherically complete field `P` of characteristic `p`, with `τ^p = id`. The difference operator `D f = (f ∘ τ - f) / π` satisfies a twisted Leibniz rule, and its `p`-th power vanishes on bounded series. The file also collects facts on integral series used in step Q2.

## Main results

* `Singularity.Polydisc.diffOp_mul`: the twisted Leibniz rule `D(fg) = D f g + f D g + π D f D g`.
* `Singularity.Polydisc.diffOp_iterate_eq_zero`: if `τ^p = id`, then `D^p f = 0` for bounded `f`.
* `Singularity.Polydisc.HasIntegralCoeffs.inv`: an integral series whose constant term has absolute value `1` has an integral inverse.

## Proof

The Leibniz rule: `f ∘ τ = f + π D f`, and composition is multiplicative.

The `p`-th power: composition with `τ` is a linear endomorphism `T` of the bounded series, and its `p`-th power is composition with the `p`-th iterate of `τ` (associativity of composition), which is the identity. In characteristic `p`, `(T - 1)^p = T^p - 1 = 0`, and `D = π⁻¹ (T - 1)`.

The inverse: the coefficients of an integral series lie in the valuation ring, where a series whose constant term is a unit is a unit.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- An integral series whose constant term has absolute value `1` has an integral inverse. -/
theorem HasIntegralCoeffs.inv {σ : Type*} {f : MvPowerSeries σ P} (hf : HasIntegralCoeffs w f)
    (h0 : w (constantCoeff f) = 1) : HasIntegralCoeffs w f⁻¹ := by
  let F : MvPowerSeries σ w.integer := fun u => ⟨coeff u f, hf u⟩
  have hF : MvPowerSeries.map w.integer.subtype F = f := by
    ext u
    rfl
  have hu : IsUnit (constantCoeff F) :=
    (Valuation.integer.integers w).isUnit_iff_valuation_eq_one.2 h0
  obtain ⟨G, hG⟩ := (MvPowerSeries.isUnit_iff_constantCoeff.2 hu).exists_right_inv
  have hf0 : constantCoeff f ≠ 0 := fun h => by simp [h] at h0
  have hinv : f⁻¹ = MvPowerSeries.map w.integer.subtype G :=
    (MvPowerSeries.inv_eq_iff_mul_eq_one hf0).2 (by rw [← hF, ← map_mul, mul_comm, hG, map_one])
  intro u
  rw [hinv, MvPowerSeries.coeff_map]
  exact (coeff u G).2

/-- A sum of integral series is integral. -/
theorem HasIntegralCoeffs.add {σ : Type*} {f g : MvPowerSeries σ P} (hf : HasIntegralCoeffs w f)
    (hg : HasIntegralCoeffs w g) : HasIntegralCoeffs w (f + g) := fun u => by
  simpa using (w.map_add _ _).trans (max_le (hf u) (hg u))

/-- A difference of integral series is integral. -/
theorem HasIntegralCoeffs.sub {σ : Type*} {f g : MvPowerSeries σ P} (hf : HasIntegralCoeffs w f)
    (hg : HasIntegralCoeffs w g) : HasIntegralCoeffs w (f - g) := fun u => by
  simpa using (w.map_sub _ _).trans (max_le (hf u) (hg u))

/-- A constant of absolute value at most `1` is integral. -/
theorem hasIntegralCoeffs_C {σ : Type*} {c : P} (hc : w c ≤ 1) :
    HasIntegralCoeffs w (C c : MvPowerSeries σ P) := fun u => by
  classical
  rw [coeff_C]
  split_ifs <;> simp [hc]

/-- The natural numbers are integral. -/
theorem hasIntegralCoeffs_natCast {σ : Type*} (n : ℕ) :
    HasIntegralCoeffs w (n : MvPowerSeries σ P) := by
  rw [← map_natCast (C (σ := σ) (R := P))]
  refine hasIntegralCoeffs_C ?_
  induction n with
  | zero => simp
  | succ n ih => simpa using (w.map_add _ _).trans (max_le ih (by simp))

/-- The coefficient of a product at a degree one monomial. -/
theorem coeff_single_one_mul {σ : Type*} (m : σ) (f g : MvPowerSeries σ P) :
    coeff (Finsupp.single m 1) (f * g) =
      coeff (Finsupp.single m 1) f * constantCoeff g +
        constantCoeff f * coeff (Finsupp.single m 1) g := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ, add_comm]

section DiffOp

variable {τ : Fin j → MvPowerSeries (Fin j) P} {π : P}

/-- **The twisted Leibniz rule.** `D(fg) = D f g + f D g + π D f D g` for bounded `f` and `g`. -/
theorem diffOp_mul (hsc : IsSphericallyComplete w) (hτ : IsUnitPolydiscAutomorphism w τ)
    (hπ : π ≠ 0) {f g : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f)
    (hg : IsUnitBounded w g) :
    diffOp w τ π (f * g) =
      diffOp w τ π f * g + f * diffOp w τ π g + C π * diffOp w τ π f * diffOp w τ π g := by
  have key : C π * diffOp w τ π (f * g) =
      C π * (diffOp w τ π f * g + f * diffOp w τ π g +
        C π * diffOp w τ π f * diffOp w τ π g) := by
    rw [C_mul_diffOp hπ, comp_mul hsc hτ.1 hτ.2.1 hf hg, comp_eq_add_diffOp hπ f,
      comp_eq_add_diffOp hπ g]
    ring
  have h := congrArg (C π⁻¹ * ·) key
  simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hπ, map_one, one_mul] using h

/-- The iterates of composition with a unit polydisc automorphism `τ` are compositions with the
iterates of `τ`, which are again unit polydisc automorphisms. -/
theorem comp_iterate (hsc : IsSphericallyComplete w) (hτ : IsUnitPolydiscAutomorphism w τ)
    (k : ℕ) : IsUnitPolydiscAutomorphism w ((compFamily w τ)^[k] fun m => X m) ∧
      ∀ f, IsUnitBounded w f → (comp w τ)^[k] f = comp w ((compFamily w τ)^[k] fun m => X m) f := by
  induction k with
  | zero => exact ⟨isUnitPolydiscAutomorphism_X w, fun f _ => (comp_X f).symm⟩
  | succ k ih =>
    refine ⟨?_, fun f hf => ?_⟩
    · rw [Function.iterate_succ_apply']
      exact hτ.compFamily hsc ih.1
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.2 f hf,
        comp_compFamily hsc hτ.1 hτ.2.1 ih.1.1 ih.1.2.1 hf]

/-- **The `p`-th power.** If `τ^p = id`, then `D^p f = 0` for every bounded `f`. -/
theorem diffOp_iterate_eq_zero {p : ℕ} [Fact p.Prime] [CharP P p] (hsc : IsSphericallyComplete w)
    (hτ : IsUnitPolydiscAutomorphism w τ)
    (hp : (compFamily w τ)^[p] (fun m => X m) = fun m => X m) (π : P)
    {f : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f) : (diffOp w τ π)^[p] f = 0 := by
  set T := compLin w hsc hτ.1 hτ.2.1
  have hT : ∀ (k : ℕ) (g : boundedSubmodule w j),
      ((T ^ k) g : MvPowerSeries (Fin j) P) = (comp w τ)^[k] g := fun k g => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply', ← ih]; rfl
  have hTp : T ^ p = 1 := LinearMap.ext fun g => Subtype.ext (by
    rw [hT, (comp_iterate hsc hτ p).2 g g.2, hp, comp_X]
    rfl)
  have hsub : (T - 1) ^ p = 0 := by
    have h := congrArg (Polynomial.aeval T)
      (sub_pow_char (p := p) (x := (Polynomial.X : Polynomial P)) (y := 1))
    simpa [hTp] using h
  set D : Module.End P (boundedSubmodule w j) := π⁻¹ • (T - 1)
  have hD : ∀ (k : ℕ) (g : boundedSubmodule w j),
      ((D ^ k) g : MvPowerSeries (Fin j) P) = (diffOp w τ π)^[k] g := fun k g => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply', ← ih]
      change π⁻¹ • (comp w τ _ - _) = _
      rw [smul_eq_C_mul]
      rfl
  have hDp : D ^ p = 0 := by rw [smul_pow, hsub, smul_zero]
  have := hD p ⟨f, hf⟩
  rw [hDp] at this
  exact this.symm

end DiffOp

end Polydisc

end Singularity
