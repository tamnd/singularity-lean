/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Polydisc.SeparableZero
import Singularity.Flows.Proof.Polydisc.SmoothZeroFinite

/-!
# Finitely many zeros on a smaller closed polydisc

Part of item F23 of the plan for Statement F (issue #1434). Let `P` be spherically complete with
an absolute value onto `ℝ≥0`, and let `f` be an integral family of `j` series in `j` variables
whose Jacobian has constant absolute value `|J₀|`. For every `ρ < 1`, the zeros `z` of `f` with
`|z_i| ≤ ρ` form a finite set.

1. One truncation `g` of `f` serves every such zero: each zero `z` has a zero `a z` of `g` with a
   nonzero Jacobian determinant at distance less than `|J₀|`
   (`exists_smooth_zero_truncTotal_uniform`).
2. The polynomial system `g` has only finitely many such zeros (`finite_setOf_smoothZero`).
3. The map `z ↦ a z` is injective: two zeros of `f` with the same partner are closer than `|J₀|`,
   so they are equal (`eq_of_valueAt_eq_zero_of_lt`).

The bound `ρ < 1` cannot be dropped. In characteristic `p`, fix `0 < |π| < 1` and take
`f = π X + ∑_{n ≥ 1} c_n X^(p^n)` with `|c_n| = |π|^(1/(n+1))`. Then `f` is integral with constant
derivative `π`. Its Newton polygon has a vertex at each `(p^n, v(c_n))`, and every slope is
negative. So over an algebraically closed spherically complete field, `f` has infinitely many
zeros in the open unit disc, with absolute values tending to `1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

namespace Singularity.Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- **Finitely many zeros on a closed polydisc of radius `ρ < 1`.** Over a spherically complete
field with an absolute value onto `ℝ≥0`, an integral family of `j` series in `j` variables whose
Jacobian has constant absolute value has only finitely many zeros `z` with `|z_i| ≤ ρ` for every
`i`. -/
theorem finite_setOf_valueAt_eq_zero (hsc : IsSphericallyComplete w)
    (hsurj : Function.Surjective w) {f : Fin j → MvPowerSeries (Fin j) P}
    (hf : ∀ m, HasIntegralCoeffs w (f m)) (hJ : HasConstantNorm w (jacobian f))
    {ρ : ℝ≥0} (hρ : ρ < 1) :
    {z : Fin j → P | (∀ i, w (z i) ≤ ρ) ∧ ∀ m, valueAt w z (f m) = 0}.Finite := by
  classical
  obtain ⟨N, hN⟩ := exists_smooth_zero_truncTotal_uniform hsc hsurj hf hJ hρ
  set S := {z : Fin j → P | (∀ i, w (z i) ≤ ρ) ∧ ∀ m, valueAt w z (f m) = 0}
  let a : (Fin j → P) → (Fin j → P) := fun z =>
    if hz : z ∈ S then (hN z hz.1 hz.2).choose else z
  have ha : ∀ z (hz : z ∈ S), a z = (hN z hz.1 hz.2).choose := fun z hz => dite_eq_left hz
  have hopen : ∀ z ∈ S, InOpenUnitPolydisc w z := fun z hz i => (hz.1 i).trans_lt hρ
  refine Set.Finite.of_finite_image (f := a)
    ((finite_setOf_smoothZero fun m => truncTotal N (f m)).subset ?_) ?_
  · rintro _ ⟨z, hz, rfl⟩
    rw [ha z hz]
    exact ⟨(hN z hz.1 hz.2).choose_spec.1, (hN z hz.1 hz.2).choose_spec.2.1⟩
  · intro z hz z' hz' hzz
    have h1 := (hN z hz.1 hz.2).choose_spec.2.2
    have h2 := (hN z' hz'.1 hz'.2).choose_spec.2.2
    rw [ha z hz, ha z' hz'] at hzz
    refine eq_of_valueAt_eq_zero_of_lt hsc hf hJ (hopen z hz) (hopen z' hz') hz.2 hz'.2
      fun i => ?_
    rw [show z i - z' i = -((hN z hz.1 hz.2).choose i - z i) +
        ((hN z' hz'.1 hz'.2).choose i - z' i) by rw [hzz]; ring]
    exact (w.map_add _ _).trans_lt (max_lt (by rw [Valuation.map_neg]; exact h1 i) (h2 i))

end Singularity.Polydisc
