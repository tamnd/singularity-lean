/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeGaussValue

/-!
# The value of the Gauss extension is continuous in the radii

Let `A` be a link frame, `C` a cube frame of `A` for a finite set `S` of variables and `w` a valuative point of the link of `A`. For a rational function `f` on `X × 𝔸^S`, this file shows that the value `|f|_{γ(w, ρ)}` at the Gauss extension is a continuous function of the log radii `ρ` on the box `-N_v ≤ ρ_v < 0`. This is Lemma 7.10 of Volume 10 for single rational functions, used in Theorem 7.12 of Statement P (item PC.9).

## The proof

Write `f = P(t) / Q(t)` for polynomials `P` and `Q` over `K`. The value of `P(t)` at `γ(w, ρ)` is `max_d |c_d|_w e^(d · ρ)` over the coefficients `c_d` of `P`, a finite maximum of continuous functions of `ρ`, and likewise for `Q`. If `Q(t) = 0` then `f = 0`; otherwise the value of `Q(t)` is positive and `|f| = |P(t)| / |Q(t)|` is a quotient of continuous functions.

## Main definitions

* `Singularity.supExp`: the function `ρ ↦ max_d c_d e^(d · ρ)` for finitely many exponents `d`.
* `LinkFrame.CubeFrame.gaussValue`: the value `|f|_{γ(w, ρ)}` as a function of `ρ`, and `0` off the box.

## Main results

* `LinkFrame.CubeFrame.functionFieldValuation_gaussExtOf_eval₂`: the value of a polynomial in the coordinates.
* `LinkFrame.CubeFrame.continuousOn_gaussValue`: the value is continuous on the box.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

open scoped NNReal

universe u

namespace Singularity

/-- The function `ρ ↦ max_d c_d e^(d · ρ)` for the exponents `d` in a finite set `s`. -/
noncomputable def supExp {S : Finset Patching.Var} (s : Finset (S →₀ ℕ)) (c : (S →₀ ℕ) → ℝ≥0)
    (ρ : Patching.Var → ℝ) : ℝ≥0 :=
  s.sup fun d => c d * Real.toNNReal (Real.exp (∑ v, (d v : ℝ) * ρ v))

/-- `ρ ↦ max_d c_d e^(d · ρ)` is continuous. -/
theorem continuous_supExp {S : Finset Patching.Var} (s : Finset (S →₀ ℕ))
    (c : (S →₀ ℕ) → ℝ≥0) : Continuous (supExp s c) := by
  show Continuous fun ρ : Patching.Var → ℝ =>
    s.sup fun d => c d * Real.toNNReal (Real.exp (∑ v, (d v : ℝ) * ρ v))
  exact Continuous.finset_sup_apply fun d _ => continuous_const.mul (continuous_real_toNNReal.comp
    (Real.continuous_exp.comp (continuous_finsetSum _ fun v _ =>
      continuous_const.mul (continuous_apply _))))

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var}

variable (C : A.CubeFrame S) {w : A.Link} (hw : w.toBethPoint.IsValuative)

/-- The value of a polynomial in the coordinates at the Gauss extension `ζ = γ(w, ρ)`: `|∑_d ι(c_d) t^d|_ζ = max_d |c_d|_w e^(d · ρ)`. -/
theorem functionFieldValuation_gaussExtOf_eval₂ {ρ : Patching.Var → ℝ} (hρ : ρ ∈ cubeBox S)
    (P : MvPolynomial S A.X.functionField) :
    (C.gaussExtOf w ρ hρ).toBethPoint.functionFieldValuation (C.isValuative_gaussExtOf hw ρ hρ)
      (MvPolynomial.eval₂ C.ι C.coordFn P) =
        supExp P.support (fun d => w.toBethPoint.functionFieldValuation hw (P.coeff d)) ρ := by
  have h := C.functionFieldValuation_gaussExtOf_sum_of_injOn hw hρ P.support
    (fun d v => (d v : ℤ)) (fun d _ d' _ h => Finsupp.ext fun v =>
      Nat.cast_injective (R := ℤ) (congrFun h v)) P.coeff
  simp only [zpow_natCast, Int.cast_natCast] at h
  rw [eval₂_eq_sum, h, supExp]

open scoped Classical in
/-- The value `|f|_{γ(w, ρ)}` of a rational function `f` at the Gauss extension, as a function of the log radii `ρ`, and `0` off the box. -/
noncomputable def gaussValue (f : C.frame.X.functionField) (ρ : Patching.Var → ℝ) : ℝ :=
  if hρ : ρ ∈ cubeBox S then
    ((C.gaussExtOf w ρ hρ).toBethPoint.functionFieldValuation (C.isValuative_gaussExtOf hw ρ hρ) f :
      ℝ)
  else 0

/-- On the box, `gaussValue` is the value at the Gauss extension. -/
theorem gaussValue_of_mem (f : C.frame.X.functionField) {ρ : Patching.Var → ℝ}
    (hρ : ρ ∈ cubeBox S) : C.gaussValue hw f ρ =
      ((C.gaussExtOf w ρ hρ).toBethPoint.functionFieldValuation (C.isValuative_gaussExtOf hw ρ hρ)
        f : ℝ) :=
  dite_eq_left hρ

/-- Lemma 7.10 for a rational function: `ρ ↦ |f|_{γ(w, ρ)}` is continuous on the box. -/
theorem continuousOn_gaussValue (f : C.frame.X.functionField) :
    ContinuousOn (C.gaussValue hw f) (cubeBox S) := by
  obtain ⟨P, Q, rfl⟩ := C.exists_eq_div f
  by_cases hQ : MvPolynomial.eval₂ C.ι C.coordFn Q = 0
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun ρ hρ => ?_
    rw [gaussValue_of_mem _ hw _ hρ, hQ, div_zero, map_zero, NNReal.coe_zero]
  have hP := NNReal.continuous_coe.comp (continuous_supExp P.support
    fun d => w.toBethPoint.functionFieldValuation hw (P.coeff d))
  have hQ' := NNReal.continuous_coe.comp (continuous_supExp Q.support
    fun d => w.toBethPoint.functionFieldValuation hw (Q.coeff d))
  refine ((hP.continuousOn.div hQ'.continuousOn) fun ρ hρ => ?_).congr fun ρ hρ => ?_
  · rw [Function.comp_apply, ← C.functionFieldValuation_gaussExtOf_eval₂ hw hρ]
    exact NNReal.coe_ne_zero.2 ((Valuation.ne_zero_iff _).2 hQ)
  · rw [Pi.div_apply, Function.comp_apply, Function.comp_apply, gaussValue_of_mem _ hw _ hρ,
      map_div₀, NNReal.coe_div, C.functionFieldValuation_gaussExtOf_eval₂ hw hρ,
      C.functionFieldValuation_gaussExtOf_eval₂ hw hρ]

end LinkFrame.CubeFrame

end Singularity
