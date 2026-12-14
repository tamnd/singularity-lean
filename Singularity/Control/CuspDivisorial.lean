/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Division
import Singularity.Control.CrossingFibre

/-!
# The divisorial points of the three blowups resolving the cusp

This file proves the divisorial part of Example 7.6.7(2) of Volume 10 (E1). Let `X = 𝔸²` with
`π = (x, y)`. The three point blowups that resolve the cusp `y² = x³` have the charts `y = x y₁`,
then `x = y₁ x₂`, then `x₂ = y₁ x₃`, with exceptional divisors `E₁ = {x = 0}` in `(x, y₁)`,
`E₂ = {y₁ = 0}` in `(x₂, y₁)` and `E₃ = {y₁ = 0}` in `(y₁, x₃)`.

All points here are Gauss seminorms over the trivial absolute value
(`Singularity.planeGauss`). In a chart `(u, v)` where the exceptional divisor is
`E = {u = 0}`, the seminorm `e^{-c ord_E}` is the Gauss seminorm with radii `(e^{-c}, 1)`. Its
value at `h` is `e^{-c n}`, where `n` is the least exponent of `u` in `h`
(`Singularity.CuspDivisorial.planeGauss_chart`).

In the chart, a monomial `x^p y^q` becomes `u^{a p + b q} v^{c p + d q}`. When `a d ≠ b c`, no two
monomials of a polynomial land on the same monomial, and the Gauss seminorm with radii `(r, s)`
pulls back to the Gauss seminorm with radii `(r^a s^c, r^b s^d)`
(`Singularity.CuspDivisorial.planeGauss_subst`). This gives:

* `ord_{E₁}` is the monomial valuation with weights `(1, 1)`;
* `ord_{E₂}` is the monomial valuation with weights `(1, 2)`;
* `ord_{E₃}` is the monomial valuation with weights `(2, 3)`.

The values on `π` are `1`, `1` and `2`. So the divisorial points are the monomial points with
radii `(e^{-1}, e^{-1})`, `(e^{-1}, e^{-2})` and `(e^{-1}, e^{-3/2})`.

The point `w_{E₃}` is centred at the generic point of `E₃` on the third model, and at the chart
origins on the first two models.

## Main results

* `Singularity.CuspDivisorial.planeGauss_subst`: a monomial substitution with nonzero determinant
  pulls Gauss seminorms back to Gauss seminorms.
* `Singularity.CuspDivisorial.planeGauss_chart`: the Gauss seminorm with radii `(ρ, 1)` is
  `ρ^{ord_u}`.
* `Singularity.CuspDivisorial.divisorial_E₁`, `Singularity.CuspDivisorial.divisorial_E₂`,
  `Singularity.CuspDivisorial.divisorial_E₃`, `Singularity.CuspDivisorial.divisorialPoint_E₃`:
  the divisorial valuations of `E₁`, `E₂` and `E₃` are monomial.
* `Singularity.CuspDivisorial.values_pi`: the values on `π`.
* `Singularity.CuspDivisorial.centre_E₃_third`, `Singularity.CuspDivisorial.centre_E₃_first`,
  `Singularity.CuspDivisorial.centre_E₃_second`: the centres of `w_{E₃}` on the three models.
-/

open MvPolynomial

universe u

namespace Singularity

namespace CuspDivisorial

variable {k : Type u} [Field k]

theorem pos_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∀ i, 0 < ![a, b] i :=
  Fin.forall_fin_two.2 ⟨ha, hb⟩

theorem planeGauss_congr {r r' : Fin 2 → ℝ} (hr : ∀ i, 0 < r i) (hr' : ∀ i, 0 < r' i)
    (e : r = r') (f : MvPolynomial (Fin 2) k) : planeGauss k r hr f = planeGauss k r' hr' f := by
  subst e
  rfl

/-- The exponent map `(p, q) ↦ (a p + b q, c p + d q)` of the substitution
`x ↦ u^a v^c`, `y ↦ u^b v^d`. -/
noncomputable def expo (a b c d : ℕ) (t : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (a * t 0 + b * t 1) + Finsupp.single 1 (c * t 0 + d * t 1)

theorem expo_apply_zero (a b c d : ℕ) (t : Fin 2 →₀ ℕ) : expo a b c d t 0 = a * t 0 + b * t 1 := by
  simp [expo]

theorem expo_apply_one (a b c d : ℕ) (t : Fin 2 →₀ ℕ) : expo a b c d t 1 = c * t 0 + d * t 1 := by
  simp [expo]

/-- If `a d ≠ b c`, the exponent map is injective: no terms of a polynomial cancel. -/
theorem expo_injective {a b c d : ℕ} (hdet : (a * d : ℤ) ≠ b * c) :
    Function.Injective (expo a b c d) := by
  intro t t' h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  simp only [expo_apply_zero, expo_apply_one] at h0 h1
  have h0' : (a : ℤ) * t 0 + b * t 1 = a * t' 0 + b * t' 1 := by exact_mod_cast h0
  have h1' : (c : ℤ) * t 0 + d * t 1 = c * t' 0 + d * t' 1 := by exact_mod_cast h1
  have hne : (a * d - b * c : ℤ) ≠ 0 := sub_ne_zero.2 hdet
  have e0 : (a * d - b * c : ℤ) * ((t 0 : ℤ) - t' 0) = 0 := by
    linear_combination (d : ℤ) * h0' - (b : ℤ) * h1'
  have e1 : (a * d - b * c : ℤ) * ((t 1 : ℤ) - t' 1) = 0 := by
    linear_combination (a : ℤ) * h1' - (c : ℤ) * h0'
  have f0 := (mul_eq_zero.1 e0).resolve_left hne
  have f1 := (mul_eq_zero.1 e1).resolve_left hne
  ext i
  fin_cases i
  · change t 0 = t' 0
    omega
  · change t 1 = t' 1
    omega

variable (k) in
/-- The substitution `x ↦ u^a v^c`, `y ↦ u^b v^d` of a chart `(u, v)` of a blowup of `𝔸²`. -/
noncomputable abbrev subst (a b c d : ℕ) : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  aeval ![X 0 ^ a * X 1 ^ c, X 0 ^ b * X 1 ^ d]

theorem subst_monomial (a b c d : ℕ) (t : Fin 2 →₀ ℕ) (s : k) :
    subst k a b c d (monomial t s) = monomial (expo a b c d t) s := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _, Fin.prod_univ_two, monomial_eq,
    Finsupp.prod_fintype _ _ fun i => pow_zero _, Fin.prod_univ_two, expo_apply_zero,
    expo_apply_one, algebraMap_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, pow_add,
    pow_mul, mul_pow]
  ring

theorem coeff_subst_expo {a b c d : ℕ} (hdet : (a * d : ℤ) ≠ b * c) (f : MvPolynomial (Fin 2) k)
    (t : Fin 2 →₀ ℕ) : (subst k a b c d f).coeff (expo a b c d t) = f.coeff t := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial u s =>
    simp only [subst_monomial, coeff_monomial, (expo_injective hdet).eq_iff]
  | add p q hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]

theorem coeff_subst_eq_zero (a b c d : ℕ) (f : MvPolynomial (Fin 2) k) {s : Fin 2 →₀ ℕ}
    (hs : ∀ t, expo a b c d t ≠ s) : (subst k a b c d f).coeff s = 0 := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial u r => simp only [subst_monomial, coeff_monomial, hs u, ↓reduceIte]
  | add p q hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, add_zero]

/-- With `a d ≠ b c`, the monomials of `f(u^a v^c, u^b v^d)` are the images of those of `f`. -/
theorem support_subst {a b c d : ℕ} (hdet : (a * d : ℤ) ≠ b * c) (f : MvPolynomial (Fin 2) k) :
    (subst k a b c d f).support = f.support.image (expo a b c d) := by
  ext s
  simp only [Finset.mem_image, mem_support_iff]
  constructor
  · intro h
    by_contra hc
    refine h (coeff_subst_eq_zero a b c d f fun t ht => hc ⟨t, ?_, ht⟩)
    rw [← coeff_subst_expo hdet f t, ht]
    exact h
  · rintro ⟨t, ht, rfl⟩
    rwa [coeff_subst_expo hdet]

/-- A monomial substitution `x ↦ u^a v^c`, `y ↦ u^b v^d` with `a d ≠ b c` pulls the Gauss
seminorm with radii `(r, s)` back to the Gauss seminorm with radii `(r^a s^c, r^b s^d)`. -/
theorem planeGauss_subst {a b c d : ℕ} (hdet : (a * d : ℤ) ≠ b * c) (r : Fin 2 → ℝ)
    (hr : ∀ i, 0 < r i) (f : MvPolynomial (Fin 2) k) :
    planeGauss k r hr (subst k a b c d f) =
      planeGauss k ![r 0 ^ a * r 1 ^ c, r 0 ^ b * r 1 ^ d]
        (pos_two (mul_pos (pow_pos (hr 0) _) (pow_pos (hr 1) _))
          (mul_pos (pow_pos (hr 0) _) (pow_pos (hr 1) _))) f := by
  classical
  rcases f.support.eq_empty_or_nonempty with h | hf
  · rw [support_eq_empty.1 h, map_zero, map_zero, map_zero]
  have hs := support_subst hdet f
  have hf' : (subst k a b c d f).support.Nonempty := by
    rw [hs]
    exact hf.image _
  rw [planeGauss_eq_sup' _ _ hf', planeGauss_eq_sup' _ _ hf]
  simp only [hs]
  rw [Finset.sup'_image]
  refine Finset.sup'_congr _ rfl fun t _ => ?_
  simp only [Function.comp, expo_apply_zero, expo_apply_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, pow_add, pow_mul, mul_pow]
  ring

/-- In a chart `(u, v)` with `E = {u = 0}`, the Gauss seminorm with radii `(ρ, 1)` sends a nonzero
`h` to `ρ^n`, where `n = ord_E h` is the least exponent of `u` in `h`. For `ρ = e^{-c}` it is the
seminorm `e^{-c ord_E}`. -/
theorem planeGauss_chart {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {h : MvPolynomial (Fin 2) k}
    (hh : h.support.Nonempty) :
    planeGauss k ![ρ, 1] (pos_two hρ one_pos) h = ρ ^ h.support.inf' hh fun t => t 0 := by
  rw [planeGauss_eq_sup' _ _ hh]
  have hp : ∀ t : Fin 2 →₀ ℕ, ![ρ, 1] 0 ^ t 0 * ![ρ, 1] 1 ^ t 1 = ρ ^ t 0 := fun t => by
    simp
  simp only [hp]
  refine le_antisymm (Finset.sup'_le _ _ fun t ht => ?_) ?_
  · exact pow_le_pow_of_le_one hρ.le hρ1 (Finset.inf'_le _ ht)
  · obtain ⟨t, ht, he⟩ := Finset.exists_mem_eq_inf' hh fun t : Fin 2 →₀ ℕ => t 0
    rw [he]
    exact Finset.le_sup' (fun t : Fin 2 →₀ ℕ => ρ ^ t 0) ht

/-- **Example 7.6.7(2)** of Volume 10, `E₁`: in the chart `(x, y₁)`, `y = x y₁`, with
`E₁ = {x = 0}`, a monomial `x^p y^q` is `x^{p + q} y₁^q`, and `ord_{E₁}` is the monomial valuation
with weights `(1, 1)`. -/
theorem divisorial_E₁ (f : MvPolynomial (Fin 2) k) :
    planeGauss k ![Real.exp (-1), 1] (pos_two (Real.exp_pos _) one_pos) (subst k 1 1 0 1 f) =
      planeGauss k ![Real.exp (-1), Real.exp (-1)]
        (pos_two (Real.exp_pos _) (Real.exp_pos _)) f := by
  rw [planeGauss_subst (by norm_num)]
  exact planeGauss_congr _ _ (by funext i; fin_cases i <;> simp) f

/-- **Example 7.6.7(2)** of Volume 10, `E₂`: in the chart `(y₁, x₂)`, `x = y₁ x₂`, `y = y₁² x₂`,
with `E₂ = {y₁ = 0}`, a monomial `x^p y^q` is `y₁^{p + 2q} x₂^{p + q}`, and `ord_{E₂}` is the
monomial valuation with weights `(1, 2)`. -/
theorem divisorial_E₂ (f : MvPolynomial (Fin 2) k) :
    planeGauss k ![Real.exp (-1), 1] (pos_two (Real.exp_pos _) one_pos) (subst k 1 2 1 1 f) =
      planeGauss k ![Real.exp (-1), Real.exp (-2)]
        (pos_two (Real.exp_pos _) (Real.exp_pos _)) f := by
  rw [planeGauss_subst (by norm_num)]
  refine planeGauss_congr _ _ (by funext i; fin_cases i <;> simp [← Real.exp_nat_mul]) f

/-- **Example 7.6.7(2)** of Volume 10, `E₃`: in the chart `(y₁, x₃)`, `x = y₁² x₃`, `y = y₁³ x₃`,
with `E₃ = {y₁ = 0}`, a monomial `x^p y^q` is `y₁^{2p + 3q} x₃^{p + q}`, and `ord_{E₃}` is the
monomial valuation with weights `(2, 3)`. -/
theorem divisorial_E₃ (f : MvPolynomial (Fin 2) k) :
    planeGauss k ![Real.exp (-1), 1] (pos_two (Real.exp_pos _) one_pos) (subst k 2 3 1 1 f) =
      planeGauss k ![Real.exp (-2), Real.exp (-3)]
        (pos_two (Real.exp_pos _) (Real.exp_pos _)) f := by
  rw [planeGauss_subst (by norm_num)]
  refine planeGauss_congr _ _ (by funext i; fin_cases i <;> simp [← Real.exp_nat_mul]) f

/-- **Example 7.6.7(2)** of Volume 10, the divisorial point `w_{E₃} = e^{-ord_{E₃}/2}`, normalized
by `ord_{E₃}(π) = 2`: on the chart `(y₁, x₃)` it is the Gauss seminorm with radii `(e^{-1/2}, 1)`,
and on `k[x, y]` it is the monomial point with radii `(e^{-1}, e^{-3/2})`. -/
theorem divisorialPoint_E₃ (f : MvPolynomial (Fin 2) k) :
    planeGauss k ![Real.exp (-(1 / 2)), 1] (pos_two (Real.exp_pos _) one_pos)
        (subst k 2 3 1 1 f) =
      planeGauss k ![Real.exp (-1), Real.exp (-(3 / 2))]
        (pos_two (Real.exp_pos _) (Real.exp_pos _)) f := by
  rw [planeGauss_subst (by norm_num)]
  refine planeGauss_congr _ _ (by funext i; fin_cases i <;> norm_num [← Real.exp_nat_mul]) f

/-- **Example 7.6.7(2)** of Volume 10, the values on `π = (x, y)`, `max(|x|, |y|)`. For the
valuations `e^{-ord_{E_i}}` they are `e^{-1}`, `e^{-1}` and `e^{-2}`. For the divisorial points,
normalized, they are all `e^{-1}`. -/
theorem values_pi :
    max (planeGauss k ![Real.exp (-1), Real.exp (-1)]
        (pos_two (Real.exp_pos _) (Real.exp_pos _)) (X 0))
        (planeGauss k ![Real.exp (-1), Real.exp (-1)]
            (pos_two (Real.exp_pos _) (Real.exp_pos _)) (X 1)) =
        Real.exp (-1) ∧
      max (planeGauss k ![Real.exp (-1), Real.exp (-2)]
          (pos_two (Real.exp_pos _) (Real.exp_pos _)) (X 0))
        (planeGauss k ![Real.exp (-1), Real.exp (-2)]
            (pos_two (Real.exp_pos _) (Real.exp_pos _)) (X 1)) =
        Real.exp (-1) ∧
      max (planeGauss k ![Real.exp (-2), Real.exp (-3)]
          (pos_two (Real.exp_pos _) (Real.exp_pos _)) (X 0))
        (planeGauss k ![Real.exp (-2), Real.exp (-3)]
            (pos_two (Real.exp_pos _) (Real.exp_pos _)) (X 1)) =
        Real.exp (-2) ∧
      max (planeGauss k ![Real.exp (-1), Real.exp (-(3 / 2))]
          (pos_two (Real.exp_pos _) (Real.exp_pos _)) (X 0))
        (planeGauss k ![Real.exp (-1), Real.exp (-(3 / 2))]
            (pos_two (Real.exp_pos _) (Real.exp_pos _)) (X 1)) =
        Real.exp (-1) := by
  simp only [planeGauss_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨max_self _, max_eq_left ?_, max_eq_left ?_, max_eq_left ?_⟩ <;>
    exact Real.exp_le_exp.2 (by norm_num)

/-- Over the trivial absolute value, with radii at most `1`, `|h| < 1` exactly when every monomial
of `h` has value `< 1`. -/
theorem planeGauss_lt_one_iff {r : Fin 2 → ℝ} (hr : ∀ i, 0 < r i) (h : MvPolynomial (Fin 2) k) :
    planeGauss k r hr h < 1 ↔ ∀ t ∈ h.support, r 0 ^ t 0 * r 1 ^ t 1 < 1 := by
  rcases h.support.eq_empty_or_nonempty with he | hh
  · rw [support_eq_empty.1 he, map_zero]
    simp
  rw [planeGauss_eq_sup' _ _ hh, Finset.sup'_lt_iff]

theorem X_zero_dvd_iff {h : MvPolynomial (Fin 2) k} : X 0 ∣ h ↔ ∀ t ∈ h.support, t 0 ≠ 0 := by
  rw [X_dvd_iff_modMonomial_eq_zero, MvPolynomial.ext_iff]
  refine forall_congr' fun t => ?_
  by_cases ht : Finsupp.single (0 : Fin 2) 1 ≤ t
  · have h0 : t 0 ≠ 0 := by
      rw [Finsupp.single_le_iff] at ht
      omega
    rw [coeff_modMonomial_of_le _ ht]
    simp [h0]
  · have h0 : t 0 = 0 := by
      rw [Finsupp.single_le_iff] at ht
      omega
    rw [coeff_modMonomial_of_not_le _ ht, mem_support_iff]
    simp [h0]

/-- With radii `r₀, r₁ < 1`, `|h| < 1` exactly when `h` vanishes at the origin: the point is
centred at the origin of the chart. -/
theorem planeGauss_lt_one_iff_coeff_zero {r : Fin 2 → ℝ} (hr : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (h : MvPolynomial (Fin 2) k) : planeGauss k r hr h < 1 ↔ h.coeff 0 = 0 := by
  rw [planeGauss_lt_one_iff]
  have key : ∀ t : Fin 2 →₀ ℕ, r 0 ^ t 0 * r 1 ^ t 1 < 1 ↔ t ≠ 0 := fun t => by
    constructor
    · rintro hlt rfl
      simp at hlt
    · intro ht
      have ht' : t 0 ≠ 0 ∨ t 1 ≠ 0 := by
        by_contra hc
        rw [not_or, not_not, not_not] at hc
        exact ht (by ext i; fin_cases i <;> simp [hc.1, hc.2])
      rcases ht' with h0 | h1
      · calc r 0 ^ t 0 * r 1 ^ t 1 ≤ r 0 ^ t 0 :=
              mul_le_of_le_one_right (pow_nonneg (hr 0).le _) (pow_le_one₀ (hr 1).le (hr1 1).le)
          _ < 1 := pow_lt_one₀ (hr 0).le (hr1 0) h0
      · calc r 0 ^ t 0 * r 1 ^ t 1 ≤ r 1 ^ t 1 :=
              mul_le_of_le_one_left (pow_nonneg (hr 1).le _) (pow_le_one₀ (hr 0).le (hr1 0).le)
          _ < 1 := pow_lt_one₀ (hr 1).le (hr1 1) h1
  simp only [key]
  constructor
  · intro H
    by_contra hc
    exact H 0 (mem_support_iff.2 hc) rfl
  · rintro H t ht rfl
    exact mem_support_iff.1 ht H

/-- **Example 7.6.7(2)** of Volume 10, the third model: `w_{E₃}` is centred at the generic point of
`E₃`. On the chart `(y₁, x₃)` the functions of value `< 1` are the multiples of `y₁`. In
particular `|1 - x₃|_{w_{E₃}} = 1`. -/
theorem centre_E₃_third (h : MvPolynomial (Fin 2) k) :
    planeGauss k ![Real.exp (-(1 / 2)), 1] (pos_two (Real.exp_pos _) one_pos) h < 1 ↔
      h ∈ Ideal.span {X 0} := by
  rw [planeGauss_lt_one_iff, Ideal.mem_span_singleton, X_zero_dvd_iff]
  refine forall₂_congr fun t _ => ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow,
    mul_one]
  constructor
  · rintro hlt h0
    simp [h0] at hlt
  · exact pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by norm_num))

/-- **Example 7.6.7(2)** of Volume 10, the first model: the chart `(x, y₁)` maps to the chart
`(y₁, x₃)` of the third model by `x ↦ y₁² x₃`, `y₁ ↦ y₁`. There `w_{E₃}` has `|x| = e^{-1}` and
`|y₁| = e^{-1/2}`, so it is centred at the origin of `(x, y₁)`. -/
theorem centre_E₃_first (h : MvPolynomial (Fin 2) k) :
    planeGauss k ![Real.exp (-(1 / 2)), 1] (pos_two (Real.exp_pos _) one_pos) (subst k 2 1 1 0 h) =
        planeGauss k ![Real.exp (-1), Real.exp (-(1 / 2))]
          (pos_two (Real.exp_pos _) (Real.exp_pos _)) h ∧
      (planeGauss k ![Real.exp (-(1 / 2)), 1] (pos_two (Real.exp_pos _) one_pos)
          (subst k 2 1 1 0 h) < 1 ↔ h.coeff 0 = 0) := by
  have e : planeGauss k ![Real.exp (-(1 / 2)), 1] (pos_two (Real.exp_pos _) one_pos)
      (subst k 2 1 1 0 h) = planeGauss k ![Real.exp (-1), Real.exp (-(1 / 2))]
        (pos_two (Real.exp_pos _) (Real.exp_pos _)) h := by
    rw [planeGauss_subst (by norm_num)]
    refine planeGauss_congr _ _ (by funext i; fin_cases i <;> simp [← Real.exp_nat_mul]) h
  refine ⟨e, ?_⟩
  rw [e, planeGauss_lt_one_iff_coeff_zero]
  exact Fin.forall_fin_two.2 ⟨Real.exp_lt_one_iff.2 (by norm_num),
    Real.exp_lt_one_iff.2 (by norm_num)⟩

/-- **Example 7.6.7(2)** of Volume 10, the second model: the chart `(y₁, x₂)` maps to the chart
`(y₁, x₃)` of the third model by `y₁ ↦ y₁`, `x₂ ↦ y₁ x₃`. There `w_{E₃}` has
`|y₁| = |x₂| = e^{-1/2}`, so it is centred at the origin of `(y₁, x₂)`. -/
theorem centre_E₃_second (h : MvPolynomial (Fin 2) k) :
    planeGauss k ![Real.exp (-(1 / 2)), 1] (pos_two (Real.exp_pos _) one_pos) (subst k 1 1 0 1 h) =
        planeGauss k ![Real.exp (-(1 / 2)), Real.exp (-(1 / 2))]
          (pos_two (Real.exp_pos _) (Real.exp_pos _)) h ∧
      (planeGauss k ![Real.exp (-(1 / 2)), 1] (pos_two (Real.exp_pos _) one_pos)
          (subst k 1 1 0 1 h) < 1 ↔ h.coeff 0 = 0) := by
  have e : planeGauss k ![Real.exp (-(1 / 2)), 1] (pos_two (Real.exp_pos _) one_pos)
      (subst k 1 1 0 1 h) = planeGauss k ![Real.exp (-(1 / 2)), Real.exp (-(1 / 2))]
        (pos_two (Real.exp_pos _) (Real.exp_pos _)) h := by
    rw [planeGauss_subst (by norm_num)]
    refine planeGauss_congr _ _ (by funext i; fin_cases i <;> simp) h
  refine ⟨e, ?_⟩
  rw [e, planeGauss_lt_one_iff_coeff_zero]
  exact Fin.forall_fin_two.2 ⟨Real.exp_lt_one_iff.2 (by norm_num),
    Real.exp_lt_one_iff.2 (by norm_num)⟩

end CuspDivisorial

end Singularity
