/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.GaussChoice
import Singularity.Link.Divisorial
import Singularity.Surface.Examples.DFourOneOrders

/-!
# The divisorial points of `E_red` and `F_j` on `z^2 + x^3 + y^3 = 0`

Handbook: Volume 10, Example 2.5.1, Steps 2, 3 and 6.

Let `k` be a field of characteristic 2 and `A = k[x, y, z]/(z^2 + x^3 + y^3)`. This file constructs the two kinds of divisorial points of Example 2.5.1 as multiplicative seminorms on `A`, through the completed local rings of the generic points of the curves, and computes their values. Write `K = k(s)` for the field of rational functions in one variable and `K⟦t⟧` for the power series over it, a discrete valuation ring with uniformizer `t`.

* **`E_red`** (Steps 2 and 3). On chart 1 of `X_1 = Bl_𝔪 X`, with `y = x y_1` and `z = x z_1`, the curve `E_red = V(x, z_1)` has generic point with residue field `k(y_1)` and uniformizer `z_1`, and there `x = z_1^2/(1 + y_1^3)`. So the completed local ring is `K⟦t⟧` with `y_1 = s` and `z_1 = t`: the ring map `A → K⟦t⟧` sends `x ↦ t^2/(1 + s^3)`, `y ↦ x s` and `z ↦ x t`. The seminorm `|·|_E = exp(-ord_t/2)` of it has `|x| = |y| = e^{-1}` and `|z| = e^{-3/2}`, and lies in the closed set `C` of Step 3.
* **`F_j`** (Step 6). Near `q_j`, with `u = y_1 + ω^j` and `ε_j = (y_1 + ω^{j+1})(y_1 + ω^{j+2})`, the second chart of the blowup of `q_j` has `x ε_j = u x''`, `z_1 = u z''` and `z''^2 = x''`, and `F_j = V(u)` has residue field `k(z'')` and uniformizer `u`. So the completed local ring is `K⟦t⟧` with `z'' = s` and `u = t`: the ring map `A → K⟦t⟧` sends `x ↦ t s^2 ε_j^{-1}` (up to sign, which is irrelevant in characteristic 2), `y ↦ x (t + ω^j)` and `z ↦ x t s`. The seminorm `|·|_{F_j} = exp(-ord_t)` of it has `|x| = |y| = e^{-1}`, `|z| = e^{-2}` and `|y + ω^j x| = e^{-2}`, and lies in `U_j`.

The values of the uniformizers and of the units, hypotheses in `Singularity.Surface.Examples.DFourOneOrders`, are computed here in `K⟦t⟧`: `ord_t(t) = 1`, and a series with nonzero constant term is a unit.

## Main results

* `Singularity.DFourOneIdeal.ordSeminorm_X` and `Singularity.DFourOneIdeal.ordSeminorm_C`: in `K⟦t⟧`, `|t| = exp(-1/c)` and `|a| = 1` for a nonzero constant `a`.
* `Singularity.DFourOneIdeal.liftCoord`: the ring map out of `A` given by images of `x`, `y` and `z` that satisfy the equation.
* `Singularity.DFourOneIdeal.seminormE`: the divisorial point `|·|_E` of `E_red`.
* `Singularity.DFourOneIdeal.seminormE_x`, `seminormE_y` and `seminormE_z`: Step 2, `|x|_E = |y|_E = e^{-1}` and `|z|_E = e^{-3/2}`.
* `Singularity.DFourOneIdeal.seminormE_mem`: Step 3, `|·|_E` is a point of the link that lies in `C`.
* `Singularity.DFourOneIdeal.seminormF`: the divisorial point `|·|_{F_j}` of `F_j`.
* `Singularity.DFourOneIdeal.seminormF_x`, `seminormF_y`, `seminormF_z` and `seminormF_linear`: Step 6, `|x| = |y| = e^{-1}` and `|z| = |y + ω^j x| = e^{-2}`.
* `Singularity.DFourOneIdeal.seminormF_mem`: Step 6, `|·|_{F_j}` is a point of the link that lies in `U_j`.

## What is not proved

The identification of `K⟦t⟧` with the completed local rings of `X_1` at the generic point of `E_red` and of the blowup of `q_j` at the generic point of `F_j` is described above and not formalized: the ring maps are written down from the chart coordinates of the book.
-/

open scoped PowerSeries

namespace Singularity.DFourOneIdeal

open IsDiscreteValuationRing

section Series

variable {K : Type*} [Field K] (c : ℕ)

/-- In `K⟦t⟧`, the uniformizer `t` has `exp(-ord_t/c)` equal to `exp(-1/c)`. -/
theorem ordSeminorm_X : ordSeminorm K⟦X⟧ c PowerSeries.X = Real.exp (-(1 / c)) := by
  rw [ordSeminorm_apply, ordExp, ite_eq_right PowerSeries.X_ne_zero,
    addVal_uniformizer PowerSeries.X_irreducible, ENat.toNat_one, Nat.cast_one]

/-- In `K⟦t⟧`, a nonzero constant is a unit, so it has `exp(-ord_t/c)` equal to `1`. -/
theorem ordSeminorm_C {a : K} (ha : a ≠ 0) : ordSeminorm K⟦X⟧ c (PowerSeries.C a) = 1 :=
  seminorm_eq_one_of_isUnit ordExp_le_one
    (PowerSeries.isUnit_iff_constantCoeff.2 (by rw [PowerSeries.constantCoeff_C]; exact ha.isUnit))

end Series

section Algebra

variable {R : Type*} [CommRing R]

/-- **The equation along `E_red`** (Example 2.5.1, Step 2). With `i (1 + s^3) = 1` and `2 = 0`, the elements `x = i t^2`, `y = x s` and `z = x t` satisfy `z^2 + x^3 + y^3 = 0`. -/
theorem eq_zero_of_divisorE (h2 : (2 : R) = 0) {i s t : R} (hi : (1 + s ^ 3) * i = 1) :
    (i * t ^ 2 * t) ^ 2 + (i * t ^ 2) ^ 3 + (i * t ^ 2 * s) ^ 3 = 0 := by
  linear_combination (i ^ 2 * t ^ 6) * hi + (i ^ 2 * t ^ 6) * h2

/-- **The equation along `F_j`** (Example 2.5.1, Step 6). Let `ω^2 + ω + 1 = 0`, `a^3 = 1`, `2 = 0`, and let `e'` be the inverse of `ε = (u + a + a ω)(u + a + a ω^2)`. Then `x = -u t^2 e'`, `y = x (u + a)` and `z = x (u t)` satisfy `z^2 + x^3 + y^3 = 0`: with `y_1 = u + a`, `1 + y_1^3 = (y_1 + a) ε = u ε`. -/
theorem eq_zero_of_divisorF (h2 : (2 : R) = 0) {ω a u t e' : R} (hω : ω ^ 2 + ω + 1 = 0)
    (ha : a ^ 3 = 1) (he : (u + a + a * ω) * (u + a + a * ω ^ 2) * e' = 1) :
    (-(u * t ^ 2 * e') * (u * t)) ^ 2 + (-(u * t ^ 2 * e')) ^ 3 +
      (-(u * t ^ 2 * e') * (u + a)) ^ 3 = 0 := by
  have h1 : 1 + (u + a) ^ 3 = (u + a + a) * ((u + a + a * ω) * (u + a + a * ω ^ 2)) := by
    linear_combination (-(a * (u + a) ^ 2 + a ^ 2 * ω * (u + a) + (ω - 1))) * hω - ω ^ 3 * ha
  have h3 : u + a + a = u := by linear_combination a * h2
  have hg : (u * t) ^ 2 + -(u * t ^ 2 * e') * (1 + (u + a) ^ 3) = 0 := by
    linear_combination (-(u * t ^ 2 * e')) * h1 +
      (-(u * t ^ 2 * e' * ((u + a + a * ω) * (u + a + a * ω ^ 2)))) * h3 + (-(u ^ 2 * t ^ 2)) * he
  linear_combination (-(u * t ^ 2 * e')) ^ 2 * hg

end Algebra

section Coordinate

variable (k : Type*) [Field k]

/-- The coordinate ring `A = k[x, y, z]/(z^2 + x^3 + y^3)` of Example 2.5.1, with `x = X 0`, `y = X 1` and `z = X 2`. -/
abbrev coordRing : Type _ :=
  MvPolynomial (Fin 3) k ⧸
    Ideal.span {(MvPolynomial.X 2 ^ 2 + MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 :
      MvPolynomial (Fin 3) k)}

/-- The coordinate `x` of `A`. -/
noncomputable def xA : coordRing k :=
  Ideal.Quotient.mk _ (MvPolynomial.X 0)

/-- The coordinate `y` of `A`. -/
noncomputable def yA : coordRing k :=
  Ideal.Quotient.mk _ (MvPolynomial.X 1)

/-- The coordinate `z` of `A`. -/
noncomputable def zA : coordRing k :=
  Ideal.Quotient.mk _ (MvPolynomial.X 2)

variable {k} {R : Type*} [CommRing R]

/-- The ring map `A → R` extending `ι : k → R` with `x ↦ x`, `y ↦ y` and `z ↦ z`, for `z^2 + x^3 + y^3 = 0` in `R`. -/
noncomputable def liftCoord (ι : k →+* R) (x y z : R) (h : z ^ 2 + x ^ 3 + y ^ 3 = 0) :
    coordRing k →+* R :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom ι ![x, y, z]) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp [h]

variable (ι : k →+* R) {x y z : R} (h : z ^ 2 + x ^ 3 + y ^ 3 = 0)

theorem liftCoord_xA : liftCoord ι x y z h (xA k) = x := by
  simp [xA, liftCoord]

theorem liftCoord_yA : liftCoord ι x y z h (yA k) = y := by
  simp [yA, liftCoord]

theorem liftCoord_zA : liftCoord ι x y z h (zA k) = z := by
  simp [zA, liftCoord]

theorem liftCoord_algebraMap (a : k) :
    liftCoord ι x y z h (algebraMap k (coordRing k) a) = ι a := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 3) k) (coordRing k),
    Ideal.Quotient.algebraMap_eq, MvPolynomial.algebraMap_eq, liftCoord, Ideal.Quotient.lift_mk,
    MvPolynomial.eval₂Hom_C]

/-- The image `y + ω^j x` of the linear form of `U_j` under `liftCoord`. -/
theorem liftCoord_linear (ω : k) (j : ℕ) :
    liftCoord ι x y z h (yA k + algebraMap k (coordRing k) ω ^ j * xA k) = y + ι ω ^ j * x := by
  rw [map_add, map_mul, map_pow, liftCoord_xA, liftCoord_yA, liftCoord_algebraMap]

end Coordinate

section Divisorial

variable {k : Type*} [Field k]

variable (k) in
/-- The constants `k → k(s)⟦t⟧`. -/
noncomputable def constSeries : k →+* (FractionRing (Polynomial k))⟦X⟧ :=
  PowerSeries.C.comp ((algebraMap (Polynomial k) (FractionRing (Polynomial k))).comp Polynomial.C)

variable (k) in
/-- The variable `s` of `k(s)`. -/
noncomputable def varS : FractionRing (Polynomial k) :=
  algebraMap (Polynomial k) (FractionRing (Polynomial k)) Polynomial.X

theorem varS_ne_zero : varS k ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k)))).2
    Polynomial.X_ne_zero

theorem one_add_varS_pow_ne_zero : 1 + varS k ^ 3 ≠ 0 := by
  rw [varS, ← map_pow, ← map_one (algebraMap (Polynomial k) (FractionRing (Polynomial k))),
    ← map_add]
  refine (map_ne_zero_iff _
    (IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k)))).2
    fun h => ?_
  simpa using congrArg (Polynomial.eval 0) h

theorem two_eq_zero_series [CharP k 2] : (2 : (FractionRing (Polynomial k))⟦X⟧) = 0 := by
  have h : (2 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 2
  rw [← map_ofNat (constSeries k) 2, h, map_zero]

theorem constSeries_omega {ω : k} (hω : ω ^ 2 + ω + 1 = 0) :
    constSeries k ω ^ 2 + constSeries k ω + 1 = 0 := by
  have := congrArg (constSeries k) hω
  rwa [map_add, map_add, map_pow, map_one, map_zero] at this

theorem constantCoeff_constSeries (a : k) :
    PowerSeries.constantCoeff (constSeries k a) =
      algebraMap (Polynomial k) (FractionRing (Polynomial k)) (Polynomial.C a) := by
  rw [constSeries, RingHom.comp_apply, PowerSeries.constantCoeff_C, RingHom.comp_apply]

section DivisorE

variable (k) in
/-- `1/(1 + s^3)` as a constant of `k(s)⟦t⟧`. -/
noncomputable def invE : (FractionRing (Polynomial k))⟦X⟧ :=
  PowerSeries.C (1 + varS k ^ 3)⁻¹

theorem one_add_pow_mul_invE :
    (1 + PowerSeries.C (varS k) ^ 3) * invE k = 1 := by
  rw [invE, ← map_pow, ← map_one PowerSeries.C, ← map_add, ← map_mul,
    mul_inv_cancel₀ one_add_varS_pow_ne_zero]

theorem ordSeminorm_invE : ordSeminorm _ 2 (invE k) = 1 :=
  ordSeminorm_C 2 (inv_ne_zero one_add_varS_pow_ne_zero)

theorem ordSeminorm_X_two :
    ordSeminorm (FractionRing (Polynomial k))⟦X⟧ 2 PowerSeries.X = Real.exp (-1 / 2) := by
  rw [ordSeminorm_X]
  congr 1
  push_cast
  ring

variable [CharP k 2]

variable (k) in
/-- The ring map `A → k(s)⟦t⟧` of the generic point of `E_red` (Example 2.5.1, Step 2): `x ↦ t^2/(1 + s^3)`, `y ↦ x s` and `z ↦ x t`, from `y_1 = s` and `z_1 = t`. -/
noncomputable def ringHomE : coordRing k →+* (FractionRing (Polynomial k))⟦X⟧ :=
  liftCoord (constSeries k) (invE k * PowerSeries.X ^ 2)
    (invE k * PowerSeries.X ^ 2 * PowerSeries.C (varS k))
    (invE k * PowerSeries.X ^ 2 * PowerSeries.X)
    (eq_zero_of_divisorE two_eq_zero_series one_add_pow_mul_invE)

variable (k) in
/-- **The divisorial point `|·|_E` of `E_red`** (Example 2.5.1, Steps 2 and 3): `|f|_E = exp(-ord_{E_red}(f)/2)`, the seminorm `exp(-ord_t/2)` of `k(s)⟦t⟧` pulled back along `Singularity.DFourOneIdeal.ringHomE`. -/
noncomputable def seminormE : MulRingSeminorm (coordRing k) :=
  comapSeminorm (ordSeminorm _ 2) (ringHomE k)

theorem seminormE_le_one (f : coordRing k) : seminormE k f ≤ 1 := by
  rw [seminormE, comapSeminorm_apply, ordSeminorm_apply]
  exact ordExp_le_one _

/-- **`ord_{E_red}(x) = 2`** (Example 2.5.1, Step 2): `|x|_E = e^{-1}`. -/
theorem seminormE_x : seminormE k (xA k) = Real.exp (-1) := by
  rw [seminormE, comapSeminorm_apply, ringHomE, liftCoord_xA, map_mul, map_pow, ordSeminorm_invE,
    ordSeminorm_X_two, one_mul, exp_neg_half_sq]

/-- **`ord_{E_red}(y) = 2`** (Example 2.5.1, Step 2): `|y|_E = e^{-1}`. -/
theorem seminormE_y : seminormE k (yA k) = Real.exp (-1) := by
  rw [seminormE, comapSeminorm_apply, ringHomE, liftCoord_yA, map_mul, map_mul, map_pow,
    ordSeminorm_invE, ordSeminorm_X_two, ordSeminorm_C 2 varS_ne_zero, one_mul, mul_one,
    exp_neg_half_sq]

/-- **`ord_{E_red}(z) = 3`** (Example 2.5.1, Step 2): `|z|_E = e^{-3/2}`. -/
theorem seminormE_z : seminormE k (zA k) = Real.exp (-3 / 2) := by
  rw [seminormE, comapSeminorm_apply, ringHomE, liftCoord_zA, map_mul, map_mul, map_pow,
    ordSeminorm_invE, ordSeminorm_X_two, one_mul, ← exp_neg_half_pow_three]
  ring

/-- **`|·|_E` lies in `C`** (Example 2.5.1, Step 3). For `ω ∈ k` with `ω^2 + ω + 1 = 0`, the divisorial point of `E_red` has `max(|x|, |y|, |z|) = e^{-1}`, so it is a point of the link, and `|y + ω^j x|_E = e^{-1}` for every `j`, so it is in no `U_j`. -/
theorem seminormE_mem {ω : k} (hω : ω ^ 2 + ω + 1 = 0) :
    max (max (seminormE k (xA k)) (seminormE k (yA k))) (seminormE k (zA k)) = Real.exp (-1) ∧
      ∀ j : Fin 3,
        ¬ seminormE k (yA k + algebraMap k (coordRing k) ω ^ (j : ℕ) * xA k) <
          Real.exp (-1) := by
  have h2 := two_eq_zero_series (k := k)
  have hi := one_add_pow_mul_invE (k := k)
  have hg : PowerSeries.X ^ 2 + invE k * PowerSeries.X ^ 2 * (1 + PowerSeries.C (varS k) ^ 3) =
      0 := by
    linear_combination PowerSeries.X ^ 2 * hi + PowerSeries.X ^ 2 * h2
  have h := forall_not_lt_of_divisorE (v := ordSeminorm _ 2) ordExp_le_one h2
    (constSeries_omega hω) hg hi (ordSeminorm_C 2 varS_ne_zero) ordSeminorm_X_two
  simp only [seminormE, comapSeminorm_apply, ringHomE, liftCoord_linear, liftCoord_xA,
    liftCoord_yA, liftCoord_zA]
  exact h

end DivisorE

section DivisorF

variable {ω : k} (hω : ω ^ 2 + ω + 1 = 0) (j : Fin 3)

/-- `ε_j = (y_1 + ω^{j+1})(y_1 + ω^{j+2})` with `y_1 = t + ω^j` in `k(s)⟦t⟧`. -/
noncomputable def epsF (ω : k) (j : Fin 3) : (FractionRing (Polynomial k))⟦X⟧ :=
  (PowerSeries.X + constSeries k ω ^ (j : ℕ) + constSeries k ω ^ (j : ℕ) * constSeries k ω) *
    (PowerSeries.X + constSeries k ω ^ (j : ℕ) +
      constSeries k ω ^ (j : ℕ) * constSeries k ω ^ 2)

include hω in
theorem constantCoeff_epsF_ne_zero : PowerSeries.constantCoeff (epsF ω j) ≠ 0 := by
  have hc : PowerSeries.constantCoeff (epsF ω j) =
      algebraMap (Polynomial k) (FractionRing (Polynomial k))
        (Polynomial.C ((ω ^ (j : ℕ) * (1 + ω)) * (ω ^ (j : ℕ) * (1 + ω ^ 2)))) := by
    simp only [epsF, map_mul, map_add, map_pow, PowerSeries.constantCoeff_X,
      constantCoeff_constSeries, zero_add, map_one]
    ring
  have hω0 : ω ≠ 0 := by
    rintro rfl
    simp at hω
  have h1 : 1 + ω ≠ 0 := by
    intro h
    have : ω = -1 := by linear_combination h
    rw [this] at hω
    norm_num at hω
  have h2 : 1 + ω ^ 2 ≠ 0 := by
    intro h
    exact hω0 (by linear_combination hω - h)
  rw [hc]
  refine (map_ne_zero_iff _
    (IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k)))).2
    ((map_ne_zero_iff _ (Polynomial.C_injective)).2 ?_)
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hω0) h1) (mul_ne_zero (pow_ne_zero _ hω0) h2)

include hω in
theorem epsF_mul_inv : epsF ω j * (epsF ω j)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (constantCoeff_epsF_ne_zero hω j)

include hω in
theorem pow_three_constSeries_pow : (constSeries k ω ^ (j : ℕ)) ^ 3 = 1 := by
  have h3 : constSeries k ω ^ 3 = 1 := by
    linear_combination (constSeries k ω - 1) * constSeries_omega hω
  rw [← pow_mul, mul_comm, pow_mul, h3, one_pow]

/-- The image of `x` along `F_j`: `-t s^2 ε_j^{-1}`. -/
noncomputable def xF (ω : k) (j : Fin 3) : (FractionRing (Polynomial k))⟦X⟧ :=
  -(PowerSeries.X * PowerSeries.C (varS k) ^ 2 * (epsF ω j)⁻¹)

theorem ordSeminorm_X_one :
    ordSeminorm (FractionRing (Polynomial k))⟦X⟧ 1 PowerSeries.X = Real.exp (-1) := by
  rw [ordSeminorm_X, Nat.cast_one, div_one]

include hω in
theorem xF_mul_epsF :
    xF ω j * epsF ω j = PowerSeries.X * -(PowerSeries.C (varS k) ^ 2) := by
  rw [xF]
  linear_combination (-(PowerSeries.X * PowerSeries.C (varS k) ^ 2)) * epsF_mul_inv hω j

theorem eq_add_add_of_divisorF [CharP k 2] (a : (FractionRing (Polynomial k))⟦X⟧) :
    PowerSeries.X = PowerSeries.X + a + a := by
  linear_combination (-a) * two_eq_zero_series (k := k)

variable [CharP k 2]

include hω in
/-- The images of `x`, `y` and `z` along `F_j` satisfy the equation of `X`. -/
theorem eq_zero_xF :
    (xF ω j * (PowerSeries.X * PowerSeries.C (varS k))) ^ 2 + xF ω j ^ 3 +
      (xF ω j * (PowerSeries.X + constSeries k ω ^ (j : ℕ))) ^ 3 = 0 :=
  eq_zero_of_divisorF two_eq_zero_series (constSeries_omega hω) (pow_three_constSeries_pow hω j)
    (epsF_mul_inv hω j)

/-- The ring map `A → k(s)⟦t⟧` of the generic point of `F_j` (Example 2.5.1, Step 6): `x ↦ -t s^2 ε_j^{-1}`, `y ↦ x (t + ω^j)` and `z ↦ x t s`, from `u = t` and `z'' = s`. -/
noncomputable def ringHomF : coordRing k →+* (FractionRing (Polynomial k))⟦X⟧ :=
  liftCoord (constSeries k) (xF ω j) (xF ω j * (PowerSeries.X + constSeries k ω ^ (j : ℕ)))
    (xF ω j * (PowerSeries.X * PowerSeries.C (varS k)))
    (eq_zero_xF hω j)

/-- **The divisorial point `|·|_{F_j}` of `F_j`** (Example 2.5.1, Step 6): `|f|_{F_j} = exp(-ord_{F_j}(f))`, the seminorm `exp(-ord_t)` of `k(s)⟦t⟧` pulled back along `Singularity.DFourOneIdeal.ringHomF`. -/
noncomputable def seminormF : MulRingSeminorm (coordRing k) :=
  comapSeminorm (ordSeminorm _ 1) (ringHomF hω j)

theorem seminormF_le_one (f : coordRing k) : seminormF hω j f ≤ 1 := by
  rw [seminormF, comapSeminorm_apply, ordSeminorm_apply]
  exact ordExp_le_one _

/-- `y_1 = t + ω^j` along `F_j`, so that `u = t = y_1 + ω^j` in characteristic 2. -/
theorem eq_add_pow_of_divisorF :
    PowerSeries.X = PowerSeries.X + constSeries k ω ^ (j : ℕ) + constSeries k ω ^ (j : ℕ) :=
  eq_add_add_of_divisorF _

/-- **`ord_{F_j}(x) = 1`** (Example 2.5.1, Step 6): `|x|_{F_j} = e^{-1}`. -/
theorem seminormF_x : seminormF hω j (xA k) = Real.exp (-1) := by
  rw [seminormF, comapSeminorm_apply, ringHomF, liftCoord_xA,
    seminorm_x_of_blowup (v := ordSeminorm _ 1) ordExp_le_one (xF_mul_epsF hω j) (by ring)
      (epsF_mul_inv hω j) (ordSeminorm_C 1 varS_ne_zero), ordSeminorm_X_one]

/-- **`ord_{F_j}(y) = 1`** (Example 2.5.1, Step 6): `|y|_{F_j} = e^{-1}`. -/
theorem seminormF_y : seminormF hω j (yA k) = Real.exp (-1) := by
  rw [seminormF, comapSeminorm_apply, ringHomF, liftCoord_yA,
    seminorm_y_of_blowup (v := ordSeminorm _ 1) ordExp_le_one (constSeries_omega hω)
      (eq_add_pow_of_divisorF j) (xF_mul_epsF hω j) (by ring) (epsF_mul_inv hω j)
      (ordSeminorm_C 1 varS_ne_zero)
      (by rw [ordSeminorm_X_one]; exact Real.exp_lt_one_iff.2 (by norm_num)),
    ordSeminorm_X_one]

/-- **`ord_{F_j}(z) = 2`** (Example 2.5.1, Step 6): `|z|_{F_j} = e^{-2}`. -/
theorem seminormF_z : seminormF hω j (zA k) = Real.exp (-2) := by
  rw [seminormF, comapSeminorm_apply, ringHomF, liftCoord_zA,
    seminorm_z_of_blowup (v := ordSeminorm _ 1) ordExp_le_one (xF_mul_epsF hω j) (by ring)
      (epsF_mul_inv hω j) (ordSeminorm_C 1 varS_ne_zero) rfl, ordSeminorm_X_one, exp_neg_one_sq]

/-- **`ord_{F_j}(y + ω^j x) = 2`** (Example 2.5.1, Step 6): `|y + ω^j x|_{F_j} = e^{-2}`. -/
theorem seminormF_linear :
    seminormF hω j (yA k + algebraMap k (coordRing k) ω ^ (j : ℕ) * xA k) = Real.exp (-2) := by
  rw [seminormF, comapSeminorm_apply, ringHomF, liftCoord_linear,
    seminorm_linear_of_blowup (v := ordSeminorm _ 1) ordExp_le_one (eq_add_pow_of_divisorF j)
      (xF_mul_epsF hω j) (by ring) (epsF_mul_inv hω j) (ordSeminorm_C 1 varS_ne_zero),
    ordSeminorm_X_one,
    exp_neg_one_sq]

/-- **`|·|_{F_j}` lies in `U_j`** (Example 2.5.1, Step 6). The divisorial point of `F_j` has `max(|x|, |y|, |z|) = e^{-1}`, so it is a point of the link, and `|y + ω^j x|_{F_j} = e^{-2} < e^{-1}`. -/
theorem seminormF_mem :
    max (max (seminormF hω j (xA k)) (seminormF hω j (yA k))) (seminormF hω j (zA k)) =
        Real.exp (-1) ∧
      seminormF hω j (yA k + algebraMap k (coordRing k) ω ^ (j : ℕ) * xA k) <
        Real.exp (-1) := by
  have h := lt_of_divisorF (v := ordSeminorm _ 1) ordExp_le_one (constSeries_omega hω)
    (eq_add_pow_of_divisorF j) (xF_mul_epsF hω j) (by ring) (epsF_mul_inv hω j) rfl
    (ordSeminorm_C 1 varS_ne_zero) ordSeminorm_X_one
  simp only [seminormF, comapSeminorm_apply, ringHomF, liftCoord_linear, liftCoord_xA,
    liftCoord_yA, liftCoord_zA]
  exact h

end DivisorF

end Divisorial

end Singularity.DFourOneIdeal
