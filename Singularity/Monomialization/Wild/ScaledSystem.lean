/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The scaled square system

Item 4 of the Lean plan for the descent datum of the inside case (item W9b of Statement M), used
in the proof of `IsInsideDescentDatum` (`Wild/ChartUpDownIn.lean`). Let `G = (G_i)` be a square
system of polynomials over a commutative ring `R`, let `p` be a point with coordinates in `R`, let
`M` be the Jacobian matrix of `G` at `p` and `J = det M`. If `G(p) = J^2 g` with `g` in `R`, then
the scaled system `G~(Y) = G(p + J adj(M) Y) / J^2` has coefficients in `R`: its constant term is
`g`, its linear part is `Y`, and its part of degree `d + 2` is `J^d` times the part of degree
`d + 2` of `h ↦ G(p + h)` at `adj(M) Y`. Its Jacobian determinant at `Y` is
`det M(p + J adj(M) Y) / J`, and a root `q` of `G` gives the root `Y* = M (q - p) / J^2` of `G~`
with `p + J adj(M) Y* = q`.

## Main results

* `aeval_const_mul_of_isHomogeneous`: for a form `φ` of degree `n`, `φ(c x) = c^n φ(x)`.
* `aeval_homogeneousComponent_one`: the linear part of `φ` at `x` is `Σ_j φ_j x_j`, with `φ_j`
  the coefficient of `X_j`.
* `pderiv_aeval_eq_sum_mul_pderiv`: the chain rule for a substitution of polynomials.
* `shiftPoly`, `coeff_zero_shiftPoly`, `coeff_single_shiftPoly`: the polynomial `h ↦ φ(p + h)`,
  with constant term `φ(p)` and linear coefficients `(∂φ/∂X_j)(p)`.
* `jacobianAt`: the Jacobian matrix of a square system at a point.
* `scaledSystem`, `scaledPoint`: the scaled system `G~` and the point `p + J adj(M) Y`.
* `C_sq_mul_scaledSystem`: `J^2 G~ = G(p + J adj(M) X)` as polynomials.
* `aeval_scaledSystem`: `J^2 G~(Y) = G(p + J adj(M) Y)`.
* `jacobianAt_scaledSystem`, `det_jacobianAt_scaledSystem`: `J^2 jac G~(Y)` is
  `jac G(p + J adj(M) Y) J adj(M)`, so `J det jac G~(Y) = det jac G(p + J adj(M) Y)` over a domain.
* `scaledRoot`, `scaledPoint_scaledRoot`, `aeval_scaledSystem_scaledRoot`,
  `det_jacobianAt_scaledSystem_scaledRoot`: over a field, the root `Y* = M (q - p) / J^2` of `G~`
  for a root `q` of `G`, with `J det jac G~(Y*) = det jac G(q)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

namespace Singularity.Monomialization

section ScaledSystem

variable {R : Type*} [CommRing R] {σ : Type*}

/-- For a form `φ` of degree `n`, `φ(c x) = c^n φ(x)`. -/
theorem aeval_const_mul_of_isHomogeneous {S : Type*} [CommRing S] [Algebra R S]
    {φ : MvPolynomial σ R} {n : ℕ} (hφ : φ.IsHomogeneous n) (c : S) (x : σ → S) :
    aeval (fun j => c * x j) φ = c ^ n * aeval x φ := by
  conv_lhs => rw [φ.as_sum]
  conv_rhs => rw [φ.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hφ.degree_eq_sum_deg_support hα]
  ring

/-- A multi-index of degree one is a unit vector. -/
theorem exists_eq_single_of_degree_eq_one {d : σ →₀ ℕ} (hd : d.degree = 1) :
    ∃ j, d = Finsupp.single j 1 := by
  classical
  obtain ⟨j, hj⟩ : d.support.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => by
    rw [Finsupp.degree_apply, h, Finset.sum_empty] at hd
    exact zero_ne_one hd
  have hj1 : d j = 1 := le_antisymm ((Finsupp.le_degree j d).trans hd.le)
    (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hj))
  refine ⟨j, Finsupp.ext fun i => ?_⟩
  rw [Finsupp.single_apply]
  split_ifs with hij
  · rw [← hij, hj1]
  · by_contra hi
    have hsub : ({i, j} : Finset σ) ⊆ d.support := by
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨Finsupp.mem_support_iff.2 hi, hj⟩
    have h := Finset.sum_le_sum_of_subset (f := fun x => d x) hsub
    rw [Finset.sum_pair (Ne.symm hij), ← Finsupp.degree_apply, hd, hj1] at h
    omega

/-- The linear part of `φ` at `x` is `Σ_j φ_j x_j`, with `φ_j` the coefficient of `X_j`. -/
theorem aeval_homogeneousComponent_one [Fintype σ] {S : Type*} [CommRing S] [Algebra R S]
    (φ : MvPolynomial σ R) (x : σ → S) :
    aeval x (homogeneousComponent 1 φ) =
      ∑ j, algebraMap R S (φ.coeff (Finsupp.single j 1)) * x j := by
  classical
  have h : homogeneousComponent 1 φ =
      ∑ j, monomial (Finsupp.single j 1) (φ.coeff (Finsupp.single j 1)) := by
    ext d
    rw [coeff_homogeneousComponent, coeff_sum]
    simp only [coeff_monomial]
    split_ifs with hd
    · obtain ⟨j, rfl⟩ := exists_eq_single_of_degree_eq_one hd
      rw [Fintype.sum_eq_single j fun l hl => ?_]
      · simp
      · rw [ite_eq_right_iff]
        intro e
        exact absurd (Finsupp.single_left_injective one_ne_zero e) hl
    · refine (Finset.sum_eq_zero fun j _ => ?_).symm
      rw [ite_eq_right_iff]
      rintro rfl
      exact absurd (Finsupp.degree_single j 1) hd
  rw [h, map_sum]
  simp [aeval_monomial]

/-- The chain rule for a substitution of polynomials: `∂_j (f(φ)) = Σ_i (∂_i f)(φ) ∂_j φ_i`. -/
theorem pderiv_aeval_eq_sum_mul_pderiv [Fintype σ] (φ : σ → MvPolynomial σ R) (j : σ)
    (f : MvPolynomial σ R) :
    pderiv j (aeval φ f) = ∑ i, aeval φ (pderiv i f) * pderiv j (φ i) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, pderiv_X, map_add,
      add_mul, Finset.sum_add_distrib, Pi.single_apply]
    simp [Finset.mul_sum, mul_comm, mul_left_comm]

/-- The polynomial `h ↦ φ(p + h)`. -/
noncomputable def shiftPoly (p : σ → R) (φ : MvPolynomial σ R) : MvPolynomial σ R :=
  aeval (fun j => C (p j) + X j) φ

theorem aeval_shiftPoly {S : Type*} [CommRing S] [Algebra R S] (p : σ → R)
    (φ : MvPolynomial σ R) (y : σ → S) :
    aeval y (shiftPoly p φ) = aeval (fun j => algebraMap R S (p j) + y j) φ := by
  rw [shiftPoly, ← AlgHom.comp_apply, comp_aeval]
  simp only [map_add, aeval_C, aeval_X]

/-- The constant term of `h ↦ φ(p + h)` is `φ(p)`. -/
theorem coeff_zero_shiftPoly (p : σ → R) (φ : MvPolynomial σ R) :
    (shiftPoly p φ).coeff 0 = aeval p φ := by
  have h := aeval_shiftPoly p φ (0 : σ → R)
  rw [aeval_zero] at h
  change constantCoeff (shiftPoly p φ) = _
  simpa using h

theorem pderiv_shiftPoly [Fintype σ] (p : σ → R) (φ : MvPolynomial σ R) (j : σ) :
    pderiv j (shiftPoly p φ) = shiftPoly p (pderiv j φ) := by
  rw [shiftPoly, pderiv_aeval_eq_sum_mul_pderiv, Fintype.sum_eq_single j]
  · simp [shiftPoly]
  · intro l hl
    simp [pderiv_X_of_ne hl]

/-- The coefficient of `X_j` in `h ↦ φ(p + h)` is `(∂φ/∂X_j)(p)`. -/
theorem coeff_single_shiftPoly [Fintype σ] (p : σ → R) (φ : MvPolynomial σ R) (j : σ) :
    (shiftPoly p φ).coeff (Finsupp.single j 1) = aeval p (pderiv j φ) := by
  have h := coeff_pderiv (i := j) (shiftPoly p φ) 0
  rw [pderiv_shiftPoly, coeff_zero_shiftPoly] at h
  simpa using h.symm

/-- The Jacobian matrix `(∂G_i/∂X_j)(x)` of a square system `G` at a point `x`. -/
noncomputable def jacobianAt {S : Type*} [CommRing S] [Algebra R S] (G : σ → MvPolynomial σ R)
    (x : σ → S) : Matrix σ σ S :=
  Matrix.of fun i j => aeval x (pderiv j (G i))

theorem jacobianAt_apply {S : Type*} [CommRing S] [Algebra R S] (G : σ → MvPolynomial σ R)
    (x : σ → S) (i j : σ) : jacobianAt G x i j = aeval x (pderiv j (G i)) :=
  rfl

/-- For `c` in `R` and a polynomial `Φ`, the polynomial `Φ(c x)` is `Φ_0 + c Φ_1(x) + c^2 Φ'(x)`,
where `Φ'` is the sum of the terms `c^d Φ_(d+2)`. -/
theorem aeval_const_mul_eq (Φ : MvPolynomial σ R) (c : R) (A : σ → MvPolynomial σ R) :
    aeval (fun j => C c * A j) Φ = C (Φ.coeff 0) + C c * aeval A (homogeneousComponent 1 Φ) +
      C (c ^ 2) * ∑ d ∈ Finset.range (Φ.totalDegree + 1),
        C (c ^ d) * aeval A (homogeneousComponent (d + 2) Φ) := by
  have hsum : ∑ d ∈ Finset.range (Φ.totalDegree + 1 + 2), homogeneousComponent d Φ = Φ := by
    rw [Finset.sum_range_add, sum_homogeneousComponent, Finset.sum_eq_zero, add_zero]
    intro d _
    apply homogeneousComponent_eq_zero
    omega
  have hs : ∀ n, aeval (fun j => C c * A j) (homogeneousComponent n Φ) =
      C c ^ n * aeval A (homogeneousComponent n Φ) := fun n =>
    aeval_const_mul_of_isHomogeneous (homogeneousComponent_isHomogeneous n Φ) _ _
  have key : ∀ d, aeval (fun j => C c * A j) (homogeneousComponent (d + 1 + 1) Φ) =
      C (c ^ 2) * (C (c ^ d) * aeval A (homogeneousComponent (d + 2) Φ)) := fun d => by
    rw [hs, show d + 1 + 1 = d + 2 from rfl, map_pow, map_pow]
    ring
  conv_lhs => rw [← hsum]
  rw [map_sum, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_congr rfl fun d _ => key d, ← Finset.mul_sum, zero_add, hs 1, hs 0,
    homogeneousComponent_zero, aeval_C, algebraMap_eq]
  ring

variable [Fintype σ] [DecidableEq σ]

theorem sum_C_mul_sum_C_adjugate_mul_X (M : Matrix σ σ R) (i : σ) :
    ∑ j, C (M i j) * ∑ l, C (M.adjugate j l) * (X l : MvPolynomial σ R) = C M.det * X i := by
  have h : ∀ l, ∑ j, M i j * M.adjugate j l = M.det * (1 : Matrix σ σ R) i l := fun l => by
    rw [← Matrix.mul_apply, Matrix.mul_adjugate, Matrix.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum, ← mul_assoc, ← C_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← map_sum, h, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    apply_ite C, map_zero, ite_mul, zero_mul]
  simp

/-- The scaled system `G~(Y) = G(p + J adj(M) Y) / J^2`, for `M` the Jacobian matrix of `G` at
`p`, `J = det M` and `g = G(p) / J^2`: the sum of `g_i`, `Y_i` and the terms
`J^d Φ_(d+2)(adj(M) Y)`, where `Φ_n` is the part of degree `n` of `h ↦ G_i(p + h)`. -/
noncomputable def scaledSystem (G : σ → MvPolynomial σ R) (p g : σ → R) (i : σ) :
    MvPolynomial σ R :=
  C (g i) + X i + ∑ d ∈ Finset.range ((shiftPoly p (G i)).totalDegree + 1),
    C ((jacobianAt G p).det ^ d) *
      aeval (fun j => ∑ l, C ((jacobianAt G p).adjugate j l) * X l)
        (homogeneousComponent (d + 2) (shiftPoly p (G i)))

/-- The point `p + J adj(M) Y`, for `M` the Jacobian matrix of `G` at `p` and `J = det M`. -/
noncomputable def scaledPoint {S : Type*} [CommRing S] [Algebra R S] (G : σ → MvPolynomial σ R)
    (p : σ → R) (Y : σ → S) : σ → S :=
  fun j => algebraMap R S (p j) + algebraMap R S (jacobianAt G p).det *
    ∑ l, algebraMap R S ((jacobianAt G p).adjugate j l) * Y l

variable {G : σ → MvPolynomial σ R} {p g : σ → R}

/-- **The scaled system** (item 4 of the Lean plan for W9b): `J^2 G~ = G(p + J adj(M) X)` as
polynomials over `R`. -/
theorem C_sq_mul_scaledSystem (hg : ∀ i, (jacobianAt G p).det ^ 2 * g i = aeval p (G i))
    (i : σ) :
    C ((jacobianAt G p).det ^ 2) * scaledSystem G p g i = aeval (scaledPoint G p X) (G i) := by
  have h1 : aeval (scaledPoint G p X) (G i) = aeval (fun j => C (jacobianAt G p).det *
      ∑ l, C ((jacobianAt G p).adjugate j l) * X l) (shiftPoly p (G i)) := by
    rw [aeval_shiftPoly]
    rfl
  have hlin : aeval (fun j => ∑ l, C ((jacobianAt G p).adjugate j l) * X l)
      (homogeneousComponent 1 (shiftPoly p (G i))) = C (jacobianAt G p).det * X i := by
    rw [aeval_homogeneousComponent_one]
    simp_rw [coeff_single_shiftPoly, algebraMap_eq]
    exact sum_C_mul_sum_C_adjugate_mul_X (jacobianAt G p) i
  rw [h1, aeval_const_mul_eq, hlin, coeff_zero_shiftPoly, ← hg i, scaledSystem]
  simp only [map_mul, map_pow]
  ring

theorem aeval_aeval_scaledPoint {S : Type*} [CommRing S] [Algebra R S] (Y : σ → S)
    (φ : MvPolynomial σ R) :
    aeval Y (aeval (scaledPoint G p (X : σ → MvPolynomial σ R)) φ) =
      aeval (scaledPoint G p Y) φ := by
  rw [← AlgHom.comp_apply, comp_aeval]
  exact congrArg (fun x => aeval x φ) (funext fun j => by simp [scaledPoint])

/-- `J^2 G~(Y) = G(p + J adj(M) Y)`. -/
theorem aeval_scaledSystem {S : Type*} [CommRing S] [Algebra R S]
    (hg : ∀ i, (jacobianAt G p).det ^ 2 * g i = aeval p (G i)) (Y : σ → S) (i : σ) :
    algebraMap R S ((jacobianAt G p).det ^ 2) * aeval Y (scaledSystem G p g i) =
      aeval (scaledPoint G p Y) (G i) := by
  have h := congrArg (aeval Y) (C_sq_mul_scaledSystem hg i)
  rwa [map_mul, aeval_C, aeval_aeval_scaledPoint] at h

theorem pderiv_scaledPoint (j k : σ) :
    pderiv k (scaledPoint G p X j) =
      C (jacobianAt G p).det * C ((jacobianAt G p).adjugate j k) := by
  simp [scaledPoint, pderiv_X, Pi.single_apply]

/-- The Jacobian matrix of the scaled system: `J^2 jac G~(Y) = jac G(p + J adj(M) Y) J adj(M)`. -/
theorem jacobianAt_scaledSystem {S : Type*} [CommRing S] [Algebra R S]
    (hg : ∀ i, (jacobianAt G p).det ^ 2 * g i = aeval p (G i)) (Y : σ → S) :
    algebraMap R S ((jacobianAt G p).det ^ 2) • jacobianAt (scaledSystem G p g) Y =
      jacobianAt G (scaledPoint G p Y) * (algebraMap R S (jacobianAt G p).det •
        (jacobianAt G p).adjugate.map (algebraMap R S)) := by
  ext i k
  have h := congrArg (fun φ => aeval Y (pderiv k φ)) (C_sq_mul_scaledSystem hg i)
  simp only [pderiv_C_mul, map_mul, aeval_C, pderiv_aeval_eq_sum_mul_pderiv, map_sum,
    aeval_aeval_scaledPoint, pderiv_scaledPoint] at h
  simp only [Matrix.smul_apply, jacobianAt_apply, Matrix.mul_apply, Matrix.map_apply,
    smul_eq_mul, h]

/-- **The Jacobian determinant of the scaled system** (item 4 of the Lean plan for W9b): over a
domain with `J ≠ 0`, `J det jac G~(Y) = det jac G(p + J adj(M) Y)`. -/
theorem det_jacobianAt_scaledSystem {S : Type*} [CommRing S] [IsDomain S] [Algebra R S]
    (hg : ∀ i, (jacobianAt G p).det ^ 2 * g i = aeval p (G i))
    (hJ : algebraMap R S (jacobianAt G p).det ≠ 0) (Y : σ → S) :
    algebraMap R S (jacobianAt G p).det * (jacobianAt (scaledSystem G p g) Y).det =
      (jacobianAt G (scaledPoint G p Y)).det := by
  have h := congrArg Matrix.det (jacobianAt_scaledSystem hg Y)
  rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_smul, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, Matrix.det_adjugate, map_pow, map_pow] at h
  cases hn : Fintype.card σ with
  | zero =>
    have : IsEmpty σ := Fintype.card_eq_zero_iff.1 hn
    simp [Matrix.det_isEmpty]
  | succ n =>
    rw [hn, Nat.add_sub_cancel] at h
    apply mul_left_cancel₀ (pow_ne_zero (2 * n + 1) hJ)
    linear_combination h

/-- The root `Y* = M (q - p) / J^2` of the scaled system, for a point `q`. -/
noncomputable def scaledRoot {S : Type*} [Field S] [Algebra R S] (G : σ → MvPolynomial σ R)
    (p : σ → R) (q : σ → S) : σ → S :=
  fun j => (algebraMap R S (jacobianAt G p).det ^ 2)⁻¹ *
    ∑ l, algebraMap R S (jacobianAt G p j l) * (q l - algebraMap R S (p l))

/-- `p + J adj(M) Y* = q`. -/
theorem scaledPoint_scaledRoot {S : Type*} [Field S] [Algebra R S]
    (hJ : algebraMap R S (jacobianAt G p).det ≠ 0) (q : σ → S) :
    scaledPoint G p (scaledRoot G p q) = q := by
  funext j
  have hAM : ∀ m, ∑ l, algebraMap R S ((jacobianAt G p).adjugate j l) *
      algebraMap R S (jacobianAt G p l m) =
        if j = m then algebraMap R S (jacobianAt G p).det else 0 := fun m => by
    simp_rw [← map_mul, ← map_sum, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hsum : ∑ l, algebraMap R S ((jacobianAt G p).adjugate j l) *
      scaledRoot G p q l = (algebraMap R S (jacobianAt G p).det ^ 2)⁻¹ *
        (algebraMap R S (jacobianAt G p).det * (q j - algebraMap R S (p j))) := by
    simp only [scaledRoot, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ m, ∑ l, algebraMap R S ((jacobianAt G p).adjugate j l) *
        ((algebraMap R S (jacobianAt G p).det ^ 2)⁻¹ * (algebraMap R S (jacobianAt G p l m) *
          (q m - algebraMap R S (p m)))) =
        (algebraMap R S (jacobianAt G p).det ^ 2)⁻¹ * ((∑ l, algebraMap R S
          ((jacobianAt G p).adjugate j l) * algebraMap R S (jacobianAt G p l m)) *
            (q m - algebraMap R S (p m))) := fun m => by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp_rw [this, hAM, ite_mul, zero_mul, mul_ite, mul_zero]
    simp
  simp only [scaledPoint, hsum]
  field_simp
  ring

/-- **The root of the scaled system** (item 4 of the Lean plan for W9b): over a field with
`J ≠ 0`, a root `q` of `G` gives the root `Y* = M (q - p) / J^2` of `G~`. -/
theorem aeval_scaledSystem_scaledRoot {S : Type*} [Field S] [Algebra R S]
    (hg : ∀ i, (jacobianAt G p).det ^ 2 * g i = aeval p (G i))
    (hJ : algebraMap R S (jacobianAt G p).det ≠ 0) {q : σ → S} (hq : ∀ i, aeval q (G i) = 0)
    (i : σ) : aeval (scaledRoot G p q) (scaledSystem G p g i) = 0 := by
  have h := aeval_scaledSystem hg (scaledRoot G p q) i
  rw [scaledPoint_scaledRoot hJ, hq, map_pow] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero 2 hJ)

/-- The Jacobian determinant of the scaled system at its root: `J det jac G~(Y*) = det jac G(q)`. -/
theorem det_jacobianAt_scaledSystem_scaledRoot {S : Type*} [Field S] [Algebra R S]
    (hg : ∀ i, (jacobianAt G p).det ^ 2 * g i = aeval p (G i))
    (hJ : algebraMap R S (jacobianAt G p).det ≠ 0) (q : σ → S) :
    algebraMap R S (jacobianAt G p).det * (jacobianAt (scaledSystem G p g) (scaledRoot G p q)).det =
      (jacobianAt G q).det := by
  rw [det_jacobianAt_scaledSystem hg hJ, scaledPoint_scaledRoot hJ]

end ScaledSystem

end Singularity.Monomialization
