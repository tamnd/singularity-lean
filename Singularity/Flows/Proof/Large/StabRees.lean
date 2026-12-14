/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Large.PowerSpan
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# The Rees ring of the degree filtration

This file is row B-1 of route B of the stability step of Statement F (#1434), the first part of the residue degree
bound.

Let `A = κ[X_1, …, X_e]`, filtered by total degree. Its Rees ring is `S = ⊕_d A_{≤ d} U^d ⊂ A[U]`, the subring
`κ[U, X_1 U, …, X_e U]`. This is the Rees ring of the degree filtration. It is not Mathlib's `reesAlgebra I` of an
ideal, whose degree `0` part is all of `A`. Here `S` is the image of the polynomial ring `κ[X_none, X_1, …, X_e]`
under `reesMap`, which sends `X_none` to `U` and `X_i` to `X_i U`. It sends a homogeneous polynomial `Q` of degree
`d` to `deh(Q) U^d`, where `deh` substitutes `1` for `X_none` (`Singularity.LargeField.dehomogenize`). So the
coefficient of `U^d` in the image of `σ` is the dehomogenized component of degree `d` of `σ`. It follows that the
image consists of the polynomials whose coefficient of `U^d` has total degree at most `d`, and that `reesMap` is
injective.

The point of `S` is integrality with degree weights. If `x` is a root of a monic `g` over `A` with
`deg g_i ≤ (deg g - i) m`, then `x U^m` is a root of the monic polynomial with coefficients `g_i U^{(deg g - i) m}`,
which lie in `S`. So `x U^m` is integral over `S` (`isIntegral_rees_of_weighted`).

## Source

The idea of bounding the residue degree through the integral closure of the Rees ring of the degree filtration follows
the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János Kollár
(https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.LargeField.Stab

variable (κ : Type*) [Field κ] (e : ℕ)

section Graded

open MvPolynomial

/-- **The Rees map of the degree filtration.** The `κ`-algebra map `κ[X_none, X_1, …, X_e] → κ[X_1, …, X_e][U]`
sending `X_none` to `U` and `X_i` to `X_i U`. Its image is the Rees ring `⊕_d A_{≤ d} U^d` of the filtration of
`A = κ[X_1, …, X_e]` by total degree, not the Rees algebra of an ideal. -/
noncomputable def reesMap : MvPolynomial (Option (Fin e)) κ →ₐ[κ] Polynomial (MvPolynomial (Fin e) κ) :=
  aeval fun o => Polynomial.C (Option.elim o 1 X) * Polynomial.X

variable {κ e}

/-- The degree of an exponent over `Option (Fin e)` is its `none` entry plus the degree of the rest. -/
private theorem degree_option (s : Option (Fin e) →₀ ℕ) : s.degree = s none + s.some.degree :=
  Finsupp.sum_option_index s (fun _ k => k) (fun _ => rfl) fun _ _ _ => rfl

private theorem eq_of_some_eq {s t : Option (Fin e) →₀ ℕ} (hd : s.degree = t.degree) (hs : s.some = t.some) :
    s = t := by
  have h1 : s.some.degree = t.some.degree := by rw [hs]
  ext o
  cases o with
  | none => have := degree_option s; have := degree_option t; omega
  | some i => rw [← Finsupp.some_apply, ← Finsupp.some_apply, hs]

private theorem dehomogenize_monomial (s : Option (Fin e) →₀ ℕ) (c : κ) :
    dehomogenize (Fin e) (monomial s c) = monomial s.some c := by
  rw [dehomogenize, aeval_monomial, Finsupp.prod_option_index _ _ (fun _ => pow_zero _)
    fun _ _ _ => pow_add _ _ _, monomial_eq]
  simp only [Option.elim, one_pow, one_mul, algebraMap_eq]

/-- The image of a monomial `c X^s` is `c X^{s'} U^{|s|}`, where `s'` forgets the exponent of `X_none`. -/
theorem reesMap_monomial (s : Option (Fin e) →₀ ℕ) (c : κ) :
    reesMap κ e (monomial s c) = Polynomial.monomial s.degree (monomial s.some c) := by
  rw [← dehomogenize_monomial, reesMap, aeval_monomial, dehomogenize, aeval_monomial,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [mul_pow, Finsupp.prod_mul, map_mul, map_finsuppProd, map_pow, Polynomial.algebraMap_apply,
    algebraMap_eq, mul_assoc]
  congr 2
  exact Finset.prod_pow_eq_pow_sum _ _ _

/-- A homogeneous polynomial `Q` of degree `d` goes to `deh(Q) U^d`. -/
theorem reesMap_of_isHomogeneous {Q : MvPolynomial (Option (Fin e)) κ} {d : ℕ} (hQ : Q.IsHomogeneous d) :
    reesMap κ e Q = Polynomial.monomial d (dehomogenize (Fin e) Q) := by
  rw [Q.as_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : s.degree = d := (hQ.degree_eq_sum_deg_support hs).symm
  rw [reesMap_monomial, dehomogenize_monomial, hd]

/-- The coefficient of `U^d` in the image of `σ` is the dehomogenized component of degree `d` of `σ`. -/
theorem coeff_reesMap (σ : MvPolynomial (Option (Fin e)) κ) (d : ℕ) :
    (reesMap κ e σ).coeff d = dehomogenize (Fin e) (homogeneousComponent d σ) := by
  have h : ∀ i, (reesMap κ e (homogeneousComponent i σ)).coeff d =
      if i = d then dehomogenize (Fin e) (homogeneousComponent i σ) else 0 := fun i => by
    rw [reesMap_of_isHomogeneous (homogeneousComponent_isHomogeneous i σ), Polynomial.coeff_monomial]
  conv_lhs => rw [← sum_homogeneousComponent σ]
  rw [map_sum, Polynomial.finsetSum_coeff]
  simp only [h, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hd
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]

/-- **The Rees ring is graded by degree.** The coefficient of `U^d` in an element of the Rees ring has total degree
at most `d`. -/
theorem totalDegree_coeff_reesMap_le (σ : MvPolynomial (Option (Fin e)) κ) (d : ℕ) :
    ((reesMap κ e σ).coeff d).totalDegree ≤ d := by
  rw [coeff_reesMap]
  exact (totalDegree_dehomogenize_le _).trans (homogeneousComponent_isHomogeneous d σ).totalDegree_le

/-- **The Rees ring is all of `⊕_d A_{≤ d} U^d`.** A polynomial over `A` whose coefficient of `U^d` has total degree
at most `d` for every `d` is in the image of `reesMap`. -/
theorem exists_reesMap_eq {f : Polynomial (MvPolynomial (Fin e) κ)} (hf : ∀ d, (f.coeff d).totalDegree ≤ d) :
    ∃ σ, reesMap κ e σ = f := by
  choose Q hQ hQd using fun d => exists_isHomogeneous_dehomogenize_eq (f.coeff d) (hf d)
  refine ⟨∑ d ∈ f.support, Q d, ?_⟩
  rw [map_sum]
  conv_rhs => rw [f.as_sum_support]
  exact Finset.sum_congr rfl fun d _ => by rw [reesMap_of_isHomogeneous (hQ d), hQd d]

/-- For `Q` homogeneous of degree `|s|`, the coefficient of `s'` in `deh(Q)` is the coefficient of `s` in `Q`. -/
private theorem coeff_dehomogenize_of_isHomogeneous {Q : MvPolynomial (Option (Fin e)) κ} {s : Option (Fin e) →₀ ℕ}
    (hQ : Q.IsHomogeneous s.degree) : (dehomogenize (Fin e) Q).coeff s.some = Q.coeff s := by
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, coeff_sum]
  simp only [dehomogenize_monomial, coeff_monomial]
  rw [Finset.sum_eq_single s (fun v hv hvs => ite_eq_right fun h =>
    hvs (eq_of_some_eq (hQ.degree_eq_sum_deg_support hv).symm h)) fun hs => by
      rw [ite_eq_left rfl, notMem_support_iff.mp hs], ite_eq_left rfl]

/-- The Rees map is injective. -/
theorem reesMap_injective : Function.Injective (reesMap κ e) := by
  refine (injective_iff_map_eq_zero (reesMap κ e)).2 fun σ hσ => ?_
  ext s
  have hQ := homogeneousComponent_isHomogeneous s.degree σ
  show σ.coeff s = 0
  calc σ.coeff s = (homogeneousComponent s.degree σ).coeff s := by
        rw [coeff_homogeneousComponent, ite_eq_left rfl]
    _ = (dehomogenize (Fin e) (homogeneousComponent s.degree σ)).coeff s.some :=
        (coeff_dehomogenize_of_isHomogeneous hQ).symm
    _ = 0 := by rw [← coeff_reesMap, hσ, Polynomial.coeff_zero]; rfl

end Graded

variable {κ e}

section Weighted

open Polynomial

/-- **Integrality with degree weights (R1).** Let `x` be a root of a monic `g` over `A = κ[X_1, …, X_e]` with
`deg g_i ≤ (deg g - i) m` for all `i`. Then `x U^m` is integral over the Rees ring of the degree filtration: its
monic equation has the coefficients `g_i U^{(deg g - i) m}`, which lie in the Rees ring by `exists_reesMap_eq`. -/
theorem isIntegral_rees_of_weighted {B : Type*} [CommRing B] [Algebra (MvPolynomial (Fin e) κ) B] {m : ℕ} {x : B}
    {g : Polynomial (MvPolynomial (Fin e) κ)} (hg : g.Monic)
    (hdeg : ∀ i, (g.coeff i).totalDegree ≤ (g.natDegree - i) * m) (hx : Polynomial.aeval x g = 0) :
    ((Polynomial.mapRingHom (algebraMap (MvPolynomial (Fin e) κ) B)).comp (reesMap κ e).toRingHom).IsIntegralElem
      (C x * X ^ m) := by
  have hσ : ∀ i : Fin g.natDegree, ∃ σ, reesMap κ e σ = C (g.coeff i) * X ^ ((g.natDegree - i) * m) :=
    fun i => exists_reesMap_eq fun d => by
      rw [coeff_C_mul_X_pow]
      split_ifs with h
      · rw [h]; exact hdeg i
      · simp
  choose σ hσ using hσ
  refine ⟨X ^ g.natDegree + ∑ i : Fin g.natDegree, C (σ i) * X ^ (i : ℕ), monic_X_pow_add (degree_sum_fin_lt σ), ?_⟩
  have hsum : x ^ g.natDegree + ∑ i : Fin g.natDegree, algebraMap _ B (g.coeff i) * x ^ (i : ℕ) = 0 := by
    conv_rhs => rw [← hx, hg.as_sum]
    simp only [map_add, map_sum, map_mul, aeval_X_pow, aeval_C, Finset.sum_range]
  have hterm : ∀ i : Fin g.natDegree, C (algebraMap _ B (g.coeff i)) * X ^ ((g.natDegree - i) * m) *
      (C x * X ^ m) ^ (i : ℕ) = C (algebraMap _ B (g.coeff i) * x ^ (i : ℕ)) * X ^ (m * g.natDegree) := fun i => by
    have : m * g.natDegree = (g.natDegree - i) * m + i * m := by
      rw [← add_mul, Nat.sub_add_cancel i.2.le, mul_comm]
    rw [this, pow_add, C_mul, C_pow, mul_pow, ← pow_mul]
    ring
  simp only [eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hσ, coe_mapRingHom, Polynomial.map_mul, map_C, Polynomial.map_pow,
    map_X, hterm]
  rw [← Finset.sum_mul, ← map_sum, mul_pow, ← C_pow, ← pow_mul, ← add_mul, ← map_add, hsum, map_zero, zero_mul]

end Weighted

/-- A sanity check of the binders: `0` is a root of the monic `T`, with weight `m = 0`. -/
example : ((Polynomial.mapRingHom (algebraMap (MvPolynomial (Fin 0) ℚ) (MvPolynomial (Fin 0) ℚ))).comp
    (reesMap ℚ 0).toRingHom).IsIntegralElem (Polynomial.C 0 * Polynomial.X ^ 0) :=
  isIntegral_rees_of_weighted Polynomial.monic_X (fun i => by
    rw [Polynomial.coeff_X]; split_ifs <;> simp) (by simp)

end Singularity.LargeField.Stab
