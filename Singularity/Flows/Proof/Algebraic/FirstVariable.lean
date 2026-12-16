/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Singularity.Flows.Proof.Algebraic.Homogenization

/-!
# Inverting the first variable of a polynomial ring

Let `R = κ[x₀, xᵢ]` be the polynomial ring over a domain `κ` in the variables `Option σ`, where
`x₀` is the variable `none`, and let `F` be a field containing `R`. Write `t` for the image of
`x₀` in `F`. The substitution `x₀ ↦ t⁻¹`, `xᵢ ↦ xᵢ t⁻¹` is a second map `φ : R → F`, and it
behaves like the inclusion: it is injective and `F` is a fraction field of `R` through it.

The two maps are exchanged by a reflection. For `deg P ≤ N`, homogenize `P` with the extra
variable `X`, reverse its coefficients at degree `N` and put `x₀` for `X`. The result `P^♭` has
total degree at most `N`, and in `F` it satisfies `φ(P^♭) tᴺ = P` and `P^♭ = tᴺ φ(P)`. So a
polynomial of degree at most `N` turns into a value of `φ` after division by `tᴺ`, and weighted
degree bounds turn into integrality through `φ`.

## Main results

* `Singularity.AlgebraAux.invertFirst`: the map `φ`.
* `Singularity.AlgebraAux.reflectFirst`: the reflection `P^♭` at degree `N`, with
  `totalDegree_reflectFirst_le`, `invertFirst_reflectFirst_mul_pow` and
  `algebraMap_reflectFirst`.
* `Singularity.AlgebraAux.invertFirst_injective` and
  `Singularity.AlgebraAux.isFractionRing_invertFirst`: `F` is a fraction field of `R` through `φ`.
* `Singularity.AlgebraAux.totalDegree_le_of_algebraMap_eq_mul_pow`: if `c = φ(P) tᴺ` in `F`, then
  `deg c ≤ N`.
* `Singularity.AlgebraAux.exists_monic_eval₂_invertFirst`: if `x` is weighted integral of weight
  `m` over `R`, then `x / tᵐ` is a root of a monic polynomial over `R` mapped by `φ`.

## Proof

Evaluating the homogenization of `P` at a point `s` with coefficients through `g` gives `P` at
`x₀ = s`, `xᵢ = g(xᵢ) s`. With `g = φ` and `s = t` this is the inclusion, and with `g` the
inclusion and `s = t⁻¹` it is `φ`. Mathlib's identity `f^♭(1/s) sᴺ = f(s)` for the reversed
polynomial then gives the two identities. If `φ(P) = 0`, then `P^♭ = 0` in `F`, so `P = 0`. A
quotient `a / b` in `F` is `φ(a^♭ x₀ᵇ) / φ(b^♭ x₀ᵃ)` with `a, b` the degrees. For the degree bound,
`c x₀ᴹ = x₀ᴺ P^♭` in `R` with `M = deg P`. For integrality, scaling the roots of `Q` by `t⁻ᵐ`
divides the coefficient of `Xⁱ` by `t^((n - i) m)`, which turns it into a value of `φ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.AlgebraAux

open Polynomial

section Reflect

variable {σ κ : Type*} [CommRing κ]

/-- Evaluating the homogenization of `P` at `s` through `g` evaluates `P` at `x₀ = s` and
`xᵢ = g(xᵢ) s`. -/
theorem eval₂_homogenization {S : Type*} [CommRing S] (g : MvPolynomial σ κ →+* S) (s : S)
    (P : MvPolynomial (Option σ) κ) :
    (homogenization P).eval₂ g s = MvPolynomial.eval₂ (g.comp MvPolynomial.C)
      (fun o => o.elim s fun i => g (MvPolynomial.X i) * s) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [homogenization]
  | add p q hp hq => rw [map_add, eval₂_add, hp, hq, MvPolynomial.eval₂_add]
  | mul_X p o hp =>
    rw [map_mul, eval₂_mul, hp, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    cases o <;> simp [homogenization]

/-- The homogenization of `P` has degree at most the total degree of `P`. -/
theorem natDegree_homogenization_le (P : MvPolynomial (Option σ) κ) :
    (homogenization P).natDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [homogenization, MvPolynomial.aeval_monomial, Polynomial.algebraMap_apply]
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun o _ => natDegree_pow_le.trans ?_)
    (MvPolynomial.le_totalDegree hm)
  refine mul_le_of_le_one_right (Nat.zero_le _) ?_
  cases o
  · exact natDegree_X_le
  · exact (natDegree_C_mul_le _ _).trans natDegree_X_le

variable (σ κ) in
/-- The reflection of `P` at degree `N`: homogenize, reverse the coefficients at degree `N`, and
put the first variable back for the extra one. For `deg P ≤ N` it is `x₀ᴺ P(1/x₀, xᵢ/x₀)`. -/
noncomputable def reflectFirst (N : ℕ) (P : MvPolynomial (Option σ) κ) :
    MvPolynomial (Option σ) κ :=
  (reflect N (homogenization P)).eval₂ (MvPolynomial.rename some).toRingHom (MvPolynomial.X none)

/-- The reflection at degree `N` has total degree at most `N`. -/
theorem totalDegree_reflectFirst_le [Nontrivial κ] {N : ℕ} {P : MvPolynomial (Option σ) κ}
    (hP : P.totalDegree ≤ N) : (reflectFirst σ κ N P).totalDegree ≤ N := by
  have hdeg : (reflect N (homogenization P)).natDegree < N + 1 := by
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_)
    rw [coeff_reflect, revAt_eq_self_of_lt hi]
    exact coeff_eq_zero_of_natDegree_lt
      ((natDegree_homogenization_le P).trans_lt ((hP.trans_lt (by exact_mod_cast hi))))
  rw [reflectFirst, eval₂_eq_sum_range' _ hdeg]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  have hi : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [coeff_reflect, revAt_le hi, MvPolynomial.totalDegree_X_pow]
  have := (MvPolynomial.totalDegree_rename_le some _).trans
    (totalDegree_coeff_homogenization_le P (N - i))
  exact (Nat.add_le_add_right this i).trans (Nat.sub_add_cancel hi).le

end Reflect

section Field

variable {σ κ F : Type*} [CommRing κ] [IsDomain κ] [Field F]
  [Algebra (MvPolynomial (Option σ) κ) F]

variable (σ κ F) in
/-- The image `t` of the first variable in `F`. -/
noncomputable def firstValue : F :=
  algebraMap (MvPolynomial (Option σ) κ) F (MvPolynomial.X none)

variable (σ κ F) in
/-- The second map `κ[x₀, xᵢ] → F`: constants as before, `x₀ ↦ t⁻¹` and `xᵢ ↦ xᵢ t⁻¹`. -/
noncomputable def invertFirst : MvPolynomial (Option σ) κ →+* F :=
  MvPolynomial.eval₂Hom ((algebraMap (MvPolynomial (Option σ) κ) F).comp MvPolynomial.C) fun o =>
    o.elim (firstValue σ κ F)⁻¹ fun i =>
      algebraMap (MvPolynomial (Option σ) κ) F (MvPolynomial.X (some i)) * (firstValue σ κ F)⁻¹

omit [IsDomain κ] in
/-- The second map sends the first variable to `t⁻¹`. -/
@[simp]
theorem invertFirst_X_none :
    invertFirst σ κ F (MvPolynomial.X none) = (firstValue σ κ F)⁻¹ := by
  simp [invertFirst]

omit [IsDomain κ] in
/-- The second map is the homogenization evaluated at `t⁻¹`. -/
theorem eval₂_homogenization_inv (P : MvPolynomial (Option σ) κ) :
    (homogenization P).eval₂ ((algebraMap _ F).comp (MvPolynomial.rename some).toRingHom)
      (firstValue σ κ F)⁻¹ = invertFirst σ κ F P := by
  rw [eval₂_homogenization, invertFirst, MvPolynomial.coe_eval₂Hom]
  congr 1
  · ext a
    simp
  · funext o
    cases o <;> simp

variable (hinj : Function.Injective (algebraMap (MvPolynomial (Option σ) κ) F))
include hinj

/-- The first variable has a nonzero image. -/
theorem firstValue_ne_zero : firstValue σ κ F ≠ 0 :=
  (map_ne_zero_iff _ hinj).2 (MvPolynomial.X_ne_zero _)

/-- The homogenization evaluated at `t` through the second map is the inclusion. -/
theorem eval₂_homogenization_first (P : MvPolynomial (Option σ) κ) :
    (homogenization P).eval₂ ((invertFirst σ κ F).comp (MvPolynomial.rename some).toRingHom)
      (firstValue σ κ F) = algebraMap _ F P := by
  have ht := firstValue_ne_zero hinj
  rw [eval₂_homogenization]
  refine RingHom.congr_fun (MvPolynomial.ringHom_ext (f := MvPolynomial.eval₂Hom _ _)
    (g := algebraMap _ F) (fun a => ?_) fun o => ?_) P
  · simp [invertFirst]
  · cases o
    · simp [firstValue]
    · simp [invertFirst, ht]

/-- The second map undoes the reflection: `φ(P^♭) tᴺ = P` for `deg P ≤ N`. -/
theorem invertFirst_reflectFirst_mul_pow {N : ℕ} {P : MvPolynomial (Option σ) κ}
    (hP : P.totalDegree ≤ N) :
    invertFirst σ κ F (reflectFirst σ κ N P) * firstValue σ κ F ^ N = algebraMap _ F P := by
  let _ : Invertible (firstValue σ κ F) := invertibleOfNonzero (firstValue_ne_zero hinj)
  have h := eval₂_reflect_mul_pow ((invertFirst σ κ F).comp (MvPolynomial.rename some).toRingHom)
    (firstValue σ κ F) N (homogenization P) ((natDegree_homogenization_le P).trans hP)
  rw [invOf_eq_inv, eval₂_homogenization_first hinj] at h
  rw [reflectFirst, hom_eval₂, invertFirst_X_none, h]

/-- The inclusion of the reflection: `P^♭ = tᴺ φ(P)` for `deg P ≤ N`. -/
theorem algebraMap_reflectFirst {N : ℕ} {P : MvPolynomial (Option σ) κ}
    (hP : P.totalDegree ≤ N) :
    algebraMap _ F (reflectFirst σ κ N P) = firstValue σ κ F ^ N * invertFirst σ κ F P := by
  have ht := firstValue_ne_zero hinj
  let _ : Invertible (firstValue σ κ F)⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
  have h := eval₂_reflect_mul_pow ((algebraMap _ F).comp (MvPolynomial.rename some).toRingHom)
    (firstValue σ κ F)⁻¹ N (homogenization P) ((natDegree_homogenization_le P).trans hP)
  rw [invOf_eq_inv, inv_inv, eval₂_homogenization_inv] at h
  rw [← h, reflectFirst, hom_eval₂, inv_pow, mul_comm, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ ht), mul_one]
  rfl

/-- The second map is injective. -/
theorem invertFirst_injective : Function.Injective (invertFirst σ κ F) := by
  refine (injective_iff_map_eq_zero _).2 fun P hP => hinj ?_
  have h0 : reflectFirst σ κ P.totalDegree P = 0 :=
    hinj (by rw [algebraMap_reflectFirst hinj le_rfl, hP, mul_zero, map_zero])
  rw [← invertFirst_reflectFirst_mul_pow hinj (le_refl P.totalDegree), h0, map_zero, zero_mul,
    map_zero]

omit hinj in
/-- An injective map from a ring to a field that reaches every element as a quotient of two
values makes the field a fraction field. -/
theorem isFractionRing_of_forall_eq_div {R K : Type*} [CommRing R] [Field K] (f : R →+* K)
    (hf : Function.Injective f) (h : ∀ z : K, ∃ a b, z = f a / f b) :
    @IsFractionRing R _ K _ f.toAlgebra := by
  let _ : Algebra R K := f.toAlgebra
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).2 hf
  exact IsFractionRing.of_field R K h

omit hinj in
/-- `F` is a fraction field of `κ[x₀, xᵢ]` through the second map. -/
theorem isFractionRing_invertFirst [IsFractionRing (MvPolynomial (Option σ) κ) F] :
    @IsFractionRing _ _ F _ (invertFirst σ κ F).toAlgebra := by
  have hinj := IsFractionRing.injective (MvPolynomial (Option σ) κ) F
  have ht := firstValue_ne_zero hinj
  refine isFractionRing_of_forall_eq_div _ (invertFirst_injective hinj) fun z => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Option σ) κ) z
  refine ⟨reflectFirst σ κ a.totalDegree a * MvPolynomial.X none ^ b.totalDegree,
    reflectFirst σ κ b.totalDegree b * MvPolynomial.X none ^ a.totalDegree, ?_⟩
  rw [← invertFirst_reflectFirst_mul_pow hinj (le_refl a.totalDegree),
    ← invertFirst_reflectFirst_mul_pow hinj (le_refl b.totalDegree)]
  simp only [map_mul, map_pow, invertFirst_X_none, inv_pow]
  field_simp

/-- **Degree bound.** If `c = φ(P) tᴺ` in `F`, then `c` has total degree at most `N`. -/
theorem totalDegree_le_of_algebraMap_eq_mul_pow {c P : MvPolynomial (Option σ) κ} {N : ℕ}
    (h : algebraMap _ F c = invertFirst σ κ F P * firstValue σ κ F ^ N) : c.totalDegree ≤ N := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have e : c * MvPolynomial.X none ^ P.totalDegree =
      MvPolynomial.X none ^ N * reflectFirst σ κ P.totalDegree P := hinj <| by
    rw [map_mul, map_mul, h, algebraMap_reflectFirst hinj le_rfl, map_pow, map_pow]
    change _ * firstValue σ κ F ^ _ = firstValue σ κ F ^ N * _
    ring
  have h1 := congrArg MvPolynomial.totalDegree e
  rw [MvPolynomial.totalDegree_mul_of_isDomain hc (pow_ne_zero _ (MvPolynomial.X_ne_zero _)),
    MvPolynomial.totalDegree_X_pow] at h1
  have h2 := (MvPolynomial.totalDegree_mul (MvPolynomial.X none ^ N)
    (reflectFirst σ κ P.totalDegree P)).trans (Nat.add_le_add
    (MvPolynomial.totalDegree_X_pow (R := κ) none N).le (totalDegree_reflectFirst_le le_rfl))
  omega

/-- **Integrality after scaling.** If `x` is weighted integral of weight `m` over
`κ[x₀, xᵢ]`, then `x / tᵐ` is a root of a monic polynomial over `κ[x₀, xᵢ]` mapped by `φ`. -/
theorem exists_monic_eval₂_invertFirst {L : Type*} [Field L] [Algebra F L]
    [Algebra (MvPolynomial (Option σ) κ) L] [IsScalarTower (MvPolynomial (Option σ) κ) F L]
    {m : ℕ} {x : L} (hx : IsWeightedIntegral (Option σ) κ m x) :
    ∃ P : Polynomial (MvPolynomial (Option σ) κ), P.Monic ∧
      P.eval₂ ((algebraMap F L).comp (invertFirst σ κ F))
        (algebraMap F L (firstValue σ κ F ^ m)⁻¹ * x) = 0 := by
  obtain ⟨Q, hQ, hQm, hQx⟩ := hx
  have ht := firstValue_ne_zero hinj
  have hGx : (Q.map (algebraMap _ F)).eval₂ (algebraMap F L) x = 0 := by
    rw [eval₂_map, ← IsScalarTower.algebraMap_eq, ← aeval_def, hQx]
  have hlift : (Q.map (algebraMap _ F)).scaleRoots (firstValue σ κ F ^ m)⁻¹ ∈
      lifts (invertFirst σ κ F) := by
    refine (lifts_iff_coeff_lifts _).2 fun i => ?_
    have hdeg : (Q.coeff i).totalDegree ≤ (Q.natDegree - i) * m := by
      rcases le_or_gt i Q.natDegree with hi | hi
      · exact hQm.totalDegree_coeff_le hi
      · rw [coeff_eq_zero_of_natDegree_lt hi, MvPolynomial.totalDegree_zero]
        exact Nat.zero_le _
    refine ⟨reflectFirst σ κ ((Q.natDegree - i) * m) (Q.coeff i), ?_⟩
    rw [coeff_scaleRoots, coeff_map, hQ.natDegree_map, ← invertFirst_reflectFirst_mul_pow hinj hdeg,
      inv_pow, ← pow_mul, mul_comm m, mul_inv_cancel_right₀ (pow_ne_zero _ ht)]
  obtain ⟨P, hPS, -, hPm⟩ :=
    lifts_and_natDegree_eq_and_monic hlift ((monic_scaleRoots_iff _).2 (hQ.map _))
  refine ⟨P, hPm, ?_⟩
  rw [← eval₂_map, hPS]
  exact scaleRoots_eval₂_eq_zero _ hGx

end Field

end Singularity.AlgebraAux
