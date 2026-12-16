/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.PointAction
import Singularity.Charts.Proof.EtaleIdentity
import Singularity.Charts.Proof.HenselFun

/-!
# Symbol lifts of coefficients

A Hensel system whose coefficients are Henselian functions, but not a ring map at every point, is
solved by lifting each coefficient to a variable of a free ring over `ℤ` (`Letter.symbolLift`),
solving there, and reading the solution back at real points. This file has the algebra of these
lifts, and two facts on renaming the variables of the ball ideal and of evaluation points.

## Main results

* `Letter.symbolLift`, `Letter.eval₂_symbolLift`: the lift of a polynomial and its evaluation.
* `Letter.mvMapCoeffs`, `Letter.eval₂_mvMapCoeffs_symbolLift`,
  `Letter.eval₂_jacobianDet_mvMapCoeffs_symbolLift`: lifting every coefficient of a system and
  of its Jacobian determinant.
* `Letter.rename_mem_ballCIdeal`, `Letter.evalPt_comp_rename`: renaming variables.

This is part of item B3.5 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

universe u

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

section Symbol

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The **symbol lift** of a polynomial over `R` to the free ring on symbols `R ⊕ Fin n`: each
coefficient `c` becomes the variable `X (inl c)`. Additive only after evaluation. -/
noncomputable def symbolLift (q : MvPolynomial (Fin n) R) : MvPolynomial (R ⊕ Fin n) ℤ :=
  ∑ d ∈ q.support, X (Sum.inl (q.coeff d)) * rename Sum.inr (monomial d 1)

theorem symbolLift_zero : symbolLift (0 : MvPolynomial (Fin n) R) = 0 := by simp [symbolLift]

/-- Evaluating the symbol lift at symbols that form a ring map on the constants is evaluating the
polynomial. -/
theorem eval₂_symbolLift {S : Type*} [CommRing S] (ρ : R →+* S) (w : Fin n → S)
    (v : R ⊕ Fin n → S) (hv : ∀ c, v (Sum.inl c) = ρ c) (hw : ∀ i, v (Sum.inr i) = w i)
    (q : MvPolynomial (Fin n) R) :
    eval₂ (Int.castRingHom S) v (symbolLift q) = eval₂ ρ w q := by
  have hw' : v ∘ Sum.inr = w := funext hw
  rw [symbolLift, eval₂_sum]
  conv_rhs => rw [q.as_sum, eval₂_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [eval₂_mul, eval₂_X, hv, eval₂_rename, hw', eval₂_monomial, eval₂_monomial, map_one, one_mul]

variable {A B : Type*} [CommRing A] [CommRing B] {σ : Type*}

/-- The polynomial with the coefficients of `P` mapped by `φ`, for any map `φ` with `φ 0 = 0`. -/
noncomputable def mvMapCoeffs (φ : A → B) (P : MvPolynomial σ A) : MvPolynomial σ B :=
  ∑ d ∈ P.support, monomial d (φ (P.coeff d))

theorem coeff_mvMapCoeffs {φ : A → B} (hφ : φ 0 = 0) (P : MvPolynomial σ A) (d : σ →₀ ℕ) :
    (mvMapCoeffs φ P).coeff d = φ (P.coeff d) := by
  classical
  by_cases h : P.coeff d = 0 <;> simp [mvMapCoeffs, coeff_monomial, h, hφ]

theorem map_mvMapCoeffs_eq_map {S : Type*} [CommRing S] {φ : A → B} (hφ : φ 0 = 0) (ψ : B →+* S)
    (χ : A →+* S) (h : ∀ a, ψ (φ a) = χ a) (P : MvPolynomial σ A) :
    map ψ (mvMapCoeffs φ P) = map χ P := by
  ext d
  rw [coeff_map, coeff_map, coeff_mvMapCoeffs hφ, h]

theorem jacobianDet_map (f : A →+* B) {m : ℕ} (G : Fin m → MvPolynomial (Fin m) A) :
    jacobianDet (fun i => map f (G i)) = map f (jacobianDet G) := by
  rw [jacobianDet, jacobianDet, RingHom.map_det]
  congr 1
  ext i j
  simp [pderiv_map]

/-- Evaluating with coefficients lifted to symbols and then by `ψ` is evaluating with `χ`, when
`ψ` and `χ` agree on the lifts. -/
theorem eval₂_mvMapCoeffs_symbolLift {S : Type*} [CommRing S] (ψ : MvPolynomial (R ⊕ Fin n) ℤ →+* S)
    (χ : MvPolynomial (Fin n) R →+* S) (h : ∀ q, ψ (symbolLift q) = χ q) (v : σ → S)
    (P : MvPolynomial σ (MvPolynomial (Fin n) R)) :
    eval₂ ψ v (mvMapCoeffs symbolLift P) = eval₂ χ v P := by
  rw [eval₂_eq_eval_map, map_mvMapCoeffs_eq_map symbolLift_zero ψ χ h, ← eval₂_eq_eval_map]

/-- The same for the Jacobian determinant of a square system. -/
theorem eval₂_jacobianDet_mvMapCoeffs_symbolLift {S : Type*} [CommRing S]
    (ψ : MvPolynomial (R ⊕ Fin n) ℤ →+* S) (χ : MvPolynomial (Fin n) R →+* S)
    (h : ∀ q, ψ (symbolLift q) = χ q) {m : ℕ} (v : Fin m → S)
    (G : Fin m → MvPolynomial (Fin m) (MvPolynomial (Fin n) R)) :
    eval₂ ψ v (jacobianDet fun i => mvMapCoeffs symbolLift (G i)) = eval₂ χ v (jacobianDet G) := by
  rw [eval₂_eq_eval_map, eval₂_eq_eval_map, ← jacobianDet_map, ← jacobianDet_map]
  simp only [map_mvMapCoeffs_eq_map symbolLift_zero ψ χ h]

end Symbol

variable {K : IntermediateField k (HahnSeries ℝ κ)}

section Rename

variable {m n : ℕ}

theorem rename_mem_ballCIdeal (σ : Fin m → Fin n) {q : MvPolynomial (Fin m) (unitBall K)}
    (hq : q ∈ HenselFun.ballCIdeal (unitBall K) m) :
    rename σ q ∈ HenselFun.ballCIdeal (unitBall K) n := by
  refine (Ideal.span_le (I := (HenselFun.ballCIdeal (unitBall K) n).comap
    (rename (R := unitBall K) σ))).2 ?_ hq
  rintro _ ⟨r, hr, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, rename_C]
  exact HenselFun.C_mem_ballCIdeal hr

theorem evalPt_comp_rename (P : unitBall K →+* Ω) (s : Fin n → Ω) (σ : Fin m → Fin n) :
    (HenselFun.evalPt P s).comp (rename (R := unitBall K) σ).toRingHom =
      HenselFun.evalPt P (s ∘ σ) :=
  RingHom.ext fun q => by simp [eval₂_rename]

end Rename

end Singularity.Charts.Letter
