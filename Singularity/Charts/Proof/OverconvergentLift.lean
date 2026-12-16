/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.OverconvergentNewton

/-!
# Near-diagonal Hensel systems and finite coefficient sets

A square system over a ring `A` that is a unit times the variables plus terms in `I` is a Hensel
system of `(A, I)` with root `0`. Over the closed unit ball `𝒪` of a subfield `L` of `Ω`, the
coefficients of a polynomial over `𝒪[X₁, …, X_e]` form a finite subset of `L`, and over every
subring of `𝒪` that contains this set the polynomial comes from a polynomial over the subring. The
small elements of `𝒪` form a radical ideal, and a polynomial that is a unit modulo the small
coefficients is a unit of `𝒪` plus small coefficients.

## Main statements

* `HenselSystem.ofNearDiag`: a square system that is a unit times the variables plus small terms
  is a Hensel system with root `0`.
* `HenselFun.exists_map_map_eq`: a polynomial over `𝒪[X]` comes from a polynomial over every
  subring of `𝒪` that contains its finite set of coefficients.
* `HenselFun.exists_isUnit_sub_hasSmallCoeffs`: a unit modulo the small coefficients is a unit
  of `𝒪` plus small coefficients.

This is part of item O3 of block B2 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Charts

section NearDiag

variable {A : Type*} [CommRing A] {I : Ideal A} {m : ℕ}

/-- A polynomial with coefficients in `I` has constant term in `I`. -/
theorem aeval_zero_mem_of_mem_map {q : MvPolynomial (Fin m) A} (hq : q ∈ Ideal.map C I) :
    aeval (0 : Fin m → A) q ∈ I := by
  rw [aeval_zero, Algebra.algebraMap_self, RingHom.id_apply, constantCoeff_eq]
  exact mem_map_C_iff.1 hq 0

/-- A polynomial with coefficients in `I` has partial derivatives with constant terms in `I`. -/
theorem aeval_zero_pderiv_mem_of_mem_map {q : MvPolynomial (Fin m) A}
    (hq : q ∈ Ideal.map C I) (b : Fin m) : aeval (0 : Fin m → A) (pderiv b q) ∈ I := by
  unfold Ideal.map at hq
  induction hq using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, -, rfl⟩ := hx
    rw [pderiv_C, map_zero]
    exact I.zero_mem
  | add x y _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | zero => simp
  | smul a x hx' ih =>
    rw [smul_eq_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
    exact add_mem (Ideal.mul_mem_left _ _ ih)
      (Ideal.mul_mem_right _ _ (aeval_zero_mem_of_mem_map hx'))

/-- A square system that is a unit `c` times the variables plus terms with coefficients in `I` is
a Hensel system with root `0`. -/
noncomputable def HenselSystem.ofNearDiag (H : Fin m → MvPolynomial (Fin m) A) (c c' : A)
    (hcc : c * c' = 1) (hH : ∀ i, H i - C c * X i ∈ Ideal.map C I) : HenselSystem A I where
  y₀ := 0
  m := m
  G := H
  hG i := by
    have h := aeval_zero_mem_of_mem_map (hH i)
    rwa [map_sub, map_mul, aeval_X, Pi.zero_apply, mul_zero, sub_zero] at h
  hJ := by
    refine ⟨c' ^ m, ?_⟩
    rw [HenselFun.aeval_jacobianDet]
    set N := Matrix.of fun a b => aeval (0 : Fin m → A) (pderiv b (H a)) with hN
    have hNab : ∀ a b, N a b - (c • (1 : Matrix (Fin m) (Fin m) A)) a b ∈ I := fun a b => by
      have h := aeval_zero_pderiv_mem_of_mem_map (hH a) b
      rw [map_sub, Derivation.leibniz, pderiv_C, smul_zero, add_zero, pderiv_X, smul_eq_mul,
        map_sub, map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at h
      convert h using 1
      rw [hN, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, Pi.single_apply, smul_eq_mul]
      rcases eq_or_ne a b with rfl | hab
      · simp
      · simp [hab]
    have h1 : (Ideal.Quotient.mk I).mapMatrix N =
        (Ideal.Quotient.mk I).mapMatrix (c • (1 : Matrix (Fin m) (Fin m) A)) := by
      ext a b
      exact Ideal.Quotient.eq.2 (hNab a b)
    have h2 : N.det - c ^ m ∈ I := by
      have h3 := Ideal.Quotient.eq.1 (by rw [RingHom.map_det, RingHom.map_det, h1] :
        Ideal.Quotient.mk I N.det = Ideal.Quotient.mk I (c • (1 : Matrix (Fin m) (Fin m) A)).det)
      rwa [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at h3
    rw [show N.det * c' ^ m - 1 = (N.det - c ^ m) * c' ^ m + ((c * c') ^ m - 1) by ring, hcc,
      one_pow, sub_self, add_zero]
    exact Ideal.mul_mem_right _ _ h2

/-- Evaluating after the substitution `Y = y + ϖ W` is evaluating at `π y + π ϖ W`. -/
theorem eval₂_aeval_shift {B : Type*} [CommRing B] (π : A →+* B) (y : Fin m → A) (ϖ : A)
    (W : Fin m → B) (q : MvPolynomial (Fin m) A) :
    eval₂ π W (aeval (fun l => C (y l) + C ϖ * X l) q) =
      eval₂ π (fun l => π (y l) + π ϖ * W l) q := by
  induction q using MvPolynomial.induction_on with
  | mul_X p n hp => simp only [map_mul, eval₂_mul, hp, aeval_X, eval₂_add, eval₂_C, eval₂_X]
  | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
  | C a => simp

end NearDiag

namespace HenselFun

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

local notation "Ω" => HahnSeries ℝ κ

local notation "𝒪" => Valuation.integer (absVal.comap (algebraMap L (HahnSeries ℝ κ)))

section Points

/-- Evaluating after scaling the variables by `ν` is evaluating at the scaled tuple. -/
theorem evalPt_comp_aeval {R : Subring L} {e : ℕ} (P : R →+* Ω) (s : Fin e → Ω) (ν : R) :
    (evalPt P s).comp (aeval fun l => C ν * X l : MvPolynomial (Fin e) R →ₐ[R] _).toRingHom =
      evalPt P fun l => P ν * s l :=
  MvPolynomial.ringHom_ext (fun a => by simp [evalPt_apply]) fun l => by simp [evalPt_apply]

end Points

section Lift

open scoped Classical in
/-- The coefficients in `L` of the coefficients of `F`. -/
noncomputable def coeffSet {σ τ : Type*} (F : MvPolynomial τ (MvPolynomial σ 𝒪)) : Finset L :=
  F.support.biUnion fun w => (F.coeff w).support.image fun d => (((F.coeff w).coeff d : 𝒪) : L)

open scoped Classical in
theorem coeff_mem_coeffSet {σ τ : Type*} (F : MvPolynomial τ (MvPolynomial σ 𝒪)) (w : τ →₀ ℕ)
    (d : σ →₀ ℕ) (h : (F.coeff w).coeff d ≠ 0) :
    (((F.coeff w).coeff d : 𝒪) : L) ∈ coeffSet F := by
  unfold coeffSet
  simp only [Finset.mem_biUnion, Finset.mem_image]
  refine ⟨w, ?_, d, ?_, rfl⟩
  · exact MvPolynomial.mem_support_iff.2 fun h0 => h (by simp [h0])
  · rwa [MvPolynomial.mem_support_iff]

open scoped Classical in
theorem absVal_le_one_of_mem_coeffSet {σ τ : Type*} {F : MvPolynomial τ (MvPolynomial σ 𝒪)}
    {x : L} (hx : x ∈ coeffSet F) : absVal (x : Ω) ≤ 1 := by
  unfold coeffSet at hx
  simp only [Finset.mem_biUnion, Finset.mem_image] at hx
  obtain ⟨w, -, d, -, rfl⟩ := hx
  exact ((F.coeff w).coeff d).2

/-- A polynomial whose coefficients have coefficients in a subring `R` comes from `R`. -/
theorem exists_map_map_eq {σ τ : Type*} {R : Subring L} (hR : R ≤ 𝒪)
    (F : MvPolynomial τ (MvPolynomial σ 𝒪)) (hF : (↑(coeffSet F) : Set L) ⊆ R) :
    ∃ F' : MvPolynomial τ (MvPolynomial σ R),
      MvPolynomial.map (MvPolynomial.map (Subring.inclusion hR)) F' = F := by
  have hmem : ∀ w d, (((F.coeff w).coeff d : 𝒪) : L) ∈ R := fun w d => by
    by_cases h : (F.coeff w).coeff d = 0
    · rw [h]
      exact R.zero_mem
    · exact hF (coeff_mem_coeffSet F w d h)
  have hq : ∀ w, MvPolynomial.map (Subring.inclusion hR)
      (∑ d ∈ (F.coeff w).support, monomial d (⟨_, hmem w d⟩ : R)) = F.coeff w := fun w => by
    rw [map_sum]
    conv_rhs => rw [(F.coeff w).as_sum]
    exact Finset.sum_congr rfl fun d _ => by rw [map_monomial]; rfl
  refine ⟨∑ w ∈ F.support, monomial w
    (∑ d ∈ (F.coeff w).support, monomial d (⟨_, hmem w d⟩ : R)), ?_⟩
  rw [map_sum]
  conv_rhs => rw [F.as_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [map_monomial, hq]

theorem coe_coeff_coeff_of_map_map {σ τ : Type*} {R : Subring L} (hR : R ≤ 𝒪)
    {F' : MvPolynomial τ (MvPolynomial σ R)} {F : MvPolynomial τ (MvPolynomial σ 𝒪)}
    (h : MvPolynomial.map (MvPolynomial.map (Subring.inclusion hR)) F' = F) (w d) :
    (((F'.coeff w).coeff d : R) : L) = (((F.coeff w).coeff d : 𝒪) : L) := by
  subst h
  rw [coeff_map, coeff_map]
  rfl

end Lift

section Unit

/-- The elements of absolute value `< 1` of `𝒪` form a radical ideal. -/
theorem isRadical_smallIdeal :
    (smallIdeal 𝒪).IsRadical := by
  have hR : ∀ r : 𝒪, absVal (((r : 𝒪) : L) : Ω) ≤ 1 := fun r => r.2
  intro x ⟨n, hn⟩
  by_contra hx
  have h1 : 1 ≤ absVal (((x : 𝒪) : L) : Ω) :=
    not_lt.1 fun h => hx ((mem_smallIdeal_iff 𝒪 hR).2 h)
  have h2 : absVal ((((x ^ n : 𝒪) : 𝒪) : L) : Ω) < 1 := (mem_smallIdeal_iff 𝒪 hR).1 hn
  rw [SubmonoidClass.coe_pow, IntermediateField.coe_pow, map_pow] at h2
  exact not_lt.2 (one_le_pow₀ h1) h2

/-- A Jacobian determinant that is a unit modulo the small constants is a unit `c` of `𝒪` modulo
the small constants. -/
theorem exists_isUnit_sub_hasSmallCoeffs {e : ℕ} {J : MvPolynomial (Fin e) 𝒪}
    (hJ : ∃ w, J * w - 1 ∈ ballCIdeal 𝒪 e) :
    ∃ c : 𝒪, IsUnit c ∧ HasSmallCoeffs (J - C c) := by
  have hR : ∀ r : 𝒪, absVal (((r : 𝒪) : L) : Ω) ≤ 1 := fun r => r.2
  set 𝔪 := smallIdeal 𝒪 with h𝔪
  have : IsReduced (𝒪 ⧸ 𝔪) := (Ideal.isRadical_iff_quotient_reduced 𝔪).1 isRadical_smallIdeal
  set ψ := MvPolynomial.map (σ := Fin e) (Ideal.Quotient.mk 𝔪) with hψ
  have hker : ∀ q, ψ q = 0 ↔ q ∈ ballCIdeal 𝒪 e := fun q => by
    rw [← RingHom.mem_ker, hψ, MvPolynomial.ker_map, Ideal.mk_ker, ballCIdeal_eq_map 𝒪 e]
  obtain ⟨w, hw⟩ := hJ
  have hu : IsUnit (ψ J) := by
    have h1 : ψ J * ψ w = 1 := by
      rw [← map_mul, ← sub_eq_zero, ← map_one ψ, ← map_sub]
      exact (hker _).2 hw
    exact ⟨⟨_, _, h1, (mul_comm _ _).trans h1⟩, rfl⟩
  obtain ⟨u, hu, hJu⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective u
  refine ⟨c, ?_, (mem_ballCIdeal_iff 𝒪 hR).1 ((hker _).1 ?_)⟩
  · obtain ⟨d', hd⟩ := hu.exists_right_inv
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d'
    have hcd : c * d - 1 ∈ 𝔪 := Ideal.Quotient.eq.1 (by rw [map_mul, hd, map_one])
    have habs : absVal ((((c * d : 𝒪) : 𝒪) : L) : Ω) = 1 := by
      have h' : absVal ((((c * d - 1 : 𝒪) : 𝒪) : L) : Ω) < 1 := (mem_smallIdeal_iff 𝒪 hR).1 hcd
      have h := Valuation.map_eq_of_sub_lt absVal (y := ((((c * d : 𝒪) : 𝒪) : L) : Ω))
        (x := (((1 : 𝒪) : L) : Ω)) (by simpa using h')
      simpa using h
    have hc1 : absVal (((c : 𝒪) : L) : Ω) = 1 := by
      rw [MulMemClass.coe_mul, IntermediateField.coe_mul, map_mul] at habs
      refine le_antisymm (hR c) ?_
      by_contra hlt
      have := (mul_le_of_le_one_right (zero_le) (hR d)).trans_lt (not_le.1 hlt)
      exact this.ne habs
    exact (Valuation.integer.integers _).isUnit_iff_valuation_eq_one.2 hc1
  · rw [map_sub, hJu, hψ, map_C, sub_self]

end Unit

end HenselFun

end Singularity.Charts
