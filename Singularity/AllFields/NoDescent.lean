/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Singularity.AllFields.OutsideFU
import Singularity.Monomialization.PBasis.Degree

/-!
# A variety that does not descend

Proposition 23.3.5 of Volume 10 of the handbook, in part. For an element `j ≠ 0, 1728` of a field `F`, the curve `W(j)` is the plane projective cubic with affine equation `y² + xy = x³ - 36/(j - 1728) x - 1/(j - 1728)`. Let `K = 𝔽_p(t₁, t₂, …)((s))` and `a₀` be as in Theorem 23.3.3. Proposition 23.3.5 says that `X = W(s) ⊔ W(a₀)` has no model over an F-finite subfield `k₀ ⊆ K` with `K / k₀` separable. This file proves the facts on the curve that the statement uses and the last step of the proof.

## Main definitions

* `weierstrassJ j`: the Weierstrass equation of `W(j)`.

## Main results

* `weierstrassJ_Δ`, `isElliptic_weierstrassJ`, `weierstrassJ_j`: Appendix A.6.9(a), the discriminant of `W(j)` is `j² / (j - 1728)³` and its `j`-invariant is `j`. They are proved here, not cited.
* `InfLaurent.s_ne_zero`, `InfLaurent.s_ne_1728`, `InfLaurent.a_zero_ne_zero`, `InfLaurent.a_zero_ne_1728`: the curve `X` is well defined, `s, a₀ ≠ 0, 1728`.
* `IsSeparablyPlaced.of_finiteDimensional`, `IsSeparablyPlaced.exists_of_isAlgebraic`: Step 5 of the proof, a finite extension `k₁ ⊆ K` of an F-finite subfield `k₀` with `K / k₀` separable is F-finite with `K / k₁` separable.
* `isElliptic_of_variableChange_map`, `j_eq_of_variableChange_map`,
  `isAlgebraic_of_variableChange_map`: Step 4 of the proof in coordinates. If a change of
  Weierstrass coordinates over `Ω` carries the base change of a Weierstrass equation over a field
  `F` algebraic over `k₀` to `W(j)`, then `j` is the image of the `j`-invariant of the equation
  over `F`, so `j` is algebraic over `k₀` (Appendix A.6.9(b)).
* `InfLaurent.not_weierstrassModels`: Steps 4 and 5. Over an F-finite subfield `k₀` with `K / k₀`
  separable, `W(s)` and `W(a₀)` are not both, over `Ω`, changes of Weierstrass coordinates of
  Weierstrass equations over a field algebraic over `k₀`.
* `InfLaurent.not_isAlgebraic_s_a`: the conclusion of the proof. No F-finite subfield `k₀ ⊆ K` with `K / k₀` separable has `s` and `a₀` both algebraic over it, by Step 5 and Theorem 23.3.3(b).

## What is not here

Proposition 23.3.5 itself is not proved. Steps 1 to 3 of its proof, and the first half of Step 4, turn a model `X₀` of `X` over `k₀` into the Weierstrass equations over `k̄₀` that `InfLaurent.not_weierstrassModels` excludes. Step 1, the descent of smooth and proper morphisms along `Spec Ω ⟶ Spec k̄₀`, is `smooth_isProper_of_isPullback` in `Singularity.AllFields.BaseChange`. Steps 2 and 3 need projective Weierstrass schemes and the genus as `dim H¹(D, 𝒪_D)` of Appendix A.6.8. Mathlib has neither: it has neither projective space nor `Proj` of a graded quotient, so `W(j)` is not yet a scheme, and it has no coherent cohomology as a vector space over the base field.
-/

open Singularity.Algebra Singularity.Algebra.MacLaneCriterion

namespace Singularity

section Weierstrass

variable {F : Type*} [Field F] (j : F)

/-- The Weierstrass equation `y² + xy = x³ - 36/(j - 1728) x - 1/(j - 1728)` of the curve `W(j)` (Section 23.3, before Proposition 23.3.5). -/
noncomputable def weierstrassJ : WeierstrassCurve F :=
  ⟨1, 0, 0, -36 / (j - 1728), -1 / (j - 1728)⟩

variable {j}

/-- **Appendix A.6.9(a)**, the discriminant. For `j ≠ 1728`, the discriminant of `W(j)` is `j² / (j - 1728)³`. -/
theorem weierstrassJ_Δ (h1728 : j ≠ 1728) : (weierstrassJ j).Δ = j ^ 2 / (j - 1728) ^ 3 := by
  have h : j - 1728 ≠ 0 := sub_ne_zero.2 h1728
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, weierstrassJ]
  field_simp
  ring

/-- For `j ≠ 0, 1728`, the equation of `W(j)` has `Δ ≠ 0`, so it defines an elliptic curve. -/
theorem isElliptic_weierstrassJ (h0 : j ≠ 0) (h1728 : j ≠ 1728) : (weierstrassJ j).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, weierstrassJ_Δ h1728]
  exact (div_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 3 (sub_ne_zero.2 h1728))).isUnit

/-- **Appendix A.6.9(a)**, the `j`-invariant. For `j ≠ 0, 1728`, the `j`-invariant of `W(j)` is `j`. -/
theorem weierstrassJ_j (h1728 : j ≠ 1728) [(weierstrassJ j).IsElliptic] :
    (weierstrassJ j).j = j := by
  have h : j - 1728 ≠ 0 := sub_ne_zero.2 h1728
  rw [WeierstrassCurve.j, Units.inv_mul_eq_iff_eq_mul, WeierstrassCurve.coe_Δ',
    weierstrassJ_Δ h1728]
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, weierstrassJ]
  field_simp
  ring

end Weierstrass

section StepFour

variable {F Ω : Type*} [Field F] [Field Ω] (ι : F →+* Ω) {E : WeierstrassCurve F}
  {W : WeierstrassCurve Ω} [W.IsElliptic] {C : WeierstrassCurve.VariableChange Ω}

/-- A Weierstrass equation over `F` whose base change to `Ω` is, after a change of Weierstrass
coordinates, an elliptic curve, is itself elliptic: the discriminant changes by `ι` and a unit. -/
theorem isElliptic_of_variableChange_map (h : C • E.map ι = W) : E.IsElliptic := by
  have hW : IsUnit W.Δ := by rwa [← WeierstrassCurve.isElliptic_iff]
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  intro h0
  rw [← h, WeierstrassCurve.variableChange_Δ, WeierstrassCurve.map_Δ, h0, map_zero,
    mul_zero] at hW
  exact not_isUnit_zero hW

/-- **Step 4 of the proof of Proposition 23.3.5**, the comparison of `j`-invariants, in
coordinates. If a change of Weierstrass coordinates carries the base change of `E` from `F` to
`Ω` to `W`, then `j(W)` is the image of `j(E)`. This is the invariance of the `j`-invariant of
Appendix A.6.9(b), for an isomorphism that is a change of Weierstrass coordinates as in
Appendix A.6.9(c). -/
theorem j_eq_of_variableChange_map [E.IsElliptic] (h : C • E.map ι = W) : W.j = ι E.j := by
  subst h
  rw [WeierstrassCurve.variableChange_j, WeierstrassCurve.map_j]

variable {k₀ K : Type*} [Field k₀] [Field K] [Algebra k₀ K] [Algebra k₀ F] [Algebra K Ω]

/-- **Step 4 of the proof of Proposition 23.3.5**, the conclusion. Let `K` and `F` be extensions
of `k₀`, with `F` algebraic over `k₀`, and let `K → Ω` and `ι : F → Ω` agree on `k₀`, as for the
algebraic closure `k̄₀` of `k₀` in an extension `Ω` of `K`. Let `j ∈ K` with `j ≠ 0, 1728`. If a
change of Weierstrass coordinates over `Ω` carries the base change of a Weierstrass equation `E`
over `F` to `W(j)`, then `j = j(E)` in `Ω`, so `j` is algebraic over `k₀`. -/
theorem isAlgebraic_of_variableChange_map [Algebra.IsAlgebraic k₀ F]
    (hι : ι.comp (algebraMap k₀ F) = (algebraMap K Ω).comp (algebraMap k₀ K)) {j : K}
    (h0 : j ≠ 0) (h1728 : j ≠ 1728) (h : C • E.map ι = (weierstrassJ j).map (algebraMap K Ω)) :
    IsAlgebraic k₀ j := by
  have := isElliptic_weierstrassJ h0 h1728
  have := isElliptic_of_variableChange_map ι h
  have hj := j_eq_of_variableChange_map ι h
  rw [WeierstrassCurve.map_j, weierstrassJ_j h1728] at hj
  obtain ⟨P, hP, hPj⟩ := Algebra.IsAlgebraic.isAlgebraic (R := k₀) E.j
  refine ⟨P, hP, (algebraMap K Ω).injective ?_⟩
  rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, ← hι, hj, ← Polynomial.hom_eval₂,
    ← Polynomial.aeval_def, hPj, map_zero]

end StepFour

section StepFive

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [CharP K p]

/-- **Step 5 of the proof of Proposition 23.3.5.** Let `k₀ ⊆ K` be an F-finite subfield with `K / k₀` separable, and let `k₁ ⊆ K` be a finite extension of `k₀`. Then `k₁` is F-finite and `K / k₁` is separable. A `p`-basis `B` of `k₀` stays `p`-independent in `K` (Theorem 3.2.7), hence in `k₁`. It extends to a `p`-basis of `k₁` (Theorem 3.2.3(a)), which has `pdeg k₁ = pdeg k₀ = |B|` elements (Theorem 3.2.4(b)), so `B` is a `p`-basis of `k₁` that is `p`-independent in `K`, and `K / k₁` is separable (Theorem 3.2.7). -/
theorem IsSeparablyPlaced.of_finiteDimensional {k₀ : Subfield K} (k₁ : IntermediateField k₀ K)
    [FiniteDimensional k₀ k₁] (hsep : IsSeparablyPlaced p k₀) (hF : IsFFiniteField k₀ p) :
    IsFFiniteField k₁ p ∧ IsSeparablyPlaced p k₁.toSubfield := by
  classical
  have : CharP k₀ p := (Algebra.charP_iff k₀ K p).mpr inferInstance
  have : CharP k₁ p := (Algebra.charP_iff k₁ K p).mpr inferInstance
  have hF₁ : IsFFiniteField k₁ p := (isFFiniteField_iff_of_finite (M := k₀)).2 hF
  refine ⟨hF₁, ?_⟩
  obtain ⟨B, hB⟩ := isFFiniteField_iff_hasPBasis.1 hF
  have hBK := IsPIndependent.image_of_preservesPIndep (K := K) hsep hB.1
  have himg : (B.image (algebraMap k₀ k₁)).image (algebraMap k₁ K) = B.image (algebraMap k₀ K) := by
    rw [Finset.image_image]
    rfl
  have hB₁ : IsPIndependent (⊥ : Subfield k₁) p (B.image (algebraMap k₀ k₁)) :=
    IsPIndependent.of_image (K := K) (by rwa [himg])
  obtain ⟨C, hC⟩ := isFFiniteField_iff_hasPBasis.1 hF₁
  have : Module.Finite (pSubring (⊥ : Subfield k₁) p) k₁ := .of_basis (Module.Basis.mk hC.1 hC.2)
  obtain ⟨B', hsub, hB'⟩ := hB₁.exists_isPBasis_superset
  have hcard : B'.card ≤ (B.image (algebraMap k₀ k₁)).card := by
    have h := pDegree_eq_of_finite (M := k₀) (L := k₁) (p := p)
    rw [IsPBasis.pDegree_eq hB', IsPBasis.pDegree_eq hB,
      ← Finset.card_image_of_injective B (algebraMap k₀ k₁).injective] at h
    exact_mod_cast h.le
  rw [← Finset.eq_of_subset_of_card_le hsub hcard] at hB'
  have hK : IsPIndependent (⊥ : Subfield K) p ((B.image (algebraMap k₀ k₁)).image (algebraMap k₁ K))
    := by rwa [himg]
  exact preservesPIndep_of_isPBasis (k := k₁) hB' hK

/-- Step 5 in the form used: if `k₀ ⊆ K` is F-finite with `K / k₀` separable and every element of a finite set `S ⊆ K` is algebraic over `k₀`, then `S` lies in an F-finite subfield `k₁ = k₀(S)` with `K / k₁` separable. -/
theorem IsSeparablyPlaced.exists_of_isAlgebraic {k₀ : Subfield K} (hsep : IsSeparablyPlaced p k₀)
    (hF : IsFFiniteField k₀ p) {S : Finset K} (hS : ∀ x ∈ S, IsAlgebraic k₀ x) :
    ∃ k₁ : Subfield K, (S : Set K) ⊆ k₁ ∧ IsFFiniteField k₁ p ∧ IsSeparablyPlaced p k₁ := by
  have : FiniteDimensional k₀ (IntermediateField.adjoin k₀ (S : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun x hx => (hS x hx).isIntegral
  obtain ⟨hF₁, hsep₁⟩ :=
    IsSeparablyPlaced.of_finiteDimensional (IntermediateField.adjoin k₀ (S : Set K)) hsep hF
  exact ⟨_, IntermediateField.subset_adjoin _ _, hF₁, hsep₁⟩

end StepFive

variable {p : ℕ} [hp : Fact p.Prime]

/-- The curve `W(s)` is defined: `s ≠ 0`. -/
theorem InfLaurent.s_ne_zero : InfLaurent.s p ≠ 0 := fun h => by
  simpa [InfLaurent.s] using congrArg (HahnSeries.coeff · 1) h

/-- The curve `W(s)` is defined: `s ≠ 1728`. -/
theorem InfLaurent.s_ne_1728 : InfLaurent.s p ≠ 1728 := fun h => by
  rw [← HahnSeries.single_zero_ofNat] at h
  simpa [InfLaurent.s, HahnSeries.coeff_single] using congrArg (HahnSeries.coeff · 1) h

/-- The constant term of `a₀` is `t₁^p`. -/
private theorem InfLaurent.coeff_a_zero_zero :
    (InfLaurent.a p 0).coeff 0 = InfRatFun.t p (0 : ℕ).succPNat ^ p := by
  have h := InfLaurent.coeff_a p 0 0
  simp only [pow_zero, Nat.sub_self, Nat.zero_div, Nat.cast_zero, zero_add, pow_one] at h
  exact h

/-- `t_i^p` is not in the prime field: it is not the image of `c ∈ 𝔽_p`. -/
private theorem InfRatFun.t_pow_ne (i : ℕ+) (c : ZMod p) :
    InfRatFun.t p i ^ p ≠ algebraMap (ZMod p) (InfRatFun p) c := fun h => by
  rw [InfRatFun.t, ← map_pow, IsScalarTower.algebraMap_apply (ZMod p) (MvPolynomial ℕ+ (ZMod p)),
    MvPolynomial.algebraMap_eq] at h
  have h1 := congrArg MvPolynomial.totalDegree (IsFractionRing.injective _ _ h)
  rw [MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_C] at h1
  exact hp.out.ne_zero h1

/-- The curve `W(a₀)` is defined: `a₀ ≠ 0`, since its constant term is `t₁^p`. -/
theorem InfLaurent.a_zero_ne_zero : InfLaurent.a p 0 ≠ 0 := fun h => by
  have h0 := congrArg (HahnSeries.coeff · 0) h
  simp only [InfLaurent.coeff_a_zero_zero, HahnSeries.coeff_zero] at h0
  exact InfRatFun.t_pow_ne _ 0 (by rw [h0, map_zero])

/-- The curve `W(a₀)` is defined: `a₀ ≠ 1728`, since its constant term `t₁^p` is not in `𝔽_p`. -/
theorem InfLaurent.a_zero_ne_1728 : InfLaurent.a p 0 ≠ 1728 := fun h => by
  rw [← HahnSeries.single_zero_ofNat] at h
  have h0 := congrArg (HahnSeries.coeff · 0) h
  simp only [InfLaurent.coeff_a_zero_zero, HahnSeries.coeff_single_same] at h0
  exact InfRatFun.t_pow_ne _ 1728 (by rw [h0, map_ofNat])

/-- **The end of the proof of Proposition 23.3.5.** No F-finite subfield `k₀ ⊆ K` with `K / k₀` separable has both `s` and `a₀` algebraic over it. Otherwise `k₁ = k₀(s, a₀)` would be a finite extension of `k₀`, hence F-finite with `K / k₁` separable (Step 5), and it contains `s` and `a₀`, against Theorem 23.3.3(b). -/
theorem InfLaurent.not_isAlgebraic_s_a {k₀ : Subfield (InfLaurent p)}
    (hsep : IsSeparablyPlaced p k₀) (hF : IsFFiniteField k₀ p) :
    ¬ (IsAlgebraic k₀ (InfLaurent.s p) ∧ IsAlgebraic k₀ (InfLaurent.a p 0)) := by
  classical
  rintro ⟨hs, ha⟩
  obtain ⟨k₁, hk₁, hF₁, hsep₁⟩ := IsSeparablyPlaced.exists_of_isAlgebraic hsep hF
    (S := {InfLaurent.s p, InfLaurent.a p 0}) (by simp [hs, ha])
  exact InfLaurent.not_isFFiniteField_of_isSeparablyPlaced hsep₁ (hk₁ (by simp))
    (hk₁ (by simp)) hF₁

/-- **Steps 4 and 5 of the proof of Proposition 23.3.5.** Let `k₀ ⊆ K` be F-finite with `K / k₀`
separable, let `Ω` be an extension of `K`, and let `F` be an extension of `k₀` that is algebraic
over `k₀`, with an embedding `ι : F → Ω` over `k₀`, as the algebraic closure `k̄₀` of `k₀` in
`Ω`. Then `W(s)` and `W(a₀)`
over `Ω` are not both changes of Weierstrass coordinates of base changes of Weierstrass equations
`E₁`, `E₂` over `F`. Otherwise `s` and `a₀` would be algebraic over `k₀` (Step 4), which
`InfLaurent.not_isAlgebraic_s_a` forbids (Step 5). Steps 1 to 3 produce `E₁` and `E₂` from a
model of `X = W(s) ⊔ W(a₀)` over `k₀`, and are not in Lean. -/
theorem InfLaurent.not_weierstrassModels {k₀ : Subfield (InfLaurent p)}
    (hsep : IsSeparablyPlaced p k₀) (hF : IsFFiniteField k₀ p) {F Ω : Type*} [Field F] [Field Ω]
    [Algebra k₀ F] [Algebra.IsAlgebraic k₀ F] [Algebra (InfLaurent p) Ω] (ι : F →+* Ω)
    (hι : ι.comp (algebraMap k₀ F) = (algebraMap (InfLaurent p) Ω).comp (algebraMap k₀ _))
    (E₁ E₂ : WeierstrassCurve F) (C₁ C₂ : WeierstrassCurve.VariableChange Ω) :
    ¬ (C₁ • E₁.map ι = (weierstrassJ (InfLaurent.s p)).map (algebraMap _ Ω) ∧
      C₂ • E₂.map ι = (weierstrassJ (InfLaurent.a p 0)).map (algebraMap _ Ω)) :=
  fun ⟨h₁, h₂⟩ => InfLaurent.not_isAlgebraic_s_a hsep hF
    ⟨isAlgebraic_of_variableChange_map ι hι InfLaurent.s_ne_zero InfLaurent.s_ne_1728 h₁,
      isAlgebraic_of_variableChange_map ι hι InfLaurent.a_zero_ne_zero
        InfLaurent.a_zero_ne_1728 h₂⟩

end Singularity
