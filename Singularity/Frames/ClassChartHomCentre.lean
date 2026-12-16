/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ClassChartHom
import Singularity.Frames.LaurentIntegral
import Singularity.Frames.WallStalkModel
import Singularity.Frames.WallModelTransport

/-!
# Homogeneity of the chart primes at the centre of a point over the link

This file belongs to the class correction step DS.4c of the plan for Statement P(a) (item PC.5c.2 of issue #1432). Let `q : X_T ⟶ X_S` restrict `C` to `C₀` with `T = S ∪ {v}`, `Ξ` a stable ideal of `X_T` with normalized blowup `ρ : Z ⟶ X_T`, `ρ' : Z' ⟶ Z` a model over `Z`, and `w'` a point of `Z'` over the rescaled point of a point `u` of the link graded in `t_v`. Let `(D, y, e)` be a wall model of the stalk of `Z` at `ρ' (centre w')`, `Ch` a homogeneous chart of `D_y`, and `φ : B_j → 𝒪_{Z', centre w'}` a map compatible with `e` and the stalk map of `ρ'`. If `e^{q_j}` has positive norm at `w'`, the chart prime `y'` under the maximal ideal is homogeneous.

## The proof

This is `HomChart.isHomogeneousPrime_chartPrime` with `w` the seminorm of `w'`. The second graded model `D₁` is the wall model of `Restricts.exists_wallModel`, `P₀` is the stable model at `q x` with `x = ρ (ρ' (centre w'))`, which is integrally closed in `K_S[T, T⁻¹]` since the sections of `X_S` on `U_{q x}` are integrally closed, and `μ₀ = ξ T^{i0}`. The seminorm is graded on `P₀` since `u` is graded in `t_v`, every generator of the wall quotient times `μ₀` lies in `P₀`, and `μ₀` has positive norm since every generator of `Ξ` on `U_x` is `μ₀` times an element of `D₁` and the norm of `Ξ` at `w'` is positive.

## Main results

* `Singularity.LinkFrame.CubeFrame.mem_stableModel_of_isIntegral`: the stable model is integrally closed in `K_S[T, T⁻¹]`.
* `Singularity.LinkFrame.CubeFrame.isHomogeneousPrime_chartPrime_centre`: the chart prime is homogeneous.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory
open scoped LaurentPolynomial

universe u

namespace Singularity

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}

/-- The stable model at `x₀` is integrally closed in `K_S[T, T⁻¹]`: the sections of `X_S` on the
affine open set `U_{x₀}` are integrally closed with fraction field `K_S`. -/
theorem mem_stableModel_of_isIntegral (C₀ : A.CubeFrame S) (x₀ : C₀.frame.X)
    {z : C₀.frame.X.functionField[T;T⁻¹]} (hz : IsIntegral (stableModel C₀ x₀) z) :
    z ∈ stableModel C₀ x₀ := by
  have : Nonempty (C₀.frame.stableOpen x₀ : C₀.frame.X.Opens) :=
    ⟨⟨_, C₀.frame.mem_stableOpen x₀⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen C₀.frame.X _ (C₀.frame.stableOpen x₀).2
  have := isIntegrallyClosed_of_isAffineOpen C₀.frame.isIntegrallyClosed
    (C₀.frame.stableOpen x₀).2
  have h : stableModel C₀ x₀ = (Polynomial.toLaurent.comp (Polynomial.mapRingHom
      (algebraMap Γ(C₀.frame.X, C₀.frame.stableOpen x₀) C₀.frame.X.functionField))).range := by
    rw [stableModel, show sectionsToFunctionField (C₀.frame.stableOpen x₀ : C₀.frame.X.Opens) x₀
      (C₀.frame.mem_stableOpen x₀) = algebraMap _ _ from
        RingHom.ext (sectionsToFunctionField_apply _ _ _)]
  rw [h] at hz ⊢
  exact WallQuotient.mem_range_of_isIntegral hz

variable {C : A.CubeFrame T} {C₀ : A.CubeFrame S} {q : C.frame.X ⟶ C₀.frame.X}
  {κ : C₀.frame.X.functionField →+* C.frame.X.functionField}

set_option maxHeartbeats 1600000 in
/-- **The chart prime at the centre of a point over the link is homogeneous.** Let `X_T → X_S`
restrict the cube frame `A_T` to `A_S` with `T = S ∪ {v}`, let `ρ : Z → X_T` be the normalized
blowup of a stable ideal `Ξ`, `ρ' : Z' → Z`, and `w'` a point of `Z'` over the rescaled point of
a point `u` of the link graded in `t_v`. Let `(D, y, e)` be a wall model of `𝒪_{Z,z}` at
`z = ρ' (centre w')`, `Ch` a homogeneous chart of `D_y` and `φ : B_j → 𝒪_{Z', centre w'}` a map
that extends the stalk map of `ρ'` through `e`. If `e^{q_j}` has positive norm at `w'`, the chart
prime `y'` under the maximal ideal is homogeneous. -/
theorem isHomogeneousPrime_chartPrime_centre (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    {v : T} (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S)
    {Ξ : C.frame.X.IdealSheafData} (hΞ : C.frame.IsStable Ξ) {Z Z' : Scheme.{u}}
    {ρ : Z ⟶ C.frame.X} (hρ : IsNormalizedBlowup ρ Ξ) {ρ' : Z' ⟶ Z} {u : C.frame.Link}
    (hu : C.IsCoordGraded C₀ q v u) (w' : BethPoint Z') (hw' : w'.LiesOver (ρ' ≫ ρ) (C.rescale u))
    {D : Subring C₀.frame.X.functionField[T;T⁻¹]} {y : Ideal D} [y.IsPrime]
    {e : Localization.AtPrime y ≃+* Z.presheaf.stalk (ρ' w'.centre)}
    (hD : IsWallModel κ v ρ (ρ' w'.centre) D y e) {π : Ideal (Localization.AtPrime y)}
    (Ch : WallQuotient.HomChart D y π) {n : ℕ} (qc : Fin n → Ch.chart.monoid) (j : Fin n)
    (φ : LogBlowup.chartAlg Ch.chart qc j →+* Z'.presheaf.stalk w'.centre)
    (hφ : φ.comp (algebraMap (Localization.AtPrime y) _) =
      (ρ'.stalkMap w'.centre).hom.comp e.toRingHom)
    (hj : 0 < w'.seminorm (φ (algebraMap _ _ (Ch.chart.mono (qc j))))) :
    WallQuotient.IsHomogeneousPrime _
      (Ch.chartPrime qc j ((IsLocalRing.maximalIdeal _).comap φ)) := by
  classical
  have : LocallyOfFiniteType C₀.frame.toBase := IsVariety.finiteType
  have : IsNoetherian C₀.frame.X := Reduction.isNoetherian_of_isVariety C₀.frame.toBase
  have : IsAffineHom q := hq.isAffineHom
  obtain ⟨K, hK⟩ := exists_forall_le_of_monotone (coeffIdeal_mono q (C.coord v) Ξ)
  -- The wall model `D₁` of `Restricts.exists_wallModel` and the equivalence `D₁_{y₁} ≅ D_y`.
  obtain ⟨D₁, y₁, _, hD₁, -, -, ⟨ξ, i0, -, -, hξ0, hW⟩, e₁, he₁, he₁', -⟩ :=
    hq.exists_wallModel hκ hv hT hΞ hK hρ (ρ' w'.centre)
  have hΞd : IsNowhereDense (Ξ.support : Set C.frame.X) :=
    (isNowhereDense_support_of_invertible C.frame.boundary_invertible).mono hΞ.2.1
  have hψ := IsFracModel.isFracEquiv hq hκ hv hT hΞd hρ (D := D₁) (y := y₁) (e := e₁)
    ⟨hD₁, he₁'⟩ hD.toIsFracModel
  have hx : ρ (ρ' w'.centre) ∈ (C.frame.stableOpen (ρ (ρ' w'.centre)) : C.frame.X.Opens) :=
    C.frame.mem_stableOpen _
  have heU := (hq.stableOpen_eq (ρ (ρ' w'.centre))).le
  have hu' : u.centre ∈ (C.frame.stableOpen (ρ (ρ' w'.centre)) : C.frame.X.Opens) := by
    rw [show u.centre = ρ (ρ' w'.centre) from hw'.1.symm]
    exact hx
  set σ := sectionsToFunctionField (C₀.frame.stableOpen (q (ρ (ρ' w'.centre))) :
    C₀.frame.X.Opens) (q (ρ (ρ' w'.centre))) (C₀.frame.mem_stableOpen _) with hσ
  letI := σ.toAlgebra
  let W : WallQuotient.WallData Γ(C₀.frame.X, C₀.frame.stableOpen (q (ρ (ρ' w'.centre)))) :=
    { Ξ := fun i => (coeffIdeal q (C.coord v) Ξ i).ideal (C₀.frame.stableOpen _), a := ⊥, b := ⊥,
      M := 0, N := 0, K := K, i0 := i0, ξ := ξ, α := 0, β := 0 }
  obtain ⟨hWD, hWi⟩ := hW W rfl rfl rfl rfl
  -- Values at `w'` of elements of `D₁` that are images of sections of `X_T` on `U_x`.
  have hstalk (d : D₁) (f : Γ(C.frame.X, C.frame.stableOpen (ρ (ρ' w'.centre))))
      (hf : laurentMap κ v d = sectionsToFunctionField _ _ hx f) :
      φ (algebraMap _ _ ((e₁.trans e.symm) (algebraMap D₁ _ d))) =
        ((ρ' ≫ ρ).stalkMap w'.centre).hom
          (C.frame.X.presheaf.germ _ ((ρ' ≫ ρ) w'.centre) hx f) := by
    have h1 (z : Localization.AtPrime y) :
        φ (algebraMap _ (LogBlowup.chartAlg Ch.chart qc j) z) = (ρ'.stalkMap _).hom (e z) :=
      RingHom.congr_fun hφ z
    rw [h1, RingEquiv.trans_apply, e.apply_symm_apply, he₁ d _ hx f hf, Scheme.Hom.stalkMap_comp]
    rfl
  have hval (d : D₁) (f : Γ(C.frame.X, C.frame.stableOpen (ρ (ρ' w'.centre))))
      (hf : laurentMap κ v d = sectionsToFunctionField _ _ hx f) :
      w'.seminorm (φ (algebraMap _ _ ((e₁.trans e.symm) (algebraMap D₁ _ d)))) =
        u.seminorm (C.frame.X.presheaf.germ _ u.centre hu' f) ^ (1 / (1 + C.shift u)) := by
    rw [hstalk d f hf]
    exact (congrArg w'.seminorm (Scheme.Hom.germ_stalkMap_apply (ρ' ≫ ρ) _ w'.centre hx f)).trans
      (hw'.2 _ hu' f)
  have hvalP (P : Polynomial Γ(C₀.frame.X, C₀.frame.stableOpen (q (ρ (ρ' w'.centre)))))
      (hP : Polynomial.toLaurent (P.map σ) ∈ D₁) :
      w'.seminorm (φ (algebraMap _ _ ((e₁.trans e.symm) (algebraMap D₁ _ ⟨_, hP⟩)))) =
        u.seminorm (C.frame.X.presheaf.germ _ u.centre hu' (P.eval₂ (q.appLE _ _ heU).hom
          (C.frame.X.presheaf.map (homOfLE le_top).op (C.coord v)))) ^ (1 / (1 + C.shift u)) :=
    hval ⟨_, hP⟩ _ (sectionsToFunctionField_eval₂_appLE hκ v heU _ hx P).symm
  -- The stable model `P₀` lies in `D₁` and contains the monomials `a T^i`.
  have hmonoS (a : Γ(C₀.frame.X, C₀.frame.stableOpen (q (ρ (ρ' w'.centre))))) (i : ℕ) :
      LaurentPolynomial.C (σ a) * LaurentPolynomial.T (i : ℤ) ∈
        stableModel C₀ (q (ρ (ρ' w'.centre))) :=
    ⟨Polynomial.monomial i a, by
      rw [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_monomial,
        Polynomial.toLaurent_C_mul_T]⟩
  have hP₀D₁ : stableModel C₀ (q (ρ (ρ' w'.centre))) ≤ D₁ := by
    rintro _ ⟨P, rfl⟩
    exact WallQuotient.toLaurent_map_mem (φ := σ) (B := D₁)
      (fun r => hWD (Or.inl (Or.inl ⟨r, rfl⟩))) (hWD (Or.inl (Or.inr rfl))) P
  have hgmul (i : ℕ) (η : Γ(C₀.frame.X, C₀.frame.stableOpen (q (ρ (ρ' w'.centre))))) :
      LaurentPolynomial.C (σ η / σ ξ) * LaurentPolynomial.T ((i : ℤ) - i0) *
        (LaurentPolynomial.C (σ ξ) * LaurentPolynomial.T (i0 : ℤ)) =
          LaurentPolynomial.C (σ η) * LaurentPolynomial.T (i : ℤ) := by
    rw [mul_comm, WallQuotient.C_mul_T_mul_C_mul_T, mul_div_cancel₀ _ hξ0, add_sub_cancel]
  have hGs : ∀ g ∈ W.gens C₀.frame.X.functionField, ∃ N : ℕ,
      g * (LaurentPolynomial.C (σ ξ) * LaurentPolynomial.T (i0 : ℤ)) ^ N ∈
        stableModel C₀ (q (ρ (ρ' w'.centre))) := by
    rintro _ ((⟨r, rfl⟩ | rfl) | ⟨i, -, η, -, rfl⟩)
    · refine ⟨0, ?_⟩
      rw [pow_zero, mul_one]
      exact ⟨Polynomial.C r, by simp; rfl⟩
    · exact ⟨0, by rw [pow_zero, mul_one]; exact ⟨Polynomial.X, by simp⟩⟩
    · refine ⟨1, ?_⟩
      rw [pow_one]
      convert hmonoS η i using 1
      exact hgmul i η
  refine Ch.isHomogeneousPrime_chartPrime qc j w'.seminorm φ hD.isGraded
    w'.seminorm_lt_one_iff hj hD₁ hψ (isGraded_stableModel C₀ _) hP₀D₁
    (fun z hz => mem_stableModel_of_isIntegral C₀ _ hz) (fun p hp m => ?_) (hmonoS ξ i0) ?_ _ hGs
    hWi
  · -- The seminorm of `w'` is graded on the stable model, since `u` is graded in `t_v`.
    obtain ⟨P, rfl⟩ := mem_stableModel.1 hp
    rcases lt_or_ge m 0 with hm0 | hm0
    · have h0 : (⟨_, hP₀D₁ (isGraded_stableModel C₀ _ _ hp m)⟩ : D₁) = 0 :=
        Subtype.ext (by
          dsimp only
          rw [WallQuotient.coeff_toLaurent_of_neg _ hm0, map_zero, zero_mul]
          rfl)
      rw [h0]
      simp only [map_zero]
      exact apply_nonneg _ _
    · lift m to ℕ using hm0
      have hcomp : LaurentPolynomial.C ((Polynomial.toLaurent (P.map σ)).coeff (m : ℤ)) *
          LaurentPolynomial.T (m : ℤ) =
            Polynomial.toLaurent ((Polynomial.monomial m (P.coeff m)).map σ) := by
        rw [WallQuotient.coeff_toLaurent_natCast, Polynomial.coeff_map, Polynomial.map_monomial,
          Polynomial.toLaurent_C_mul_T]
      have hm' := hcomp ▸ hP₀D₁ (isGraded_stableModel C₀ _ _ hp m)
      rw [show (⟨_, hP₀D₁ (isGraded_stableModel C₀ _ _ hp m)⟩ : D₁) = ⟨_, hm'⟩ from
        Subtype.ext hcomp, hvalP, hvalP]
      exact Real.rpow_le_rpow (apply_nonneg _ _) (hu.germ_eval₂_monomial_le heU hu' P m)
        (div_nonneg zero_le_one (by linarith [C.shift_nonneg u]))
  · -- The value of `μ₀ = ξ T^{i0}` is positive: every generator of `Ξ` on `U_x` is `μ₀` times an
    -- element of `D₁`, and the norm of `Ξ` at `w'` is positive.
    by_contra! h0
    obtain ⟨H, hHspan, hHK⟩ := hq.exists_monomial_span hκ hv hT hΞ.1 hK (ρ (ρ' w'.centre))
    have hle : ∀ f ∈ stalkIdeal (Ξ.comap (ρ' ≫ ρ)) w'.centre, w'.seminorm f ≤ 0 := by
      intro f hf
      rw [stalkIdeal_comap, pullbackIdealAt, stalkIdeal_eq_map_germ Ξ (C.frame.stableOpen _)
        (z := (ρ' ≫ ρ) w'.centre) hx, ← hHspan, Ideal.map_span, Ideal.map_span] at hf
      suffices hs : f ∈ Ideal.span {φ (algebraMap _ _ ((e₁.trans e.symm)
          (algebraMap D₁ _ ⟨_, hP₀D₁ (hmonoS ξ i0)⟩)))} by
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hs
        rw [map_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (apply_nonneg _ _) h0
      refine Ideal.span_le.2 ?_ hf
      rintro _ ⟨_, ⟨_, ⟨h, rfl⟩, rfl⟩, rfl⟩
      have hg : LaurentPolynomial.C (σ h.1.1 / σ ξ) *
          LaurentPolynomial.T ((h.1.2 : ℤ) - i0) ∈ D₁ :=
        hWD (Or.inr ⟨h.1.2, (hHK h.1 h.2).1, h.1.1, (hHK h.1 h.2).2, rfl⟩)
      refine Ideal.mem_span_singleton'.2 ⟨φ (algebraMap _ _ ((e₁.trans e.symm)
        (algebraMap D₁ _ ⟨_, hg⟩))), Eq.trans ?_ (hstalk (⟨_, hg⟩ * ⟨_, hP₀D₁ (hmonoS ξ i0)⟩)
          _ ?_)⟩
      · simp only [map_mul]
      · exact (congrArg (laurentMap κ v) (hgmul _ _)).trans
          (sectionsToFunctionField_appLE_mul_pow hκ v heU _ hx _ _).symm
    have h1 := hw'.idealNorm_comap Ξ
    rw [C.idealNorm_rescale u Ξ] at h1
    have h2 : 0 < u.idealNorm Ξ ^ (1 / (1 + C.shift u)) :=
      Real.rpow_pos_of_pos (idealNorm_pos hΞ u) _
    have h3 : w'.idealNorm (Ξ.comap (ρ' ≫ ρ)) ≤ 0 := w'.norm_le hle
    linarith

end LinkFrame.CubeFrame

end Singularity
