/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.OneBlowup
import Singularity.Scheme.ProjChart
import Singularity.Scheme.ProjBlowup
import Singularity.Surface.Blowup.Regular

/-!
# The projective line over a field

Handbook: Volume 10, Example 2.5.1.

Let `k` be a field. This file defines the projective line `ℙ¹_k` as the scheme `Proj k[X_0, X_1]`, with the grading of `k[X_0, X_1]` by total degree, and it gives the tools to map `ℙ¹_k` to another scheme by gluing two affine lines.

The open set `D₊(X_0)` is `Spec k[t]` with `t = X_1 / X_0`, and `D₊(X_1)` is `Spec k[s]` with `s = X_0 / X_1`. In both cases the ring isomorphism `k[X_0, X_1]_(X_i) ≅ k[X]` sends a fraction `a / X_i^n`, with `a` homogeneous of degree `n`, to the dehomogenization of `a`: the polynomial obtained by setting `X_i = 1` and the other variable equal to `X`. It is injective because `a = X_i^n a(X_0 / X_i, X_1 / X_i)` in the localization at `X_i`, and surjective because `C c` and `X` are in its image. The two charts cover `ℙ¹_k`, since `X_0` and `X_1` generate the irrelevant ideal.

The overlap `D₊(X_0 X_1)` is the localization of `k[t]` at `t`, which we write as the Laurent ring `k[t, t⁻¹]`. The first chart induces the inclusion `k[t] → k[t, t⁻¹]`, and the second the map `k[s] → k[t, t⁻¹]` with `s ↦ t⁻¹`. So two morphisms `g₀, g₁ : 𝔸¹_k ⟶ Y` that agree on `Spec k[t, t⁻¹]` in this sense glue to a morphism `ℙ¹_k ⟶ Y`.

## Main results

* `Singularity.projectiveLine k`: the projective line `Proj k[X_0, X_1]`.
* `Singularity.projectiveLineChartEquiv`: the ring isomorphism `k[X_0, X_1]_(X_i) ≅ k[X]`.
* `Singularity.projectiveLineChart`: the open immersions `Spec k[X] ⟶ ℙ¹_k` with image `D₊(X_i)` (`Singularity.projectiveLineChart_opensRange`). The two images cover `ℙ¹_k` (`Singularity.projectiveLineChart_opensRange_sup`).
* `Singularity.projectiveLineChart_overlap`: the two charts agree on `Spec k[t, t⁻¹]`, by `t` and by `s ↦ t⁻¹`.
* `Singularity.projectiveLineChart_preimage_opensRange`: the preimage under one chart of the image of the other chart is the open set `D(X)` of `Spec k[X]`.
* `Singularity.projectiveLineLift`: the morphism `ℙ¹_k ⟶ Y` glued from two morphisms `g₀, g₁ : Spec k[X] ⟶ Y` that agree on the overlap, with `Singularity.projectiveLineChart_zero_comp_lift` and `Singularity.projectiveLineChart_one_comp_lift`. Two morphisms out of `ℙ¹_k` that agree on both charts are equal (`Singularity.projectiveLine_hom_ext`).
* `Singularity.projectiveLineLift_preimage`: the preimage of an open set `V` under the glued morphism is the union of the images of `g₀⁻¹(V)` and `g₁⁻¹(V)` under the two charts.
* `Singularity.isRegularScheme_projectiveLine`: the projective line is regular, and so it is reduced.
-/

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization

universe u

namespace Singularity

variable (k : Type u) [Field k]

/-! ### The graded ring and the dehomogenization -/

/-- The grading of `k[X_0, X_1]` by total degree. -/
def projectiveLineGrading : ℕ → Submodule k (MvPolynomial (Fin 2) k) :=
  MvPolynomial.homogeneousSubmodule (Fin 2) k

noncomputable instance : GradedAlgebra (projectiveLineGrading k) :=
  MvPolynomial.gradedAlgebra

theorem mem_projectiveLineGrading_iff (n : ℕ) (p : MvPolynomial (Fin 2) k) :
    p ∈ projectiveLineGrading k n ↔ p.IsHomogeneous n :=
  Iff.rfl

theorem X_mem_projectiveLineGrading (i : Fin 2) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) k) ∈ projectiveLineGrading k 1 :=
  MvPolynomial.isHomogeneous_X k i

/-- The dehomogenization at `X_i`: the ring map `k[X_0, X_1] → k[X]` with `X_i ↦ 1` and the other variable `↦ X`. -/
noncomputable def projectiveLineDehom (i : Fin 2) : MvPolynomial (Fin 2) k →+* Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C fun j => if j = i then 1 else Polynomial.X

theorem projectiveLineDehom_C (i : Fin 2) (c : k) :
    projectiveLineDehom k i (MvPolynomial.C c) = Polynomial.C c :=
  MvPolynomial.eval₂Hom_C _ _ c

theorem projectiveLineDehom_X_self (i : Fin 2) :
    projectiveLineDehom k i (MvPolynomial.X i) = 1 := by
  rw [projectiveLineDehom, MvPolynomial.eval₂Hom_X']
  exact ite_eq_left_of_eq_true _ _ (eq_self i)

theorem projectiveLineDehom_X_of_ne {i j : Fin 2} (h : j ≠ i) :
    projectiveLineDehom k i (MvPolynomial.X j) = Polynomial.X := by
  rw [projectiveLineDehom, MvPolynomial.eval₂Hom_X']
  exact ite_eq_right_of_eq_false _ _ (eq_false h)

theorem eq_rev_of_ne_fin_two {i j : Fin 2} (h : j ≠ i) : j = i.rev := by
  revert i j
  decide

theorem rev_ne_self_fin_two (i : Fin 2) : i.rev ≠ i := by
  revert i
  decide

/-! ### The charts as rings -/

/-- The ring map `k[X_0, X_1]_(X_i) → k[X]` that sends `a / X_i^n` to the dehomogenization of `a`. -/
noncomputable def projectiveLineChartHom (i : Fin 2) :
    Away (projectiveLineGrading k) (MvPolynomial.X i) →+* Polynomial k :=
  (Localization.awayLift (projectiveLineDehom k i) (MvPolynomial.X i)
      (by rw [projectiveLineDehom_X_self]; exact isUnit_one)).comp
    (algebraMap (Away (projectiveLineGrading k) (MvPolynomial.X i))
      (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin 2) k)))

theorem projectiveLineChartHom_mk (i : Fin 2) (n : ℕ) (a : MvPolynomial (Fin 2) k)
    (ha : a ∈ projectiveLineGrading k (n • 1)) :
    projectiveLineChartHom k i (Away.mk _ (X_mem_projectiveLineGrading k i) n a ha) =
      projectiveLineDehom k i a := by
  rw [projectiveLineChartHom, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    Away.val_mk, Localization.awayLift_mk (projectiveLineDehom k i) _ a 1
      (by rw [projectiveLineDehom_X_self, one_mul]) n, one_pow, mul_one]

theorem projectiveLineChartHom_fromZeroRingHom (i : Fin 2) (a : projectiveLineGrading k 0) :
    projectiveLineChartHom k i (fromZeroRingHom (projectiveLineGrading k)
      (Submonoid.powers (MvPolynomial.X i)) a) = projectiveLineDehom k i a := by
  have h : fromZeroRingHom (projectiveLineGrading k) (Submonoid.powers (MvPolynomial.X i)) a =
      Away.mk _ (X_mem_projectiveLineGrading k i) 0 a (by rw [zero_smul]; exact a.2) := by
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk]
    change Localization.mk (a : MvPolynomial (Fin 2) k) 1 = _
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp⟩
  rw [h, projectiveLineChartHom_mk]

theorem projectiveLineChartHom_injective (i : Fin 2) :
    Function.Injective (projectiveLineChartHom k i) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, a, ha, rfl⟩ :=
    Away.mk_surjective (projectiveLineGrading k) (X_mem_projectiveLineGrading k i) z
  rw [projectiveLineChartHom_mk] at hz
  have hn : a.IsHomogeneous n := by
    have h := ha
    rwa [smul_eq_mul, mul_one] at h
  let g : Fin 2 → Localization.Away (MvPolynomial.X i : MvPolynomial (Fin 2) k) := fun j =>
    IsLocalization.mk' (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin 2) k))
      (MvPolynomial.X j : MvPolynomial (Fin 2) k)
      (⟨MvPolynomial.X i, Submonoid.mem_powers _⟩ :
        Submonoid.powers (MvPolynomial.X i : MvPolynomial (Fin 2) k))
  let Φ : Polynomial k →+* Localization.Away (MvPolynomial.X i : MvPolynomial (Fin 2) k) :=
    Polynomial.eval₂RingHom ((algebraMap (MvPolynomial (Fin 2) k)
        (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin 2) k))).comp MvPolynomial.C) (g i.rev)
  have hΦ : Φ.comp (projectiveLineDehom k i) =
      MvPolynomial.eval₂Hom ((algebraMap (MvPolynomial (Fin 2) k)
        (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin 2) k))).comp MvPolynomial.C) g := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
    · rw [RingHom.comp_apply, projectiveLineDehom_C, MvPolynomial.eval₂Hom_C]
      exact Polynomial.eval₂_C _ _
    · rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      by_cases hj : j = i
      · rw [hj, projectiveLineDehom_X_self, map_one]
        exact (IsLocalization.mk'_self _ _).symm
      · rw [projectiveLineDehom_X_of_ne k hj, eq_rev_of_ne_fin_two hj]
        exact Polynomial.eval₂_X _ _
  have hA : algebraMap (MvPolynomial (Fin 2) k)
      (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin 2) k)) =
      MvPolynomial.eval₂Hom ((algebraMap (MvPolynomial (Fin 2) k)
        (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin 2) k))).comp MvPolynomial.C)
        (fun j => algebraMap (MvPolynomial (Fin 2) k)
          (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin 2) k)) (MvPolynomial.X i) * g j) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
    · rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    · rw [MvPolynomial.eval₂Hom_X']
      exact (IsLocalization.mk'_spec' _ _ _).symm
  have key : algebraMap (MvPolynomial (Fin 2) k)
      (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin 2) k)) a =
      algebraMap (MvPolynomial (Fin 2) k)
        (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin 2) k)) (MvPolynomial.X i) ^ n * Φ (projectiveLineDehom k i a) := by
    rw [RingHom.congr_fun hA a, MvPolynomial.coe_eval₂Hom, eval₂_mul_of_isHomogeneous hn, ← MvPolynomial.coe_eval₂Hom,
      ← hΦ, RingHom.comp_apply]
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, HomogeneousLocalization.val_zero, Localization.mk_eq_mk',
    IsLocalization.mk'_eq_mul_mk'_one, key, hz, map_zero, mul_zero, zero_mul]

theorem projectiveLineChartHom_surjective (i : Fin 2) :
    Function.Surjective (projectiveLineChartHom k i) := by
  have hC : ∀ c : k, Polynomial.C c ∈ (projectiveLineChartHom k i).range := fun c =>
    ⟨fromZeroRingHom (projectiveLineGrading k) _ ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩,
      by rw [projectiveLineChartHom_fromZeroRingHom, projectiveLineDehom_C]⟩
  have hX : Polynomial.X ∈ (projectiveLineChartHom k i).range :=
    ⟨Away.mk _ (X_mem_projectiveLineGrading k i) 1 (MvPolynomial.X i.rev)
      (by rw [smul_eq_mul, mul_one]; exact X_mem_projectiveLineGrading k _),
      by rw [projectiveLineChartHom_mk, projectiveLineDehom_X_of_ne k (rev_ne_self_fin_two i)]⟩
  intro p
  change p ∈ (projectiveLineChartHom k i).range
  induction p using Polynomial.induction_on with
  | C c => exact hC c
  | add p q hp hq => exact add_mem hp hq
  | monomial n c h =>
    rw [pow_succ, ← mul_assoc]
    exact mul_mem h hX

/-- The ring isomorphism `k[X_0, X_1]_(X_i) ≅ k[X]`. For `i = 0` it sends `X_1 / X_0` to `X`, and for `i = 1` it sends `X_0 / X_1` to `X`. -/
noncomputable def projectiveLineChartEquiv (i : Fin 2) :
    Away (projectiveLineGrading k) (MvPolynomial.X i) ≃+* Polynomial k :=
  RingEquiv.ofBijective (projectiveLineChartHom k i)
    ⟨projectiveLineChartHom_injective k i, projectiveLineChartHom_surjective k i⟩

theorem projectiveLineChartEquiv_apply (i : Fin 2)
    (z : Away (projectiveLineGrading k) (MvPolynomial.X i)) :
    projectiveLineChartEquiv k i z = projectiveLineChartHom k i z :=
  rfl

theorem projectiveLineChartEquiv_symm_C (i : Fin 2) (c : k) :
    (projectiveLineChartEquiv k i).symm (Polynomial.C c) =
      fromZeroRingHom (projectiveLineGrading k) _
        ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩ := by
  rw [RingEquiv.symm_apply_eq, projectiveLineChartEquiv_apply,
    projectiveLineChartHom_fromZeroRingHom, projectiveLineDehom_C]

theorem projectiveLineChartEquiv_symm_X {i j : Fin 2} (h : j ≠ i) :
    (projectiveLineChartEquiv k i).symm Polynomial.X =
      Away.mk _ (X_mem_projectiveLineGrading k i) 1 (MvPolynomial.X j)
        (by rw [smul_eq_mul, mul_one]; exact X_mem_projectiveLineGrading k _) := by
  rw [RingEquiv.symm_apply_eq, projectiveLineChartEquiv_apply, projectiveLineChartHom_mk,
    projectiveLineDehom_X_of_ne k h]

/-! ### The overlap as a ring -/

/-- The map `k[s] → k[t, t⁻¹]` with `s ↦ t⁻¹`, where `k[t, t⁻¹]` is the localization of `k[t]` at `t`. -/
noncomputable def projectiveLineInvMap :
    Polynomial k →ₐ[k] Localization.Away (Polynomial.X : Polynomial k) :=
  Polynomial.aeval (IsLocalization.Away.invSelf (S := Localization.Away (Polynomial.X : Polynomial k))
    (Polynomial.X : Polynomial k))

/-- The ring isomorphism `k[X_0, X_1]_(X_0 X_1) ≅ k[t, t⁻¹]`. It is the localization at `X_1 / X_0` of the isomorphism `k[X_0, X_1]_(X_0) ≅ k[t]`. -/
noncomputable def projectiveLineOverlapEquiv :
    Away (projectiveLineGrading k) (MvPolynomial.X 0 * MvPolynomial.X 1) ≃+*
      Localization.Away (Polynomial.X : Polynomial k) :=
  letI := (awayMap (projectiveLineGrading k) (X_mem_projectiveLineGrading k 1)
    (rfl : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k) = _)).toAlgebra
  haveI := Away.isLocalization_mul (X_mem_projectiveLineGrading k 0)
    (X_mem_projectiveLineGrading k 1) rfl one_ne_zero
  IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers (Away.isLocalizationElem
      (X_mem_projectiveLineGrading k 0) (X_mem_projectiveLineGrading k 1)))
    (T := Submonoid.powers (Polynomial.X : Polynomial k)) _ _ (projectiveLineChartEquiv k 0) <| by
      rw [Submonoid.map_powers]
      congr 1
      change projectiveLineChartHom k 0 (Away.mk _ _ 1 _ _) = _
      rw [projectiveLineChartHom_mk, map_pow, projectiveLineDehom_X_of_ne k (by decide), pow_one]

theorem projectiveLineOverlapEquiv_awayMap_left
    (z : Away (projectiveLineGrading k) (MvPolynomial.X 0)) :
    projectiveLineOverlapEquiv k (awayMap (projectiveLineGrading k)
        (X_mem_projectiveLineGrading k 1) rfl z) =
      algebraMap (Polynomial k) (Localization.Away (Polynomial.X : Polynomial k))
        (projectiveLineChartEquiv k 0 z) := by
  let := (awayMap (projectiveLineGrading k) (X_mem_projectiveLineGrading k 1)
    (rfl : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k) = _)).toAlgebra
  have := Away.isLocalization_mul (X_mem_projectiveLineGrading k 0)
    (X_mem_projectiveLineGrading k 1) rfl one_ne_zero
  exact IsLocalization.ringEquivOfRingEquiv_eq _ z

theorem projectiveLineOverlapEquiv_awayMap_right
    (z : Away (projectiveLineGrading k) (MvPolynomial.X 1)) :
    projectiveLineOverlapEquiv k (awayMap (projectiveLineGrading k)
        (X_mem_projectiveLineGrading k 0) (mul_comm _ _) z) =
      projectiveLineInvMap k (projectiveLineChartEquiv k 1 z) := by
  have h : (projectiveLineOverlapEquiv k).toRingHom.comp ((awayMap (projectiveLineGrading k)
      (X_mem_projectiveLineGrading k 0) (mul_comm _ _)).comp
        (projectiveLineChartEquiv k 1).symm.toRingHom) = (projectiveLineInvMap k).toRingHom := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · change projectiveLineOverlapEquiv k (awayMap (projectiveLineGrading k)
          (X_mem_projectiveLineGrading k 0) (mul_comm (MvPolynomial.X 0) (MvPolynomial.X 1))
          ((projectiveLineChartEquiv k 1).symm (Polynomial.C c))) =
        projectiveLineInvMap k (Polynomial.C c)
      rw [projectiveLineChartEquiv_symm_C, awayMap_fromZeroRingHom,
        ← awayMap_fromZeroRingHom (projectiveLineGrading k) (X_mem_projectiveLineGrading k 1)
          (x := MvPolynomial.X 0 * MvPolynomial.X 1) rfl,
        projectiveLineOverlapEquiv_awayMap_left, projectiveLineChartEquiv_apply,
        projectiveLineChartHom_fromZeroRingHom, projectiveLineDehom_C, projectiveLineInvMap,
        Polynomial.aeval_C, IsScalarTower.algebraMap_apply k (Polynomial k)
          (Localization.Away (Polynomial.X : Polynomial k)), Polynomial.algebraMap_eq]
    · have h1 : awayMap (projectiveLineGrading k) (X_mem_projectiveLineGrading k 0)
            (mul_comm (MvPolynomial.X 0) (MvPolynomial.X 1))
            (Away.mk _ (X_mem_projectiveLineGrading k 1) 1 (MvPolynomial.X 0)
              (by rw [smul_eq_mul, mul_one]; exact X_mem_projectiveLineGrading k _)) *
          awayMap (projectiveLineGrading k) (X_mem_projectiveLineGrading k 1) rfl
            (Away.mk _ (X_mem_projectiveLineGrading k 0) 1 (MvPolynomial.X 1)
              (by rw [smul_eq_mul, mul_one]; exact X_mem_projectiveLineGrading k _)) = 1 := by
        apply HomogeneousLocalization.val_injective
        rw [HomogeneousLocalization.val_mul, awayMap_mk, awayMap_mk, Away.val_mk, Away.val_mk,
          Localization.mk_mul, HomogeneousLocalization.val_one, ← Localization.mk_one,
          Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp only [OneMemClass.coe_one, Submonoid.coe_mul, one_mul, mul_one]; ring⟩
      have h2 := congrArg (projectiveLineOverlapEquiv k) h1
      rw [map_mul, map_one, projectiveLineOverlapEquiv_awayMap_left, projectiveLineChartEquiv_apply,
        projectiveLineChartHom_mk, projectiveLineDehom_X_of_ne k (by decide)] at h2
      change projectiveLineOverlapEquiv k (awayMap (projectiveLineGrading k)
          (X_mem_projectiveLineGrading k 0) (mul_comm (MvPolynomial.X 0) (MvPolynomial.X 1))
          ((projectiveLineChartEquiv k 1).symm Polynomial.X)) =
        projectiveLineInvMap k Polynomial.X
      rw [projectiveLineChartEquiv_symm_X k (by decide : (0 : Fin 2) ≠ 1), projectiveLineInvMap,
        Polynomial.aeval_X]
      exact left_inv_eq_right_inv h2 (IsLocalization.Away.mul_invSelf _)
  have := congrArg (fun φ => φ (projectiveLineChartEquiv k 1 z)) h
  simpa using this

/-! ### The projective line and its charts -/

/-- **The projective line** `ℙ¹_k = Proj k[X_0, X_1]` over a field `k`. -/
noncomputable abbrev projectiveLine : Scheme.{u} :=
  Proj (projectiveLineGrading k)

instance (i : Fin 2) : IsIso (CommRingCat.ofHom (projectiveLineChartEquiv k i).toRingHom) :=
  (projectiveLineChartEquiv k i).toCommRingCatIso.isIso_hom

/-- The chart `Spec k[X] ⟶ ℙ¹_k` with image `D₊(X_i)`. For `i = 0` the coordinate `X` is `t = X_1 / X_0`, and for `i = 1` it is `s = X_0 / X_1`. -/
noncomputable def projectiveLineChart (i : Fin 2) : Spec (.of (Polynomial k)) ⟶ projectiveLine k :=
  Spec.map (CommRingCat.ofHom (projectiveLineChartEquiv k i).toRingHom) ≫
    Proj.awayι (projectiveLineGrading k) (MvPolynomial.X i) (X_mem_projectiveLineGrading k i)
      one_pos

instance (i : Fin 2) : IsOpenImmersion (projectiveLineChart k i) := by
  rw [projectiveLineChart]
  infer_instance

theorem projectiveLineChart_opensRange (i : Fin 2) :
    (projectiveLineChart k i).opensRange =
      Proj.basicOpen (projectiveLineGrading k) (MvPolynomial.X i) := by
  exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Proj.opensRange_awayι _ _ _ _)

theorem irrelevant_projectiveLineGrading_le :
    (HomogeneousIdeal.irrelevant (projectiveLineGrading k)).toIdeal ≤
      Ideal.span (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) k)) :=
  irrelevant_le_span_of_adjoin _ _ (X_mem_projectiveLineGrading k) (MvPolynomial.adjoin_range_X)

/-- The two charts cover the projective line. -/
theorem projectiveLineChart_opensRange_sup :
    (projectiveLineChart k 0).opensRange ⊔ (projectiveLineChart k 1).opensRange = ⊤ := by
  rw [projectiveLineChart_opensRange, projectiveLineChart_opensRange, eq_top_iff,
    ← Proj.iSup_basicOpen_eq_top _ _ (irrelevant_projectiveLineGrading_le k)]
  refine iSup_le fun i => ?_
  fin_cases i
  exacts [le_sup_left, le_sup_right]

theorem projectiveLineChart_preimage_opensRange {i j : Fin 2} (hij : i ≠ j) :
    projectiveLineChart k i ⁻¹ᵁ (projectiveLineChart k j).opensRange =
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial k) := by
  rw [projectiveLineChart_opensRange, projectiveLineChart, Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen _ (X_mem_projectiveLineGrading k i) one_pos
      (X_mem_projectiveLineGrading k j) one_pos, SpecMap_preimage_basicOpen]
  change PrimeSpectrum.basicOpen (projectiveLineChartHom k i (Away.mk _ _ 1 _ _)) = _
  rw [projectiveLineChartHom_mk, map_pow, projectiveLineDehom_X_of_ne k hij.symm, pow_one]

/-! ### The overlap of the two charts -/

theorem projectiveLineChartEquiv_comp_left :
    (algebraMap (Polynomial k) (Localization.Away (Polynomial.X : Polynomial k))).comp
        (projectiveLineChartEquiv k 0).toRingHom =
      (projectiveLineOverlapEquiv k).toRingHom.comp
        (awayMap (projectiveLineGrading k) (X_mem_projectiveLineGrading k 1) rfl) :=
  RingHom.ext fun z => (projectiveLineOverlapEquiv_awayMap_left k z).symm

theorem projectiveLineChartEquiv_comp_right :
    (projectiveLineInvMap k).toRingHom.comp (projectiveLineChartEquiv k 1).toRingHom =
      (projectiveLineOverlapEquiv k).toRingHom.comp
        (awayMap (projectiveLineGrading k) (X_mem_projectiveLineGrading k 0) (mul_comm _ _)) :=
  RingHom.ext fun z => (projectiveLineOverlapEquiv_awayMap_right k z).symm

theorem awayMap_comp_projectiveLineChartEquiv_symm_left :
    (awayMap (projectiveLineGrading k) (X_mem_projectiveLineGrading k 1) rfl).comp
        (projectiveLineChartEquiv k 0).symm.toRingHom =
      (projectiveLineOverlapEquiv k).symm.toRingHom.comp
        (algebraMap (Polynomial k) (Localization.Away (Polynomial.X : Polynomial k))) := by
  refine RingHom.ext fun p => ?_
  change _ = (projectiveLineOverlapEquiv k).symm _
  rw [RingEquiv.eq_symm_apply]
  change projectiveLineOverlapEquiv k (awayMap (projectiveLineGrading k)
    (X_mem_projectiveLineGrading k 1) rfl ((projectiveLineChartEquiv k 0).symm p)) = _
  rw [projectiveLineOverlapEquiv_awayMap_left, RingEquiv.apply_symm_apply]

theorem awayMap_comp_projectiveLineChartEquiv_symm_right :
    (awayMap (projectiveLineGrading k) (X_mem_projectiveLineGrading k 0) (mul_comm _ _)).comp
        (projectiveLineChartEquiv k 1).symm.toRingHom =
      (projectiveLineOverlapEquiv k).symm.toRingHom.comp (projectiveLineInvMap k).toRingHom := by
  refine RingHom.ext fun p => ?_
  change _ = (projectiveLineOverlapEquiv k).symm _
  rw [RingEquiv.eq_symm_apply]
  change projectiveLineOverlapEquiv k (awayMap (projectiveLineGrading k)
    (X_mem_projectiveLineGrading k 0) (mul_comm (MvPolynomial.X 0) (MvPolynomial.X 1))
    ((projectiveLineChartEquiv k 1).symm p)) = _
  rw [projectiveLineOverlapEquiv_awayMap_right, RingEquiv.apply_symm_apply]
  rfl

/-- The two charts agree on `Spec k[t, t⁻¹]`: the first chart through `k[t] → k[t, t⁻¹]`, and the second through `s ↦ t⁻¹`. -/
theorem projectiveLineChart_overlap :
    Spec.map (CommRingCat.ofHom
        (algebraMap (Polynomial k) (Localization.Away (Polynomial.X : Polynomial k)))) ≫
        projectiveLineChart k 0 =
      Spec.map (CommRingCat.ofHom (projectiveLineInvMap k).toRingHom) ≫
        projectiveLineChart k 1 := by
  rw [projectiveLineChart, projectiveLineChart, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, projectiveLineChartEquiv_comp_left,
    projectiveLineChartEquiv_comp_right, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp,
    Spec.map_comp_assoc, Spec.map_comp_assoc, Proj.SpecMap_awayMap_awayι,
    Proj.SpecMap_awayMap_awayι]

/-! ### Gluing morphisms out of the projective line -/

/-- The open cover of the projective line by `Spec k[X_0, X_1]_(X_0)` and `Spec k[X_0, X_1]_(X_1)`. -/
noncomputable def projectiveLineCover : (projectiveLine k).OpenCover :=
  (Proj.affineOpenCoverOfIrrelevantLESpan (projectiveLineGrading k)
    (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) k) (X_mem_projectiveLineGrading k)
    (fun _ => one_pos) (irrelevant_projectiveLineGrading_le k)).openCover

theorem projectiveLineCover_f (i : Fin 2) :
    (projectiveLineCover k).f i =
      Proj.awayι (projectiveLineGrading k) (MvPolynomial.X i) (X_mem_projectiveLineGrading k i)
        one_pos :=
  rfl

theorem spec_map_symm_comp_projectiveLineChart (i : Fin 2) :
    Spec.map (CommRingCat.ofHom (projectiveLineChartEquiv k i).symm.toRingHom) ≫
        projectiveLineChart k i =
      Proj.awayι (projectiveLineGrading k) (MvPolynomial.X i) (X_mem_projectiveLineGrading k i)
        one_pos := by
  rw [projectiveLineChart, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    RingEquiv.symm_toRingHom_comp_toRingHom, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

theorem spec_map_comp_symm_projectiveLineChart (i : Fin 2) :
    Spec.map (CommRingCat.ofHom (projectiveLineChartEquiv k i).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (projectiveLineChartEquiv k i).symm.toRingHom) = 𝟙 _ := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, RingEquiv.toRingHom_comp_symm_toRingHom,
    CommRingCat.ofHom_id, Spec.map_id]

theorem pullback_fst_comp_eq_of_swap {X Y Z W : Scheme.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {a : X ⟶ W} {b : Y ⟶ W} (h : pullback.fst f g ≫ a = pullback.snd f g ≫ b) :
    pullback.fst g f ≫ b = pullback.snd g f ≫ a := by
  rw [← pullbackSymmetry_hom_comp_snd g f, ← pullbackSymmetry_hom_comp_fst g f, Category.assoc,
    Category.assoc, h]

variable {k}

/-- The morphisms on the two charts `D₊(X_0)` and `D₊(X_1)` agree on their intersection. -/
theorem projectiveLineGlue_compat {Y : Scheme.{u}} (g₀ g₁ : Spec (.of (Polynomial k)) ⟶ Y)
    (h : Spec.map (CommRingCat.ofHom
        (algebraMap (Polynomial k) (Localization.Away (Polynomial.X : Polynomial k)))) ≫ g₀ =
      Spec.map (CommRingCat.ofHom (projectiveLineInvMap k).toRingHom) ≫ g₁) :
    pullback.fst (Proj.awayι (projectiveLineGrading k) (MvPolynomial.X 0)
        (X_mem_projectiveLineGrading k 0) one_pos)
        (Proj.awayι (projectiveLineGrading k) (MvPolynomial.X 1)
          (X_mem_projectiveLineGrading k 1) one_pos) ≫
        Spec.map (CommRingCat.ofHom (projectiveLineChartEquiv k 0).symm.toRingHom) ≫ g₀ =
      pullback.snd (Proj.awayι (projectiveLineGrading k) (MvPolynomial.X 0)
        (X_mem_projectiveLineGrading k 0) one_pos)
        (Proj.awayι (projectiveLineGrading k) (MvPolynomial.X 1)
          (X_mem_projectiveLineGrading k 1) one_pos) ≫
        Spec.map (CommRingCat.ofHom (projectiveLineChartEquiv k 1).symm.toRingHom) ≫ g₁ := by
  rw [← cancel_epi (Proj.pullbackAwayιIso (projectiveLineGrading k) (X_mem_projectiveLineGrading k 0)
      one_pos (X_mem_projectiveLineGrading k 1) one_pos rfl).inv,
    Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc,
    ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, awayMap_comp_projectiveLineChartEquiv_symm_left,
    awayMap_comp_projectiveLineChartEquiv_symm_right,
    CommRingCat.ofHom_comp (algebraMap (Polynomial k) (Localization.Away (Polynomial.X : Polynomial k)))
      (projectiveLineOverlapEquiv k).symm.toRingHom,
    CommRingCat.ofHom_comp (projectiveLineInvMap k).toRingHom
      (projectiveLineOverlapEquiv k).symm.toRingHom, Spec.map_comp_assoc, Spec.map_comp_assoc, h]

/-- The morphisms on the pieces of `projectiveLineCover` agree on all intersections. -/
theorem projectiveLineGlue_compat' {Y : Scheme.{u}} (g₀ g₁ : Spec (.of (Polynomial k)) ⟶ Y)
    (h : Spec.map (CommRingCat.ofHom
        (algebraMap (Polynomial k) (Localization.Away (Polynomial.X : Polynomial k)))) ≫ g₀ =
      Spec.map (CommRingCat.ofHom (projectiveLineInvMap k).toRingHom) ≫ g₁) (i j : Fin 2) :
    pullback.fst (Proj.awayι (projectiveLineGrading k) (MvPolynomial.X i)
        (X_mem_projectiveLineGrading k i) one_pos)
        (Proj.awayι (projectiveLineGrading k) (MvPolynomial.X j)
          (X_mem_projectiveLineGrading k j) one_pos) ≫
        Spec.map (CommRingCat.ofHom (projectiveLineChartEquiv k i).symm.toRingHom) ≫ ![g₀, g₁] i =
      pullback.snd (Proj.awayι (projectiveLineGrading k) (MvPolynomial.X i)
        (X_mem_projectiveLineGrading k i) one_pos)
        (Proj.awayι (projectiveLineGrading k) (MvPolynomial.X j)
          (X_mem_projectiveLineGrading k j) one_pos) ≫
        Spec.map (CommRingCat.ofHom (projectiveLineChartEquiv k j).symm.toRingHom) ≫
          ![g₀, g₁] j := by
  fin_cases i <;> fin_cases j
  · rw [fst_eq_snd_of_mono_eq]
  · exact projectiveLineGlue_compat g₀ g₁ h
  · exact pullback_fst_comp_eq_of_swap (projectiveLineGlue_compat g₀ g₁ h)
  · rw [fst_eq_snd_of_mono_eq]

/-- **Gluing morphisms out of the projective line.** Two morphisms `g₀, g₁ : Spec k[X] ⟶ Y` that agree on `Spec k[t, t⁻¹]`, the first through `k[t] → k[t, t⁻¹]` and the second through `s ↦ t⁻¹`, glue to a morphism `ℙ¹_k ⟶ Y` that is `g₀` on the first chart and `g₁` on the second. -/
noncomputable def projectiveLineLift {Y : Scheme.{u}} (g₀ g₁ : Spec (.of (Polynomial k)) ⟶ Y)
    (h : Spec.map (CommRingCat.ofHom
        (algebraMap (Polynomial k) (Localization.Away (Polynomial.X : Polynomial k)))) ≫ g₀ =
      Spec.map (CommRingCat.ofHom (projectiveLineInvMap k).toRingHom) ≫ g₁) :
    projectiveLine k ⟶ Y :=
  (projectiveLineCover k).glueMorphisms
    (fun i => Spec.map (CommRingCat.ofHom (projectiveLineChartEquiv k i).symm.toRingHom) ≫
      ![g₀, g₁] i) fun i j => projectiveLineGlue_compat' g₀ g₁ h i j

section Lift

variable {Y : Scheme.{u}} (g₀ g₁ : Spec (.of (Polynomial k)) ⟶ Y)
  (h : Spec.map (CommRingCat.ofHom
      (algebraMap (Polynomial k) (Localization.Away (Polynomial.X : Polynomial k)))) ≫ g₀ =
    Spec.map (CommRingCat.ofHom (projectiveLineInvMap k).toRingHom) ≫ g₁)

theorem projectiveLineCover_f_comp_lift (i : (projectiveLineCover k).I₀) :
    (projectiveLineCover k).f i ≫ projectiveLineLift g₀ g₁ h =
      Spec.map (CommRingCat.ofHom (projectiveLineChartEquiv k i).symm.toRingHom) ≫ ![g₀, g₁] i :=
  Scheme.Cover.ι_glueMorphisms (projectiveLineCover k)
    (fun i => Spec.map (CommRingCat.ofHom (projectiveLineChartEquiv k i).symm.toRingHom) ≫
      ![g₀, g₁] i) (fun i j => projectiveLineGlue_compat' g₀ g₁ h i j) i

theorem projectiveLineChart_comp_lift (i : Fin 2) :
    projectiveLineChart k i ≫ projectiveLineLift g₀ g₁ h = ![g₀, g₁] i := by
  have h' : Proj.awayι (projectiveLineGrading k) (MvPolynomial.X i)
      (X_mem_projectiveLineGrading k i) one_pos ≫ projectiveLineLift g₀ g₁ h =
      Spec.map (CommRingCat.ofHom (projectiveLineChartEquiv k i).symm.toRingHom) ≫ ![g₀, g₁] i :=
    projectiveLineCover_f_comp_lift g₀ g₁ h i
  rw [projectiveLineChart, Category.assoc, h', ← Category.assoc,
    spec_map_comp_symm_projectiveLineChart, Category.id_comp]

@[reassoc]
theorem projectiveLineChart_zero_comp_lift :
    projectiveLineChart k 0 ≫ projectiveLineLift g₀ g₁ h = g₀ :=
  projectiveLineChart_comp_lift g₀ g₁ h 0

@[reassoc]
theorem projectiveLineChart_one_comp_lift :
    projectiveLineChart k 1 ≫ projectiveLineLift g₀ g₁ h = g₁ :=
  projectiveLineChart_comp_lift g₀ g₁ h 1

/-- The preimage of an open set `V` under the glued morphism is the union of the images of `g₀⁻¹(V)` and `g₁⁻¹(V)` under the two charts. -/
theorem projectiveLineLift_preimage (V : Y.Opens) :
    projectiveLineLift g₀ g₁ h ⁻¹ᵁ V =
      projectiveLineChart k 0 ''ᵁ (g₀ ⁻¹ᵁ V) ⊔ projectiveLineChart k 1 ''ᵁ (g₁ ⁻¹ᵁ V) := by
  have e₀ : g₀ ⁻¹ᵁ V = projectiveLineChart k 0 ⁻¹ᵁ (projectiveLineLift g₀ g₁ h ⁻¹ᵁ V) := by
    rw [← Scheme.Hom.comp_preimage, projectiveLineChart_zero_comp_lift]
  have e₁ : g₁ ⁻¹ᵁ V = projectiveLineChart k 1 ⁻¹ᵁ (projectiveLineLift g₀ g₁ h ⁻¹ᵁ V) := by
    rw [← Scheme.Hom.comp_preimage, projectiveLineChart_one_comp_lift]
  rw [e₀, e₁, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Hom.image_preimage_eq_opensRange_inf, ← inf_sup_right,
    projectiveLineChart_opensRange_sup, top_inf_eq]

end Lift

/-- Two morphisms out of the projective line that agree on both charts are equal. -/
theorem projectiveLine_hom_ext {Y : Scheme.{u}} {f₁ f₂ : projectiveLine k ⟶ Y}
    (h₀ : projectiveLineChart k 0 ≫ f₁ = projectiveLineChart k 0 ≫ f₂)
    (h₁ : projectiveLineChart k 1 ≫ f₁ = projectiveLineChart k 1 ≫ f₂) : f₁ = f₂ := by
  have key : ∀ i : Fin 2, Proj.awayι (projectiveLineGrading k) (MvPolynomial.X i)
      (X_mem_projectiveLineGrading k i) one_pos ≫ f₁ =
      Proj.awayι (projectiveLineGrading k) (MvPolynomial.X i)
        (X_mem_projectiveLineGrading k i) one_pos ≫ f₂ := by
    intro i
    rw [← spec_map_symm_comp_projectiveLineChart, Category.assoc, Category.assoc]
    fin_cases i
    · exact congrArg (_ ≫ ·) h₀
    · exact congrArg (_ ≫ ·) h₁
  exact (projectiveLineCover k).hom_ext f₁ f₂ fun i => key i

/-! ### Regularity -/

variable (k)

/-- The projective line over a field is a regular scheme: it is covered by two copies of `Spec k[X]`, and `k[X]` is a regular ring. -/
theorem isRegularScheme_projectiveLine : IsRegularScheme (projectiveLine k) := by
  intro x
  have hx : x ∈ (projectiveLineChart k 0).opensRange ⊔ (projectiveLineChart k 1).opensRange := by
    rw [projectiveLineChart_opensRange_sup]
    trivial
  have key : ∀ i : Fin 2, x ∈ (projectiveLineChart k i).opensRange →
      IsRegularLocalRing ((projectiveLine k).presheaf.stalk x) := by
    intro i hi
    obtain ⟨y, rfl⟩ := Scheme.Hom.mem_opensRange.mp hi
    have : IsRegularRing (CommRingCat.of (Polynomial k)) :=
      (inferInstance : IsRegularRing (Polynomial k))
    have := isRegularScheme_spec_of_isRegularRing (CommRingCat.of (Polynomial k)) y
    exact IsRegularLocalRing.of_ringEquiv
      (asIso ((projectiveLineChart k i).stalkMap y)).commRingCatIsoToRingEquiv.symm
  rcases (TopologicalSpace.Opens.mem_sup.mp hx) with h | h
  · exact key 0 h
  · exact key 1 h

instance : IsReduced (projectiveLine k) :=
  isReduced_of_isRegularScheme (isRegularScheme_projectiveLine k)

end Singularity
