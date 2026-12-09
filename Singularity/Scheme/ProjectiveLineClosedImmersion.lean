/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.ProjectiveLine

/-!
# Closed immersions out of the projective line

Handbook: Volume 10, Example 2.5.1.

Let `k` be a field. This file gives a criterion for a morphism `ℙ¹_k ⟶ Y`, glued from two morphisms `g₀, g₁ : Spec k[X] ⟶ Y`, to be a closed immersion.

The projective line is proper over `Spec k`. Its structure morphism is `Proj k[X_0, X_1] ⟶ Spec k[X_0, X_1]_0`, which is proper because `k[X_0, X_1]` is of finite type over its degree zero part, followed by `Spec k[X_0, X_1]_0 ⟶ Spec k`, which is a closed immersion because every homogeneous polynomial of degree zero is a constant. On each chart it is the morphism `Spec k[X] ⟶ Spec k` given by the inclusion of constants.

Suppose that `Y` is separated over `Spec k` by a morphism `σ`, and that `g₀` and `g₁` are morphisms over `Spec k`. Then the glued morphism `f` followed by `σ` is the structure morphism of `ℙ¹_k`, so `f` is universally closed, and in particular its image is closed. If moreover `g₀` and `g₁` are immersions, then `f` is a closed immersion as soon as it is injective. Its stalk maps are surjective because those of `g₀` and `g₁` are and the charts are open immersions. For injectivity it is enough to know that a point `y` of the second chart with the same image as a point of the first chart lies in the open set `D(X)`, where the two charts overlap: then `y` is also a point of the first chart, and `g₀` is injective.

## Main results

* `Singularity.projectiveLineToSpec`: the structure morphism `ℙ¹_k ⟶ Spec k`, which is proper.
* `Singularity.projectiveLineChart_comp_toSpec`: on each chart it is given by the inclusion of constants `k → k[X]`.
* `Singularity.universallyClosed_projectiveLineLift`: a glued morphism over `Spec k` into a separated scheme is universally closed.
* `Singularity.isClosedImmersion_projectiveLineLift`: a glued morphism over `Spec k` into a separated scheme, built from two immersions that only meet over `D(X)` of the second chart, is a closed immersion.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

variable (k : Type u) [Field k]

/-! ### The structure morphism -/

/-- Every homogeneous polynomial of degree zero in `k[X_0, X_1]` is a constant. -/
theorem algebraMap_projectiveLineGrading_zero_surjective :
    Function.Surjective (algebraMap k (projectiveLineGrading k 0)) := by
  intro a
  have ha : (a : MvPolynomial (Fin 2) k) ∈ (1 : Submodule k (MvPolynomial (Fin 2) k)) := by
    rw [← MvPolynomial.homogeneousSubmodule_zero]
    exact a.2
  obtain ⟨c, hc⟩ := Submodule.mem_one.mp ha
  exact ⟨c, Subtype.ext hc⟩

/-- The structure morphism `ℙ¹_k ⟶ Spec k`. -/
noncomputable def projectiveLineToSpec : projectiveLine k ⟶ Spec (.of k) :=
  Proj.toSpecZero (projectiveLineGrading k) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (projectiveLineGrading k 0)))

/-- The projective line is proper over `Spec k`. -/
instance : IsProper (projectiveLineToSpec k) := by
  have : IsScalarTower k (projectiveLineGrading k 0) (MvPolynomial (Fin 2) k) :=
    IsScalarTower.of_algebraMap_eq (R := k) (S := projectiveLineGrading k 0)
      (A := MvPolynomial (Fin 2) k) fun _ => rfl
  have : Algebra.FiniteType (projectiveLineGrading k 0) (MvPolynomial (Fin 2) k) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  have : IsClosedImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap k (projectiveLineGrading k 0)))) :=
    IsClosedImmersion.spec_of_surjective _ (algebraMap_projectiveLineGrading_zero_surjective k)
  rw [projectiveLineToSpec]
  infer_instance

/-- On each chart, the structure morphism of `ℙ¹_k` is given by the inclusion of constants `k → k[X]`. -/
theorem projectiveLineChart_comp_toSpec (i : Fin 2) :
    projectiveLineChart k i ≫ projectiveLineToSpec k =
      Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) := by
  rw [projectiveLineChart, projectiveLineToSpec, Category.assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
  change projectiveLineChartEquiv k i (HomogeneousLocalization.fromZeroRingHom
    (projectiveLineGrading k) (Submonoid.powers (MvPolynomial.X i))
      (algebraMap k (projectiveLineGrading k 0) c)) = Polynomial.C c
  rw [projectiveLineChartEquiv_apply, projectiveLineChartHom_fromZeroRingHom,
    SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq, projectiveLineDehom_C]

/-! ### Glued morphisms over `Spec k` -/

section Lift

variable {k} {Y : Scheme.{u}} (g₀ g₁ : Spec (.of (Polynomial k)) ⟶ Y)
  (h : Spec.map (CommRingCat.ofHom
      (algebraMap (Polynomial k) (Localization.Away (Polynomial.X : Polynomial k)))) ≫ g₀ =
    Spec.map (CommRingCat.ofHom (projectiveLineInvMap k).toRingHom) ≫ g₁)
  (σ : Y ⟶ Spec (.of k))
  (h₀ : g₀ ≫ σ = Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))))
  (h₁ : g₁ ≫ σ = Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))))

include h₀ h₁

/-- A morphism glued from two morphisms over `Spec k` is a morphism over `Spec k`. -/
theorem projectiveLineLift_comp_eq_toSpec :
    projectiveLineLift g₀ g₁ h ≫ σ = projectiveLineToSpec k :=
  projectiveLine_hom_ext
    (by rw [projectiveLineChart_zero_comp_lift_assoc, h₀, projectiveLineChart_comp_toSpec])
    (by rw [projectiveLineChart_one_comp_lift_assoc, h₁, projectiveLineChart_comp_toSpec])

/-- A morphism glued from two morphisms over `Spec k` into a scheme separated over `Spec k` is universally closed. -/
theorem universallyClosed_projectiveLineLift [IsSeparated σ] :
    UniversallyClosed (projectiveLineLift g₀ g₁ h) := by
  have : UniversallyClosed (projectiveLineLift g₀ g₁ h ≫ σ) := by
    rw [projectiveLineLift_comp_eq_toSpec g₀ g₁ h σ h₀ h₁]
    infer_instance
  exact UniversallyClosed.of_comp_of_isSeparated _ σ

/-- **A closed immersion criterion for the projective line.** Let `g₀, g₁ : Spec k[X] ⟶ Y` be immersions over `Spec k` that agree on the overlap, into a scheme `Y` separated over `Spec k`. Suppose that a point `y` of the second chart with the same image as a point of the first chart lies in `D(X)`. Then the glued morphism `ℙ¹_k ⟶ Y` is a closed immersion. -/
theorem isClosedImmersion_projectiveLineLift [IsSeparated σ] [IsPreimmersion g₀]
    [IsPreimmersion g₁]
    (hsep : ∀ x y, g₀ x = g₁ y → (Polynomial.X : Polynomial k) ∉ y.asIdeal) :
    IsClosedImmersion (projectiveLineLift g₀ g₁ h) := by
  have := universallyClosed_projectiveLineLift g₀ g₁ h σ h₀ h₁
  have e₀ (x) : projectiveLineLift g₀ g₁ h (projectiveLineChart k 0 x) = g₀ x := by
    rw [← Scheme.Hom.comp_apply, projectiveLineChart_zero_comp_lift]
  have e₁ (y) : projectiveLineLift g₀ g₁ h (projectiveLineChart k 1 y) = g₁ y := by
    rw [← Scheme.Hom.comp_apply, projectiveLineChart_one_comp_lift]
  have key (x y) (hxy : projectiveLineLift g₀ g₁ h (projectiveLineChart k 0 x) =
      projectiveLineLift g₀ g₁ h (projectiveLineChart k 1 y)) :
      projectiveLineChart k 0 x = projectiveLineChart k 1 y := by
    rw [e₀, e₁] at hxy
    have hy : y ∈ projectiveLineChart k 1 ⁻¹ᵁ (projectiveLineChart k 0).opensRange := by
      rw [projectiveLineChart_preimage_opensRange k (by decide : (1 : Fin 2) ≠ 0)]
      exact hsep x y hxy
    obtain ⟨x', hx'⟩ := Scheme.Hom.mem_opensRange.mp hy
    have : x' = x := g₀.isEmbedding.injective (by rw [← e₀, hx', e₁, hxy])
    rw [← hx', this]
  have hcov (p : projectiveLine k) : p ∈ (projectiveLineChart k 0).opensRange ∨
      p ∈ (projectiveLineChart k 1).opensRange := by
    have hp : p ∈ (projectiveLineChart k 0).opensRange ⊔ (projectiveLineChart k 1).opensRange := by
      rw [projectiveLineChart_opensRange_sup]
      trivial
    exact TopologicalSpace.Opens.mem_sup.mp hp
  have inj : Function.Injective (projectiveLineLift g₀ g₁ h) := by
    intro p q hpq
    rcases hcov p with hp | hp <;> rcases hcov q with hq | hq <;>
      obtain ⟨x, rfl⟩ := Scheme.Hom.mem_opensRange.mp hp <;>
      obtain ⟨y, rfl⟩ := Scheme.Hom.mem_opensRange.mp hq
    · rw [e₀, e₀] at hpq
      rw [g₀.isEmbedding.injective hpq]
    · exact key x y hpq
    · exact (key y x hpq.symm).symm
    · rw [e₁, e₁] at hpq
      rw [g₁.isEmbedding.injective hpq]
  have : SurjectiveOnStalks (projectiveLineLift g₀ g₁ h) := by
    refine IsZariskiLocalAtSource.of_openCover (projectiveLineCover k) fun i => ?_
    have hpre : ∀ i : Fin 2, IsPreimmersion (![g₀, g₁] i) :=
      Fin.forall_fin_two.mpr ⟨inferInstanceAs (IsPreimmersion g₀),
        inferInstanceAs (IsPreimmersion g₁)⟩
    have he : IsPreimmersion
        (Spec.map (CommRingCat.ofHom (projectiveLineChartEquiv k i).symm.toRingHom)) :=
      have := IsClosedImmersion.spec_of_surjective
        (CommRingCat.ofHom (projectiveLineChartEquiv k i).symm.toRingHom)
        (projectiveLineChartEquiv k i).symm.surjective
      inferInstance
    rw [projectiveLineCover_f_comp_lift]
    exact (@IsPreimmersion.comp _ _ _ _ _ he (hpre i)).toSurjectiveOnStalks
  rw [isClosedImmersion_iff]
  exact ⟨this, .of_continuous_injective_isClosedMap (projectiveLineLift g₀ g₁ h).continuous inj
    (projectiveLineLift g₀ g₁ h).isClosedMap⟩

end Lift

end Singularity
