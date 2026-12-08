/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.AllFields.WeierstrassProj
import Singularity.Scheme.ProjBaseChange

/-!
# Base change of the projective Weierstrass cubic

Let `E` be a Weierstrass equation over a field `F` and `S` an extension of `F`. The projective
cubic `W(E.map (algebraMap F S))` of the base change of `E` is the base change of `W(E)`: the
square formed by a map `W(E_S) ⟶ W(E)` and the structure morphisms to `Spec S` and `Spec F` is a
pullback. Steps 2 to 4 of the proof of Proposition 23.3.5 in Section 23.3 of Volume 10 of the
handbook use this to identify `X_Ω` with `W(s)_Ω ⊔ W(a₀)_Ω` and the base change of a Weierstrass
model over `k̄₀` with the cubic of the base changed equation.

The proof is algebra. With `A = F[X, Y, Z] ⧸ (G)`, the ring map `S ⊗[F] A → S[X, Y, Z] ⧸ (G)`
sending `s ⊗ P` to `s P` is graded, and it is bijective, its inverse sending `X_i` to `1 ⊗ X_i`.
So `Proj` of it is an isomorphism `W(E_S) ≅ Proj (S ⊗[F] A)`, and `isPullback_projToSpec` is the
base change square for `Proj (S ⊗[F] A)`.

## Main definitions

* `projIsoOfInverse φ ψ`: the isomorphism `Proj ℬ ≅ Proj 𝒜` induced by mutually inverse graded
  ring maps `φ : 𝒜 →+*ᵍ ℬ` and `ψ : ℬ →+*ᵍ 𝒜`.
* `weierstrassBaseChange E S`: the map `W(E.map (algebraMap F S)) ⟶ W(E)`.

## Main results

* `mem_of_inverse`: the inverse of a bijective graded ring map is graded.
* `map_projToSpec`: `Proj.map` of a graded map of graded `R`-algebras commutes with the structure
  morphisms to `Spec R`.
* `isPullback_weierstrassBaseChange`: `W(E.map (algebraMap F S))` is the base change of `W(E)`
  along `Spec S ⟶ Spec F`.
-/

universe u

namespace Singularity

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial TensorProduct
  HomogeneousLocalization

section graded

variable {R A B : Type u} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {ℬ : ℕ → Submodule R B} [GradedAlgebra ℬ]

/-- The inverse of a bijective graded ring map is graded: if `φ (ψ b) = b` and `ψ (φ a) = a`,
then `ψ` sends `ℬ i` into `𝒜 i`. The degree `i` part `a_i` of `a = ψ b` has `φ a_i = b_i = b`,
so `a = ψ (φ a_i) = a_i`. -/
theorem mem_of_inverse (φ : 𝒜 →+*ᵍ ℬ) {ψ : B → A} (h₁ : ∀ a, ψ (φ a) = a)
    (h₂ : ∀ b, φ (ψ b) = b) {i : ℕ} {b : B} (hb : b ∈ ℬ i) : ψ b ∈ 𝒜 i := by
  have h : φ (DirectSum.decompose 𝒜 (ψ b) i) = b := by
    rw [GradedRingHom.map_directSumDecompose, h₂, DirectSum.decompose_of_mem_same _ hb]
  rw [← h, h₁]
  exact SetLike.coe_mem _

/-- A graded ring map with a graded right inverse satisfies the condition on irrelevant ideals
of `Proj.map`: an element `b` of positive degree is the image of `ψ b`, of the same degree. -/
theorem irrelevant_le_map_of_rightInverse (φ : 𝒜 →+*ᵍ ℬ) (ψ : ℬ →+*ᵍ 𝒜)
    (h : ∀ b, φ (ψ b) = b) :
    HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ := by
  rw [HomogeneousIdeal.irrelevant_le]
  intro i hi b hb
  have hb' : φ (ψ b) ∈ ((HomogeneousIdeal.irrelevant 𝒜).map φ).toIdeal :=
    Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hi (ψ.map_mem hb))
  rwa [h] at hb'

/-- `Proj.map` of a graded ring map equal to the identity is the identity. -/
private theorem proj_map_eq_id (f : 𝒜 →+*ᵍ 𝒜) (hf) (h : f = GradedRingHom.id 𝒜) :
    Proj.map f hf = 𝟙 _ := by
  subst h
  exact Proj.map_id

/-- Mutually inverse graded ring maps `φ : 𝒜 →+*ᵍ ℬ` and `ψ : ℬ →+*ᵍ 𝒜` induce an isomorphism
`Proj ℬ ≅ Proj 𝒜`. -/
noncomputable def projIsoOfInverse (φ : 𝒜 →+*ᵍ ℬ) (ψ : ℬ →+*ᵍ 𝒜) (h₁ : ∀ a, ψ (φ a) = a)
    (h₂ : ∀ b, φ (ψ b) = b) : Proj ℬ ≅ Proj 𝒜 where
  hom := Proj.map φ (irrelevant_le_map_of_rightInverse φ ψ h₂)
  inv := Proj.map ψ (irrelevant_le_map_of_rightInverse ψ φ h₁)
  hom_inv_id := by
    rw [← Proj.map_comp]
    exact proj_map_eq_id _ _ (GradedRingHom.ext h₂)
  inv_hom_id := by
    rw [← Proj.map_comp]
    exact proj_map_eq_id _ _ (GradedRingHom.ext h₁)

set_option backward.isDefEq.respectTransparency false in
/-- `Proj.map` of a graded map of graded `R`-algebras that is `R`-linear on the image of `R`
commutes with the structure morphisms to `Spec R`. -/
theorem map_projToSpec (φ : 𝒜 →+*ᵍ ℬ)
    (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    (h : ∀ r : R, φ (algebraMap R A r) = algebraMap R B r) :
    Proj.map φ hφ ≫ projToSpec 𝒜 = projToSpec ℬ := by
  refine (Proj.mapAffineOpenCover φ hφ).openCover.hom_ext _ _ fun s ↦ ?_
  simp only [Scheme.AffineOpenCover.openCover_f, Proj.mapAffineOpenCover_f]
  rw [Proj.awayι_comp_map_assoc _ _ _ _ s.2.2, awayι_projToSpec, awayι_projToSpec,
    ← Spec.map_comp]
  congr 1
  ext r
  simp [fromZeroRingHom, Away.map, HomogeneousLocalization.map_mk, h]

end graded

section weierstrass

attribute [local instance] MvPolynomial.gradedAlgebra

variable {F : Type u} [Field F] (E : WeierstrassCurve F) (S : Type u) [Field S] [Algebra F S]

/-- The grading of `F[X, Y, Z] ⧸ (G)`, whose `Proj` is `W(E)`. -/
private noncomputable abbrev grading :=
  quotientGrading (homogeneousSubmodule (Fin 3) F) (weierstrassIdeal E)

/-- The image in `S[X, Y, Z]` of the cubic `G` of `E` is the cubic of `E.map (algebraMap F S)`. -/
private theorem polynomial_map :
    (E.map (algebraMap F S)).toProjective.polynomial =
      MvPolynomial.map (algebraMap F S) E.toProjective.polynomial :=
  WeierstrassCurve.Projective.map_polynomial ..

/-- The map `F[X, Y, Z] ⧸ (G) → S[X, Y, Z] ⧸ (G)` induced by `F → S`. -/
private noncomputable def coeffMap :
    MvPolynomial (Fin 3) F ⧸ (weierstrassIdeal E).toIdeal →ₐ[F]
      MvPolynomial (Fin 3) S ⧸ (weierstrassIdeal (E.map (algebraMap F S))).toIdeal :=
  Ideal.quotientMapₐ _ (mapAlgHom (Algebra.ofId F S)) <| Ideal.span_le.mpr <|
    Set.singleton_subset_iff.mpr <| by
      change MvPolynomial.map (algebraMap F S) _ ∈ Ideal.span _
      rw [← polynomial_map]
      exact Ideal.subset_span rfl

private theorem coeffMap_mk (p : MvPolynomial (Fin 3) F) :
    coeffMap E S (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap F S) p) :=
  rfl

/-- The map `S ⊗[F] (F[X, Y, Z] ⧸ (G)) → S[X, Y, Z] ⧸ (G)`, `s ⊗ P ↦ s P`. -/
private noncomputable def toMap :
    S ⊗[F] (MvPolynomial (Fin 3) F ⧸ (weierstrassIdeal E).toIdeal) →ₐ[S]
      MvPolynomial (Fin 3) S ⧸ (weierstrassIdeal (E.map (algebraMap F S))).toIdeal :=
  Algebra.TensorProduct.lift (Algebra.ofId S _) (coeffMap E S) fun _ _ ↦ Commute.all _ _

/-- The inclusion `F[X, Y, Z] ⧸ (G) → S ⊗[F] (F[X, Y, Z] ⧸ (G))` is the map of polynomials
sending `X_i` to `1 ⊗ X_i`. -/
private theorem aeval_eq_includeRight :
    (aeval fun i ↦ (1 : S) ⊗ₜ[F] Ideal.Quotient.mk (weierstrassIdeal E).toIdeal (X i) :
        MvPolynomial (Fin 3) F →ₐ[F] _) =
      Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ F _) :=
  MvPolynomial.algHom_ext fun i ↦ by simp

/-- The map `S[X, Y, Z] ⧸ (G) → S ⊗[F] (F[X, Y, Z] ⧸ (G))`, `X_i ↦ 1 ⊗ X_i`. -/
private noncomputable def invMap :
    MvPolynomial (Fin 3) S ⧸ (weierstrassIdeal (E.map (algebraMap F S))).toIdeal →ₐ[S]
      S ⊗[F] (MvPolynomial (Fin 3) F ⧸ (weierstrassIdeal E).toIdeal) :=
  Ideal.Quotient.liftₐ _ (aeval (R := S) fun i ↦
      (1 : S) ⊗ₜ[F] Ideal.Quotient.mk (weierstrassIdeal E).toIdeal (X i)) fun a ha ↦ by
    have hG : Ideal.Quotient.mk (weierstrassIdeal E).toIdeal E.toProjective.polynomial = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have h0 : aeval (R := S) (fun i ↦ (1 : S) ⊗ₜ[F] Ideal.Quotient.mk
        (weierstrassIdeal E).toIdeal (X i))
          (E.map (algebraMap F S)).toProjective.polynomial = 0 := by
      rw [polynomial_map, aeval_map_algebraMap, aeval_eq_includeRight, AlgHom.comp_apply,
        Ideal.Quotient.mkₐ_eq_mk, hG, map_zero]
    have hle : (weierstrassIdeal (E.map (algebraMap F S))).toIdeal ≤ RingHom.ker (aeval (R := S)
        fun i ↦ (1 : S) ⊗ₜ[F] Ideal.Quotient.mk (weierstrassIdeal E).toIdeal (X i)) :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr h0))
    exact RingHom.mem_ker.mp (hle ha)

private theorem invMap_mk (q : MvPolynomial (Fin 3) S) :
    invMap E S (Ideal.Quotient.mk _ q) = aeval (R := S)
      (fun i ↦ (1 : S) ⊗ₜ[F] Ideal.Quotient.mk (weierstrassIdeal E).toIdeal (X i)) q :=
  rfl

private theorem toMap_invMap (y) : toMap E S (invMap E S y) = y := by
  have h : (toMap E S).comp (invMap E S) = AlgHom.id S _ := by
    refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i ↦ ?_)
    simp [invMap_mk, toMap, coeffMap_mk]
  exact DFunLike.congr_fun h y

private theorem invMap_toMap (x) : invMap E S (toMap E S x) = x := by
  have h : (invMap E S).comp (toMap E S) = AlgHom.id S _ := by
    refine Algebra.TensorProduct.ext_ring <|
      Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i ↦ ?_)
    simp [invMap_mk, toMap, coeffMap_mk]
  exact DFunLike.congr_fun h x

/-- `S ⊗[F] (F[X, Y, Z] ⧸ (G)) → S[X, Y, Z] ⧸ (G)` is graded: `1 ⊗ P` goes to `P` for `P`
homogeneous over `F`. -/
private theorem toMap_mem {i : ℕ} {x} (hx : x ∈ (grading E i).baseChange S) :
    toMap E S x ∈ grading (E.map (algebraMap F S)) i := by
  rw [Submodule.baseChange_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ⟨p, hp, rfl⟩, rfl⟩ := hx
    have h : toMap E S (1 ⊗ₜ Ideal.Quotient.mk _ p) =
        Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap F S) p) := by
      simp [toMap, coeffMap_mk]
    rw [TensorProduct.mk_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, h]
    exact quotientGrading.mk_mem _ ((mem_homogeneousSubmodule _ _).mpr
      (((mem_homogeneousSubmodule _ _).mp hp).map _))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul s x _ hx => rw [map_smul]; exact Submodule.smul_mem _ s hx

/-- `S ⊗[F] (F[X, Y, Z] ⧸ (G)) → S[X, Y, Z] ⧸ (G)` as a graded ring map. -/
private noncomputable def toMapGraded :
    (fun i ↦ (grading E i).baseChange S) →+*ᵍ grading (E.map (algebraMap F S)) where
  toRingHom := (toMap E S).toRingHom
  map_mem := toMap_mem E S

/-- `S[X, Y, Z] ⧸ (G) → S ⊗[F] (F[X, Y, Z] ⧸ (G))` as a graded ring map. -/
private noncomputable def invMapGraded :
    grading (E.map (algebraMap F S)) →+*ᵍ fun i ↦ (grading E i).baseChange S where
  toRingHom := (invMap E S).toRingHom
  map_mem := mem_of_inverse (toMapGraded E S) (invMap_toMap E S) (toMap_invMap E S)

/-- `W(E.map (algebraMap F S)) ≅ Proj (S ⊗[F] (F[X, Y, Z] ⧸ (G)))`. -/
private noncomputable def projIso :
    weierstrassProj (E.map (algebraMap F S)) ≅ Proj fun i ↦ (grading E i).baseChange S :=
  projIsoOfInverse (toMapGraded E S) (invMapGraded E S) (invMap_toMap E S) (toMap_invMap E S)

/-- The map `W(E.map (algebraMap F S)) ⟶ W(E)`, `Proj` of `F[X, Y, Z] ⧸ (G) → S[X, Y, Z] ⧸ (G)`
up to the identification `S[X, Y, Z] ⧸ (G) = S ⊗[F] (F[X, Y, Z] ⧸ (G))`. -/
noncomputable def weierstrassBaseChange :
    weierstrassProj (E.map (algebraMap F S)) ⟶ weierstrassProj E :=
  (projIso E S).hom ≫ Proj.map (baseChangeHom (grading E) S)
    (irrelevant_le_map_baseChangeHom (grading E) S)

/-- **The projective Weierstrass cubic commutes with base change.** For an extension `S` of `F`,
`W(E.map (algebraMap F S))` is the base change of `W(E)` along `Spec S ⟶ Spec F`. -/
theorem isPullback_weierstrassBaseChange :
    IsPullback (weierstrassBaseChange E S) (weierstrassToSpec (E.map (algebraMap F S)))
      (weierstrassToSpec E) (Spec.map (CommRingCat.ofHom (algebraMap F S))) := by
  refine (isPullback_projToSpec (grading E) S).of_iso (projIso E S).symm (Iso.refl _)
    (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · simp [weierstrassBaseChange]
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp]
    exact map_projToSpec _ _ fun r ↦ (toMap E S).commutes r

end weierstrass

end Singularity
