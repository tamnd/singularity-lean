/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeFlowBound
import Singularity.Frames.CubeFlowWeight
import Singularity.Frames.CubeVariety
import Singularity.Statements.CubeFrame

/-!
# The cube frames of a link frame

Let `A` be a link frame with variety `X`, and `S` a finite set of patching variables. Definition 11.1.7 of Volume 10 of the handbook builds the cube frame `A_S` on `X_S = X × 𝔸^S`, and the paragraphs "The graded pair", "The weights" and "The chain" after it check that it is a link frame. This file assembles the cube frame from the earlier stages. It is the last stage of the construction of the cube frames.

## The proof

The variety, the boundary and the regularity are the first stage (`Singularity.Frames.CubeVariety`). The weights `K_ℓ t^a` and their properties are the third stage (`Singularity.Frames.CubeWeight`), the graded rings of sections and boundary ideals the fourth (`Singularity.Frames.CubeGraded`). The chain is the chain of `A`, with each flow extended by fixing the `t_v` (`Singularity.Frames.CubeFlow`), followed by the translations `τ_v` of radius `e^(-N_v)` in the order of `S`. Condition (C1) for them is the sixth stage (`Singularity.Frames.CubeFlowWeight`), and condition (C3) the seventh (`Singularity.Frames.CubeFlowBound`). The characters `(ℓ, a)` of `T × 𝔾_m^S` are indexed by `ℤ^(r + |S|)`, with the coordinates of `ℤ^S` in the order of `S`.

## Main results

* `Singularity.LinkFrame.cubeLinkFrame`: the link frame `A_S` on `X × 𝔸^S`.
* `Singularity.LinkFrame.cubeFrame`: the cube frame of `A` for `S`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory PowerSeries

universe u

namespace Singularity

/-- If the subgroup `T` is graded by the `K_λ`, it is graded by the `K_(e μ)` for an equivalence `e`. -/
theorem IsGradedBy.comp_equiv {Λ Λ' K : Type*} [AddCommGroup K] {W : Λ → AddSubgroup K}
    {T : AddSubgroup K} (e : Λ' ≃ Λ) (h : IsGradedBy W T) : IsGradedBy (W ∘ e) T :=
  h.trans (e.iSup_comp (g := fun p => T ⊓ W p)).symm

/-- The bound `N_v` of a variable is nonnegative, so the radius `e^(-N_v)` of the translation `τ_v` is at most `1`. -/
theorem Patching.Var.bound_nonneg (v : Patching.Var) : 0 ≤ v.bound := by
  cases v <;> simp only [Patching.Var.bound] <;> positivity

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k) (S : Finset Patching.Var)

/-- The identification of the characters `ℤ^(r + |S|)` of the cube frame with `ℤ^r × ℤ^S`, with the coordinates of `ℤ^S` in the order of `S`. -/
noncomputable def cubeIndexEquiv :
    (Fin (A.rank + S.card) → ℤ) ≃+ (Fin A.rank → ℤ) × (ULift.{u} S → ℤ) where
  toFun ℓ :=
    (fun i => ℓ (Fin.castAdd S.card i), fun v => ℓ (Fin.natAdd A.rank (S.equivFin v.down)))
  invFun p := Fin.append p.1 fun j => p.2 ⟨S.equivFin.symm j⟩
  left_inv ℓ := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun j => ?_) j <;> simp
  right_inv p := by
    ext <;> simp
  map_add' _ _ := rfl

/-- The cube frame `A_S` on `X × 𝔸^S` (Definition 11.1.7): the boundary `π 𝒪`, the weights `K_ℓ t^a`, the stable affine open sets `U_x × 𝔸^S`, and the chain of `A` extended by fixing the `t_v`, followed by the translations `τ_v` of radius `e^(-N_v)` in the order of `S`. -/
noncomputable def cubeLinkFrame : LinkFrame.{u} k where
  X := 𝔸(ULift.{u} S; A.X)
  toBase := 𝔸(ULift.{u} S; A.X) ↘ A.X ≫ A.toBase
  isIntegrallyClosed := isIntegrallyClosed_stalk_affineSpace A.isIntegrallyClosed
  boundary := A.boundary.comap (𝔸(ULift.{u} S; A.X) ↘ A.X)
  boundary_invertible := exists_stalkIdeal_comap_eq_span A.boundary_invertible
  regular_off_boundary := by
    have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
    have : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.toBase
    exact compl_support_comap_subset_regularLocus A.regular_off_boundary
  rank := A.rank + S.card
  weight ℓ := A.cubeWeight (ULift.{u} S) (A.cubeIndexEquiv S ℓ)
  mul_mem_weight ℓ m a b ha hb := by
    rw [map_add]
    exact A.mul_mem_cubeWeight (ULift.{u} S) _ _ _ _ ha hb
  inv_mem_weight ℓ a ha := by
    rw [map_neg]
    exact A.inv_mem_cubeWeight (ULift.{u} S) _ _ ha
  base_mem_weight c := by
    rw [map_zero]
    exact A.toFunctionField_mem_cubeWeight (ULift.{u} S) c
  independent := (A.iSupIndep_cubeWeight (ULift.{u} S)).comp (A.cubeIndexEquiv S).injective
  stableOpen := A.cubeStableOpen (ULift.{u} S)
  mem_stableOpen := A.mem_cubeStableOpen (ULift.{u} S)
  graded z :=
    (A.isGradedBy_cubeWeight_range (ULift.{u} S) z).comp_equiv (A.cubeIndexEquiv S).toEquiv
  boundary_graded z :=
    (A.isGradedBy_cubeWeight_boundary (ULift.{u} S) z).comp_equiv (A.cubeIndexEquiv S).toEquiv
  chainLength := A.chainLength + S.card
  flow := Fin.append (A.cubeFlow (ULift.{u} S)) fun j =>
    A.cubeTranslation (ULift.{u} S) ⟨S.equivFin.symm j⟩
  radius := Fin.append A.radius fun j => Real.exp (-(S.equivFin.symm j : Patching.Var).bound)
  radius_pos i := by
    induction i using Fin.addCases with
    | left i => simpa using A.radius_pos i
    | right j => simpa using Real.exp_pos _
  flowDomain := Fin.append (fun i => (𝔸(ULift.{u} S; A.X) ↘ A.X) ⁻¹' A.flowDomain i)
    fun _ => Set.univ
  isOpen_flowDomain := Fin.addCases (fun i => by
      simpa using (A.isOpen_flowDomain i).preimage (𝔸(ULift.{u} S; A.X) ↘ A.X).continuous)
    fun _ => by simp
  constantCoeff_flow i g := by
    induction i using Fin.addCases with
    | left i => simpa using A.constantCoeff_cubeFlow (ULift.{u} S) i g
    | right j => simpa using A.constantCoeff_cubeTranslation (ULift.{u} S) _ g
  flow_weight i := by
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨χ, hχ⟩ := A.cubeFlow_weight (ULift.{u} S) i
      refine ⟨(A.cubeIndexEquiv S).symm χ, fun ℓ g m hg => ?_⟩
      simpa only [Fin.append_left, map_add, map_zsmul, AddEquiv.apply_symm_apply] using
        hχ _ g m hg
    | right j =>
      obtain ⟨χ, hχ⟩ := A.cubeTranslation_weight (ULift.{u} S) ⟨S.equivFin.symm j⟩
      refine ⟨(A.cubeIndexEquiv S).symm χ, fun ℓ g m hg => ?_⟩
      simpa only [Fin.append_right, map_add, map_zsmul, AddEquiv.apply_symm_apply] using
        hχ _ g m hg
  flow_boundary := OnDomain.of_mem fun i w hw g hg m _ => by
    induction i using Fin.addCases with
    | left i =>
      simpa only [Fin.append_left] using A.cubeFlow_boundary (ULift.{u} S) i w
        (mem_dom_iff.2 ((inDom_preimage (Fin.append_left _ _ i)).1 hw)) hg m
    | right j =>
      simpa only [Fin.append_right] using A.cubeTranslation_boundary (ULift.{u} S) _
        (Real.exp_pos _) (Real.exp_le_one_iff.2 (neg_nonpos.2 (Patching.Var.bound_nonneg _)))
        w.toBethPoint hg m

/-- The first steps of the chain of `A_S` are the flows `θ_i^S` of `A`, extended by fixing the `t_v`. -/
theorem cubeLinkFrame_flow_castAdd (i : Fin A.chainLength) (h) :
    (A.cubeLinkFrame S).flow (Fin.cast h (Fin.castAdd S.card i)) = A.cubeFlow (ULift.{u} S) i :=
  Fin.append_left (A.cubeFlow (ULift.{u} S))
    (fun j => A.cubeTranslation (ULift.{u} S) ⟨S.equivFin.symm j⟩) i

/-- The last `|S|` steps of the chain of `A_S` are the translations `τ_v`, in the order of `S`. -/
theorem cubeLinkFrame_flow_natAdd (j : Fin S.card) (h) :
    (A.cubeLinkFrame S).flow (Fin.cast h (Fin.natAdd A.chainLength j)) =
      A.cubeTranslation (ULift.{u} S) ⟨S.equivFin.symm j⟩ :=
  Fin.append_right (A.cubeFlow (ULift.{u} S))
    (fun j => A.cubeTranslation (ULift.{u} S) ⟨S.equivFin.symm j⟩) j

/-- The first radii of the chain of `A_S` are the radii of `A`. -/
theorem cubeLinkFrame_radius_castAdd (i : Fin A.chainLength) (h) :
    (A.cubeLinkFrame S).radius (Fin.cast h (Fin.castAdd S.card i)) = A.radius i :=
  Fin.append_left A.radius (fun j => Real.exp (-(S.equivFin.symm j : Patching.Var).bound)) i

/-- The radius of the translation `τ_v` in the chain of `A_S` is `e^(-N_v)`. -/
theorem cubeLinkFrame_radius_natAdd (j : Fin S.card) (h) :
    (A.cubeLinkFrame S).radius (Fin.cast h (Fin.natAdd A.chainLength j)) =
      Real.exp (-(S.equivFin.symm j : Patching.Var).bound) :=
  Fin.append_right A.radius (fun j => Real.exp (-(S.equivFin.symm j : Patching.Var).bound)) j

/-- The cube frame of `A` for `S` (Definition 11.1.7): the link frame `cubeLinkFrame A S` on `X × 𝔸^S`, with the projection to `X`, the coordinates `t_v`, the map `ι : K → K(t)` and the order of `S`. -/
noncomputable def cubeFrame : A.CubeFrame S where
  frame := A.cubeLinkFrame S
  proj := 𝔸(ULift.{u} S; A.X) ↘ A.X
  coord v := AffineSpace.coord A.X ⟨v⟩
  isIso_homOfVector := by
    have h : AffineSpace.homOfVector (𝔸(ULift.{u} S; A.X) ↘ A.X)
        (fun v : ULift.{u} S => AffineSpace.coord A.X ⟨v.down⟩) = 𝟙 _ := by
      ext1 <;> simp
    change IsIso (AffineSpace.homOfVector (𝔸(ULift.{u} S; A.X) ↘ A.X)
      fun v : ULift.{u} S => AffineSpace.coord A.X ⟨v.down⟩)
    rw [h]
    infer_instance
  proj_toBase := rfl
  stalkIdeal_boundary := stalkIdeal_comap A.boundary (𝔸(ULift.{u} S; A.X) ↘ A.X)
  ι := affineSpaceFieldMap (ULift.{u} S) A.X
  ι_comp_algebraMap := affineSpaceFieldMap_comp_algebraMap (ULift.{u} S)
  stableOpen_eq _ := rfl
  weightEquiv := (A.cubeIndexEquiv S).trans (AddEquiv.prodCongr (AddEquiv.refl _)
    (LinearEquiv.funCongrLeft ℤ ℤ Equiv.ulift.symm).toAddEquiv)
  mem_weight_iff ℓ a F :=
    ((congrArg (F ∈ A.cubeWeight (ULift.{u} S) ·)
      ((A.cubeIndexEquiv S).apply_symm_apply (ℓ, fun v => a v.down))).to_iff.trans
        (A.mem_cubeWeight (ULift.{u} S))).trans
      (exists_congr fun g => and_congr_right fun _ => Eq.to_iff (congrArg
        (fun P : 𝔸(ULift.{u} S; A.X).functionField =>
          (F : 𝔸(ULift.{u} S; A.X).functionField) = affineSpaceFieldMap (ULift.{u} S) A.X g * P)
        (Fintype.prod_equiv Equiv.ulift
          (fun v : ULift.{u} S => affineSpaceVar (ULift.{u} S) A.X v ^ a v.down)
          (fun v : S => affineSpaceVar (ULift.{u} S) A.X ⟨v⟩ ^ a v) fun _ => rfl)))
  chainLength_eq := rfl
  order := S.equivFin
  flow_map i g := by
    rw [cubeLinkFrame_flow_castAdd]
    exact A.cubeFlow_map (ULift.{u} S) i g
  flow_coord i v := by
    rw [cubeLinkFrame_flow_castAdd]
    exact A.cubeFlow_var (ULift.{u} S) i ⟨v⟩
  radius_eq i := A.cubeLinkFrame_radius_castAdd S i _
  translation_map v g := by
    rw [cubeLinkFrame_flow_natAdd, Equiv.symm_apply_apply]
    exact A.cubeTranslation_map (ULift.{u} S) ⟨v⟩ g
  translation_coord v u := by
    rw [cubeLinkFrame_flow_natAdd, Equiv.symm_apply_apply]
    exact (A.cubeTranslation_var (ULift.{u} S) ⟨v⟩ ⟨u⟩).trans
      (congrArg (C (affineSpaceVar (ULift.{u} S) A.X ⟨u⟩) + ·) (if_congr ULift.ext_iff rfl rfl))
  translation_radius v := by
    rw [cubeLinkFrame_radius_natAdd, Equiv.symm_apply_apply]
  closure_eq_top := by
    have h : (Set.range fun v : S => affineSpaceVar (ULift.{u} S) A.X ⟨v⟩) =
        Set.range (affineSpaceVar (ULift.{u} S) A.X) :=
      Equiv.ulift.symm.surjective.range_comp (affineSpaceVar (ULift.{u} S) A.X)
    change Subfield.closure (Set.range (affineSpaceFieldMap (ULift.{u} S) A.X) ∪
      Set.range fun v : S => affineSpaceVar (ULift.{u} S) A.X ⟨v⟩) = ⊤
    rw [h]
    exact closure_affineSpaceFieldMap (ULift.{u} S)

end LinkFrame

end Singularity
