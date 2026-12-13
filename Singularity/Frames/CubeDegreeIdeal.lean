/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.FrameSliceCoeff

/-!
# The homogeneous components of an invariant ideal of a cube frame

This file is part of item PC.9 of Statement P on issue #1432 (Volume 10, Proposition 7.11(b)). Let `C` be a cube frame of `A` for a finite set `S` of patching variables, with coordinates `t_v`, and `Ξ` an ideal of `C` that is invariant under the torus. For an exponent `d : S → ℕ` the component of degree `d` is the ideal

  `J_d = (Ξ : t^d) ∩ 𝒪_X`

of `A`: the push forward along the projection of the colon ideal (`CubeFrame.degreeIdeal`). Each `J_d` is invariant under the torus of `A`, and its support lies in the support of the boundary when the support of `Ξ` does.

## The proof

For the grading of `J_d`, write a section `g` of `J_d` on `U_x` as a sum of homogeneous `g_ℓ` of weight `ℓ`. The `ι(g_ℓ) t^d` have the distinct weights `(ℓ, d)` and sum to the section `g t^d` of `Ξ`, so each is a section of `Ξ`, and `g_ℓ` is a section of `J_d`.

## Main definitions

* `Singularity.LinkFrame.CubeFrame.degreeIdeal`: the component `J_d = (Ξ : t^d) ∩ 𝒪_X` of degree `d`.

## Main results

* `Singularity.LinkFrame.CubeFrame.isInvariant_degreeIdeal`: `J_d` is invariant when `Ξ` is.
* `Singularity.LinkFrame.CubeFrame.support_degreeIdeal_subset`: the support of `J_d` lies in the boundary when the support of `Ξ` does.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

section Graded

variable {ι κ G G' : Type*} [AddCommGroup G] [AddCommGroup G']

/-- An element of `⨆ i, T ⊓ W i` is a finite sum of elements of the `T ⊓ W i`. -/
private theorem exists_finsupp_of_mem_iSup {W : ι → AddSubgroup G} {T : AddSubgroup G} {y : G}
    (hy : y ∈ ⨆ i, T ⊓ W i) :
    ∃ f : ι →₀ G, (∀ i, f i ∈ T ⊓ W i) ∧ (f.sum fun _ g => g) = y := by
  classical
  refine AddSubgroup.iSup_induction _
    (C := fun y => ∃ f : ι →₀ G, (∀ i, f i ∈ T ⊓ W i) ∧ (f.sum fun _ g => g) = y) hy
    (fun i g hg => ⟨Finsupp.single i g, fun j => ?_, Finsupp.sum_single_index rfl⟩)
    ⟨0, fun _ => zero_mem _, Finsupp.sum_zero_index⟩
    fun y y' ⟨f, hf, hfy⟩ ⟨f', hf', hfy'⟩ => ⟨f + f', fun i => add_mem (hf i) (hf' i), by
      rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, hfy, hfy']⟩
  rw [Finsupp.single_apply]
  split_ifs with h
  · subst h
    exact hg
  · exact zero_mem _

/-- Let `T` be graded by `W` and `T'` graded by the independent `W'`, and let `ψ` map `W i` into `W' (e i)` for an injective `e`. Then the elements of `T` that `ψ` maps into `T'` form a group graded by `W`. -/
private theorem isGradedBy_inf_comap {W : ι → AddSubgroup G} {W' : κ → AddSubgroup G'}
    (hind : iSupIndep W') {T : AddSubgroup G} {T' : AddSubgroup G'} (hT : IsGradedBy W T)
    (hT' : IsGradedBy W' T') (ψ : G →+ G') {e : ι → κ} (he : Function.Injective e)
    (hψ : ∀ i, ∀ y ∈ W i, ψ y ∈ W' (e i)) : IsGradedBy W (T ⊓ T'.comap ψ) := by
  classical
  refine le_antisymm (fun y hy => ?_) (iSup_le fun _ => inf_le_left)
  have hyT : y ∈ ⨆ i, T ⊓ W i := hT ▸ (AddSubgroup.mem_inf.1 hy).1
  obtain ⟨f, hf, rfl⟩ := exists_finsupp_of_mem_iSup hyT
  have hψy : ψ (f.sum fun _ g => g) ∈ T' := (AddSubgroup.mem_inf.1 hy).2
  rw [Finsupp.sum] at hψy ⊢
  refine sum_mem fun i hi => AddSubgroup.mem_iSup_of_mem i (AddSubgroup.mem_inf.2
    ⟨AddSubgroup.mem_inf.2 ⟨(AddSubgroup.mem_inf.1 (hf i)).1, ?_⟩, (AddSubgroup.mem_inf.1 (hf i)).2⟩)
  rw [map_sum, ← Finset.add_sum_erase _ _ hi] at hψy
  refine mem_of_isGradedBy_fibre hind hT' (fun μ => μ) (e i) ?_ ?_ hψy
  · exact AddSubgroup.mem_iSup_of_mem (e i)
      (AddSubgroup.mem_iSup_of_mem rfl (hψ i _ (AddSubgroup.mem_inf.1 (hf i)).2))
  · exact sum_mem fun j hj => AddSubgroup.mem_iSup_of_mem (e j)
      (AddSubgroup.mem_iSup_of_mem (he.ne (Finset.ne_of_mem_erase hj))
        (hψ j _ (AddSubgroup.mem_inf.1 (hf j)).2))

end Graded

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var}
  (C : A.CubeFrame S)

/-- The projection of a cube frame is affine. -/
private theorem isAffineHom_proj : IsAffineHom C.proj := by
  rw [← toAffineSpace_over]
  infer_instance

/-- The component `J_d = (Ξ : t^d) ∩ 𝒪_X` of degree `d` of an ideal `Ξ` of the cube frame `C`: the ideal of `A` whose sections on `U` are the `g` with `g t^d ∈ Ξ` on `U × 𝔸^S` (`CubeFrame.mem_degreeIdeal`). -/
noncomputable def degreeIdeal (Ξ : C.frame.X.IdealSheafData) (d : S → ℕ) : A.X.IdealSheafData :=
  coeffIdeal C.proj (∏ v, C.coord v ^ d v) Ξ 1

/-- A section `g` on `U` lies in `J_d` if and only if `g t^d` lies in `Ξ` on `U × 𝔸^S`. -/
theorem mem_degreeIdeal (Ξ : C.frame.X.IdealSheafData) (d : S → ℕ) {U : A.X.affineOpens}
    {V : C.frame.X.affineOpens} (hV : (V : C.frame.X.Opens) = C.proj ⁻¹ᵁ (U : A.X.Opens))
    {g : Γ(A.X, U)} :
    g ∈ (C.degreeIdeal Ξ d).ideal U ↔ (C.proj.appLE U V hV.le).hom g *
      C.frame.X.presheaf.map (homOfLE le_top).op (∏ v, C.coord v ^ d v) ∈ Ξ.ideal V := by
  have := C.isAffineHom_proj
  rw [degreeIdeal, mem_coeffIdeal C.proj _ Ξ 1 hV, pow_one]

/-- `J_d t^d ⊆ Ξ`. -/
theorem comap_degreeIdeal_mul_le (Ξ : C.frame.X.IdealSheafData) (d : S → ℕ) :
    (C.degreeIdeal Ξ d).comap C.proj *
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {∏ v, C.coord v ^ d v}) ≤ Ξ := by
  have h := comap_coeffIdeal_mul_le C.proj (∏ v, C.coord v ^ d v) Ξ 1
  rw [pow_one] at h
  exact h

/-- The image in the function field of `C` of a section `b t^d` on `U_x × 𝔸^S` is `ι(b) t^d`. -/
private theorem sectionsToFunctionField_mul_coord (z : C.frame.X) {V : C.frame.X.Opens}
    (hV : V = C.proj ⁻¹ᵁ (A.stableOpen (C.proj z) : A.X.Opens)) (hz : z ∈ V)
    (b : Γ(A.X, A.stableOpen (C.proj z))) (d : S → ℕ) :
    sectionsToFunctionField V z hz ((C.proj.appLE _ V hV.le).hom b *
        C.frame.X.presheaf.map (homOfLE le_top).op (∏ v, C.coord v ^ d v)) =
      C.ι (sectionsToFunctionField _ (C.proj z) (A.mem_stableOpen _) b) *
        ∏ v, (C.frame.X.presheaf.germ ⊤ (genericPoint C.frame.X) trivial (C.coord v) :
          C.frame.X.functionField) ^ d v := by
  have hτ (v : S) : sectionsToFunctionField V z hz
      (C.frame.X.presheaf.map (homOfLE le_top).op (C.coord v)) =
        C.frame.X.presheaf.germ ⊤ (genericPoint C.frame.X) trivial (C.coord v) := by
    simp only [sectionsToFunctionField, RingHom.comp_apply]
    rw [TopCat.Presheaf.germ_res_apply]
    have : Nonempty (⊤ : C.frame.X.Opens) := ⟨⟨z, trivial⟩⟩
    exact Scheme.algebraMap_germ_eq_germToFunctionField _ _ _
  have hb : sectionsToFunctionField V z hz ((C.proj.appLE _ V hV.le).hom b) =
      C.ι (sectionsToFunctionField _ (C.proj z) (A.mem_stableOpen _) b) := by
    simp only [sectionsToFunctionField, RingHom.comp_apply]
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]
    have h1 := Scheme.Hom.germ_stalkMap_apply C.proj (A.stableOpen (C.proj z) : A.X.Opens) z
      (A.mem_stableOpen (C.proj z)) b
    exact (congrArg (algebraMap _ _) h1).symm.trans
      (DFunLike.congr_fun (C.ι_comp_algebraMap z) _).symm
  simp only [map_mul, map_prod, map_pow, hb, hτ]

/-- `ι(y) t^d` has weight `(ℓ, d)` for `y` of weight `ℓ`. -/
private theorem ι_mul_mem_weight {ℓ : Fin A.rank → ℤ} {y : A.X.functionField}
    (hy : y ∈ A.weight ℓ) (d : S → ℕ) :
    C.ι y * ∏ v, (C.frame.X.presheaf.germ ⊤ (genericPoint C.frame.X) trivial (C.coord v) :
      C.frame.X.functionField) ^ d v ∈
        C.frame.weight (C.weightEquiv.symm (ℓ, fun v => (d v : ℤ))) :=
  (C.mem_weight_iff ℓ _ _).2 ⟨y, hy, by simp only [zpow_natCast]⟩

/-- The component `J_d` of an invariant ideal `Ξ` of `C` is invariant under the torus of `A`. -/
theorem isInvariant_degreeIdeal {Ξ : C.frame.X.IdealSheafData} (hΞ : C.frame.IsInvariant Ξ)
    (d : S → ℕ) : A.IsInvariant (C.degreeIdeal Ξ d) := by
  intro x
  obtain ⟨z, rfl⟩ : ∃ z, C.proj z = x := ⟨(C.lift (𝟙 A.X) fun _ => 0) x, by
    rw [← Scheme.Hom.comp_apply, lift_proj]
    rfl⟩
  have hVA := C.stableOpen_eq z
  have hz := C.frame.mem_stableOpen z
  let ψ : A.X.functionField →+ C.frame.X.functionField :=
    (AddMonoidHom.mulRight (∏ v, (C.frame.X.presheaf.germ ⊤ (genericPoint C.frame.X) trivial
      (C.coord v) : C.frame.X.functionField) ^ d v)).comp C.ι.toAddMonoidHom
  have key : ((C.degreeIdeal Ξ d).ideal (A.stableOpen (C.proj z))).toAddSubgroup.map
      (sectionsToFunctionField _ (C.proj z) (A.mem_stableOpen _)).toAddMonoidHom =
        (sectionsToFunctionField _ (C.proj z) (A.mem_stableOpen _)).range.toAddSubgroup ⊓
          ((Ξ.ideal (C.frame.stableOpen z)).toAddSubgroup.map
            (sectionsToFunctionField _ z hz).toAddMonoidHom).comap ψ := by
    ext y
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g, rfl⟩, _, (C.mem_degreeIdeal Ξ d hVA).1 hg,
        C.sectionsToFunctionField_mul_coord z hVA hz g d⟩
    · rintro ⟨⟨g, rfl⟩, s, hs, hsg⟩
      refine ⟨g, (C.mem_degreeIdeal Ξ d hVA).2 ?_, rfl⟩
      rwa [sectionsToFunctionField_injective _ z hz
        (hsg.trans (C.sectionsToFunctionField_mul_coord z hVA hz g d).symm)] at hs
  rw [key]
  exact isGradedBy_inf_comap C.frame.independent (A.graded _) (hΞ z) ψ
    (e := fun ℓ => C.weightEquiv.symm (ℓ, fun v => (d v : ℤ)))
    (fun ℓ ℓ' h => (Prod.mk.inj (C.weightEquiv.symm.injective h)).1)
    fun ℓ y hy => C.ι_mul_mem_weight hy d

/-- The support of the component `J_d` lies in the support of the boundary of `A` when the support of `Ξ` lies in the support of the boundary of `C`. -/
theorem support_degreeIdeal_subset {Ξ : C.frame.X.IdealSheafData}
    (hΞ : (Ξ.support : Set C.frame.X) ⊆ C.frame.boundary.support) (d : S → ℕ) :
    ((C.degreeIdeal Ξ d).support : Set A.X) ⊆ A.boundary.support := by
  have := C.isAffineHom_proj
  have hle : Ξ.map C.proj ≤ C.degreeIdeal Ξ d :=
    Scheme.IdealSheafData.map_mono C.proj (Scheme.IdealSheafData.le_def.2 fun U g hg =>
      mem_colonIdeal.2 (Ideal.mul_mem_right _ _ hg))
  intro x hx
  have hx' : x ∈ (Ξ.map C.proj).support := Scheme.IdealSheafData.support_antitone hle hx
  rw [Scheme.IdealSheafData.support_map] at hx'
  refine closure_minimal ?_ A.boundary.support.isClosed hx'
  rintro _ ⟨z, hz, rfl⟩
  by_contra hzx
  have h := C.stalkIdeal_boundary z
  rw [pullbackIdealAt, stalkIdeal_eq_top_of_notMem hzx, Ideal.map_top] at h
  exact stalkIdeal_ne_top_iff.2 (hΞ hz) h

end LinkFrame.CubeFrame

end Singularity
