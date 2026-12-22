/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.FrameSliceStable

/-!
# The closure pieces of a stable ideal: invariance and support

Let `A_T` be a cube frame over `A_S` along `q : X_T ⟶ X_S`, and let `d : T → ℕ` vanish on `S`. For an ideal `J` of `X_T`, the piece of `J` of degree `d` in the new coordinates is the coefficient ideal `K_d = (J : t^d) ∩ 𝒪_{X_S}` along the monomial `t^d = ∏_v t_v^(d v)` (`Singularity.LinkFrame.CubeFrame.coordMonomial`). These are the closure pieces of the cube models: the pieces of degree `d` of an ideal `J` itself need not be stable, those of its integral closure are. This file proves the first two of the three conditions of `isStable_iff_isIntegralOverIdeal` for `K_d`, for any global section in place of `t^d`, and provides the flows that the third one needs.

## The proof

The ideal `K_d` is invariant if `J` is, since `t^d` is homogeneous of weight `(0, d)` and `F ↦ κ(F) t^d` shifts the weights of `K_S` by this weight; the proof is that of `Restricts.isInvariant_coeffIdeal` with `t_v^n` replaced by a homogeneous section. Its support lies in the boundary if that of `J` does, since `J 𝒪_{X_S} ⊆ K_d`. A flow `θ'` of `A_S` is the restriction to `K_S` of a flow of `A_T` with the same radius that fixes every `t_v` with `v ∈ T \ S`, the flow of `Restricts.exists_flow_eq`, so this flow fixes `t^d`.

## Main definitions

* `Singularity.LinkFrame.CubeFrame.coordMonomial`: the monomial `t^d` in the coordinates of a cube frame.

## Main results

* `Singularity.LinkFrame.CubeFrame.Restricts.isInvariant_coeffIdeal_of_mem_weight`: the coefficient ideals of an invariant ideal along a homogeneous section are invariant.
* `Singularity.LinkFrame.CubeFrame.Restricts.support_coeffIdeal_subset_of_section`: the coefficient ideals along a section have their support in the boundary.
* `Singularity.LinkFrame.CubeFrame.Restricts.exists_flow_eq_coordMonomial`: each flow of `A_S` is the restriction of a flow of `A_T` with the same radius that fixes `t^d`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory PowerSeries

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

namespace CubeFrame

variable {S T : Finset Patching.Var} {C' : A.CubeFrame T} {C : A.CubeFrame S}
  {q : C'.frame.X ⟶ C.frame.X} {κ : C.frame.X.functionField →+* C'.frame.X.functionField}

/-- The monomial `t^d = ∏_v t_v^(d v)` in the coordinates of the cube frame `A_T`, a global section of `X_T`. -/
noncomputable def coordMonomial (C : A.CubeFrame T) (d : T → ℕ) : Γ(C.frame.X, ⊤) :=
  ∏ v, C.coord v ^ d v

/-- The germ of `t^d` is the product of the powers of the germs of the coordinates. -/
theorem germ_coordMonomial (C : A.CubeFrame T) (d : T → ℕ) (x : C.frame.X) :
    C.frame.X.presheaf.germ ⊤ x trivial (C.coordMonomial d) =
      ∏ v, C.frame.X.presheaf.germ ⊤ x trivial (C.coord v) ^ d v := by
  rw [coordMonomial, map_prod]
  simp only [map_pow]

/-- The power `(t^d)^n` is homogeneous of weight `(0, n d)` in `K_T`. -/
theorem germ_coordMonomial_pow_mem_weight (C : A.CubeFrame T) (d : T → ℕ) (n : ℕ) :
    C.frame.X.presheaf.germ ⊤ (genericPoint C.frame.X) trivial (C.coordMonomial d) ^ n ∈
      C.frame.weight (C.weightEquiv.symm (0, fun v => ((n * d v : ℕ) : ℤ))) := by
  refine (C.mem_weight_iff _ _ _).2 ⟨1, A.one_mem_weight, ?_⟩
  rw [map_one, one_mul, germ_coordMonomial, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [zpow_natCast, ← pow_mul, mul_comm]


/-- The coefficient ideals `Ξ_n = (Ξ : τ^n) ∩ 𝒪_{X_S}` of an invariant ideal `Ξ` of `X_T` along a global section `τ` of `X_T` with `τ^n` homogeneous of weight `μ₀` are invariant. The proof is that of `Restricts.isInvariant_coeffIdeal`, with `t_v^n` replaced by `τ^n`: the map `F ↦ κ(F) τ^n` sends the weight `(ℓ, a)` of `K_S` to the weight `(ℓ, a') + μ₀` of `K_T`, where `a'` extends `a` by `0`. -/
theorem Restricts.isInvariant_coeffIdeal_of_mem_weight (hq : C'.Restricts C q)
    (τ : Γ(C'.frame.X, ⊤)) {Ξ : C'.frame.X.IdealSheafData} (hΞ : C'.frame.IsInvariant Ξ) (n : ℕ)
    {μ₀ : Fin C'.frame.rank → ℤ}
    (hτn : C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X) trivial τ ^ n ∈ C'.frame.weight μ₀) :
    C.frame.IsInvariant (coeffIdeal q τ Ξ n) := by
  classical
  have : IsAffineHom q := hq.isAffineHom
  obtain ⟨hST, hproj, -, κ, hκ⟩ := id hq
  intro x
  have hz : C'.proj (C'.lift C.proj (fun _ => 0) x) = C.proj x := by
    rw [← Scheme.Hom.comp_apply, C'.lift_proj]
  set z := C'.lift C.proj (fun _ => 0) x
  have hVU : (C'.frame.stableOpen z : C'.frame.X.Opens) =
      q ⁻¹ᵁ (C.frame.stableOpen x : C.frame.X.Opens) := by
    rw [C'.stableOpen_eq, C.stableOpen_eq, hz, ← Scheme.Hom.comp_preimage, hproj]
  have hzV : z ∈ (C'.frame.stableOpen z : C'.frame.X.Opens) := C'.frame.mem_stableOpen z
  have hqz : q z ∈ (C.frame.stableOpen x : C.frame.X.Opens) := hVU.le hzV
  have hgerm (r : Γ(C.frame.X, (C.frame.stableOpen x : C.frame.X.Opens))) :
      C'.frame.X.presheaf.germ _ z hzV ((q.appLE _ _ hVU.le).hom r) =
        (q.stalkMap z).hom (C.frame.X.presheaf.germ _ (q z) hqz r) :=
    (C'.frame.X.presheaf.germ_res_apply (homOfLE hVU.le) z hzV _).trans
      (Scheme.Hom.germ_stalkMap_apply q _ z hqz r).symm
  have hs (r : Γ(C.frame.X, (C.frame.stableOpen x : C.frame.X.Opens))) :
      sectionsToFunctionField _ z hzV ((q.appLE _ _ hVU.le).hom r) =
        κ (sectionsToFunctionField _ x (C.frame.mem_stableOpen x) r) := by
    have : Nonempty (C.frame.stableOpen x : C.frame.X.Opens) := ⟨⟨x, C.frame.mem_stableOpen x⟩⟩
    rw [sectionsToFunctionField_apply _ x, ← sectionsToFunctionField_apply _ (q z) hqz]
    simp only [sectionsToFunctionField, RingHom.comp_apply]
    rw [hgerm]
    exact (DFunLike.congr_fun (hκ z) _).symm
  have hτ : sectionsToFunctionField _ z hzV
      (C'.frame.X.presheaf.map (homOfLE le_top).op τ) =
        C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X) trivial τ := by
    simp only [sectionsToFunctionField, RingHom.comp_apply]
    rw [TopCat.Presheaf.germ_res_apply]
    have : Nonempty (⊤ : C'.frame.X.Opens) := ⟨⟨z, trivial⟩⟩
    exact Scheme.algebraMap_germ_eq_germToFunctionField _ _ _
  let ψ : C.frame.X.functionField →+ C'.frame.X.functionField :=
    (AddMonoidHom.mulRight
      (C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X) trivial τ ^ n)).comp
        κ.toAddMonoidHom
  have hψ (y : C.frame.X.functionField) : ψ y =
      κ y * C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X) trivial τ ^ n := rfl
  obtain ⟨e, he, heψ⟩ : ∃ e : (Fin C.frame.rank → ℤ) → (Fin C'.frame.rank → ℤ),
      Function.Injective e ∧ ∀ μ, ∀ y ∈ C.frame.weight μ, ψ y ∈ C'.frame.weight (e μ) := by
    refine ⟨fun μ => C'.weightEquiv.symm ((C.weightEquiv μ).1,
        fun u => if hu : (u : Patching.Var) ∈ S then (C.weightEquiv μ).2 ⟨u, hu⟩ else 0) +
      μ₀, fun μ₁ μ₂ h => ?_,
      fun μ y hy => ?_⟩
    · have h' := C'.weightEquiv.symm.injective (add_right_cancel h)
      have h1 : (C.weightEquiv μ₁).1 = (C.weightEquiv μ₂).1 := by simpa using congrArg Prod.fst h'
      refine C.weightEquiv.injective (Prod.ext h1 (funext fun s => ?_))
      have := congrFun (congrArg Prod.snd h') ⟨s, hST s.2⟩
      simpa using this
    · rw [← C.weightEquiv.symm_apply_apply μ] at hy
      rw [hψ]
      exact C'.frame.mul_mem_weight _ _ _ _ (hq.map_mem_weight hκ _ _ hy) hτn
  have hEq : ((coeffIdeal q τ Ξ n).ideal (C.frame.stableOpen x)).toAddSubgroup.map
      (sectionsToFunctionField _ x (C.frame.mem_stableOpen x)).toAddMonoidHom =
        (sectionsToFunctionField _ x (C.frame.mem_stableOpen x)).range.toAddSubgroup ⊓
          ((Ξ.ideal (C'.frame.stableOpen z)).toAddSubgroup.map
            (sectionsToFunctionField _ z hzV).toAddMonoidHom).comap ψ := by
    ext y
    constructor
    · rintro ⟨g, hg, rfl⟩
      refine ⟨⟨g, rfl⟩, _, (mem_coeffIdeal q τ Ξ n hVU).1 hg, ?_⟩
      change sectionsToFunctionField _ z hzV (_ * _) = ψ _
      rw [map_mul, map_pow, hτ, hs, hψ]
      rfl
    · rintro ⟨⟨g, rfl⟩, h, hh, hhg⟩
      refine ⟨g, (mem_coeffIdeal q τ Ξ n hVU).2 ?_, rfl⟩
      have hh' : sectionsToFunctionField _ z hzV h = sectionsToFunctionField _ z hzV
          ((q.appLE _ _ hVU.le).hom g *
            C'.frame.X.presheaf.map (homOfLE le_top).op τ ^ n) := by
        rw [map_mul, map_pow, hτ, hs]
        exact hhg
      rw [← sectionsToFunctionField_injective _ z hzV hh']
      exact hh
  change IsGradedBy _ _
  rw [hEq]
  exact isGradedBy_inf_comap C'.frame.independent (C.frame.graded x) (hΞ z) ψ e he heψ

/-- The coefficient ideals `Ξ_n = (Ξ : τ^n) ∩ 𝒪_{X_S}` along a global section `τ` have their support in the boundary of `A_S` if `Ξ` has its support in the boundary of `A_T`, as in `Restricts.support_coeffIdeal_subset`: `Ξ 𝒪_{X_S} ⊆ Ξ_n`, the support of the push forward `Ξ 𝒪_{X_S}` is the closure of the image of the support of `Ξ`, and `q` maps the boundary of `A_T` into the boundary of `A_S`. -/
theorem Restricts.support_coeffIdeal_subset_of_section (hq : C'.Restricts C q)
    (τ : Γ(C'.frame.X, ⊤))
    {Ξ : C'.frame.X.IdealSheafData}
    (hΞ : (Ξ.support : Set C'.frame.X) ⊆ C'.frame.boundary.support) (n : ℕ) :
    ((coeffIdeal q τ Ξ n).support : Set C.frame.X) ⊆ C.frame.boundary.support := by
  have : IsAffineHom q := hq.isAffineHom
  have hle : Ξ.map q ≤ coeffIdeal q τ Ξ n :=
    Scheme.IdealSheafData.map_mono q (Scheme.IdealSheafData.le_def.2 fun U g hg =>
      mem_colonIdeal.2 (Ideal.mul_mem_right _ _ hg))
  intro y hy
  have hy' : y ∈ (Ξ.map q).support := Scheme.IdealSheafData.support_antitone hle hy
  rw [Scheme.IdealSheafData.support_map, ← SetLike.mem_coe,
    TopologicalSpace.Closeds.coe_closure] at hy'
  refine closure_minimal ?_ C.frame.boundary.support.isClosed hy'
  rintro _ ⟨z, hz, rfl⟩
  have hz' := hΞ hz
  rw [SetLike.mem_coe, ← stalkIdeal_ne_top_iff, hq.stalkIdeal_boundary] at hz'
  rw [SetLike.mem_coe, ← stalkIdeal_ne_top_iff]
  intro h
  exact hz' (by rw [pullbackIdealAt, h, Ideal.map_top])

/-- Each flow of `A_S` is, on the image of `K_S`, a flow of `A_T` with the same radius that fixes the monomial `t^d` if `d` vanishes on `S`. The flow of `A_T` of `Restricts.exists_flow_eq` does not depend on `v`: it fixes every `t_v` with `v ∈ T \ S`, hence `t^d`. -/
theorem Restricts.exists_flow_eq_coordMonomial (hq : C'.Restricts C q)
    (hκ : ∀ z : C'.frame.X, κ.comp (algebraMap (C.frame.X.presheaf.stalk (q z)) C.frame.X.functionField) =
      (algebraMap (C'.frame.X.presheaf.stalk z) C'.frame.X.functionField).comp (q.stalkMap z).hom)
    {d : T → ℕ} (hd : ∀ v : T, (v : Patching.Var) ∈ S → d v = 0) (i : Fin C.frame.chainLength) :
    ∃ j, C'.frame.radius j = C.frame.radius i ∧
      (∀ x, C'.frame.flow j (κ x) = PowerSeries.map κ (C.frame.flow i x)) ∧
      C'.frame.flow j (C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X) trivial
        (C'.coordMonomial d)) = PowerSeries.C (C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X)
          trivial (C'.coordMonomial d)) ∧
      ∀ z, InDom C.frame.flowDomain i (q z) → InDom C'.frame.flowDomain j z := by
  have hmono (j : Fin C'.frame.chainLength) (hj : ∀ v : T, (v : Patching.Var) ∉ S →
      C'.frame.flow j (C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X) trivial (C'.coord v)) =
        PowerSeries.C (C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X) trivial (C'.coord v))) :
      C'.frame.flow j (C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X) trivial
        (C'.coordMonomial d)) = PowerSeries.C (C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X)
          trivial (C'.coordMonomial d)) := by
    rw [germ_coordMonomial, map_prod, map_prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases hv : (v : Patching.Var) ∈ S
    · simp [hd v hv]
    · rw [map_pow, map_pow, hj v hv]
  have hι := hq.comp_ι hκ
  have hιg (g : A.X.functionField) : κ (C.ι g) = C'.ι g := DFunLike.congr_fun hι g
  have hcoord := hq.map_coord hκ
  obtain ⟨h, hproj, -, -⟩ := hq
  obtain ⟨i, rfl⟩ : ∃ i', Fin.cast C.chainLength_eq.symm i' = i :=
    ⟨Fin.cast C.chainLength_eq i, by simp⟩
  induction i using Fin.addCases with
  | left i =>
    refine ⟨Fin.cast C'.chainLength_eq.symm (Fin.castAdd T.card i), by
      rw [C.radius_eq, C'.radius_eq], fun x => DFunLike.congr_fun
        (RingHom.eq_of_eqOn_of_field_closure_eq_top C.closure_eq_top
          (f := (C'.frame.flow _).comp κ) (g := (PowerSeries.map κ).comp (C.frame.flow _)) ?_) x,
      hmono _ fun v _ => C'.flow_coord i v,
      fun z hz => (C'.inDom_castAdd_iff i z).2 (by
        rw [← hproj, Scheme.Hom.comp_apply]; exact (C.inDom_castAdd_iff i (q z)).1 hz)⟩
    rintro _ (⟨g, rfl⟩ | ⟨u, rfl⟩) <;> simp only [RingHom.comp_apply]
    · rw [hιg, C'.flow_map, C.flow_map, ← RingHom.comp_apply (PowerSeries.map κ),
        ← PowerSeries.map_comp, hι]
    · rw [hcoord u (h u.2), C'.flow_coord i ⟨u, h u.2⟩, C.flow_coord, PowerSeries.map_C,
        hcoord u (h u.2)]
  | right l =>
    obtain ⟨s, rfl⟩ := C.order.surjective l
    refine ⟨Fin.cast C'.chainLength_eq.symm (Fin.natAdd A.chainLength (C'.order ⟨s, h s.2⟩)),
      by rw [C.translation_radius, C'.translation_radius], fun x => DFunLike.congr_fun
        (RingHom.eq_of_eqOn_of_field_closure_eq_top C.closure_eq_top
          (f := (C'.frame.flow _).comp κ) (g := (PowerSeries.map κ).comp (C.frame.flow _)) ?_) x,
      hmono _ fun v hv => ?_, fun z _ => C'.inDom_translation _ z⟩
    · rintro _ (⟨g, rfl⟩ | ⟨u, rfl⟩) <;> simp only [RingHom.comp_apply]
      · rw [hιg, C'.translation_map, C.translation_map, PowerSeries.map_C, hιg]
      · rw [hcoord u (h u.2), C'.translation_coord, C.translation_coord, map_add,
          PowerSeries.map_C, hcoord u (h u.2)]
        by_cases hus : (u : Patching.Var) = s
        · simp [Subtype.ext_iff, hus]
        · simp [Subtype.ext_iff, hus]
    · rw [C'.translation_coord, ite_eq_right fun hvs => hv (by rw [hvs]; exact s.2), add_zero]

end CubeFrame

end LinkFrame

end Singularity
