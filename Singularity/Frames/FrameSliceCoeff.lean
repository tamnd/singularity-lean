/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeField
import Singularity.Frames.CubeMaps
import Singularity.Frames.FrameSliceGluing
import Singularity.Frames.GradedPair

/-!
# Slice gluing in the patching system of a frame: the coefficient ideals

This file proves the second step of the proof of P2 (slice gluing, Question 11.3.5 of Volume 10 of the handbook) for the patching system `G(A)` of a link frame `A`. Let `S` be a finite set of variables, `v ∉ S`, and `q : X_{S ⊔ {v}} ⟶ X_S` the map of cube frames. The first step (`Singularity.Frames.FrameSliceGluing`) treats the ideals `∑_{i ≤ K} Ξ_i 𝒪 t_v^i` of the Rees algebra type. Here we show that every ideal `Ξ` of `X_{S ⊔ {v}}` that is invariant under the torus is of this type, with the coefficient ideals

  `Ξ_i = (Ξ : t_v^i) ∩ 𝒪_{X_S}`,

the ideal sheaf on `X_S` of the sections `g` with `q^* g t_v^i ∈ Ξ` (`Singularity.coeffIdeal`). So a stable ideal `Ξ` has at every point `u` over `w` the norm `|Ξ|_u = max_{i ≤ K} |Ξ_i|_w |t_v|_u^i`.

## The proof

The ideal sheaf `(Ξ : t)` on `X_{S ⊔ {v}}` has the sections `g` with `g t ∈ Ξ` (`Singularity.colonIdeal`); localization commutes with this colon, so these sections form an ideal sheaf. Its push forward along the affine map `q` is `Ξ_i` for `t = t_v^i`. Then `Ξ_i 𝒪 t_v^i ⊆ Ξ` by construction, and the `Ξ_i` increase with `i`; as `X_S` is noetherian, they are constant from some `K` on.

For the converse inclusion, let `z` be a point of `X_{S ⊔ {v}}` over `x ∈ X`. On the torus stable affine open set `U_x × 𝔸^{S ⊔ {v}}` a section of `Ξ` is a polynomial `∑_d b_d t^d` with `b_d` in the graded ring `B` of `U_x`. Its part `∑_{d_v = n} b_d t^d` of degree `n` in `t_v` lies in the sum of the weights `(ℓ, a)` of the torus with `a_v = n`, and the rest lies in the sum of the other weights. Since `Ξ` is invariant, its sections there are graded, so the part of degree `n` is a section of `Ξ` too. It is `q^* g t_v^n` with `g = ∑_{d_v = n} b_d ∏_{u ≠ v} t_u^{d_u}` on `U_x × 𝔸^S`, so `g` is a section of `Ξ_n`, and `q^* g t_v^n` lies in `Ξ_{min(n, K)} 𝒪 t_v^{min(n, K)}`.

## Main definitions

* `Singularity.colonIdeal`: the ideal sheaf `(J : t)` for a global section `t`.
* `Singularity.coeffIdeal`: the coefficient ideal `Ξ_n = (Ξ : t^n) ∩ 𝒪_Y` on `Y` for a map `q : X ⟶ Y`.

## Main results

* `Singularity.mem_coeffIdeal`: `g` is a section of `Ξ_n` on `U` if and only if `q^* g t^n` is a section of `Ξ` on `q⁻¹ U`, for `q` affine.
* `Singularity.exists_forall_le_of_monotone`: an increasing sequence of ideal sheaves on a noetherian scheme is eventually constant.
* `Singularity.LinkFrame.CubeFrame.exists_eq_eval₂`: the sections of `X_S` over `U × 𝔸^S` are the polynomials in the `t_v` over the sections of `X` on `U`, for `U` affine.
* `Singularity.LinkFrame.CubeFrame.Restricts.eq_reesIdeal_of_le`: an invariant ideal `Ξ` of `X_{S ⊔ {v}}` is `∑_{i ≤ K} Ξ_i 𝒪 t_v^i` for every `K` past which the `Ξ_i` stop growing.
* `Singularity.LinkFrame.CubeFrame.Restricts.eq_reesIdeal`: an invariant ideal `Ξ` of `X_{S ⊔ {v}}` is `∑_{i ≤ K} Ξ_i 𝒪 t_v^i` for some `K`.
* `Singularity.LinkFrame.CubeFrame.Restricts.exists_idealNorm_eq`: `|Ξ|_u = max_{i ≤ K} |Ξ_i|_w |t_v|_u^i` at every point `u` over `w`.
* `Singularity.LinkFrame.FrameSystem.exists_idealNorm_cubeIdeal_eq`: the same for the stable ideals of the cube frames of `G(A)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

section Colon

/-- Localization commutes with the colon `(I : x)` by one element. -/
theorem map_colon_singleton_algebraMap {R : Type*} [CommRing R] (M : Submonoid R) (S : Type*)
    [CommRing S] [Algebra R S] [IsLocalization M S] (I : Ideal R) (x : R) :
    (I.colon {x}).map (algebraMap R S) = (I.map (algebraMap R S)).colon {algebraMap R S x} := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun r hr => ?_) fun y hy => ?_
  · rw [Submodule.mem_colon_singleton, smul_eq_mul] at hr
    rw [Ideal.mem_comap, Submodule.mem_colon_singleton, smul_eq_mul, ← map_mul]
    exact Ideal.mem_map_of_mem _ hr
  · obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq M y
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul,
      IsLocalization.mk'_mem_map_algebraMap_iff] at hy
    obtain ⟨m, hm, hmr⟩ := hy
    rw [IsLocalization.mk'_mem_map_algebraMap_iff]
    refine ⟨m, hm, ?_⟩
    rw [Submodule.mem_colon_singleton, smul_eq_mul]
    convert hmr using 1
    ring

variable {X Y : Scheme.{u}}

/-- The ideal sheaf `(J : t)` of the sections `g` with `g t ∈ J`, for a global section `t`. -/
noncomputable def colonIdeal (J : X.IdealSheafData) (t : Γ(X, ⊤)) : X.IdealSheafData where
  ideal U := (J.ideal U).colon {X.presheaf.map (homOfLE le_top).op t}
  map_ideal_basicOpen U f := by
    let : Algebra Γ(X, U) Γ(X, X.affineBasicOpen f) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom.toAlgebra
    have : IsLocalization.Away f Γ(X, X.basicOpen f) :=
      U.2.isLocalization_of_eq_basicOpen _ _ rfl
    have ht : X.presheaf.map (homOfLE le_top).op t =
        algebraMap Γ(X, U) Γ(X, X.affineBasicOpen f) (X.presheaf.map (homOfLE le_top).op t) := by
      change _ = (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
        ((X.presheaf.map (homOfLE le_top).op).hom t)
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl
    rw [← J.map_ideal_basicOpen U f, ht]
    exact map_colon_singleton_algebraMap (.powers f) _ _ _

theorem mem_colonIdeal {J : X.IdealSheafData} {t : Γ(X, ⊤)} {U : X.affineOpens} {g : Γ(X, U)} :
    g ∈ (colonIdeal J t).ideal U ↔ g * X.presheaf.map (homOfLE le_top).op t ∈ J.ideal U := by
  rw [colonIdeal, Submodule.mem_colon_singleton, smul_eq_mul]

/-- `(J : t^n) ⊆ (J : t^m)` for `n ≤ m`. -/
theorem colonIdeal_pow_mono (J : X.IdealSheafData) (t : Γ(X, ⊤)) {n m : ℕ} (h : n ≤ m) :
    colonIdeal J (t ^ n) ≤ colonIdeal J (t ^ m) := by
  refine Scheme.IdealSheafData.le_def.2 fun U g hg => ?_
  rw [mem_colonIdeal] at hg ⊢
  rw [← Nat.add_sub_cancel' h, pow_add, map_mul, ← mul_assoc]
  exact (J.ideal U).mul_mem_right _ hg

/-- If `I ⊆ (J : t^n)`, then `I t^n ⊆ J`. -/
theorem mul_ofIdealTop_pow_le {J I : X.IdealSheafData} {t : Γ(X, ⊤)} {n : ℕ}
    (h : I ≤ colonIdeal J (t ^ n)) :
    I * Scheme.IdealSheafData.ofIdealTop (Ideal.span {t}) ^ n ≤ J := by
  refine Scheme.IdealSheafData.le_def.2 fun U => ?_
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply,
    Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_pow, Ideal.mul_le]
  intro g hg r hr
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hr
  rw [mul_left_comm, ← map_pow]
  exact (J.ideal U).mul_mem_left c (mem_colonIdeal.1 (Scheme.IdealSheafData.le_def.1 h U hg))

/-- The coefficient ideal `Ξ_n = (Ξ : t^n) ∩ 𝒪_Y` on `Y` for a map `q : X ⟶ Y`, a global section `t` of `X` and an ideal sheaf `Ξ` on `X`: the push forward of `(Ξ : t^n)`, whose sections on `U` are the `g` with `q^* g t^n ∈ Ξ` when `q` is affine (`Singularity.mem_coeffIdeal`). -/
noncomputable def coeffIdeal (q : X ⟶ Y) (t : Γ(X, ⊤)) (Ξ : X.IdealSheafData) (n : ℕ) :
    Y.IdealSheafData :=
  (colonIdeal Ξ (t ^ n)).map q

/-- A section `g` of `Y` on `U` lies in `Ξ_n` if and only if `q^* g t^n` lies in `Ξ` on `q⁻¹ U`. -/
theorem mem_coeffIdeal (q : X ⟶ Y) [IsAffineHom q] (t : Γ(X, ⊤)) (Ξ : X.IdealSheafData) (n : ℕ)
    {U : Y.affineOpens} {V : X.affineOpens} (hV : (V : X.Opens) = q ⁻¹ᵁ (U : Y.Opens))
    {g : Γ(Y, U)} :
    g ∈ (coeffIdeal q t Ξ n).ideal U ↔
      q.appLE U V hV.le g * X.presheaf.map (homOfLE le_top).op t ^ n ∈ Ξ.ideal V := by
  obtain ⟨V, hVa⟩ := V
  dsimp only at hV
  subst hV
  rw [coeffIdeal, Scheme.IdealSheafData.ideal_map_of_isAffineHom, Ideal.mem_comap, mem_colonIdeal,
    map_pow, Scheme.Hom.app_eq_appLE]

/-- `Ξ_n ⊆ Ξ_m` for `n ≤ m`. -/
theorem coeffIdeal_mono (q : X ⟶ Y) (t : Γ(X, ⊤)) (Ξ : X.IdealSheafData) :
    Monotone (coeffIdeal q t Ξ) := fun _ _ h =>
  Scheme.IdealSheafData.map_mono q (colonIdeal_pow_mono Ξ t h)

/-- `Ξ_n 𝒪_X t^n ⊆ Ξ`. -/
theorem comap_coeffIdeal_mul_le (q : X ⟶ Y) (t : Γ(X, ⊤)) (Ξ : X.IdealSheafData) (n : ℕ) :
    (coeffIdeal q t Ξ n).comap q * Scheme.IdealSheafData.ofIdealTop (Ideal.span {t}) ^ n ≤ Ξ :=
  mul_ofIdealTop_pow_le (Scheme.IdealSheafData.comap_map_le _ _)

/-- An increasing sequence of ideal sheaves on a noetherian scheme is eventually constant: some term contains all of them. -/
theorem exists_forall_le_of_monotone [IsLocallyNoetherian Y] [CompactSpace Y]
    {F : ℕ → Y.IdealSheafData} (hF : Monotone F) : ∃ K, ∀ n, F n ≤ F K := by
  have hstab (U : Y.affineOpens) : ∃ K, ∀ n, K ≤ n → (F n).ideal U = (F K).ideal U := by
    have := IsLocallyNoetherian.component_noetherian U
    obtain ⟨K, hK⟩ := monotone_stabilizes_iff_noetherian.2 inferInstance
      ⟨fun n => (F n).ideal U, fun n m h => Scheme.IdealSheafData.le_def.1 (hF h) U⟩
    exact ⟨K, fun n hn => (hK n hn).symm⟩
  choose K hK using hstab
  choose U hU using fun y : Y => exists_affineOpens_mem y
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun y => ((U y).1 : Set Y))
    (fun y => (U y).1.isOpen) fun y _ => Set.mem_iUnion.2 ⟨y, hU y⟩
  refine ⟨s.sup fun y => K (U y), fun n => ?_⟩
  rcases le_total n (s.sup fun y => K (U y)) with h | h
  · exact hF h
  refine le_of_stalkIdeal_le fun p => ?_
  obtain ⟨y, hy, hp⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ p))
  have hy' : K (U y) ≤ s.sup fun y => K (U y) := Finset.le_sup (f := fun y => K (U y)) hy
  rw [stalkIdeal_eq_map_germ _ (U y) hp, stalkIdeal_eq_map_germ _ (U y) hp,
    hK (U y) n (hy'.trans h)]
  exact Ideal.map_mono (Scheme.IdealSheafData.le_def.1 (hF hy') (U y))

end Colon

section Graded

/-- Sums of independent additive subgroups over disjoint sets of indices are disjoint. -/
theorem disjoint_biSup_of_iSupIndep {ι G : Type*} [AddCommGroup G]
    {W : ι → AddSubgroup G} (h : iSupIndep W) {s t : Set ι} (hst : Disjoint s t) :
    Disjoint (⨆ i ∈ s, W i) (⨆ i ∈ t, W i) := by
  have h' := (h.map_orderIso AddSubgroup.toIntSubmodule).disjoint_biSup_biSup hst
  rw [← disjoint_map_orderIso_iff AddSubgroup.toIntSubmodule]
  simpa only [OrderIso.map_iSup, Function.comp_apply] using h'

/-- Let `W` be independent and `S` graded by `W`. If `x` lies in the sum of the `W_i` with `f i = n`, `y` lies in the sum of the other `W_i`, and `x + y ∈ S`, then `x ∈ S`. -/
theorem mem_of_isGradedBy_fibre {ι κ G : Type*} [AddCommGroup G] {W : ι → AddSubgroup G}
    (hind : iSupIndep W) {S : AddSubgroup G} (hS : IsGradedBy W S) (f : ι → κ) (n : κ) {x y : G}
    (hx : x ∈ ⨆ i ∈ {i | f i = n}, W i) (hy : y ∈ ⨆ i ∈ {i | f i ≠ n}, W i) (hxy : x + y ∈ S) :
    x ∈ S := by
  have hdec : ∃ s ∈ S, s ∈ (⨆ i ∈ {i | f i = n}, W i) ∧
      x + y - s ∈ ⨆ i ∈ {i | f i ≠ n}, W i := by
    rw [hS] at hxy
    refine AddSubgroup.iSup_induction _ (C := fun z => ∃ s ∈ S, s ∈ (⨆ i ∈ {i | f i = n}, W i) ∧
        z - s ∈ ⨆ i ∈ {i | f i ≠ n}, W i) hxy (fun i z hz => ?_)
      ⟨0, zero_mem _, zero_mem _, by simp⟩
      fun z z' ⟨s, hs, hs', hzs⟩ ⟨s', hs₂, hs₂', hzs'⟩ =>
        ⟨s + s', add_mem hs hs₂, add_mem hs' hs₂', by rw [add_sub_add_comm]; exact add_mem hzs hzs'⟩
    by_cases hi : f i = n
    · exact ⟨z, hz.1, AddSubgroup.mem_iSup_of_mem i (AddSubgroup.mem_iSup_of_mem hi hz.2), by simp⟩
    · exact ⟨0, zero_mem _, zero_mem _, by
        rw [sub_zero]
        exact AddSubgroup.mem_iSup_of_mem i (AddSubgroup.mem_iSup_of_mem hi hz.2)⟩
  obtain ⟨s, hs, hs', hrest⟩ := hdec
  have hd := disjoint_biSup_of_iSupIndep hind (s := {i | f i = n}) (t := {i | f i ≠ n})
    (Set.disjoint_left.2 fun _ h₁ h₂ => h₂ h₁)
  have h0 : x - s = 0 := AddSubgroup.mem_bot.1 (hd.le_bot (AddSubgroup.mem_inf.2
    ⟨sub_mem hx hs', by rw [show x - s = x + y - s - y by abel]; exact sub_mem hrest hy⟩))
  rwa [sub_eq_zero.1 h0]

/-- The map from the sections on `U` to the function field is injective. -/
theorem sectionsToFunctionField_injective {X : Scheme.{u}} [IsIntegral X] (U : X.Opens) (x : X)
    (hx : x ∈ U) : Function.Injective (sectionsToFunctionField U x hx) := by
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  intro a b h
  rw [sectionsToFunctionField_apply, sectionsToFunctionField_apply] at h
  exact Scheme.germToFunctionField_injective X U h

end Graded

namespace LinkFrame

namespace CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}

/-- On the preimage `U × 𝔸^S` of an affine open set `U` of `X`, every section of `X_S` is a polynomial in the coordinates `t_v` with coefficients pulled back from `U`. -/
theorem exists_eq_eval₂ (C : A.CubeFrame S) {U : A.X.Opens} (hU : IsAffineOpen U)
    {V : C.frame.X.Opens} (hV : V = C.proj ⁻¹ᵁ U) (s : Γ(C.frame.X, V)) :
    ∃ Q : MvPolynomial (ULift.{u} S) Γ(A.X, U), s = MvPolynomial.eval₂ (C.proj.appLE U V hV.le).hom
      (fun i => C.frame.X.presheaf.map (homOfLE le_top).op (C.coord i.down)) Q := by
  subst hV
  have h₂ : C.toAffineSpace ⁻¹ᵁ ((𝔸(ULift.{u} S; A.X) ↘ A.X) ⁻¹ᵁ U) = C.proj ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, toAffineSpace_over]
  have he : C.proj ⁻¹ᵁ U ≤ C.toAffineSpace ⁻¹ᵁ ((𝔸(ULift.{u} S; A.X) ↘ A.X) ⁻¹ᵁ U) := h₂.ge
  have hψ : Function.Bijective (C.toAffineSpace.appLE ((𝔸(ULift.{u} S; A.X) ↘ A.X) ⁻¹ᵁ U) (C.proj ⁻¹ᵁ U) he).hom := by
    refine (Scheme.Hom.appLE_congr C.toAffineSpace le_rfl rfl h₂ (fun f => Function.Bijective f.hom)).1 ?_
    rw [Scheme.Hom.appLE_eq_app]
    exact ConcreteCategory.bijective_of_isIso _
  have key : ∀ (f g : C.frame.X ⟶ A.X) (_ : f = g) e₁ e₂,
      f.appLE U (C.proj ⁻¹ᵁ U) e₁ = g.appLE U (C.proj ⁻¹ᵁ U) e₂ := by
    rintro f _ rfl _ _
    rfl
  have hcomp : (C.toAffineSpace.appLE ((𝔸(ULift.{u} S; A.X) ↘ A.X) ⁻¹ᵁ U) (C.proj ⁻¹ᵁ U) he).hom.comp (affineSpaceSections (ULift.{u} S) U) =
      MvPolynomial.eval₂Hom (C.proj.appLE U (C.proj ⁻¹ᵁ U) le_rfl).hom
        (fun i => C.frame.X.presheaf.map (homOfLE le_top).op (C.coord i.down)) := by
    refine MvPolynomial.ringHom_ext (fun b => ?_) (fun i => ?_)
    · simp only [affineSpaceSections, RingHom.coe_comp, Function.comp_apply,
        MvPolynomial.eval₂Hom_C]
      rw [← CommRingCat.comp_apply]
      exact congrArg (fun φ => φ.hom b) ((Scheme.Hom.comp_appLE C.toAffineSpace
        (𝔸(ULift.{u} S; A.X) ↘ A.X) U (C.proj ⁻¹ᵁ U) he).symm.trans
          (key _ _ (toAffineSpace_over C) _ _))
    · simp only [affineSpaceSections, RingHom.coe_comp, Function.comp_apply,
        MvPolynomial.eval₂Hom_X']
      rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE, Scheme.Hom.appLE, CommRingCat.comp_apply]
      exact congrArg _ (C.toAffineSpace_appTop_coord i.down)
  obtain ⟨σ, rfl⟩ := hψ.2 s
  obtain ⟨Q, rfl⟩ := (bijective_affineSpaceSections (ULift.{u} S) U hU).2 σ
  exact ⟨Q, DFunLike.congr_fun hcomp Q⟩

variable {C' : A.CubeFrame T} {C : A.CubeFrame S} {q : C'.frame.X ⟶ C.frame.X}

/-- A map of cube frames is affine: both projections to `X` are affine. -/
theorem Restricts.isAffineHom (hq : C'.Restricts C q) : IsAffineHom q := by
  obtain ⟨-, hproj, -⟩ := hq
  have : IsAffineHom C.proj := by
    rw [← toAffineSpace_over]
    infer_instance
  have : IsAffineHom (q ≫ C.proj) := by
    rw [hproj, ← toAffineSpace_over]
    infer_instance
  exact IsAffineHom.of_comp q C.proj

/-- `∑_{i ≤ K} Ξ_i 𝒪 t_v^i ⊆ Ξ` for the coefficient ideals `Ξ_i = (Ξ : t_v^i) ∩ 𝒪`. -/
theorem reesIdeal_coeffIdeal_le (C' : A.CubeFrame T) {Y : Scheme.{u}} (q : C'.frame.X ⟶ Y) (v : T)
    (Ξ : C'.frame.X.IdealSheafData) (K : ℕ) :
    C'.reesIdeal q v (coeffIdeal q (C'.coord v) Ξ) K ≤ Ξ :=
  Finset.sup'_le _ _ fun i _ => comap_coeffIdeal_mul_le q (C'.coord v) Ξ i

/-- A monomial `b t^d` on `U_x × 𝔸^T` lies in the sum of the weights `(ℓ, a)` of the torus of `A_T` with `a_v = d_v`. -/
theorem sectionsToFunctionField_monomial_mem (C' : A.CubeFrame T) (z : C'.frame.X)
    {V : C'.frame.X.Opens} (hV : V = C'.proj ⁻¹ᵁ (A.stableOpen (C'.proj z) : A.X.Opens))
    (hz : z ∈ V) (b : Γ(A.X, A.stableOpen (C'.proj z))) (d : ULift.{u} T →₀ ℕ) (v : T) :
    sectionsToFunctionField V z hz ((C'.proj.appLE _ V hV.le).hom b *
        ∏ i, C'.frame.X.presheaf.map (homOfLE le_top).op (C'.coord i.down) ^ d i) ∈
      ⨆ μ ∈ {μ | (C'.weightEquiv μ).2 v = d ⟨v⟩}, C'.frame.weight μ := by
  set τ : T → C'.frame.X.functionField := fun u =>
    C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X) trivial (C'.coord u)
  set a : T → ℤ := fun u => d ⟨u⟩
  have hτ (u : T) : sectionsToFunctionField V z hz
      (C'.frame.X.presheaf.map (homOfLE le_top).op (C'.coord u)) = τ u := by
    simp only [sectionsToFunctionField, RingHom.comp_apply]
    rw [TopCat.Presheaf.germ_res_apply]
    have : Nonempty (⊤ : C'.frame.X.Opens) := ⟨⟨z, trivial⟩⟩
    exact Scheme.algebraMap_germ_eq_germToFunctionField _ _ _
  have hb : sectionsToFunctionField V z hz ((C'.proj.appLE _ V hV.le).hom b) =
      C'.ι (sectionsToFunctionField _ (C'.proj z) (A.mem_stableOpen _) b) := by
    simp only [sectionsToFunctionField, RingHom.comp_apply]
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]
    have h1 := Scheme.Hom.germ_stalkMap_apply C'.proj (A.stableOpen (C'.proj z) : A.X.Opens) z
      (A.mem_stableOpen (C'.proj z)) b
    exact (congrArg (algebraMap _ _) h1).symm.trans
      (DFunLike.congr_fun (C'.ι_comp_algebraMap z) _).symm
  have hprod : ∏ i, τ i.down ^ d i = ∏ u, τ u ^ a u := by
    rw [← (Equiv.ulift (α := T)).symm.prod_comp]
    exact Finset.prod_congr rfl fun u _ => (zpow_natCast _ _).symm
  rw [map_mul, map_prod, hb]
  simp only [map_pow, hτ]
  rw [hprod]
  have hy : sectionsToFunctionField _ (C'.proj z) (A.mem_stableOpen _) b ∈ ⨆ ℓ, A.weight ℓ := by
    have h := (A.graded (C'.proj z)).le ⟨b, rfl⟩
    exact (iSup_mono fun ℓ => (inf_le_right : _ ⊓ A.weight ℓ ≤ A.weight ℓ)) h
  refine AddSubgroup.iSup_induction _ (C := fun y => C'.ι y * ∏ u, τ u ^ a u ∈
      ⨆ μ ∈ {μ | (C'.weightEquiv μ).2 v = d ⟨v⟩}, C'.frame.weight μ) hy (fun ℓ y hy => ?_)
    (by simp only [map_zero, zero_mul, zero_mem]) fun y y' hy hy' => by
      rw [map_add, add_mul]
      exact add_mem hy hy'
  refine AddSubgroup.mem_iSup_of_mem (C'.weightEquiv.symm (ℓ, a))
    (AddSubgroup.mem_iSup_of_mem (by simp [a]) ((C'.mem_weight_iff ℓ a _).2 ⟨y, hy, rfl⟩))

variable (hq : C'.Restricts C q) (v : T) (hTS : ∀ u : T, u ≠ v → (u : Patching.Var) ∈ S)
include hq hTS

/-- On `U_x × 𝔸^T` a monomial `b t^d` is `q^* g t_v^{d_v}` for a section `g` of `X_S` on `U_x × 𝔸^S`, when every variable of `T` other than `v` lies in `S`. -/
theorem Restricts.exists_monomial_eq {z : C'.frame.X} {U : C.frame.X.Opens} {V : C'.frame.X.Opens}
    (hUA : U = C.proj ⁻¹ᵁ (A.stableOpen (C'.proj z) : A.X.Opens))
    (hVA : V = C'.proj ⁻¹ᵁ (A.stableOpen (C'.proj z) : A.X.Opens)) (hVU : V ≤ q ⁻¹ᵁ U)
    (b : Γ(A.X, A.stableOpen (C'.proj z))) (d : ULift.{u} T →₀ ℕ) :
    ∃ g : Γ(C.frame.X, U), (C'.proj.appLE _ V hVA.le).hom b *
        ∏ i, C'.frame.X.presheaf.map (homOfLE le_top).op (C'.coord i.down) ^ d i =
      (q.appLE U V hVU).hom g * C'.frame.X.presheaf.map (homOfLE le_top).op (C'.coord v) ^ d ⟨v⟩ := by
  classical
  obtain ⟨hST, hproj, hcoord, -⟩ := hq
  have key : ∀ (f g : C'.frame.X ⟶ A.X) (_ : f = g) e₁ e₂,
      f.appLE (A.stableOpen (C'.proj z)) V e₁ = g.appLE (A.stableOpen (C'.proj z)) V e₂ := by
    rintro f _ rfl _ _
    rfl
  have hb : (q.appLE U V hVU).hom ((C.proj.appLE _ U hUA.le).hom b) =
      (C'.proj.appLE _ V hVA.le).hom b := by
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE, key _ _ hproj]
  have ht (w : S) : (q.appLE U V hVU).hom (C.frame.X.presheaf.map (homOfLE le_top).op (C.coord w)) =
      C'.frame.X.presheaf.map (homOfLE le_top).op (C'.coord ⟨w, hST w.2⟩) := by
    rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE, Scheme.Hom.appLE, CommRingCat.comp_apply,
      ← hcoord w]
    rfl
  refine ⟨(C.proj.appLE _ U hUA.le).hom b * ∏ i ∈ Finset.univ.erase (⟨v⟩ : ULift.{u} T),
      (if h : (i.down : Patching.Var) ∈ S then
        C.frame.X.presheaf.map (homOfLE le_top).op (C.coord ⟨i.down, h⟩) else 1) ^ d i, ?_⟩
  have hprod : ∏ i ∈ Finset.univ.erase (⟨v⟩ : ULift.{u} T), (q.appLE U V hVU).hom
      ((if h : (i.down : Patching.Var) ∈ S then
        C.frame.X.presheaf.map (homOfLE le_top).op (C.coord ⟨i.down, h⟩) else 1) ^ d i) =
      ∏ i ∈ Finset.univ.erase (⟨v⟩ : ULift.{u} T),
        C'.frame.X.presheaf.map (homOfLE le_top).op (C'.coord i.down) ^ d i := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hv : (i.down : Patching.Var) ∈ S :=
      hTS i.down fun h => (Finset.mem_erase.1 hi).1 (ULift.ext h)
    rw [map_pow, dite_eq_left_of_eq_true (eq_true hv), ht ⟨i.down, hv⟩]
  rw [map_mul, hb, map_prod, hprod, ← Finset.mul_prod_erase Finset.univ
    (fun i : ULift.{u} T => C'.frame.X.presheaf.map (homOfLE le_top).op (C'.coord i.down) ^ d i)
    (Finset.mem_univ ⟨v⟩)]
  ring

/-- Every section of an invariant ideal `Ξ` of `X_T` on `U_x × 𝔸^T` lies in `∑_{i ≤ K} Ξ_i 𝒪 t_v^i`, when the coefficient ideals are constant from `K` on. -/
theorem Restricts.ideal_stableOpen_le_reesIdeal {Ξ : C'.frame.X.IdealSheafData}
    (hΞ : C'.frame.IsInvariant Ξ) (K : ℕ)
    (hK : ∀ n, coeffIdeal q (C'.coord v) Ξ n ≤ coeffIdeal q (C'.coord v) Ξ K) (z : C'.frame.X) :
    Ξ.ideal (C'.frame.stableOpen z) ≤
      (C'.reesIdeal q v (coeffIdeal q (C'.coord v) Ξ) K).ideal (C'.frame.stableOpen z) := by
  classical
  have : IsAffineHom q := hq.isAffineHom
  have hproj : q ≫ C.proj = C'.proj := hq.2.1
  have hqz : C.proj (q z) = C'.proj z := by rw [← Scheme.Hom.comp_apply, hproj]
  set V := C'.frame.stableOpen z
  set U := C.frame.stableOpen (q z)
  have hVA : (V : C'.frame.X.Opens) = C'.proj ⁻¹ᵁ (A.stableOpen (C'.proj z) : A.X.Opens) :=
    C'.stableOpen_eq z
  have hUA : (U : C.frame.X.Opens) = C.proj ⁻¹ᵁ (A.stableOpen (C'.proj z) : A.X.Opens) := by
    rw [C.stableOpen_eq, hqz]
  have hVU : (V : C'.frame.X.Opens) = q ⁻¹ᵁ (U : C.frame.X.Opens) := by
    rw [hVA, hUA, ← Scheme.Hom.comp_preimage, hproj]
  set t := C'.frame.X.presheaf.map (homOfLE le_top).op (C'.coord v)
  -- the sections `g t_v^n` with `g ∈ Ξ_n` lie in the Rees ideal
  have hrees (n : ℕ) (g : Γ(C.frame.X, U)) (hg : g ∈ (coeffIdeal q (C'.coord v) Ξ n).ideal U) :
      (q.appLE U V hVU.le).hom g * t ^ n ∈
        (C'.reesIdeal q v (coeffIdeal q (C'.coord v) Ξ) K).ideal V := by
    set i := min n K
    have hgi : g ∈ (coeffIdeal q (C'.coord v) Ξ i).ideal U := by
      rcases le_total n K with h | h
      · rwa [show i = n from min_eq_left h]
      · rw [show i = K from min_eq_right h]
        exact Scheme.IdealSheafData.le_def.1 (hK n) U hg
    have hle : (coeffIdeal q (C'.coord v) Ξ i).comap q *
        Scheme.IdealSheafData.ofIdealTop (Ideal.span {C'.coord v}) ^ i ≤
          C'.reesIdeal q v (coeffIdeal q (C'.coord v) Ξ) K :=
      Finset.le_sup' (f := fun i => (coeffIdeal q (C'.coord v) Ξ i).comap q *
        Scheme.IdealSheafData.ofIdealTop (Ideal.span {C'.coord v}) ^ i)
        (Finset.mem_range.2 (Nat.lt_succ_of_le (min_le_right n K)))
    refine Scheme.IdealSheafData.le_def.1 hle V ?_
    rw [← Nat.add_sub_cancel' (min_le_left n K), pow_add, ← mul_assoc]
    refine Ideal.mul_mem_right _ _ ?_
    rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Scheme.IdealSheafData.ideal_pow,
      Pi.pow_apply, Scheme.IdealSheafData.ofIdealTop_ideal,
      ideal_comap _ q U V hVU.le]
    exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hgi)
      (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)) _)
  intro s hs
  obtain ⟨Q, rfl⟩ := C'.exists_eq_eval₂ (A.stableOpen (C'.proj z)).2 hVA s
  rw [MvPolynomial.eval₂_eq'] at hs ⊢
  set m : (ULift.{u} T →₀ ℕ) → Γ(C'.frame.X, V) := fun d =>
    (C'.proj.appLE _ V hVA.le).hom (Q.coeff d) *
      ∏ i, C'.frame.X.presheaf.map (homOfLE le_top).op (C'.coord i.down) ^ d i
  change ∑ d ∈ Q.support, m d ∈ _ at hs
  change ∑ d ∈ Q.support, m d ∈ _
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun d => d ⟨v⟩)
    (t := Q.support.image fun d => d ⟨v⟩) fun d hd => Finset.mem_image_of_mem _ hd]
  refine Ideal.sum_mem _ fun n _ => ?_
  -- the part of degree `n` in `t_v` lies in `Ξ`, as `Ξ` is graded
  have hz : z ∈ (V : C'.frame.X.Opens) := C'.frame.mem_stableOpen z
  set φ := sectionsToFunctionField (V : C'.frame.X.Opens) z hz
  have hdeg (d : ULift.{u} T →₀ ℕ) : φ (m d) ∈
      ⨆ μ ∈ {μ | (C'.weightEquiv μ).2 v = d ⟨v⟩}, C'.frame.weight μ :=
    C'.sectionsToFunctionField_monomial_mem z hVA hz _ d v
  have hn : ∑ d ∈ Q.support with d ⟨v⟩ = n, m d ∈ Ξ.ideal V := by
    have hx : φ (∑ d ∈ Q.support with d ⟨v⟩ = n, m d) ∈
        ⨆ μ ∈ {μ | (C'.weightEquiv μ).2 v = n}, C'.frame.weight μ := by
      rw [map_sum]
      refine sum_mem fun d hd => ?_
      have h := hdeg d
      rwa [(Finset.mem_filter.1 hd).2] at h
    have hy : φ (∑ d ∈ Q.support with ¬d ⟨v⟩ = n, m d) ∈
        ⨆ μ ∈ {μ | (C'.weightEquiv μ).2 v ≠ n}, C'.frame.weight μ := by
      rw [map_sum]
      refine sum_mem fun d hd => ?_
      have hmono : (⨆ μ ∈ {μ | (C'.weightEquiv μ).2 v = d ⟨v⟩}, C'.frame.weight μ) ≤
          ⨆ μ ∈ {μ | (C'.weightEquiv μ).2 v ≠ n}, C'.frame.weight μ := by
        refine biSup_mono fun μ (hμ : (C'.weightEquiv μ).2 v = d ⟨v⟩) => ?_
        change (C'.weightEquiv μ).2 v ≠ n
        rw [hμ]
        exact_mod_cast (Finset.mem_filter.1 hd).2
      exact hmono (hdeg d)
    have hxy : φ (∑ d ∈ Q.support with d ⟨v⟩ = n, m d) +
        φ (∑ d ∈ Q.support with ¬d ⟨v⟩ = n, m d) ∈
          (Ξ.ideal V).toAddSubgroup.map φ.toAddMonoidHom := by
      rw [← map_add, Finset.sum_filter_add_sum_filter_not]
      exact ⟨_, hs, rfl⟩
    obtain ⟨y, hy', hyx⟩ := mem_of_isGradedBy_fibre C'.frame.independent (hΞ z)
      (fun μ => (C'.weightEquiv μ).2 v) (n : ℤ) hx hy hxy
    rwa [← sectionsToFunctionField_injective _ z hz hyx]
  -- it is `q^* g t_v^n` with `g ∈ Ξ_n`
  choose g hg using fun d : ULift.{u} T →₀ ℕ =>
    hq.exists_monomial_eq v hTS hUA hVA hVU.le (Q.coeff d) d
  have hsum : ∑ d ∈ Q.support with d ⟨v⟩ = n, m d =
      (q.appLE U V hVU.le).hom (∑ d ∈ Q.support with d ⟨v⟩ = n, g d) * t ^ n := by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    exact (hg d).trans (by rw [(Finset.mem_filter.1 hd).2])
  rw [hsum] at hn ⊢
  exact hrees n _ ((mem_coeffIdeal q (C'.coord v) Ξ n (U := U) (V := V) hVU).2 hn)

/-- An invariant ideal `Ξ` of `X_T` is `∑_{i ≤ K} Ξ_i 𝒪 t_v^i` for the coefficient ideals `Ξ_i = (Ξ : t_v^i) ∩ 𝒪_{X_S}`, for every `K` with `Ξ_n ⊆ Ξ_K` for all `n`, when `T = S ⊔ {v}`. -/
theorem Restricts.eq_reesIdeal_of_le {Ξ : C'.frame.X.IdealSheafData} (hΞ : C'.frame.IsInvariant Ξ)
    {K : ℕ} (hK : ∀ n, coeffIdeal q (C'.coord v) Ξ n ≤ coeffIdeal q (C'.coord v) Ξ K) :
    Ξ = C'.reesIdeal q v (coeffIdeal q (C'.coord v) Ξ) K := by
  refine le_antisymm (le_of_stalkIdeal_le fun z => ?_) (reesIdeal_coeffIdeal_le C' q v Ξ K)
  rw [stalkIdeal_eq_map_germ _ (C'.frame.stableOpen z) (C'.frame.mem_stableOpen z),
    stalkIdeal_eq_map_germ _ (C'.frame.stableOpen z) (C'.frame.mem_stableOpen z)]
  exact Ideal.map_mono (hq.ideal_stableOpen_le_reesIdeal v hTS hΞ K hK z)

/-- An invariant ideal `Ξ` of `X_T` is `∑_{i ≤ K} Ξ_i 𝒪 t_v^i` for the coefficient ideals `Ξ_i = (Ξ : t_v^i) ∩ 𝒪_{X_S}` and some `K`, when `T = S ⊔ {v}`. -/
theorem Restricts.eq_reesIdeal {Ξ : C'.frame.X.IdealSheafData} (hΞ : C'.frame.IsInvariant Ξ) :
    ∃ K, Ξ = C'.reesIdeal q v (coeffIdeal q (C'.coord v) Ξ) K := by
  obtain ⟨K, hK⟩ := exists_forall_le_of_monotone (coeffIdeal_mono q (C'.coord v) Ξ)
  exact ⟨K, hq.eq_reesIdeal_of_le v hTS hΞ hK⟩

/-- A stable ideal `Ξ` of `X_T` has at every point `u` of the link over `w` the norm `|Ξ|_u = max_{i ≤ K} |Ξ_i|_w |t_v|_u^i` for the coefficient ideals `Ξ_i = (Ξ : t_v^i) ∩ 𝒪_{X_S}` and some `K`, when `T = S ⊔ {v}`. -/
theorem Restricts.exists_idealNorm_eq {Ξ : C'.frame.X.IdealSheafData} (hΞ : C'.frame.IsInvariant Ξ) :
    ∃ K, Ξ = C'.reesIdeal q v (coeffIdeal q (C'.coord v) Ξ) K ∧
      ∀ (u : C'.frame.Link) (w : BethPoint C.frame.X), u.toBethPoint.LiesOver q w →
        u.idealNorm Ξ = (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one fun i =>
          w.idealNorm (coeffIdeal q (C'.coord v) Ξ i) * C'.coordNorm v u ^ i := by
  obtain ⟨K, hK⟩ := hq.eq_reesIdeal v hTS hΞ
  refine ⟨K, hK, fun u w hw => ?_⟩
  conv_lhs => rw [hK]
  exact C'.idealNorm_reesIdeal v _ K hw

end CubeFrame

namespace FrameSystem

open Patching

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {p : ℕ} (G : A.FrameSystem p)

/-- The decomposition on the slices of `G(A)`: for `v ∉ S`, a stable ideal `Ξ` of `X_{S ⊔ {v}}` is `∑_{i ≤ K} Ξ_i 𝒪 t_v^i` for the coefficient ideals `Ξ_i = (Ξ : t_v^i) ∩ 𝒪_{X_S}` and some `K`, so `|Ξ|_z = max_{i ≤ K} |Ξ_i|_w |t_v|_z^i` at every point `z` of `L_{S ⊔ {v}}` over the point `w` of `L_S`. -/
theorem exists_idealNorm_cubeIdeal_eq {S : Finset Var} (v : Var)
    {Ξ : (G.cube (insert v S)).frame.X.IdealSheafData} (hΞ : (G.cube (insert v S)).frame.IsStable Ξ) :
    ∃ K, Ξ = (G.cube (insert v S)).reesIdeal (G.cubeMap (Finset.subset_insert v S))
        ⟨v, Finset.mem_insert_self v S⟩ (coeffIdeal (G.cubeMap (Finset.subset_insert v S))
          ((G.cube (insert v S)).coord ⟨v, Finset.mem_insert_self v S⟩) Ξ) K ∧
      ∀ z : G.sys.L (insert v S), (G.cubeLink (insert v S) z).1.idealNorm Ξ =
        (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one fun i =>
          (G.cubeLink S (G.sys.proj (Finset.subset_insert v S) z)).1.idealNorm
            (coeffIdeal (G.cubeMap (Finset.subset_insert v S))
              ((G.cube (insert v S)).coord ⟨v, Finset.mem_insert_self v S⟩) Ξ i) *
            (G.cube (insert v S)).coordNorm ⟨v, Finset.mem_insert_self v S⟩
              (G.cubeLink (insert v S) z).1 ^ i := by
  obtain ⟨K, hK, hnorm⟩ := (G.restricts_cubeMap (Finset.subset_insert v S)).exists_idealNorm_eq
    ⟨v, Finset.mem_insert_self v S⟩
    (fun u hu => (Finset.mem_insert.1 u.2).resolve_left fun h => hu (Subtype.ext h)) hΞ.1
  exact ⟨K, hK, fun z => hnorm _ _ (G.cubeLink_proj (Finset.subset_insert v S) z)⟩

end FrameSystem

end LinkFrame

end Singularity
