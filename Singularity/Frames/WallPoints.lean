/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.FrameSliceGauss
import Singularity.Frames.WallStalkModel

/-!
# Points of a cube frame with one more variable and their rescalings

This file proves (A'.4c) of the plan for Statement P(a), item PC.5c.2: points and rescaling. Let `q : X_T ⟶ X_S` be a map of cube frames with `T = S ∪ {v}`, and `w` a point of the link of `A_S`. The Gauss point `γ` of radius `σ` over `w` is a point of the link of `A_T` that is graded in the coordinate `t_v`, so the centre of the point of a normalized blowup over its rescaling `γ̂` is homogeneous. A point `γ'` of `Z` over `γ̂`, together with a local map of local rings from `Y` to `Z` compatible with `q`, restricts to a point `w'` of `Y` over the rescaling `ŵ` of `w`, and the norms agree up to the exponent `(1 + c(γ)) / (1 + c(w))`.

## The proof

The Gauss point is the restriction to `X_T` of the Gauss point of radius `σ` of `Spec 𝒪_{X_S,c}[t]` over `w`, along the map that sends `t_v` to `t`. The pullback of a germ of `X_S` is a constant polynomial, and the pullback of `t_v` is `t`. So a polynomial `∑ f_i t_v^i` in `t_v` with coefficients from `X_S` pulls back to a polynomial `∑ a_i t^i`, whose Gauss norm `max_i |a_i|_w σ^i` is at least the norm `|a_i|_w σ^i` of each of its terms.

For the restriction of points, the point `w'` has the centre `z₀` and the seminorm `f ↦ |φ f|_{γ'}^λ`, with `λ = (1 + c(γ)) / (1 + c(w))`. It is a point of `Y^beth` because `φ` is a local map. On a germ of `X_S`, the value at `w'` is the value at `γ̂` of its pullback along `q`, raised to the power `λ`. Since `γ` lies over `w`, this is `|f|_w^(λ / (1 + c(γ)))`, and `λ / (1 + c(γ)) = 1 / (1 + c(w))`. For the norm of an ideal `I`, the image of `I` generates `I 𝒪_{Z,z}`, and the norm of a sum is at most the maximum of the norms, so the norm of `I 𝒪_{Z,z}` at `γ'` is the supremum of `|φ f|_{γ'}` over `f ∈ I`.

## Main definitions

* `Singularity.BethPoint.ofLocalHom`: the point of `Y^beth` with centre `y` and seminorm `f ↦ |φ f|_w`, for a local map `φ` from the local ring of `Y` at `y` to the local ring at the centre of `w`.
* `Singularity.LinkFrame.CubeFrame.Restricts.gaussLink`: the Gauss point of radius `σ` over a point `w` of the link of `A_S`, as a point of the link of `A_T`.
* `Singularity.LinkFrame.CubeFrame.rescaleRatio`: the exponent `(1 + c(γ)) / (1 + c(w))`.
* `Singularity.LinkFrame.CubeFrame.wallPoint`: the point `w'` of `Y^beth` with centre `z₀` and seminorm `f ↦ |φ f|_{γ'}^λ`.

## Main results

* `Singularity.BethPoint.norm_rpowPos_ofLocalHom`: `|I|_{w'} = |I 𝒪|_w^s` for the point `w'` given by `f ↦ |φ f|_w^s`.
* `Singularity.LinkFrame.CubeFrame.Restricts.liesOver_gaussLink`, `Singularity.LinkFrame.CubeFrame.Restricts.coordNorm_gaussLink`: the Gauss point lies over `w`, and `|t_v|` is `σ` there.
* `Singularity.LinkFrame.CubeFrame.Restricts.isCoordGraded_gaussLink`: the Gauss point is graded in `t_v`.
* `Singularity.LinkFrame.CubeFrame.liesOver_wallPoint`: `w'` lies over `ŵ`.
* `Singularity.LinkFrame.CubeFrame.wallPoint_seminorm`, `Singularity.LinkFrame.CubeFrame.norm_wallPoint`: `|f|_{w'} = |φ f|_{γ'}^λ` and `|I|_{w'} = |I 𝒪_{Z,z}|_{γ'}^λ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

namespace BethPoint

variable {X Y : Scheme.{u}}

/-- The point of `Y^beth` with centre `y` and seminorm `f ↦ |φ f|_w`, for a local map `φ` from the local ring of `Y` at `y` to the local ring at the centre of `w`. -/
noncomputable def ofLocalHom (w : BethPoint X) (y : Y)
    (φ : Y.presheaf.stalk y →+* X.presheaf.stalk w.centre) [IsLocalHom φ] : BethPoint Y where
  centre := y
  seminorm :=
    { toFun := fun f => w.seminorm (φ f)
      map_zero' := by simp
      add_le' := fun f g => by simpa only [map_add] using map_add_le_add w.seminorm _ _
      neg' := fun f => by simp
      map_one' := by simp
      map_mul' := fun f g => by simp }
  le_one _ := w.le_one _
  lt_one f hf := w.lt_one _ ((mem_maximalIdeal _).2 fun hu =>
    (mem_maximalIdeal _).1 hf (isUnit_of_map_unit φ f hu))

@[simp]
theorem ofLocalHom_seminorm (w : BethPoint X) (y : Y)
    (φ : Y.presheaf.stalk y →+* X.presheaf.stalk w.centre) [IsLocalHom φ] (f) :
    (w.ofLocalHom y φ).seminorm f = w.seminorm (φ f) :=
  rfl

/-- The norm of an ideal `I` at the point `f ↦ |φ f|_w^s` is the norm of `I` extended along `φ` at `w`, to the power `s`. -/
theorem norm_rpowPos_ofLocalHom (w : BethPoint X) (y : Y)
    (φ : Y.presheaf.stalk y →+* X.presheaf.stalk w.centre) [IsLocalHom φ] {s : ℝ} (hs : 0 < s)
    (I : Ideal (Y.presheaf.stalk y)) :
    ((w.ofLocalHom y φ).rpowPos s hs).norm I = w.norm (I.map φ) ^ s := by
  set w' := (w.ofLocalHom y φ).rpowPos s hs
  refine le_antisymm (seminormIdeal_le fun f hf => ?_) ?_
  · exact Real.rpow_le_rpow (apply_nonneg _ _)
      (le_seminormIdeal w.le_one (Ideal.mem_map_of_mem φ hf)) hs.le
  · have hM : 0 ≤ w'.norm I := seminormIdeal_nonneg I
    have hle : w.norm (I.map φ) ≤ w'.norm I ^ s⁻¹ := by
      refine seminormIdeal_le fun g hg => ?_
      change g ∈ Ideal.span (φ '' I) at hg
      induction hg using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨f, hf, rfl⟩ := hx
        have h : w.seminorm (φ f) ^ s ≤ w'.norm I := le_seminormIdeal w'.le_one hf
        calc w.seminorm (φ f) = (w.seminorm (φ f) ^ s) ^ s⁻¹ :=
              (Real.rpow_rpow_inv (apply_nonneg _ _) hs.ne').symm
          _ ≤ w'.norm I ^ s⁻¹ :=
              Real.rpow_le_rpow (Real.rpow_nonneg (apply_nonneg _ _) _) h (inv_nonneg.2 hs.le)
      | zero => simpa using Real.rpow_nonneg hM s⁻¹
      | add x y _ _ hx hy => exact (seminorm_add_le_max w.seminorm w.le_one x y).trans (max_le hx hy)
      | smul r x _ hx =>
        rw [smul_eq_mul, map_mul]
        exact (mul_le_of_le_one_left (apply_nonneg _ x) (w.le_one r)).trans hx
    calc w.norm (I.map φ) ^ s ≤ (w'.norm I ^ s⁻¹) ^ s :=
          Real.rpow_le_rpow (seminormIdeal_nonneg _) hle hs.le
      _ = w'.norm I := Real.rpow_inv_rpow hM hs.ne'

/-- A germ of `X` pulled back along a map `Spec 𝒪_{X,c}[t] ⟶ X` equal to the base map is the germ of a constant polynomial. -/
theorem germ_app_eq_C {c : X} {f : Spec (polyRing c) ⟶ X} (hf : f = polyBase c)
    (x : Spec (polyRing c)) {U : X.Opens} (hU : f x ∈ U) (hc : c ∈ U) (s : Γ(X, U)) :
    (Spec (polyRing c)).presheaf.germ (f ⁻¹ᵁ U) x hU (f.app U s) =
      (Spec (polyRing c)).presheaf.germ ⊤ x trivial
        ((Scheme.ΓSpecIso (polyRing c)).inv (Polynomial.C (X.presheaf.germ U c hc s))) := by
  subst hf
  rw [polyBase_app_apply hc]
  exact TopCat.Presheaf.germ_res_apply _ _ _ _ _

end BethPoint

namespace LinkFrame

namespace CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}
  {C : A.CubeFrame T} {C₀ : A.CubeFrame S} {q : C.frame.X ⟶ C₀.frame.X}

/-- The Gauss point `γ` of radius `σ` over the point `w` of the link of `A_S`, as a point of the link of `A_T`: the restriction to `X_T` of the Gauss point of `Spec 𝒪_{X_S,c}[t]`. -/
noncomputable def Restricts.gaussLink (hq : C.Restricts C₀ q) (w : C₀.frame.Link) {σ : ℝ}
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) : C.frame.Link where
  toBethPoint := (BethPoint.gaussPoint w.toBethPoint hσ₀ hσ₁).comap (gaussMap C C₀ w.centre)
  idealNorm_boundary := by
    have hlies : ((BethPoint.gaussPoint w.toBethPoint hσ₀ hσ₁).comap
        (gaussMap C C₀ w.centre)).LiesOver q w.toBethPoint := by
      have h := (BethPoint.liesOver_gaussPoint w.toBethPoint hσ₀ hσ₁).eq_comap
      rw [← gaussMap_comp hq, BethPoint.comap_comp] at h
      have h' := BethPoint.liesOver_comap q
        ((BethPoint.gaussPoint w.toBethPoint hσ₀ hσ₁).comap (gaussMap C C₀ w.centre))
      rwa [← h] at h'
    rw [BethPoint.idealNorm, hq.stalkIdeal_boundary, hlies.norm_pullbackIdealAt]
    exact w.idealNorm_boundary

/-- The Gauss point over `w` lies over `w`. -/
theorem Restricts.liesOver_gaussLink (hq : C.Restricts C₀ q) (w : C₀.frame.Link) {σ : ℝ}
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    (hq.gaussLink w hσ₀ hσ₁).toBethPoint.LiesOver q w.toBethPoint := by
  have h := (BethPoint.liesOver_gaussPoint w.toBethPoint hσ₀ hσ₁).eq_comap
  rw [← gaussMap_comp hq, BethPoint.comap_comp] at h
  have h' := BethPoint.liesOver_comap q
    ((BethPoint.gaussPoint w.toBethPoint hσ₀ hσ₁).comap (gaussMap C C₀ w.centre))
  rwa [← h] at h'

/-- The coordinate `t_v` for `v ∉ S` has the norm `σ` at the Gauss point of radius `σ`. -/
theorem Restricts.coordNorm_gaussLink (hq : C.Restricts C₀ q) (w : C₀.frame.Link) {v : T}
    (hv : (v : Patching.Var) ∉ S) {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    C.coordNorm v (hq.gaussLink w hσ₀ hσ₁) = σ := by
  change (BethPoint.gaussPoint w.toBethPoint hσ₀ hσ₁).seminorm ((gaussMap C C₀ w.centre).stalkMap _
    (C.frame.X.presheaf.germ ⊤ _ trivial (C.coord v))) = σ
  erw [Scheme.Hom.germ_stalkMap_apply, BethPoint.gaussPoint_germ, gaussMap_appTop_coord _ hv]
  rw [Iso.inv_hom_id_apply, ← Polynomial.monomial_one_one_eq_X, Polynomial.gaussNorm_monomial,
    map_one, one_mul, pow_one]

/-- The Gauss point over `w` is graded in the coordinate `t_v` for `v ∉ S`: a polynomial in `t_v` with coefficients from the stalk of `X_S` pulls back to a polynomial in `t`, whose Gauss norm is at least the norm of each of its terms. -/
theorem Restricts.isCoordGraded_gaussLink (hq : C.Restricts C₀ q) (w : C₀.frame.Link) {v : T}
    (hv : (v : Patching.Var) ∉ S) {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    C.IsCoordGraded C₀ q v (hq.gaussLink w hσ₀ hσ₁) := by
  classical
  set u₀ := BethPoint.gaussPoint w.toBethPoint hσ₀ hσ₁
  set g := gaussMap C C₀ w.centre
  set x₀ := u₀.centre
  let ψ : Polynomial (C₀.frame.X.presheaf.stalk w.centre) →+*
      (Spec (BethPoint.polyRing w.centre)).presheaf.stalk x₀ :=
    ((Spec (BethPoint.polyRing w.centre)).presheaf.germ ⊤ x₀ trivial).hom.comp
      (Scheme.ΓSpecIso (BethPoint.polyRing w.centre)).inv.hom
  have hψ (P) : u₀.seminorm (ψ P) = P.gaussNorm w.seminorm σ := by
    change u₀.seminorm ((Spec _).presheaf.germ ⊤ x₀ trivial ((Scheme.ΓSpecIso _).inv P)) = _
    rw [BethPoint.gaussPoint_germ, Iso.inv_hom_id_apply]
  have hc : BethPoint.polyBase w.centre x₀ = w.centre :=
    (BethPoint.liesOver_gaussPoint w.toBethPoint hσ₀ hσ₁).1
  have hqg : q (g x₀) = w.centre := by
    rw [← Scheme.Hom.comp_apply, gaussMap_comp hq]
    exact hc
  have hA (a : C₀.frame.X.presheaf.stalk (q (g x₀))) :
      ∃ a' : C₀.frame.X.presheaf.stalk w.centre,
        g.stalkMap x₀ (q.stalkMap (g x₀) a) = ψ (Polynomial.C a') := by
    obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq C₀.frame.X.presheaf a
    have hcU : w.centre ∈ U := hqg ▸ hU
    refine ⟨C₀.frame.X.presheaf.germ U w.centre hcU s, ?_⟩
    rw [Scheme.Hom.germ_stalkMap_apply]
    erw [Scheme.Hom.germ_stalkMap_apply]
    exact BethPoint.germ_app_eq_C (gaussMap_comp hq w.centre) x₀ hU hcU s
  have hB : g.stalkMap x₀ (C.frame.X.presheaf.germ ⊤ (g x₀) trivial (C.coord v)) =
      ψ Polynomial.X := by
    erw [Scheme.Hom.germ_stalkMap_apply, gaussMap_appTop_coord _ hv]
    rfl
  choose a' ha' using hA
  have hterm (a : C₀.frame.X.presheaf.stalk (q (g x₀))) (j : ℕ) :
      g.stalkMap x₀ (q.stalkMap (g x₀) a *
        C.frame.X.presheaf.germ ⊤ (g x₀) trivial (C.coord v) ^ j) =
          ψ (Polynomial.C (a' a) * Polynomial.X ^ j) := by
    rw [map_mul, map_pow, map_mul ψ, map_pow ψ]
    erw [ha', hB]
  intro n f i hi
  have hsum : g.stalkMap x₀ (∑ j ∈ Finset.range n, q.stalkMap (g x₀) (f j) *
      C.frame.X.presheaf.germ ⊤ (g x₀) trivial (C.coord v) ^ j) =
        ψ (∑ j ∈ Finset.range n, Polynomial.C (a' (f j)) * Polynomial.X ^ j) := by
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => hterm (f j) j
  calc _ = u₀.seminorm (ψ (Polynomial.C (a' (f i)) * Polynomial.X ^ i)) :=
        congrArg u₀.seminorm (hterm (f i) i)
    _ ≤ u₀.seminorm (ψ (∑ j ∈ Finset.range n, Polynomial.C (a' (f j)) * Polynomial.X ^ j)) := ?_
    _ = _ := congrArg u₀.seminorm hsum.symm
  rw [hψ, hψ, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.gaussNorm_monomial]
  refine le_of_eq_of_le ?_ (Polynomial.le_gaussNorm _ _ hσ₀ i)
  simp [Finset.mem_range.2 hi]

/-- The exponent `λ = (1 + c(γ)) / (1 + c(w))` relating the rescalings of `γ` and `w`. -/
noncomputable def rescaleRatio (C : A.CubeFrame T) (C₀ : A.CubeFrame S) (γ : C.frame.Link)
    (w : C₀.frame.Link) : ℝ :=
  (1 + C.shift γ) / (1 + C₀.shift w)

theorem rescaleRatio_pos (C : A.CubeFrame T) (C₀ : A.CubeFrame S) (γ : C.frame.Link)
    (w : C₀.frame.Link) : 0 < rescaleRatio C C₀ γ w := by
  have := C.shift_nonneg γ
  have := C₀.shift_nonneg w
  unfold rescaleRatio
  positivity

variable {Y Z : Scheme.{u}}

/-- The restriction `w'` of a point `γ'` of `Z` to `Y`, along a local map `φ` from the local ring of `Y` at `z₀` to the local ring of `Z` at the centre of `γ'`: the point with centre `z₀` and seminorm `f ↦ |φ f|_{γ'}^λ`, with `λ = (1 + c(γ)) / (1 + c(w))`. -/
noncomputable def wallPoint (C : A.CubeFrame T) (C₀ : A.CubeFrame S) (γ : C.frame.Link)
    (w : C₀.frame.Link) (γ' : BethPoint Z) (z₀ : Y)
    (φ : Y.presheaf.stalk z₀ →+* Z.presheaf.stalk γ'.centre) [IsLocalHom φ] : BethPoint Y :=
  (γ'.ofLocalHom z₀ φ).rpowPos (rescaleRatio C C₀ γ w) (rescaleRatio_pos C C₀ γ w)

variable (C C₀) (γ : C.frame.Link) (w : C₀.frame.Link) (γ' : BethPoint Z) {z₀ : Y}
  (φ : Y.presheaf.stalk z₀ →+* Z.presheaf.stalk γ'.centre) [IsLocalHom φ]

@[simp]
theorem wallPoint_centre : (wallPoint C C₀ γ w γ' z₀ φ).centre = z₀ :=
  rfl

/-- `|f|_{w'} = |φ f|_{γ'}^λ`. -/
theorem wallPoint_seminorm (f : Y.presheaf.stalk z₀) :
    (wallPoint C C₀ γ w γ' z₀ φ).seminorm f = γ'.seminorm (φ f) ^ rescaleRatio C C₀ γ w :=
  rfl

/-- `|I|_{w'} = |I 𝒪_{Z,z}|_{γ'}^λ`. -/
theorem norm_wallPoint (I : Ideal (Y.presheaf.stalk z₀)) :
    (wallPoint C C₀ γ w γ' z₀ φ).norm I = γ'.norm (I.map φ) ^ rescaleRatio C C₀ γ w :=
  BethPoint.norm_rpowPos_ofLocalHom γ' z₀ φ _ I

variable {C C₀ γ w γ' φ}

/-- Let `γ` lie over `w` along `q`, `γ'` lie over `γ̂` along `ρ : Z ⟶ X_T`, and `φ` be a local map from the local ring of `Y` at `z₀` to the local ring of `Z` at the centre `z` of `γ'`, compatible with `ρ₀ : Y ⟶ X_S` and `q ∘ ρ` on the germs of `X_S`. Then `w'` lies over `ŵ` along `ρ₀`. -/
theorem liesOver_wallPoint {ρ : Z ⟶ C.frame.X} {ρ₀ : Y ⟶ C₀.frame.X}
    (hγ : γ.toBethPoint.LiesOver q w.toBethPoint) (hγ' : γ'.LiesOver ρ (C.rescale γ))
    (hz₀ : ρ₀ z₀ = q (ρ γ'.centre))
    (hφ : ∀ (U : C₀.frame.X.Opens) (hU : q (ρ γ'.centre) ∈ U) (f : Γ(C₀.frame.X, U)),
      φ (Y.presheaf.germ (ρ₀ ⁻¹ᵁ U) z₀ (show ρ₀ z₀ ∈ U by rw [hz₀]; exact hU) (ρ₀.app U f)) =
        Z.presheaf.germ (ρ ⁻¹ᵁ (q ⁻¹ᵁ U)) γ'.centre hU (ρ.app _ (q.app U f))) :
    (wallPoint C C₀ γ w γ' z₀ φ).LiesOver ρ₀ (C₀.rescale w) := by
  obtain ⟨hρ, hρs⟩ := hγ'
  obtain ⟨hqc, hqs⟩ := hγ
  have hcen : q (ρ γ'.centre) = w.centre := by
    rw [hρ]
    exact hqc
  refine ⟨hz₀.trans hcen, fun U hU s => ?_⟩
  have hU' : q (ρ γ'.centre) ∈ U := by
    rw [hcen]
    exact hU
  change γ'.seminorm (φ (Y.presheaf.germ (ρ₀ ⁻¹ᵁ U) z₀ _ (ρ₀.app U s))) ^ rescaleRatio C C₀ γ w =
    w.seminorm (C₀.frame.X.presheaf.germ U w.centre hU s) ^ (1 / (1 + C₀.shift w))
  rw [hφ U hU' s, hρs (q ⁻¹ᵁ U) (by rw [← hρ]; exact hU') (q.app U s)]
  change (γ.seminorm (C.frame.X.presheaf.germ (q ⁻¹ᵁ U) γ.centre _ (q.app U s)) ^
    (1 / (1 + C.shift γ))) ^ rescaleRatio C C₀ γ w =
      w.seminorm (C₀.frame.X.presheaf.germ U w.centre hU s) ^ (1 / (1 + C₀.shift w))
  rw [hqs U hU s, ← Real.rpow_mul (apply_nonneg _ _)]
  congr 1
  have := C.shift_nonneg γ
  have := C₀.shift_nonneg w
  unfold rescaleRatio
  field_simp

end CubeFrame

end LinkFrame

end Singularity
