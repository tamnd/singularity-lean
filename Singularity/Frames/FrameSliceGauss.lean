/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Polynomial.GaussNorm
import Singularity.Frames.CubeMaps
import Singularity.Frames.NonValuativePatching
import Singularity.Link.Compact

/-!
# Gauss points over a point of a cube frame

This file proves a step of the proof of P2 (slice gluing, Question 11.3.5 of Volume 10 of the handbook) for the patching system `G(A)` of a link frame `A`. Let `q : X_T ⟶ X_S` be a map of cube frames and `v ∈ T \ S`. Over every point `w` of the link of `A_S` and for every `0 ≤ σ ≤ 1` there is a point `u` of the link of `A_T` with `|t_v|_u = σ`: the Gauss point of radius `σ` in the variable `t_v` over `w`. The stability of the ideal of a slice is tested at these points.

## The proof

Let `c` be the centre of `w` and `R = 𝒪_{X_S,c}`. The Gauss norm `|∑ a_i t^i| = max_i |a_i|_w σ^i` is a multiplicative seminorm on `R[t]` bounded by `1`, since `|·|_w` is non-archimedean (`Singularity.gaussPolySeminorm`); multiplicativity is the usual argument with the first indices at which the maxima are reached. It gives a point `u₀` of `Spec R[t]` (`BethPoint.ofSeminorm`). The map `ψ : Spec R[t] ⟶ Spec R ⟶ X_S` pulls back a section `s` near `c` to the constant polynomial `s_c`, and the Gauss norm of a constant is its norm at `w`. So `u₀` lies over `w`: the image of the centre of `u₀` is a generization of `c`, and it lies in the same basic open sets as `c`, because a germ is a unit exactly when its norm is `1`.

The map `ψ` lifts along `q` to the map `Spec R[t] ⟶ X_T` over `X` with the coordinates `t_u` for `u ∈ S` and `t` for the other variables (`LinkFrame.CubeFrame.gaussMap`). The restriction `u` of `u₀` to `X_T` lies over `w`, so it is a point of the link of `A_T`, and `|t_v|_u = |t| = σ`.

## Main definitions

* `Singularity.gaussPolySeminorm`: the Gauss seminorm on `R[t]` of radius `σ`.
* `Singularity.BethPoint.gaussPoint`: the point of `Spec 𝒪_{X,c}[t]` given by the Gauss seminorm over a point `w` of `X^beth` centred at `c`.
* `Singularity.LinkFrame.CubeFrame.gaussMap`: the map `Spec 𝒪_{X_S,c}[t] ⟶ X_T` with the coordinates of `X_S` and `t`.

## Main results

* `Singularity.gaussNorm_mul_of_isNonarchimedean`: the Gauss norm of a non-archimedean multiplicative seminorm is multiplicative.
* `Singularity.BethPoint.liesOver_gaussPoint`: the Gauss point lies over `w`.
* `Singularity.LinkFrame.CubeFrame.Restricts.exists_liesOver_coordNorm_eq`: a point of the link of `A_T` over `w` with `|t_v| = σ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

section Gauss

variable {R : Type*} [CommRing R] (v : MulRingSeminorm R) {c : ℝ}

/-- The Gauss norm of radius `c ≥ 0` of a non-archimedean multiplicative seminorm `v` is multiplicative. Let `i` and `j` be the first indices at which the Gauss norms of `p` and `q` are reached. In the coefficient of `t^(i + j)` of `p q` the term `p_i q_j` is strictly larger than the other terms, so its norm is that of the coefficient. -/
theorem gaussNorm_mul_of_isNonarchimedean (hna : IsNonarchimedean v) (hc : 0 ≤ c)
    (p q : Polynomial R) : (p * q).gaussNorm v c = p.gaussNorm v c * q.gaussNorm v c := by
  refine le_antisymm (Polynomial.gaussNorm_mul_le v hna p q hc) ?_
  obtain ⟨i, hi, hlti⟩ := p.exists_min_eq_gaussNorm v hc
  obtain ⟨j, hj, hltj⟩ := q.exists_min_eq_gaussNorm v hc
  rcases (p.gaussNorm_nonneg v hc).eq_or_lt with hp | hp
  · rw [← hp, zero_mul]
    exact (p * q).gaussNorm_nonneg v hc
  rcases (q.gaussNorm_nonneg v hc).eq_or_lt with hq | hq
  · rw [← hq, mul_zero]
    exact (p * q).gaussNorm_nonneg v hc
  refine le_trans (le_of_eq ?_) ((p * q).le_gaussNorm v hc (i + j))
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    hna.apply_sum_eq_of_lt _ (map_neg_eq_map v) (k := i) (Finset.mem_range.2 (by omega))]
  · rw [map_mul, Nat.add_sub_cancel_left, hi, hj, pow_add]
    ring
  intro x hx hne
  have hx' : x ≤ i + j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hx)
  have hpos : 0 < c ^ (i + j) := by
    rcases hc.eq_or_lt with h0 | h0
    · subst h0
      have hi0 : i = 0 := by
        by_contra h
        rw [hi, zero_pow h, mul_zero] at hp
        exact lt_irrefl _ hp
      have hj0 : j = 0 := by
        by_contra h
        rw [hj, zero_pow h, mul_zero] at hq
        exact lt_irrefl _ hq
      rw [hi0, hj0, pow_zero]
      exact one_pos
    · exact pow_pos h0 _
  refine lt_of_mul_lt_mul_right ?_ hpos.le
  have h₁ : v (p.coeff x * q.coeff (i + j - x)) * c ^ (i + j) =
      (v (p.coeff x) * c ^ x) * (v (q.coeff (i + j - x)) * c ^ (i + j - x)) := by
    rw [map_mul, mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' hx']
  have h₂ : v (p.coeff i * q.coeff (i + j - i)) * c ^ (i + j) =
      p.gaussNorm v c * q.gaussNorm v c := by
    rw [map_mul, Nat.add_sub_cancel_left, hi, hj, pow_add]
    ring
  dsimp only
  rw [h₁, h₂]
  have hnx : 0 ≤ v (p.coeff x) * c ^ x := mul_nonneg (apply_nonneg v _) (pow_nonneg hc _)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · calc _ ≤ (v (p.coeff x) * c ^ x) * q.gaussNorm v c :=
          mul_le_mul_of_nonneg_left (q.le_gaussNorm v hc _) hnx
      _ < p.gaussNorm v c * q.gaussNorm v c := mul_lt_mul_of_pos_right (hlti x hlt) hq
  · calc _ ≤ p.gaussNorm v c * (v (q.coeff (i + j - x)) * c ^ (i + j - x)) :=
          mul_le_mul_of_nonneg_right (p.le_gaussNorm v hc _)
            (mul_nonneg (apply_nonneg v _) (pow_nonneg hc _))
      _ < p.gaussNorm v c * q.gaussNorm v c := mul_lt_mul_of_pos_left (hltj _ (by omega)) hp

/-- The Gauss seminorm `∑ a_i t^i ↦ max_i v(a_i) c^i` of radius `c ≥ 0` on `R[t]`, for a non-archimedean multiplicative seminorm `v` on `R`. -/
noncomputable def gaussPolySeminorm (hna : IsNonarchimedean v) (hc : 0 ≤ c) :
    MulRingSeminorm (Polynomial R) where
  toFun p := p.gaussNorm v c
  map_zero' := Polynomial.gaussNorm_zero v c
  add_le' p q := (Polynomial.isNonarchimedean_gaussNorm v hna hc p q).trans
    (max_le_add_of_nonneg (p.gaussNorm_nonneg v hc) (q.gaussNorm_nonneg v hc))
  neg' p := by
    simp only [Polynomial.gaussNorm, Polynomial.support_neg, Polynomial.coeff_neg,
      map_neg_eq_map]
  map_one' := by rw [← Polynomial.C_1, Polynomial.gaussNorm_C, map_one]
  map_mul' p q := gaussNorm_mul_of_isNonarchimedean v hna hc p q

theorem gaussPolySeminorm_apply (hna : IsNonarchimedean v) (hc : 0 ≤ c) (p : Polynomial R) :
    gaussPolySeminorm v hna hc p = p.gaussNorm v c :=
  rfl

end Gauss

namespace BethPoint

variable {X : Scheme.{u}}

/-- The norm at a point of `X^beth` of a germ at the centre is `1` exactly when the germ is a unit: a germ that is not a unit lies in the maximal ideal. -/
theorem seminorm_eq_one_iff_isUnit (w : BethPoint X) (f : X.presheaf.stalk w.centre) :
    w.seminorm f = 1 ↔ IsUnit f := by
  refine ⟨fun h => ?_, fun hf => ?_⟩
  · by_contra hf
    exact (w.lt_one f ((mem_maximalIdeal f).2 hf)).ne h
  · obtain ⟨g, rfl⟩ := hf
    have h : w.seminorm ↑g * w.seminorm ↑g⁻¹ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    refine le_antisymm (w.le_one _) ?_
    have := mul_le_of_le_one_right (apply_nonneg w.seminorm (g : X.presheaf.stalk w.centre))
      (w.le_one ↑g⁻¹)
    linarith

/-- The ring `𝒪_{X,c}[t]` of polynomials over the local ring at `c`. -/
noncomputable abbrev polyRing (c : X) : CommRingCat.{u} :=
  CommRingCat.of (Polynomial (X.presheaf.stalk c))

/-- The map `Spec 𝒪_{X,c}[t] ⟶ Spec 𝒪_{X,c} ⟶ X`. -/
noncomputable def polyBase (c : X) : Spec (polyRing c) ⟶ X :=
  Spec.map (CommRingCat.ofHom Polynomial.C) ≫ X.fromSpecStalk c

/-- The map `Spec 𝒪_{X,c}[t] ⟶ X` pulls back a section `s` near `c` to the constant polynomial `s_c`. -/
theorem polyBase_app {c : X} {U : X.Opens} (hU : c ∈ U) :
    (polyBase c).app U = X.presheaf.germ U c hU ≫ CommRingCat.ofHom Polynomial.C ≫
      (Scheme.ΓSpecIso (polyRing c)).inv ≫ (Spec (polyRing c)).presheaf.map (homOfLE le_top).op := by
  rw [polyBase, Scheme.Hom.comp_app, Scheme.fromSpecStalk_app hU]
  simp only [Category.assoc]
  rw [Scheme.Hom.naturality]
  erw [← reassoc_of% Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (Polynomial.C (R := X.presheaf.stalk c)))]
  rfl

/-- The map `Spec 𝒪_{X,c}[t] ⟶ X` pulls back a section `s` near `c` to the constant polynomial `s_c`. -/
theorem polyBase_app_apply {c : X} {U : X.Opens} (hU : c ∈ U) (s : Γ(X, U)) :
    (polyBase c).app U s = (Spec (polyRing c)).presheaf.map (homOfLE le_top).op
      ((Scheme.ΓSpecIso (polyRing c)).inv (Polynomial.C (X.presheaf.germ U c hU s))) := by
  rw [polyBase_app hU]
  rfl

/-- The map `Spec 𝒪_{X,c}[t] ⟶ X` pulls back a global section `s` to the constant polynomial `s_c`. -/
theorem polyBase_appTop (c : X) (s : Γ(X, ⊤)) :
    (polyBase c).appTop s =
      (Scheme.ΓSpecIso (polyRing c)).inv (Polynomial.C (X.presheaf.germ ⊤ c trivial s)) := by
  rw [Scheme.Hom.appTop, polyBase_app (U := ⊤) trivial]
  rfl

/-- The image of every point of `Spec 𝒪_{X,c}[t]` is a generization of `c`. -/
theorem polyBase_specializes (c : X) (x : Spec (polyRing c)) : polyBase c x ⤳ c := by
  have : polyBase c x ∈ Set.range (X.fromSpecStalk c) := ⟨_, rfl⟩
  rwa [Scheme.range_fromSpecStalk] at this

variable (w : BethPoint X) {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)

/-- The Gauss seminorm of radius `σ` on the global sections of `Spec 𝒪_{X,c}[t]`, for the seminorm of `w` on `𝒪_{X,c}`. -/
noncomputable def gaussSeminormTop : MulRingSeminorm Γ(Spec (polyRing w.centre), ⊤) :=
  let v := gaussPolySeminorm w.seminorm (seminorm_add_le_max w.seminorm w.le_one) hσ₀
  { toFun := fun F => v ((Scheme.ΓSpecIso (polyRing w.centre)).hom F)
    map_zero' := by simp
    add_le' := fun F G => by simpa only [map_add] using map_add_le_add v _ _
    neg' := fun F => by simp
    map_one' := by simp
    map_mul' := fun F G => by simp }

include hσ₁ in
theorem gaussSeminormTop_le_one (F : Γ(Spec (polyRing w.centre), ⊤)) :
    gaussSeminormTop w hσ₀ F ≤ 1 := by
  change Polynomial.gaussNorm w.seminorm σ _ ≤ 1
  obtain ⟨i, hi⟩ := Polynomial.exists_eq_gaussNorm w.seminorm σ
    ((Scheme.ΓSpecIso (polyRing w.centre)).hom F)
  rw [hi]
  exact (mul_le_mul (w.le_one _) (pow_le_one₀ hσ₀ hσ₁) (pow_nonneg hσ₀ i) zero_le_one).trans
    (one_mul 1).le

/-- The Gauss point of radius `σ` over `w`: the point of `Spec 𝒪_{X,c}[t]` given by the Gauss seminorm `∑ a_i t^i ↦ max_i |a_i|_w σ^i`. -/
noncomputable def gaussPoint : BethPoint (Spec (polyRing w.centre)) :=
  ofSeminorm (isAffineOpen_top _) (gaussSeminormTop w hσ₀) (gaussSeminormTop_le_one w hσ₀ hσ₁)

/-- The norm of `F` at the Gauss point is the Gauss norm of `F`. -/
theorem gaussPoint_germ (F : Γ(Spec (polyRing w.centre), ⊤)) :
    (gaussPoint w hσ₀ hσ₁).seminorm ((Spec (polyRing w.centre)).presheaf.germ ⊤ _ trivial F) =
      ((Scheme.ΓSpecIso (polyRing w.centre)).hom F).gaussNorm w.seminorm σ :=
  ofSeminorm_germ (isAffineOpen_top _) _ _ trivial F

/-- The Gauss point lies over `w` along `Spec 𝒪_{X,c}[t] ⟶ X`. -/
theorem liesOver_gaussPoint : (gaussPoint w hσ₀ hσ₁).LiesOver (polyBase w.centre) w := by
  set u₀ := gaussPoint w hσ₀ hσ₁
  have hmem (U : X.Opens) (hU : w.centre ∈ U) : u₀.centre ∈ polyBase w.centre ⁻¹ᵁ U :=
    (polyBase_specializes w.centre u₀.centre).mem_open U.isOpen hU
  have hgerm (U : X.Opens) (hU : w.centre ∈ U) (s : Γ(X, U)) :
      u₀.seminorm ((Spec (polyRing w.centre)).presheaf.germ (polyBase w.centre ⁻¹ᵁ U) u₀.centre
        (hmem U hU) ((polyBase w.centre).app U s)) = w.seminorm (X.presheaf.germ U w.centre hU s) := by
    rw [polyBase_app_apply hU, TopCat.Presheaf.germ_res_apply (Spec (polyRing w.centre)).presheaf, gaussPoint_germ,
      Iso.inv_hom_id_apply, Polynomial.gaussNorm_C]
  refine ⟨?_, fun U hU s => hgerm U hU s⟩
  obtain ⟨V, hV⟩ := exists_affineOpens_mem w.centre
  refine eq_of_forall_mem_basicOpen_iff V.2 (hmem V hV) hV fun s => ?_
  rw [← Scheme.Hom.mem_preimage, Scheme.preimage_basicOpen,
    Scheme.mem_basicOpen _ _ _ (hmem V hV), Scheme.mem_basicOpen _ _ _ hV,
    ← seminorm_eq_one_iff_isUnit, ← seminorm_eq_one_iff_isUnit, hgerm V hV]

end BethPoint

namespace LinkFrame

namespace CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}
  {C' : A.CubeFrame T} {C : A.CubeFrame S} {q : C'.frame.X ⟶ C.frame.X}

open Classical in
/-- The map `Spec 𝒪_{X_S,c}[t] ⟶ X_T` over `X` with the coordinates `t_u` of `X_S` for `u ∈ S` and `t` for the other variables. -/
noncomputable def gaussMap (C' : A.CubeFrame T) (C : A.CubeFrame S) (c : C.frame.X) :
    Spec (BethPoint.polyRing c) ⟶ C'.frame.X :=
  C'.lift (BethPoint.polyBase c ≫ C.proj) fun u => (Scheme.ΓSpecIso _).inv
    (if h : (u : Patching.Var) ∈ S then
      Polynomial.C (C.frame.X.presheaf.germ ⊤ c trivial (C.coord ⟨u, h⟩)) else Polynomial.X)

/-- The map `Spec 𝒪_{X_S,c}[t] ⟶ X_T` lifts `Spec 𝒪_{X_S,c}[t] ⟶ X_S` along `q`. -/
theorem gaussMap_comp (hq : C'.Restricts C q) (c : C.frame.X) :
    gaussMap C' C c ≫ q = BethPoint.polyBase c := by
  obtain ⟨h, hproj, hcoord, -⟩ := hq
  refine C.hom_ext ?_ fun s => ?_
  · rw [Category.assoc, hproj, gaussMap, lift_proj]
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hcoord, gaussMap, lift_appTop_coord,
      dite_eq_left s.2, BethPoint.polyBase_appTop]

/-- The coordinate `t_v` for `v ∉ S` pulls back to `t` along `Spec 𝒪_{X_S,c}[t] ⟶ X_T`. -/
theorem gaussMap_appTop_coord (c : C.frame.X) {v : T} (hv : (v : Patching.Var) ∉ S) :
    (gaussMap C' C c).appTop (C'.coord v) = (Scheme.ΓSpecIso _).inv Polynomial.X := by
  rw [gaussMap, lift_appTop_coord, dite_eq_right hv]

/-- Let `q : X_T ⟶ X_S` be a map of cube frames and `v ∈ T \ S`. Over every point `w` of the link of `A_S` and for every `0 ≤ σ ≤ 1` there is a point `u` of the link of `A_T` with `|t_v|_u = σ`: the restriction to `X_T` of the Gauss point of radius `σ` over `w`. -/
theorem Restricts.exists_liesOver_coordNorm_eq (hq : C'.Restricts C q) (w : C.frame.Link)
    {v : T} (hv : (v : Patching.Var) ∉ S) {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    ∃ u : C'.frame.Link, u.toBethPoint.LiesOver q w.toBethPoint ∧ C'.coordNorm v u = σ := by
  set u₀ := BethPoint.gaussPoint w.toBethPoint hσ₀ hσ₁
  set u := u₀.comap (gaussMap C' C w.centre)
  have hlies : u.LiesOver q w.toBethPoint := by
    have h := (BethPoint.liesOver_gaussPoint w.toBethPoint hσ₀ hσ₁).eq_comap
    rw [← gaussMap_comp hq, BethPoint.comap_comp] at h
    rw [h]
    exact BethPoint.liesOver_comap q u
  refine ⟨⟨u, ?_⟩, hlies, ?_⟩
  · rw [BethPoint.idealNorm, hq.stalkIdeal_boundary, hlies.norm_pullbackIdealAt]
    exact w.idealNorm_boundary
  · change u₀.seminorm ((gaussMap C' C w.centre).stalkMap u₀.centre
      (C'.frame.X.presheaf.germ ⊤ _ trivial (C'.coord v))) = σ
    erw [Scheme.Hom.germ_stalkMap_apply, BethPoint.gaussPoint_germ, gaussMap_appTop_coord _ hv]
    rw [ Iso.inv_hom_id_apply, ← Polynomial.monomial_one_one_eq_X,
      Polynomial.gaussNorm_monomial, map_one, one_mul, pow_one]

end CubeFrame

end LinkFrame

end Singularity
