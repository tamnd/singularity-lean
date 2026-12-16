/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.ValueTransfer
import Singularity.Frames.ClassCorrection
import Singularity.Frames.CoordIdealCentre
import Singularity.Frames.CubeAuxRadii
import Singularity.Frames.CubeCentreContinuity
import Singularity.Frames.CubeGaussCover
import Singularity.Frames.CubeGaussValue
import Singularity.Frames.CubeModelCentre

/-!
# The walls of the auxiliary variables

Let `C` be a cube frame on `X_T`, `S ⊆ T`, and let every `v ∈ S` have its partner `u_v` (`auxPartner`) in `T`. The wall ideal of the partners is
`O_S = ∏_{v ∈ S} O_v`, with `O_v = ((t_v) + π^(N_v)) + ((t_(u_v)) + π^(N_(u_v)))`.
It is stable (`isStable_auxWallIdeal`). This file shows two facts that the skeleton models of item 7d.3 of Statement P use.

* On a normalized blowup `f` along `Ξ₁ O_S`, with `Ξ₁` any stable ideal, take the centre `y` of the lift of the Gauss point `γ(w, ρ')`. At `y`, `O_v` pulls back to `(t_v)` if `ρ'_(u_v) ≤ ρ'_v`, and to `(t_(u_v))` otherwise (`pullbackIdealAt_auxWall_eq_span`).
* If `ρ'_(u_v) = r₀_v` for all `v` and `|g|_w e^(⟨n, r₀⟩) = 1`, then `ι(g) ∏_v t_(u_v)^(n_v)` has value `1` at `γ(w, ρ')`. Also, `ι(g) t^n` is this unit times `∏_v (t_v / t_(u_v))^(n_v)` (`functionFieldValuation_gaussExtOf_auxSlice`, `ι_mul_prod_coordFn_eq_auxSlice`).

## The proof

`O_v 𝒪_y` is a factor of the nonzero principal ideal `Ξ₁ O_S 𝒪_y` of the local domain `𝒪_y`, so it is principal, `(s)`. Its value at the lift is `max(|t_v|, |t_(u_v)|)`, since on the cube link `|(t) + π^N| = |t|` (`idealNorm_coordIdeal`). If `t` is the coordinate of larger value, then `t = h s` with `|s| ≤ |t|`, so `|h| = 1`, `h` is a unit, and `(s) = (t)`.

## Main results

* `LinkFrame.CubeFrame.auxWallIdeal`, `LinkFrame.CubeFrame.isStable_auxWallIdeal`.
* `LinkFrame.CubeFrame.pullbackIdealAt_auxWall_eq_span`.
* `LinkFrame.CubeFrame.functionFieldValuation_gaussExtOf_auxSlice`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- Let `J 𝒪_z` be a factor of a nonzero principal ideal at the centre `z` of `w'`, where `Z` is integral. Suppose `J ⊇ (g)` and `|J|_{w'} ≤ |g|_{w'}`, with `|g|_{w'} > 0`. Then `J 𝒪_z = (g)`. -/
theorem BethPoint.pullbackIdealAt_eq_span_of_idealNorm_le {X Z : Scheme.{u}} [IsIntegral Z]
    {ρ : Z ⟶ X} (w' : BethPoint Z) {J 𝔟 : X.IdealSheafData} {g : Γ(X, ⊤)}
    (hg : Scheme.IdealSheafData.ofIdealTop (Ideal.span {g}) ≤ J) {a : Z.presheaf.stalk w'.centre}
    (ha : a ≠ 0) (h𝔞 : pullbackIdealAt ρ (𝔟 * J) w'.centre = Ideal.span {a})
    (hle : w'.idealNorm (J.comap ρ) ≤
      w'.idealNorm ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})).comap ρ))
    (hpos : 0 < w'.idealNorm ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})).comap ρ)) :
    pullbackIdealAt ρ J w'.centre =
      Ideal.span {(ρ.stalkMap w'.centre).hom (X.presheaf.germ ⊤ _ trivial g)} := by
  set t' := (ρ.stalkMap w'.centre).hom (X.presheaf.germ ⊤ (ρ w'.centre) trivial g)
  have hcb : pullbackIdealAt ρ J w'.centre * pullbackIdealAt ρ 𝔟 w'.centre = Ideal.span {a} := by
    rw [← h𝔞, pullbackIdealAt, pullbackIdealAt, pullbackIdealAt, stalkIdeal_mul, Ideal.map_mul,
      mul_comm]
  obtain ⟨s, hs⟩ := exists_eq_span_singleton_of_mul_eq ha hcb
  have ht : pullbackIdealAt ρ (Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})) w'.centre =
      Ideal.span {t'} := by
    rw [pullbackIdealAt, stalkIdeal_ofIdealTop_span_singleton, Ideal.map_span, Set.image_singleton]
  have hts : t' ∈ Ideal.span {s} := by
    rw [← hs]
    have ht' : t' ∈ pullbackIdealAt ρ (Scheme.IdealSheafData.ofIdealTop (Ideal.span {g}))
        w'.centre := by rw [ht]; exact Ideal.mem_span_singleton_self t'
    exact Ideal.map_mono (stalkIdeal_mono hg _) ht'
  obtain ⟨h, hh⟩ := Ideal.mem_span_singleton'.1 hts
  rw [w'.idealNorm_comap_eq_seminorm _ hs, w'.idealNorm_comap_eq_seminorm _ ht] at hle
  rw [w'.idealNorm_comap_eq_seminorm _ ht] at hpos
  have hunit : IsUnit h := by
    by_contra hnu
    have h1 := (BethPoint.seminorm_lt_one_iff w' h).2 hnu
    have h2 : w'.seminorm t' = w'.seminorm h * w'.seminorm s := by rw [← hh, map_mul]
    nlinarith [apply_nonneg w'.seminorm h, apply_nonneg w'.seminorm s]
  rw [hs, ← hh, Ideal.span_singleton_mul_left_unit hunit]

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}

/-- Let `y` be the centre of the lift of a point `z` of the cube link to a normalized blowup `f` along a stable ideal `Ξ`. Suppose `O = ((t_v) + π^(N_v)) + ((t_(v')) + π^(N_(v')))` divides `Ξ` and `|t_(v')|_z ≤ |t_v|_z`. Then `O 𝒪_y = (t_v)`. -/
theorem pullbackIdealAt_coordIdeal_sup_eq_span (C : A.CubeFrame T) {Ξ : C.frame.X.IdealSheafData}
    (hΞ : C.frame.IsStable Ξ) {Y : Scheme.{u}} {f : Y ⟶ C.frame.X} (hf : IsNormalizedBlowup f Ξ)
    {v v' : T} (hdvd : C.coordIdeal v ⊔ C.coordIdeal v' ∣ Ξ) {z : C.frame.Link}
    (hz : z ∈ C.cubeLink) (hvv' : C.coordNorm v' z ≤ C.coordNorm v z) {y : Y}
    (hy : (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) z).centre = y) :
    pullbackIdealAt f (C.coordIdeal v ⊔ C.coordIdeal v') y =
      Ideal.span {Y.presheaf.germ ⊤ y trivial (f.appTop (C.coord v))} := by
  have : LocallyOfFiniteType C.frame.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian C.frame.X := LocallyOfFiniteType.isLocallyNoetherian C.frame.toBase
  have : IsIntegral Y := hf.isIntegral C.frame.isIntegrallyClosed
    ((isNowhereDense_support_of_invertible C.frame.boundary_invertible).mono hΞ.2.1)
  subst hy
  set w' := LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) z
  have hn : ∀ J, w'.idealNorm (J.comap f) = z.idealNorm J := fun J => by
    rw [← LinkPoint.idealNorm_comap, LinkPoint.comap_lift]
  obtain ⟨J, hJ⟩ := hdvd
  obtain ⟨a, ha⟩ := hf.exists_pullbackIdealAt_eq_span w'.centre
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.2 rfl, pullbackIdealAt, Ideal.map_eq_bot_iff_of_injective
      (stalkMap_injective_of_apply_genericPoint f hf.apply_genericPoint _)] at ha
    exact hf.stalkIdeal_ne_bot _ ha
  have h𝔞 : pullbackIdealAt f (J * (C.coordIdeal v ⊔ C.coordIdeal v')) w'.centre =
      Ideal.span {a} := by
    rw [mul_comm, ← hJ]
    exact ha
  refine (w'.pullbackIdealAt_eq_span_of_idealNorm_le (J := C.coordIdeal v ⊔ C.coordIdeal v')
    ((show _ ≤ C.coordIdeal v from le_sup_left).trans le_sup_left) ha0 h𝔞 ?_ ?_).trans
    (congrArg (fun x => Ideal.span {x}) (f.germ_stalkMap_apply ⊤ _ trivial _))
  · rw [hn, hn, BethPoint.idealNorm_sup, C.idealNorm_coordIdeal v hz, C.idealNorm_coordIdeal v' hz,
      max_eq_left hvv', C.coordNorm_eq_idealNorm]
  · rw [hn, ← C.coordNorm_eq_idealNorm]
    exact (Real.exp_pos _).trans_le (hz v)

/-- The wall ideal `O_S = ∏_{v ∈ S} (((t_v) + π^(N_v)) + ((t_(u_v)) + π^(N_(u_v))))` of the partners `u_v` of `S` on the cube frame `C` for `T`. -/
noncomputable def auxWallIdeal (C : A.CubeFrame T) (hS : S ⊆ T)
    (hU : ∀ v ∈ S, auxPartner S v ∈ T) : C.frame.X.IdealSheafData :=
  ∏ v : S, (C.coordIdeal ⟨v, hS v.2⟩ ⊔ C.coordIdeal ⟨auxPartner S v, hU v v.2⟩)

/-- The wall ideal `O_S` is stable. -/
theorem isStable_auxWallIdeal (C : A.CubeFrame T) (hS : S ⊆ T)
    (hU : ∀ v ∈ S, auxPartner S v ∈ T) : C.frame.IsStable (C.auxWallIdeal hS hU) :=
  IsStable.prod _ fun _ _ => (C.isStable_coordIdeal _).sup (C.isStable_coordIdeal _)

/-- **The wall factors at the centres (item 7d.3).** Let `f` be a normalized blowup of `X_T` along `Ξ₁ O_S`, with `Ξ₁` stable, and `y` the centre of the lift of the Gauss point `γ(w, ρ')`. Then for every `v ∈ S`, `O_v 𝒪_y` is generated by `t_v` if `ρ'_(u_v) ≤ ρ'_v`, and by `t_(u_v)` otherwise. -/
theorem pullbackIdealAt_auxWall_eq_span (C : A.CubeFrame T) (hS : S ⊆ T)
    (hU : ∀ v ∈ S, auxPartner S v ∈ T) {Ξ₁ : C.frame.X.IdealSheafData} (hΞ₁ : C.frame.IsStable Ξ₁)
    {Y : Scheme.{u}} {f : Y ⟶ C.frame.X} (hf : IsNormalizedBlowup f (Ξ₁ * C.auxWallIdeal hS hU))
    (w : A.Link) {ρ' : Patching.Var → ℝ} (hρ' : ρ' ∈ cubeBox T) (v : S) {y : Y}
    (hy : (LinkPoint.lift (C.frame.isModel_of_isStable (hΞ₁.mul (C.isStable_auxWallIdeal hS hU)) hf)
      (C.gaussExtOf w ρ' hρ')).centre = y) :
    pullbackIdealAt f (C.coordIdeal ⟨v, hS v.2⟩ ⊔ C.coordIdeal ⟨auxPartner S v, hU v v.2⟩) y =
      Ideal.span {Y.presheaf.germ ⊤ y trivial (f.appTop (C.coord
        (if ρ' (auxPartner S v) ≤ ρ' v then ⟨v, hS v.2⟩ else ⟨auxPartner S v, hU v v.2⟩)))} := by
  have hdvd := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun v : S =>
    C.coordIdeal ⟨v, hS v.2⟩ ⊔ C.coordIdeal ⟨auxPartner S v, hU v v.2⟩) (Finset.mem_univ v)) Ξ₁
  have hz := C.gaussExtOf_mem_cubeLink w ρ' hρ'
  have hn : ∀ x : T, C.coordNorm x (C.gaussExtOf w ρ' hρ') = Real.exp (ρ' x) := fun x =>
    C.coordNorm_gaussExt w _ _ x
  have hΞ := hΞ₁.mul (C.isStable_auxWallIdeal hS hU)
  split_ifs with h
  · exact C.pullbackIdealAt_coordIdeal_sup_eq_span hΞ hf hdvd hz
      (by rw [hn, hn]; exact Real.exp_le_exp.2 h) hy
  · rw [sup_comm] at hdvd ⊢
    exact C.pullbackIdealAt_coordIdeal_sup_eq_span hΞ hf hdvd hz
      (by rw [hn, hn]; exact Real.exp_le_exp.2 (not_le.1 h).le) hy

variable {w : A.Link} (hw : w.toBethPoint.IsValuative) {ρ' : Patching.Var → ℝ} (hρ' : ρ' ∈ cubeBox T)

/-- **The slice unit (item 7d.3).** If `ρ'_(u_v) = r₀_v` for every `v ∈ S` and `|g|_w e^(⟨n, r₀⟩) = 1`, then `ι(g) ∏_v t_(u_v)^(n_v)` has value `1` at the Gauss point `γ(w, ρ')`. -/
theorem functionFieldValuation_gaussExtOf_auxSlice (C : A.CubeFrame T)
    (hU : ∀ v ∈ S, auxPartner S v ∈ T) {r₀ : Patching.Var → ℝ}
    (hr : ∀ v ∈ S, ρ' (auxPartner S v) = r₀ v) (g : A.X.functionField) (n : S → ℤ)
    (hg : (w.toBethPoint.functionFieldValuation hw g : ℝ) * Real.exp (∑ v, (n v : ℝ) * r₀ v) = 1) :
    (C.gaussExtOf w ρ' hρ').toBethPoint.functionFieldValuation (C.isValuative_gaussExtOf hw ρ' hρ')
      (C.ι g * ∏ v : S, C.coordFn ⟨auxPartner S v, hU v v.2⟩ ^ n v) = 1 := by
  refine NNReal.coe_injective ?_
  rw [map_mul, map_prod, NNReal.coe_mul, NNReal.coe_prod, C.functionFieldValuation_gaussExtOf_ι hw hρ',
    NNReal.coe_one, ← hg, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [map_zpow₀, NNReal.coe_zpow, C.functionFieldValuation_gaussExtOf_coordFn hw hρ', ← hr v v.2,
    ← Real.rpow_intCast, ← Real.exp_mul, mul_comm]

include hw hρ' in
/-- `ι(g) ∏_v t_v^(n_v)` is the slice unit `ι(g) ∏_v t_(u_v)^(n_v)` times `∏_v (t_v / t_(u_v))^(n_v)`. -/
theorem ι_mul_prod_coordFn_eq_auxSlice (C : A.CubeFrame T) (hS : S ⊆ T)
    (hU : ∀ v ∈ S, auxPartner S v ∈ T) (g : A.X.functionField) (n : S → ℤ) :
    C.ι g * ∏ v : S, C.coordFn ⟨v, hS v.2⟩ ^ n v =
      (C.ι g * ∏ v : S, C.coordFn ⟨auxPartner S v, hU v v.2⟩ ^ n v) *
        ∏ v : S, (C.coordFn ⟨v, hS v.2⟩ / C.coordFn ⟨auxPartner S v, hU v v.2⟩) ^ n v := by
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun v _ => ?_)
  rw [← mul_zpow, mul_div_cancel₀ _ (C.coordFn_ne_zero hw hρ' _)]

end LinkFrame.CubeFrame

end Singularity
