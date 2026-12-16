/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.BoundarySection
import Singularity.Control.ChartEquiv
import Singularity.Control.CommonRefinement
import Singularity.Control.GaussLink
import Singularity.Frames.NonValuativePatching
import Singularity.Frames.WallDegree
import Singularity.Frames.WallModelChart
import Singularity.Frames.WallModelTransport
import Singularity.Frames.WallPoints
import Singularity.Frames.WallSliceControl
import Singularity.Frames.WallTranslationBoundary

/-!
# Homogeneous charts with a monomial of class one at the centres

This file proves item 8h of the class correction step DS.4c of the plan for Statement P(a) (item PC.5c.2 of issue #1432). Let `q : X_T ⟶ X_S` restrict a cube frame `A_T` to `A_S` with `T = S ∪ {v}`, let `Ξ` be a stable ideal of `A_T` that is good at a point `u` of the link of `A_T` graded in `t_v`, and assume (H2) and (H3) at the centres over `û` of the normalized blowups along `Ξ`, with exponent `N > 0` of `t_v`. Then at the centre of every point over `û` of every normalized blowup along `Ξ`, every wall model `D_y` has `H_y = e ℤ` for some `e ∣ N`, `e > 0`, and a homogeneous chart for `π_T` with a monomial whose degree is `1` mod `e` (`LinkFrame.CubeFrame.CentreHasHomChart`).

## The proof

The point over `û` is unique: raising to the power `1 + c(u)` sends the points over `û` to the points over `u`, which is a point of the link `L(X_T, π)`, and there the point over `u` is unique (`BethPoint.eq_of_liesOver_of_isNormalizedBlowup`). So goodness of `Ξ` at `u` makes every centre over `û` log regular for `π_T` (`LinkFrame.CubeFrame.isLogRegular_of_isGoodAt_of_liesOver`), and every wall model has a homogeneous chart (`IsWallModel.exists_homChart`). By (H2) and (H3) the slope `t^N β^M / α^M` is a homogeneous unit of degree `N` at one wall model with the generators of the wall quotient, and `H_y` is the same for all wall models of a stalk (`IsFracEquiv.unitDegrees_eq`), so `N ∈ H_y = e ℤ`. The coordinate `t_v` is the fraction `t` of degree `1`, and it is a boundary section for `π_T`, so `t = μ e^a` for a unit `μ` and a monomial `e^a` of the chart (Lemma 9.1.8, `LogChart.exists_eq_unit_mul_mono`). Then `1 - deg a ∈ H_y` (`WallQuotient.sub_mem_unitDegrees`), so `deg a ≡ 1` mod `e`.

## Main definitions

* `LinkFrame.CubeFrame.CentreHasHomChart`: the condition of item 8.5 of the plan at a point `u`.

## Main results

* `LinkFrame.CubeFrame.eq_of_liesOver_rescale`: at most one point of a normalized blowup along a stable ideal lies over `û`.
* `LinkFrame.CubeFrame.isLogRegular_of_isGoodAt_of_liesOver`: if a stable ideal is good at `u`, the centres over `û` of the normalized blowups along it are log regular for `π_T`.
* `LinkFrame.CubeFrame.Restricts.centreHasHomChart`: the condition `CentreHasHomChart` from goodness and (H2), (H3).
* `LinkFrame.CubeFrame.Restricts.restrictLink_gaussLink`, `LinkFrame.CubeFrame.Restricts.gaussLink_mem_cubeLink`: the Gauss point over `w` restricts to `w`, and it lies in the link set `L_T` when `w ∈ L_S` and `σ ≥ e^(-N_v)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory
open scoped LaurentPolynomial

universe u

namespace Singularity

namespace BethPoint

variable {X : Scheme.{u}}

/-- `(w^a)^b = w` when `a b = 1`. -/
theorem rpowPos_rpowPos_of_mul_eq_one (w : BethPoint X) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a * b = 1) : (w.rpowPos a ha).rpowPos b hb = w := by
  obtain ⟨c, s, h₁, h₂⟩ := w
  change BethPoint.mk c _ _ _ = BethPoint.mk c _ _ _
  congr 1
  ext g
  change (s g ^ a) ^ b = s g
  exact (Real.rpow_mul (apply_nonneg s g) a b).symm.trans (by rw [h, Real.rpow_one]; rfl)

/-- `(w^a)^b = w` when `a b = 1`, for `a ≤ 1`. -/
theorem rpow_rpowPos_of_mul_eq_one (w : BethPoint X) {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : 0 < b) (h : a * b = 1) : (w.rpow a ha ha1).rpowPos b hb = w := by
  obtain ⟨c, s, h₁, h₂⟩ := w
  change BethPoint.mk c _ _ _ = BethPoint.mk c _ _ _
  congr 1
  ext g
  change (s g ^ a) ^ b = s g
  exact (Real.rpow_mul (apply_nonneg s g) a b).symm.trans (by rw [h, Real.rpow_one]; rfl)

end BethPoint

namespace LinkFrame

namespace CubeFrame

open WallQuotient

variable {p : ℕ} {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}
  {C : A.CubeFrame T} {C₀ : A.CubeFrame S} {q : C.frame.X ⟶ C₀.frame.X}
  {κ : C₀.frame.X.functionField →+* C.frame.X.functionField}

/-- The condition of item 8.5 of the plan for DS.4c. At the centre of every point over `û` of every normalized blowup along `Ξ`, every wall model `D_y` has `H_y = e ℤ` with `e > 0` and `e ∣ N`, and a homogeneous chart for `π_T` with a monomial of class `1` mod `e`. -/
def CentreHasHomChart (κ : C₀.frame.X.functionField →+* C.frame.X.functionField) (v : T)
    (Ξ : C.frame.X.IdealSheafData) (u : C.frame.Link) (N : ℕ) : Prop :=
  ∀ ⦃Z : Scheme.{u}⦄ ⦃ρ : Z ⟶ C.frame.X⦄, IsNormalizedBlowup ρ Ξ →
    ∀ w' : BethPoint Z, w'.LiesOver ρ (C.rescale u) →
      ∀ (D : Subring C₀.frame.X.functionField[T;T⁻¹]) (y : Ideal D) [y.IsPrime]
        (e : Localization.AtPrime y ≃+* Z.presheaf.stalk w'.centre),
        IsWallModel κ v ρ w'.centre D y e →
        ∃ e₀ : ℕ, 0 < e₀ ∧ e₀ ∣ N ∧
          WallQuotient.unitDegrees D y = AddSubgroup.zmultiples (e₀ : ℤ) ∧
          ∃ Ch : WallQuotient.HomChart D y
              ((pullbackIdealAt ρ C.cubeBoundary w'.centre).comap e),
            ∃ a ∈ Ch.chart.monoid, ((Ch.deg a : ℤ) : ZMod e₀) = 1

/-- `û^(1 + c(u)) = u`. -/
theorem rescale_rpowPos (C : A.CubeFrame T) (u : C.frame.Link) :
    (C.rescale u).rpowPos (1 + C.shift u) (C.one_add_shift_pos u) = u.toBethPoint :=
  BethPoint.rpow_rpowPos_of_mul_eq_one _ _ _ _ (one_div_mul_cancel (C.one_add_shift_pos u).ne')

/-- **Uniqueness of the point over `û`.** On a normalized blowup along a stable ideal `Ξ` of `A_T`, at most one point lies over the rescaled point `û` of any point `u` of the link. The power `1 + c(u)` of a point over `û` lies over `u`, a point of `L(X_T, π)`, and the support of `Ξ` lies in the support of `π`. -/
theorem eq_of_liesOver_rescale (C : A.CubeFrame T) {Ξ : C.frame.X.IdealSheafData}
    (hΞ : C.frame.IsStable Ξ) {Z : Scheme.{u}} {ρ : Z ⟶ C.frame.X} (hρ : IsNormalizedBlowup ρ Ξ)
    {u : C.frame.Link} {v₁ v₂ : BethPoint Z} (h₁ : v₁.LiesOver ρ (C.rescale u))
    (h₂ : v₂.LiesOver ρ (C.rescale u)) : v₁ = v₂ := by
  have : LocallyOfFiniteType C.frame.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian C.frame.X := LocallyOfFiniteType.isLocallyNoetherian C.frame.toBase
  have hs := C.one_add_shift_pos u
  have hs' : 0 < 1 / (1 + C.shift u) := one_div_pos.2 hs
  have hmul : (1 + C.shift u) * (1 / (1 + C.shift u)) = 1 := mul_one_div_cancel hs.ne'
  have h₁' := h₁.rpowPos hs
  have h₂' := h₂.rpowPos hs
  rw [C.rescale_rpowPos u] at h₁' h₂'
  have h := BethPoint.eq_of_liesOver_of_isNormalizedBlowup C.frame.isIntegrallyClosed
    (π := C.frame.boundary) hΞ.2.1 hρ (w := u) h₁' h₂'
  calc v₁ = (v₁.rpowPos _ hs).rpowPos _ hs' :=
        (BethPoint.rpowPos_rpowPos_of_mul_eq_one v₁ hs hs' hmul).symm
    _ = (v₂.rpowPos _ hs).rpowPos _ hs' := by rw [h]
    _ = v₂ := BethPoint.rpowPos_rpowPos_of_mul_eq_one v₂ hs hs' hmul

/-- **Log regularity at the centres over `û`.** If a stable ideal `Ξ` of `A_T` is good at a point `u` of the link, then on every normalized blowup `ρ : Z ⟶ X_T` along `Ξ` the local ring at the centre of every point over `û` is log regular for `π_T`. Goodness gives one normalized blowup with a log regular centre over `û` (`isGoodAt_iff_isLogRegular`), it is isomorphic to `Z` over `X_T`, and the point over `û` is unique (`eq_of_liesOver_rescale`). -/
theorem isLogRegular_of_isGoodAt_of_liesOver [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p)
    (C : A.CubeFrame T) {Ξ : C.frame.X.IdealSheafData} (hΞ : C.frame.IsStable Ξ)
    {u : C.frame.Link} (hgood : C.IsGoodAt p Ξ u) {Z : Scheme.{u}} {ρ : Z ⟶ C.frame.X}
    (hρ : IsNormalizedBlowup ρ Ξ) {w' : BethPoint Z} (hw' : w'.LiesOver ρ (C.rescale u)) :
    IsLogRegular (Z.presheaf.stalk w'.centre) (pullbackIdealAt ρ C.cubeBoundary w'.centre) := by
  have : LocallyOfFiniteType C.frame.toBase := IsVariety.finiteType
  have : QuasiCompact C.frame.toBase := IsVariety.quasiCompact
  have : IsLocallyNoetherian C.frame.X := LocallyOfFiniteType.isLocallyNoetherian C.frame.toBase
  obtain ⟨Y, f, hf, w₂, hw₂, hlog⟩ := (isGoodAt_iff_isLogRegular k hk C.frame.toBase).1 hgood
  obtain ⟨e, he⟩ := hρ.exists_iso
    ((isNowhereDense_support_of_invertible C.frame.boundary_invertible).mono hΞ.2.1) hf
  have hv : (w'.comap e.hom).LiesOver f (C.rescale u) := by
    rw [← he] at hw'
    rw [hw'.eq_comap, BethPoint.comap_comp]
    exact BethPoint.liesOver_comap f _
  obtain rfl := C.eq_of_liesOver_rescale hΞ hf hw₂ hv
  obtain ⟨Ch⟩ := hlog
  let ψ := (asIso (e.hom.stalkMap w'.centre)).commRingCatIsoToRingEquiv
  exact ⟨Ch.mapEquiv ψ (by rw [← he, pullbackIdealAt_comp]; rfl)⟩

set_option maxHeartbeats 1600000 in
/-- **Homogeneous charts with a monomial of class one** (item 8h of DS.4c). Let `q : X_T ⟶ X_S` restrict `C` to `C₀` with `T = S ∪ {v}`, `Ξ` a stable ideal of `A_T` and `u` a point of the link of `A_T` graded in `t_v` at which `Ξ` is good. If (H2) and (H3) hold with `N > 0` at the centre of every point over `û` of every normalized blowup along `Ξ`, then `CentreHasHomChart κ v Ξ u N` holds. -/
theorem Restricts.centreHasHomChart [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p)
    (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    {v : T} (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S)
    {Ξ : C.frame.X.IdealSheafData} (hΞ : C.frame.IsStable Ξ) {u : C.frame.Link}
    (hu : C.IsCoordGraded C₀ q v u) (hgood : C.IsGoodAt p Ξ u)
    {a b : C₀.frame.X.IdealSheafData} {M N : ℕ} (hN : 0 < N)
    (hH : ∀ ⦃Z : Scheme.{u}⦄ ⦃ρ : Z ⟶ C.frame.X⦄, IsNormalizedBlowup ρ Ξ → ∀ z : BethPoint Z,
      z.LiesOver ρ (C.rescale u) → IsWallUnitAt q v ρ a (a ⊔ b) M N z.centre) :
    C.CentreHasHomChart κ v Ξ u N := by
  classical
  intro Z ρ hρ w' hw' D y _ e hW
  have : LocallyOfFiniteType C.frame.toBase := IsVariety.finiteType
  have : LocallyOfFiniteType C₀.frame.toBase := IsVariety.finiteType
  have : IsNoetherian C₀.frame.X := Reduction.isNoetherian_of_isVariety C₀.frame.toBase
  have hΞN : IsNowhereDense (Ξ.support : Set C.frame.X) :=
    (isNowhereDense_support_of_invertible C.frame.boundary_invertible).mono hΞ.2.1
  -- `N ∈ H_y`, from a wall model that contains the generators of the wall quotient.
  obtain ⟨K, hK⟩ := exists_forall_le_of_monotone (coeffIdeal_mono q (C.coord v) Ξ)
  obtain ⟨D', y', _, e', hW', ξ, i0, -, -, -, hW₀⟩ :=
    hq.exists_isWallModel hκ hv hT hΞ hK hρ hu w' hw'
  have hNu := natCast_mem_unitDegrees_of_principal hκ v w'.centre hW'.isGraded
    (C₀.frame.mem_stableOpen _) hW₀ e' hW'.map_germ (hH hρ w' hw')
  rw [← (hW.isFracEquiv hq hκ hv hT hΞN hρ hW').unitDegrees_eq hW.isGraded hW'.isGraded] at hNu
  obtain ⟨n, hn⟩ := AddSubgroup.exists_eq_zmultiples_natCast (unitDegrees D y)
  rw [hn] at hNu
  have hnN : n ∣ N := Int.natCast_dvd_natCast.1 (Int.mem_zmultiples_iff.1 hNu)
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 => hN.ne' (Nat.eq_zero_of_zero_dvd (h0 ▸ hnN))
  -- The homogeneous chart.
  obtain ⟨Ch⟩ := hW.exists_homChart hq hκ hv hT hρ
    (C.isLogRegular_of_isGoodAt_of_liesOver hk hΞ hgood hρ hw')
  refine ⟨n, hn0, hnN, hn, Ch, ?_⟩
  -- The coordinate `t_v` is the fraction `t` and a boundary section.
  have := hW.isNoetherianRing
  have : IsNoetherianRing (Localization.AtPrime y) :=
    IsLocalization.isNoetherianRing y.primeCompl _ hW.isNoetherianRing
  obtain ⟨h11, hg⟩ := hW.symm_stalkMap_eq_frac hq hκ hv hT
    (g := C.frame.X.presheaf.germ ⊤ (ρ w'.centre) trivial (C.coord v)) (c := 1) (d := 1) (by
      have : Nonempty (⊤ : C.frame.X.Opens) := ⟨⟨ρ w'.centre, trivial⟩⟩
      rw [laurentMap_C_mul_T, map_one, one_mul, zpow_one]
      exact Scheme.algebraMap_germ_eq_germToFunctionField _ _ _)
  have hp : ((p : ℕ) : Localization.AtPrime y) = 0 := by
    have h0 := congrArg e.symm (natCast_eq_zero_stalk (p := p) k (ρ ≫ C.frame.toBase) w'.centre)
    rwa [map_natCast, map_zero] at h0
  have hrad : (pullbackIdealAt ρ C.cubeBoundary w'.centre).comap e ≤
      (Ideal.span {frac D y 1 1}).radical := by
    refine (Ideal.comap_mono (C.pullbackIdealAt_cubeBoundary_le_radical_coord ρ w'.centre v)).trans
      (le_of_eq ?_)
    rw [Ideal.comap_radical, ← Ideal.map_symm, Ideal.map_span, Set.image_singleton]
    exact congrArg (fun g => (Ideal.span {g}).radical) hg
  obtain ⟨μ, t, ht⟩ := Ch.chart.exists_eq_unit_mul_mono hp hrad
  rw [Ch.mono_eq] at ht
  have hd := sub_mem_unitDegrees hW.isGraded h11 (Ch.isFrac_coef t) one_ne_zero ht
  have hd' : (1 : ℤ) - Ch.deg t ∈ AddSubgroup.zmultiples (n : ℤ) := by rw [← hn]; exact hd
  refine ⟨t, t.2, ?_⟩
  exact ((ZMod.intCast_eq_intCast_iff_dvd_sub (Ch.deg t) 1 n).2
    (Int.mem_zmultiples_iff.1 hd')).trans Int.cast_one

/-- The Gauss point over `w` restricts to `w`. -/
theorem Restricts.restrictLink_gaussLink (hq : C.Restricts C₀ q) (w : C₀.frame.Link) {σ : ℝ}
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) : restrictLink hq (hq.gaussLink w hσ₀ hσ₁) = w := by
  obtain ⟨w, hw⟩ := w
  have h := (hq.liesOver_gaussLink ⟨w, hw⟩ hσ₀ hσ₁).eq_comap
  change LinkPoint.mk _ _ = LinkPoint.mk _ _
  congr 1
  exact h.symm

/-- **The Gauss point lies in the link set.** If `w` lies in the link set `L_S` of `A_S` and `e^(-N_v) ≤ σ`, then the Gauss point of radius `σ` over `w` lies in the link set `L_T` of `A_T`, for `T = S ∪ {v}`: the coordinates of `S` have the same norms as at `w`, and `|t_v| = σ`. -/
theorem Restricts.gaussLink_mem_cubeLink (hq : C.Restricts C₀ q) {w : C₀.frame.Link}
    (hw : w ∈ C₀.cubeLink) {v : T} (hT : T = insert (v : Patching.Var) S) {σ : ℝ}
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hσ : Real.exp (-(v : Patching.Var).bound) ≤ σ) :
    hq.gaussLink w hσ₀ hσ₁ ∈ C.cubeLink := by
  intro v'
  by_cases hv' : (v' : Patching.Var) ∈ S
  · have h := hw ⟨v', hv'⟩
    rw [← hq.restrictLink_gaussLink w hσ₀ hσ₁, coordNorm_restrictLink hq _ ⟨v', hv'⟩ v'.2] at h
    exact h
  · have hvv : (v' : Patching.Var) = v := by
      have h : (v' : Patching.Var) ∈ insert (v : Patching.Var) S := hT ▸ v'.2
      exact (Finset.mem_insert.1 h).resolve_right hv'
    rw [hq.coordNorm_gaussLink w hv' hσ₀ hσ₁, hvv]
    exact hσ

end CubeFrame

end LinkFrame

end Singularity
