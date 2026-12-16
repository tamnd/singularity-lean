/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.WallClassZero

/-!
# Transport between wall models

This file belongs to the class correction step DS.4c of the plan for Statement P(a) (item PC.5c.2 of issue #1432). The condition (W0), `ClassZeroAt κ v Ξ u`, asks for a homogeneous chart at every wall model of a stalk. Here we show that one wall model is enough: two wall models of the same stalk carry the same homogeneous charts and the same group `H_y` of weights of homogeneous units.

Let `D, D'` be subrings of `F[T, T⁻¹]` with primes `y, y'` and let `φ : D_y ≅ D'_{y'}` preserve fractions: `φ(a / s) = a' / s'` only if `a s' = a' s` in `F[T, T⁻¹]` (`WallQuotient.IsFracEquiv`). If `D'` is graded, every fraction `κ t^d` of `D` with a homogeneous denominator outside `y` is such a fraction of `D'`, and `φ` sends it to the same fraction: write `φ(a / s) = a' / s'`, so `a' = κ t^d s'`, and take a homogeneous component `s'_n` of `s'` outside `y'`; then `κ t^d s'_n` is the component of degree `n + d` of `a'`, so it lies in `D'`. A homogeneous chart then moves along `φ` with the same weights and coefficients (`WallQuotient.HomChart.transport`).

Two wall models `(D, y, e)` and `(D', y', e')` of the stalk of a normalized blowup `ρ : Z ⟶ X_T` at `z` give such a `φ = e'⁻¹ ∘ e`. Write `w = e(a / s)` as a quotient `g / h` of germs of `X_T` at `ρ z` in the function field `K(Z) ≅ K_T`, and `e⁻¹(h) = b / r`. The compatibility of `e` with the Laurent map `Λ : T ↦ t_v` gives `Λ(a b) = g Λ(s r)` and `Λ b = h Λ r`, so `Λ a = w Λ s` in `K(Z)`, and the same for `e'`. Since `Λ` is injective, `a s' = a' s`.

The argument uses only that `D'` is graded and the compatibility of `e` with `Λ` on fractions, not that `D` is Noetherian, integrally closed or that `y` is homogeneous. These two properties make a fraction model (`IsFracModel`), for instance the graded chart rings of the construction of step (DS), which need not be integrally closed.

## Main definitions

* `Singularity.WallQuotient.IsFracEquiv`: an isomorphism of localizations that preserves fractions.
* `Singularity.WallQuotient.HomChart.transport`: a homogeneous chart moved along such an isomorphism.
* `Singularity.LinkFrame.CubeFrame.IsFracModel`: a graded subring with an isomorphism to a stalk that is compatible with the Laurent map on fractions.

## Main results

* `Singularity.WallQuotient.IsFracEquiv.unitDegrees_eq`: such an isomorphism preserves `H_y`.
* `Singularity.LinkFrame.CubeFrame.IsWallModel.toIsFracModel`: a wall model is a fraction model.
* `Singularity.LinkFrame.CubeFrame.IsFracModel.isFracEquiv`, `Singularity.LinkFrame.CubeFrame.IsWallModel.isFracEquiv`: two fraction models, or two wall models, of the same stalk give such an isomorphism.
* `Singularity.LinkFrame.CubeFrame.IsFracModel.exists_homChart_of_homChart`, `Singularity.LinkFrame.CubeFrame.IsWallModel.exists_homChart_of_homChart`: a homogeneous chart with weights in `H_y` at one fraction model gives one at every fraction model of the same stalk.
* `Singularity.LinkFrame.CubeFrame.classZeroAt_of_exists_fracModel`, `Singularity.LinkFrame.CubeFrame.classZeroAt_of_exists`: (W0) holds once every centre over `û` has one fraction model, or one wall model, with such a chart.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory
open scoped LaurentPolynomial
open LaurentPolynomial

universe u

namespace Singularity

namespace WallQuotient

variable {F : Type*} [Field F] {D : Subring F[T;T⁻¹]} {y : Ideal D} {D' : Subring F[T;T⁻¹]}
  {y' : Ideal D'} [y.IsPrime] [y'.IsPrime]

variable (D y D' y') in
/-- An isomorphism `φ : D_y ≅ D'_{y'}` preserves fractions: `φ(a / s) = a' / s'` only if `a s' = a' s` in `F[T, T⁻¹]`. -/
def IsFracEquiv (φ : Localization.AtPrime y ≃+* Localization.AtPrime y') : Prop :=
  ∀ (a : D) (s : y.primeCompl) (a' : D') (s' : y'.primeCompl),
    φ (IsLocalization.mk' _ a s) = IsLocalization.mk' _ a' s' →
      (a : F[T;T⁻¹]) * ((s' : D') : F[T;T⁻¹]) = (a' : F[T;T⁻¹]) * ((s : D) : F[T;T⁻¹])

variable {φ : Localization.AtPrime y ≃+* Localization.AtPrime y'}

/-- The inverse of an isomorphism that preserves fractions preserves fractions. -/
theorem IsFracEquiv.symm (h : IsFracEquiv D y D' y' φ) : IsFracEquiv D' y' D y φ.symm :=
  fun a' s' a s he => (h a s a' s' (by rw [← he, RingEquiv.apply_symm_apply])).symm

/-- An isomorphism that preserves fractions, into a graded `D'`, sends the fraction `κ t^d` of `D` to the fraction `κ t^d` of `D'`. -/
theorem IsFracEquiv.isFrac (h : IsFracEquiv D y D' y' φ) (hD' : IsGraded D') {κ : F} {d : ℤ}
    (hf : IsFrac D y κ d) : IsFrac D' y' κ d ∧ φ (frac D y κ d) = frac D' y' κ d := by
  obtain ⟨p, c, e, hpc, hpn⟩ := isFrac_iff_exists_fracRep.mp hf
  obtain ⟨⟨a', s'⟩, hx : IsLocalization.mk' (Localization.AtPrime y') a' s' = _⟩ :=
    IsLocalization.mk'_surjective y'.primeCompl
      (φ (IsLocalization.mk' (Localization.AtPrime y) p.1 p.2))
  have hrel := h p.1 p.2 a' s' hx.symm
  rw [hpn, hpc] at hrel
  have hne : (C c * T e : F[T;T⁻¹]) ≠ 0 := by
    intro h0
    refine p.2.2 ?_
    rw [show (p.2 : D) = 0 from Subtype.ext (by rw [hpc, h0]; rfl)]
    exact y.zero_mem
  have ha' : (a' : F[T;T⁻¹]) = C κ * T d * ((s' : D') : F[T;T⁻¹]) := by
    refine mul_right_cancel₀ hne ?_
    rw [← hrel]
    simp only [map_mul, T_add]
    ring
  obtain ⟨n, hσ, hny⟩ := exists_component_notMem hD' s'.2
  have hnum : C (((s' : D') : F[T;T⁻¹]).coeff n * κ) * T (n + d) ∈ D' := by
    have := hD' a' a'.2 (n + d)
    rwa [ha', coeff_C_mul_T_mul, add_sub_cancel_right, mul_comm κ] at this
  have hrep : FracRep D' y' κ d (⟨_, hnum⟩, ⟨⟨_, hσ⟩, hny⟩) := ⟨_, n, rfl, rfl⟩
  refine ⟨isFrac_iff_exists_fracRep.mpr ⟨_, hrep⟩, ?_⟩
  rw [frac_eq ⟨c, e, hpc, hpn⟩, ← hx, frac_eq hrep, IsLocalization.mk'_eq_iff_eq]
  congr 1
  refine Subtype.ext ?_
  show (C (((s' : D') : F[T;T⁻¹]).coeff n) * T n) * (a' : F[T;T⁻¹]) =
    ((s' : D') : F[T;T⁻¹]) * (C (((s' : D') : F[T;T⁻¹]).coeff n * κ) * T (n + d))
  rw [ha']
  simp only [map_mul, T_add]
  ring

/-- An isomorphism that preserves fractions between graded rings preserves the group `H_y` of weights of homogeneous units. -/
theorem IsFracEquiv.unitDegrees_le (h : IsFracEquiv D y D' y' φ) (hD' : IsGraded D') :
    unitDegrees D y ≤ unitDegrees D' y' := by
  rintro d ⟨κ, hκ, hf, hi⟩
  exact ⟨κ, hκ, (h.isFrac hD' hf).1, (h.isFrac hD' hi).1⟩

/-- An isomorphism that preserves fractions between graded rings identifies the groups `H_y` and `H_{y'}`. -/
theorem IsFracEquiv.unitDegrees_eq (h : IsFracEquiv D y D' y' φ) (hD : IsGraded D)
    (hD' : IsGraded D') : unitDegrees D y = unitDegrees D' y' :=
  le_antisymm (h.unitDegrees_le hD') (h.symm.unitDegrees_le hD)

/-- A homogeneous chart of `D_y` for `π`, moved along an isomorphism `φ : D_y ≅ D'_{y'}` that preserves fractions into a graded `D'`. The weights and the coefficients do not change. -/
noncomputable def HomChart.transport (h : IsFracEquiv D y D' y' φ) (hD' : IsGraded D')
    {π : Ideal (Localization.AtPrime y)} (Ch : HomChart D y π)
    {π' : Ideal (Localization.AtPrime y')} (hπ : π.map φ = π') : HomChart D' y' π' where
  chart := Ch.chart.mapEquiv φ hπ
  deg := Ch.deg
  coef := Ch.coef
  isFrac_coef a := (h.isFrac hD' (Ch.isFrac_coef a)).1
  mono_eq a := (congrArg φ (Ch.mono_eq a)).trans (h.isFrac hD' (Ch.isFrac_coef a)).2
  freeCoef := Ch.freeCoef
  dz := Ch.dz
  isFrac_free k := (h.isFrac hD' (Ch.isFrac_free k)).1
  param_eq k := (congrArg φ (Ch.param_eq k)).trans (h.isFrac hD' (Ch.isFrac_free k)).2

/-- The transported chart has the same weights of free parameters. -/
@[simp]
theorem HomChart.transport_dz (h : IsFracEquiv D y D' y' φ) (hD' : IsGraded D')
    {π : Ideal (Localization.AtPrime y)} (Ch : HomChart D y π)
    {π' : Ideal (Localization.AtPrime y')} (hπ : π.map φ = π') (k : Fin Ch.chart.dim) :
    (Ch.transport h hD' hπ).dz k = Ch.dz k :=
  rfl

end WallQuotient

namespace LinkFrame.CubeFrame

section FracModel

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}
  {C : A.CubeFrame T} {C₀ : A.CubeFrame S}

/-- A fraction model of the stalk of `Z` at `z`: `D` is a graded subring of `K_S[T, T⁻¹]`, `y` is a prime of `D` and `e : D_y ≅ 𝒪_{Z,z}` is compatible with the Laurent map `T ↦ t_v` on fractions: if `e(a / s)` is the image of a germ `g` of `X_T` at `ρ z`, then `Λ a = g Λ s`. A wall model is a fraction model (`IsWallModel.toIsFracModel`); a fraction model need not be Noetherian or integrally closed, and `y` need not be homogeneous. -/
structure IsFracModel (κ : C₀.frame.X.functionField →+* C.frame.X.functionField) (v : T)
    {Z : Scheme.{u}} (ρ : Z ⟶ C.frame.X) (z : Z) (D : Subring C₀.frame.X.functionField[T;T⁻¹])
    (y : Ideal D) [y.IsPrime] (e : Localization.AtPrime y ≃+* Z.presheaf.stalk z) : Prop where
  isGraded : WallQuotient.IsGraded D
  laurentMap_mk' : ∀ (a : D) (s : y.primeCompl) (g : C.frame.X.presheaf.stalk (ρ z)),
    e (IsLocalization.mk' _ a s) = ρ.stalkMap z g →
      laurentMap κ v a = algebraMap _ C.frame.X.functionField g * laurentMap κ v (s : D)

end FracModel

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}
  {C : A.CubeFrame T} {C₀ : A.CubeFrame S} {q : C.frame.X ⟶ C₀.frame.X}
  {κ : C₀.frame.X.functionField →+* C.frame.X.functionField} {v : T}
  {Ξ : C.frame.X.IdealSheafData} {Z : Scheme.{u}} {ρ : Z ⟶ C.frame.X} {z : Z}
  {D : Subring C₀.frame.X.functionField[T;T⁻¹]} {y : Ideal D}
  {D' : Subring C₀.frame.X.functionField[T;T⁻¹]} {y' : Ideal D'}
  [y.IsPrime] [y'.IsPrime] {e : Localization.AtPrime y ≃+* Z.presheaf.stalk z}
  {e' : Localization.AtPrime y' ≃+* Z.presheaf.stalk z}

/-- A wall model is a fraction model. -/
theorem IsWallModel.toIsFracModel (hW : IsWallModel κ v ρ z D y e) : IsFracModel κ v ρ z D y e :=
  ⟨hW.isGraded, hW.laurentMap_mk'⟩

/-- **Two fraction models of a stalk agree on fractions.** If `(D, y, e)` and `(D', y', e')` are fraction models of the stalk of a normalized blowup `ρ` along an ideal with nowhere dense support, then `e'⁻¹ ∘ e : D_y ≅ D'_{y'}` preserves fractions: both send `a / s` to `Λ a / Λ s` in the function field of `Z`, where `Λ` is the Laurent map `T ↦ t_v`. -/
theorem IsFracModel.isFracEquiv (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S)
    (hΞ : IsNowhereDense (Ξ.support : Set C.frame.X)) (hρ : IsNormalizedBlowup ρ Ξ)
    (hW : IsFracModel κ v ρ z D y e) (hW' : IsFracModel κ v ρ z D' y' e') :
    WallQuotient.IsFracEquiv D y D' y' (e.trans e'.symm) := by
  classical
  have : LocallyOfFiniteType C.frame.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian C.frame.X := LocallyOfFiniteType.isLocallyNoetherian C.frame.toBase
  have hX := C.frame.isIntegrallyClosed
  have : IsIntegral Z := hρ.isIntegral hX hΞ
  let ε := hρ.functionFieldEquiv hX hΞ
  have hL := hq.injective_laurentMap hκ hv hT
  -- A wall model sends `a / s` to `Λ a / Λ s`.
  have key : ∀ {D : Subring C₀.frame.X.functionField[T;T⁻¹]} {y : Ideal D} [y.IsPrime]
      {e : Localization.AtPrime y ≃+* Z.presheaf.stalk z}, IsFracModel κ v ρ z D y e →
      ∀ (a : D) (s : y.primeCompl),
        algebraMap (Z.presheaf.stalk z) Z.functionField (e (IsLocalization.mk' _ a s)) *
          ε (laurentMap κ v (s : D)) = ε (laurentMap κ v a) := by
    intro D y _ e hW a s
    set w := e (IsLocalization.mk' (Localization.AtPrime y) a s)
    obtain ⟨g, h, hh, hgh⟩ := IsFractionRing.div_surjective
      (A := C.frame.X.presheaf.stalk (ρ z)) (ε.symm (algebraMap _ Z.functionField w))
    have hh0 : algebraMap _ C.frame.X.functionField h ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hh
    have hε (f : C.frame.X.presheaf.stalk (ρ z)) : ε (algebraMap _ _ f) =
        algebraMap (Z.presheaf.stalk z) Z.functionField ((ρ.stalkMap z).hom f) :=
      hρ.functionFieldEquiv_algebraMap hX hΞ z f
    have hwh : w * ρ.stalkMap z h = ρ.stalkMap z g := by
      refine IsFractionRing.injective (Z.presheaf.stalk z) Z.functionField ?_
      rw [map_mul, ← hε, ← hε, ← ε.apply_symm_apply (algebraMap _ Z.functionField w), ← hgh,
        ← map_mul, div_mul_cancel₀ _ hh0]
    obtain ⟨⟨b, r⟩, hbr : IsLocalization.mk' (Localization.AtPrime y) b r = _⟩ :=
      IsLocalization.mk'_surjective y.primeCompl (e.symm (ρ.stalkMap z h))
    have hbr' : e (IsLocalization.mk' (Localization.AtPrime y) b r) = ρ.stalkMap z h := by
      rw [hbr, RingEquiv.apply_symm_apply]
    have hab : e (IsLocalization.mk' (Localization.AtPrime y) (a * b) (s * r)) =
        ρ.stalkMap z g := by
      rw [IsLocalization.mk'_mul, map_mul, hbr', hwh]
    have e1 := hW.laurentMap_mk' (a * b) (s * r) g hab
    have e2 := hW.laurentMap_mk' b r h hbr'
    have hr0 : ε (laurentMap κ v (r : D)) ≠ 0 := by
      rw [map_ne_zero_iff _ ε.injective, map_ne_zero_iff _ hL]
      intro h0
      refine r.2 ?_
      rw [show (r : D) = 0 from Subtype.ext h0]
      exact y.zero_mem
    have hH : ε (algebraMap _ C.frame.X.functionField h) ≠ 0 :=
      (map_ne_zero_iff _ ε.injective).2 hh0
    have e1' := congrArg ε e1
    have e2' := congrArg ε e2
    simp only [Subring.coe_mul, Submonoid.coe_mul, map_mul] at e1' e2'
    have e3 : algebraMap (Z.presheaf.stalk z) Z.functionField w *
        ε (algebraMap _ C.frame.X.functionField h) = ε (algebraMap _ C.frame.X.functionField g) := by
      rw [hε, hε, ← map_mul, hwh]
    refine mul_right_cancel₀ (mul_ne_zero hH hr0) ?_
    linear_combination (ε (laurentMap κ v (s : D)) * ε (laurentMap κ v (r : D))) * e3 - e1' +
      ε (laurentMap κ v a) * e2'
  intro a s a' s' he
  have he' : e (IsLocalization.mk' _ a s) = e' (IsLocalization.mk' _ a' s') := by
    rw [← he]
    simp
  have k1 := key hW a s
  have k2 := key hW' a' s'
  rw [he'] at k1
  apply hL
  apply ε.injective
  simp only [map_mul]
  linear_combination ε (laurentMap κ v (s : D)) * k2 - ε (laurentMap κ v (s' : D')) * k1

/-- **Two wall models of a stalk agree on fractions.** If `(D, y, e)` and `(D', y', e')` are wall models of the stalk of a normalized blowup `ρ` along an ideal with nowhere dense support, then `e'⁻¹ ∘ e : D_y ≅ D'_{y'}` preserves fractions (`IsFracModel.isFracEquiv`). -/
theorem IsWallModel.isFracEquiv (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S)
    (hΞ : IsNowhereDense (Ξ.support : Set C.frame.X)) (hρ : IsNormalizedBlowup ρ Ξ)
    (hW : IsWallModel κ v ρ z D y e) (hW' : IsWallModel κ v ρ z D' y' e') :
    WallQuotient.IsFracEquiv D y D' y' (e.trans e'.symm) :=
  hW.toIsFracModel.isFracEquiv hq hκ hv hT hΞ hρ hW'.toIsFracModel

/-- **One fraction model is enough.** If a fraction model `(D, y, e)` of the stalk at `z` has a homogeneous chart for `π` with weights in `H_y`, then so does every fraction model `(D', y', e')` of the same stalk. -/
theorem IsFracModel.exists_homChart_of_homChart (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S)
    (hΞ : IsNowhereDense (Ξ.support : Set C.frame.X)) (hρ : IsNormalizedBlowup ρ Ξ)
    (hW : IsFracModel κ v ρ z D y e) (hW' : IsFracModel κ v ρ z D' y' e')
    {P : Ideal (Z.presheaf.stalk z)} (Ch : WallQuotient.HomChart D y (P.comap e))
    (hCh : ∀ i, Ch.dz i ∈ WallQuotient.unitDegrees D y) :
    ∃ Ch' : WallQuotient.HomChart D' y' (P.comap e'),
      ∀ i, Ch'.dz i ∈ WallQuotient.unitDegrees D' y' := by
  have h := hW.isFracEquiv hq hκ hv hT hΞ hρ hW'
  have hπ : (P.comap e).map (e.trans e'.symm) = P.comap e' := by
    ext x
    simp only [Ideal.mem_map_of_equiv, Ideal.mem_comap, RingEquiv.trans_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hx
      exact ⟨e.symm (e' x), by simpa using hx, by simp⟩
  refine ⟨Ch.transport h hW'.isGraded hπ, fun i => ?_⟩
  rw [← h.unitDegrees_eq hW.isGraded hW'.isGraded]
  exact hCh i

/-- **One wall model is enough.** If a wall model `(D, y, e)` of the stalk at `z` has a homogeneous chart for `π` with weights in `H_y`, then so does every wall model `(D', y', e')` of the same stalk. -/
theorem IsWallModel.exists_homChart_of_homChart (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S)
    (hΞ : IsNowhereDense (Ξ.support : Set C.frame.X)) (hρ : IsNormalizedBlowup ρ Ξ)
    (hW : IsWallModel κ v ρ z D y e) (hW' : IsWallModel κ v ρ z D' y' e')
    {P : Ideal (Z.presheaf.stalk z)} (Ch : WallQuotient.HomChart D y (P.comap e))
    (hCh : ∀ i, Ch.dz i ∈ WallQuotient.unitDegrees D y) :
    ∃ Ch' : WallQuotient.HomChart D' y' (P.comap e'),
      ∀ i, Ch'.dz i ∈ WallQuotient.unitDegrees D' y' :=
  hW.toIsFracModel.exists_homChart_of_homChart hq hκ hv hT hΞ hρ hW'.toIsFracModel Ch hCh

/-- **(W0) from one fraction model.** If at the centre of every point over `û` of every normalized blowup along `Ξ` some fraction model has a homogeneous chart for `π_T` with weights in `H_y`, then `ClassZeroAt κ v Ξ u` holds. -/
theorem classZeroAt_of_exists_fracModel (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S)
    (hΞ : IsNowhereDense (Ξ.support : Set C.frame.X)) {u : C.frame.Link}
    (h : ∀ ⦃Z : Scheme.{u}⦄ ⦃ρ : Z ⟶ C.frame.X⦄, IsNormalizedBlowup ρ Ξ →
      ∀ w' : BethPoint Z, w'.LiesOver ρ (C.rescale u) →
        ∃ (D : Subring C₀.frame.X.functionField[T;T⁻¹]) (y : Ideal D) (_ : y.IsPrime)
          (e : Localization.AtPrime y ≃+* Z.presheaf.stalk w'.centre),
          IsFracModel κ v ρ w'.centre D y e ∧
          ∃ Ch : WallQuotient.HomChart D y ((pullbackIdealAt ρ C.cubeBoundary w'.centre).comap e),
            ∀ i, Ch.dz i ∈ WallQuotient.unitDegrees D y) :
    C.ClassZeroAt κ v Ξ u := by
  intro Z ρ hρ w' hw' D' y' _ e' hW'
  obtain ⟨D, y, _, e, hW, Ch, hCh⟩ := h hρ w' hw'
  exact hW.exists_homChart_of_homChart hq hκ hv hT hΞ hρ hW'.toIsFracModel Ch hCh

/-- **(W0) from one wall model.** If at the centre of every point over `û` of every normalized blowup along `Ξ` some wall model has a homogeneous chart for `π_T` with weights in `H_y`, then `ClassZeroAt κ v Ξ u` holds. -/
theorem classZeroAt_of_exists (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S)
    (hΞ : IsNowhereDense (Ξ.support : Set C.frame.X)) {u : C.frame.Link}
    (h : ∀ ⦃Z : Scheme.{u}⦄ ⦃ρ : Z ⟶ C.frame.X⦄, IsNormalizedBlowup ρ Ξ →
      ∀ w' : BethPoint Z, w'.LiesOver ρ (C.rescale u) →
        ∃ (D : Subring C₀.frame.X.functionField[T;T⁻¹]) (y : Ideal D) (_ : y.IsPrime)
          (e : Localization.AtPrime y ≃+* Z.presheaf.stalk w'.centre),
          IsWallModel κ v ρ w'.centre D y e ∧
          ∃ Ch : WallQuotient.HomChart D y ((pullbackIdealAt ρ C.cubeBoundary w'.centre).comap e),
            ∀ i, Ch.dz i ∈ WallQuotient.unitDegrees D y) :
    C.ClassZeroAt κ v Ξ u := by
  refine classZeroAt_of_exists_fracModel hq hκ hv hT hΞ fun Z ρ hρ w' hw' => ?_
  obtain ⟨D, y, _, e, hW, hCh⟩ := h hρ w' hw'
  exact ⟨D, y, inferInstance, e, hW.toIsFracModel, hCh⟩

end LinkFrame.CubeFrame

end Singularity
