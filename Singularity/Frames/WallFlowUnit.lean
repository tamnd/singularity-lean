/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.WallModelTransport
import Singularity.Frames.WallTranslationModel

/-!
# Flow units and the induction step on wall models

This file proves Lemma B of the class correction step DS.4c of the plan for Statement P(a) (item PC.5c.2 of issue #1432). Let `q : X_T ⟶ X_S` restrict the cube frame `C` on `T = S ∪ {v}` to `C₀` on `S`, let `κ : K_S → K_T` be the map of function fields, `Λ` the Laurent map `T ↦ t_v`, and let `(D, y, e)` be a wall model of the stalk of `Z` at `z` over `ρ : Z ⟶ X_T`. These lemmas serve the uniform class ideal route of DS.4c: B1 rules out unit values of the rescaled flow coefficients `F_m`, and B2 holds for any map of wall models, in particular for blowups along the product of class ideals.

**Flow units** (`LinkFrame.CubeFrame.IsWallModel.mem_unitDegrees_of_isUnit`). Let `θ_j` be a flow of `A_T` that preserves the grading: it acts on `K_S` through a flow `θ_i` of `A_S` and fixes `t_v`. Let `θ^Z` extend `θ_j` along a map `ι : K_T → K(Z)` compatible with the stalks, and let `g` generate the boundary of `A_T` at `ρ z`. If `κ t^d` is a fraction of `D` with a homogeneous denominator, and the rescaled coefficient `F = g^(N m) θ^Z_m(e(κ t^d))` is a unit of `𝒪_{Z,z}`, then `d` lies in the group `H_y` of weights of homogeneous units. Only grading preserving flows are covered. The translation of `t_v` is handled by the automatic bound on the link, as in the split of Lemma C.

The proof: the generator `g` and the image `g₀` of a generator `a₀` of the boundary of `A_S` generate the same ideal (`Restricts.stalkIdeal_boundary`), so changing `g` to `g₀` changes `F` by a unit. The flow sends `κ c t_v^d` to `κ θ_i(c) t_v^d`, so the image of `F` in `K(Z)` becomes `ι Λ(c' T^d)` with `c' = a₀^(N m) θ_{i,m}(c)`. By `WallQuotient.isFrac_of_map_eq`, `e⁻¹(F)` is the fraction `c' T^d` and its inverse is the fraction `c'⁻¹ T^(-d)`.

**The induction step** (`LinkFrame.CubeFrame.IsWallModel.isFrac_of_comp`). Let `σ : Z' ⟶ Z`, let `(D, y, e)` be a wall model at `σ z'` over `ρ` and `(D', y', e')` a wall model at `z'` over `σ ≫ ρ`. Every fraction `κ t^d` of `D` with a homogeneous denominator is such a fraction of `D'`, and the stalk map of `σ` sends it to the same fraction. Write `Λ(κ t^d) = f / h` with germs `f, h` at `ρ σ z'`. Then `e(κ t^d) ρ(h) = ρ(f)`, applying `σ` gives the same identity at `z'`, so the image of `σ(e(κ t^d))` in `K(Z')` is `ι' Λ(κ t^d)`, and `WallQuotient.isFrac_of_map_eq` applies to `D'`. Hence `H_y ⊆ H_{y'}` (`LinkFrame.CubeFrame.IsWallModel.unitDegrees_le_of_comp`): the group of weights of homogeneous units does not shrink at a point over `z`.

## Main results

* `Singularity.map_zpow_of_eq_C`: a ring map `φ : K → K⟦X⟧` that fixes `t` fixes every integer power of `t`.
* `Singularity.LinkFrame.CubeFrame.IsWallModel.mem_unitDegrees_of_isUnit`: a rescaled flow coefficient that is a unit has its degree in `H_y`.
* `Singularity.LinkFrame.CubeFrame.IsWallModel.isFrac_of_comp`: fractions move along a map of wall models.
* `Singularity.LinkFrame.CubeFrame.IsWallModel.unitDegrees_le_of_comp`: `H_y ⊆ H_{y'}`.
* `Singularity.LinkFrame.CubeFrame.IsWallModel.unitDegrees_le_of_isNormalizedBlowup`: the same for normalized blowups along ideals with nowhere dense support.
-/

open AlgebraicGeometry CategoryTheory
open scoped LaurentPolynomial

universe u

namespace Singularity

section Fixed

variable {K : Type*} [Field K]

/-- A ring map `φ : K → K⟦X⟧` with `φ(t) = t` for some `t ≠ 0` fixes every integer power of `t`. -/
theorem map_zpow_of_eq_C (φ : K →+* PowerSeries K) {t : K} (ht : t ≠ 0)
    (hφ : φ t = PowerSeries.C t) (n : ℤ) : φ (t ^ n) = PowerSeries.C (t ^ n) := by
  have hnat (m : ℕ) : φ (t ^ m) = PowerSeries.C (t ^ m) := by rw [map_pow, hφ, map_pow]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast, hnat]
  · have hm : t ^ m ≠ 0 := pow_ne_zero m ht
    rw [zpow_neg, zpow_natCast]
    calc φ (t ^ m)⁻¹ = φ (t ^ m)⁻¹ * (PowerSeries.C (t ^ m) * PowerSeries.C (t ^ m)⁻¹) := by
          rw [← map_mul, mul_inv_cancel₀ hm, map_one, mul_one]
      _ = PowerSeries.C (t ^ m)⁻¹ := by
          rw [← mul_assoc, ← hnat, ← map_mul, inv_mul_cancel₀ hm, map_one, one_mul]

end Fixed

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}
  {C : A.CubeFrame T} {C₀ : A.CubeFrame S} {q : C.frame.X ⟶ C₀.frame.X}
  {κ : C₀.frame.X.functionField →+* C.frame.X.functionField} {v : T}
  {D : Subring C₀.frame.X.functionField[T;T⁻¹]} {y : Ideal D} [y.IsPrime]
  {D' : Subring C₀.frame.X.functionField[T;T⁻¹]} {y' : Ideal D'} [y'.IsPrime]

/-- **Flow units** (DS.4c, Lemma B1). Let `(D, y, e)` be a wall model of the stalk of `Z` at `z`, and let `θ_j` be a flow of `A_T` that preserves the grading: `θ_j(κ x) = κ θ_i(x)` for a flow `θ_i` of `A_S`, and `θ_j(t_v) = t_v`. Let `θ^Z` extend `θ_j` along `ι : K_T → K(Z)`, compatible with the stalk map of `ρ` at `z`, and let `g` generate the boundary of `A_T` at `ρ z`. If `κ t^d` is a fraction of `D` with a homogeneous denominator and `F = g^(N m) θ^Z_m(e(κ t^d))` is a unit of `𝒪_{Z,z}`, then `d ∈ H_y`.

Only grading preserving flows are covered. The translation of `t_v` is handled by the automatic bound on the link, as in the split of Lemma C. -/
theorem IsWallModel.mem_unitDegrees_of_isUnit (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S)
    {Z : Scheme.{u}} [IsIntegral Z] {ρ : Z ⟶ C.frame.X} {z : Z}
    {e : Localization.AtPrime y ≃+* Z.presheaf.stalk z} (hW : IsWallModel κ v ρ z D y e)
    {i : Fin C₀.frame.chainLength} {j : Fin C.frame.chainLength}
    (hj : ∀ x, C.frame.flow j (κ x) = PowerSeries.map κ (C₀.frame.flow i x))
    (hjv : C.frame.flow j
        (C.frame.X.presheaf.germ ⊤ (genericPoint C.frame.X) trivial (C.coord v)) =
      PowerSeries.C (C.frame.X.presheaf.germ ⊤ (genericPoint C.frame.X) trivial (C.coord v)))
    (ι : C.frame.X.functionField →+* Z.functionField)
    (hι : ∀ f, ι (algebraMap (C.frame.X.presheaf.stalk (ρ z)) _ f) =
      algebraMap _ Z.functionField ((ρ.stalkMap z).hom f))
    (θ : Z.functionField →+* PowerSeries Z.functionField)
    (hθ : ∀ x, θ (ι x) = PowerSeries.map ι (C.frame.flow j x))
    {g : C.frame.X.presheaf.stalk (ρ z)}
    (hg : stalkIdeal C.frame.boundary (ρ z) = Ideal.span {g})
    {c : C₀.frame.X.functionField} {d : ℤ} (hc : WallQuotient.IsFrac D y c d) {N m : ℕ}
    {F : Z.presheaf.stalk z}
    (hF : algebraMap _ Z.functionField F =
      algebraMap _ Z.functionField ((ρ.stalkMap z).hom g) ^ (N * m) *
        PowerSeries.coeff m
          (θ (algebraMap _ Z.functionField (e (WallQuotient.frac D y c d)))))
    (hu : IsUnit F) : d ∈ WallQuotient.unitDegrees D y := by
  set t : C.frame.X.functionField :=
    C.frame.X.presheaf.germ ⊤ (genericPoint C.frame.X) trivial (C.coord v)
  have ht : t ≠ 0 := coordGerm_ne_zero C v
  set Ψ : Localization.AtPrime y →+* Z.functionField :=
    (algebraMap _ Z.functionField).comp e.toRingHom
  set Λ : C₀.frame.X.functionField[T;T⁻¹] →+* Z.functionField := ι.comp (laurentMap κ v)
  have hΛ : Function.Injective Λ := ι.injective.comp (hq.injective_laurentMap hκ hv hT)
  have hΨ (d : D) : Ψ (algebraMap D _ d) = Λ d :=
    algebraMap_wallModel hq hκ hv hT ρ z ι hι e hW.laurentMap_mk' d
  -- Replace `g` by the image `g₀` of a generator `a₀` of the boundary of `A_S`.
  obtain ⟨a₀, -, ha₀⟩ := C₀.frame.boundary_invertible (q (ρ z))
  set g₀ := (q.stalkMap (ρ z)).hom a₀
  have hg₀ : algebraMap _ C.frame.X.functionField g₀ = κ (algebraMap _ _ a₀) :=
    (DFunLike.congr_fun (hκ (ρ z)) a₀).symm
  have hspan : Ideal.span {g} = Ideal.span {g₀} := by
    rw [← hg, hq.stalkIdeal_boundary, pullbackIdealAt, ha₀, Ideal.map_span,
      Set.image_singleton]
  obtain ⟨w, hw⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  set U : (Z.presheaf.stalk z)ˣ := Units.map (ρ.stalkMap z).hom.toMonoidHom w
  have hU : (ρ.stalkMap z).hom g * (U : Z.presheaf.stalk z) = (ρ.stalkMap z).hom g₀ := by
    rw [← hw, map_mul]
    rfl
  -- The image of `F U^(N m)` in `K(Z)` is `Λ(c' T^d)`.
  set c' : C₀.frame.X.functionField :=
    algebraMap _ _ a₀ ^ (N * m) * PowerSeries.coeff m (C₀.frame.flow i c)
  set F₀ : Z.presheaf.stalk z := F * (U : Z.presheaf.stalk z) ^ (N * m)
  have hF₀ : Ψ (e.symm F₀) = Λ (LaurentPolynomial.C c' * LaurentPolynomial.T d) := by
    have h1 : algebraMap _ Z.functionField (e (WallQuotient.frac D y c d)) =
        ι (κ c * t ^ d) := by
      exact (WallQuotient.map_frac hΨ hΛ hc).trans (congrArg ι (laurentMap_C_mul_T κ v c d))
    have h2 : PowerSeries.coeff m (θ (ι (κ c * t ^ d))) =
        ι (κ (PowerSeries.coeff m (C₀.frame.flow i c)) * t ^ d) := by
      rw [hθ, map_mul, hj, map_zpow_of_eq_C _ ht hjv, PowerSeries.coeff_map,
        PowerSeries.coeff_mul_C, PowerSeries.coeff_map]
    have h3 : algebraMap _ Z.functionField ((ρ.stalkMap z).hom g₀) = ι (κ (algebraMap _ _ a₀)) := by
      rw [← hι, hg₀]
    change algebraMap _ Z.functionField (e (e.symm F₀)) = _
    rw [RingEquiv.apply_symm_apply, map_mul, hF, h1, h2, map_pow, mul_right_comm, ← mul_pow,
      ← map_mul, hU, h3, RingHom.comp_apply, laurentMap_C_mul_T]
    simp only [c', map_mul, map_pow]
    ring
  have hF₀u : IsUnit F₀ := hu.mul (U.isUnit.pow _)
  obtain ⟨hfr, -⟩ := WallQuotient.isFrac_of_map_eq hW.isGraded hΨ hΛ hF₀
  -- The inverse of `e⁻¹(F₀)` is the fraction `c'⁻¹ T^(-d)`.
  have hxu : IsUnit (e.symm F₀) := hF₀u.map e.symm
  have hinv : Ψ (e.symm F₀) * Ψ (↑hxu.unit⁻¹) = 1 := by
    rw [← map_mul, IsUnit.mul_val_inv, map_one]
  have hc'0 : c' ≠ 0 := by
    rintro h0
    rw [hF₀, h0, map_zero, zero_mul, map_zero, zero_mul] at hinv
    exact zero_ne_one hinv
  have hF₀' : Ψ (↑hxu.unit⁻¹) =
      Λ (LaurentPolynomial.C c'⁻¹ * LaurentPolynomial.T (-d)) := by
    rw [eq_inv_of_mul_eq_one_right hinv, hF₀]
    change (ι (laurentMap κ v _))⁻¹ = ι (laurentMap κ v _)
    rw [laurentMap_C_mul_T, laurentMap_C_mul_T, ← map_inv₀, map_inv₀ κ, zpow_neg, mul_inv]
  obtain ⟨hfr', -⟩ := WallQuotient.isFrac_of_map_eq hW.isGraded hΨ hΛ hF₀'
  exact ⟨c', hc'0, hfr, hfr'⟩

/-- **The induction step** (DS.4c, Lemma B2). Let `σ : Z' ⟶ Z` and `ρ : Z ⟶ X_T`, let `(D, y, e)` be a wall model of the stalk of `Z` at `σ z'` over `ρ`, and `(D', y', e')` a wall model of the stalk of `Z'` at `z'` over `σ ≫ ρ`. Let `ι : K_T → K(Z)` and `ι' : K_T → K(Z')` be compatible with the stalk maps of `ρ` at `σ z'` and of `σ ≫ ρ` at `z'`. If `κ t^d` is a fraction of `D` with a homogeneous denominator outside `y`, then it is such a fraction of `D'`, and the stalk map of `σ` sends the one to the other. -/
theorem IsWallModel.isFrac_of_comp (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S)
    {Z Z' : Scheme.{u}} [IsIntegral Z] [IsIntegral Z'] {ρ : Z ⟶ C.frame.X} (σ : Z' ⟶ Z)
    (z' : Z') {e : Localization.AtPrime y ≃+* Z.presheaf.stalk (σ z')}
    {e' : Localization.AtPrime y' ≃+* Z'.presheaf.stalk z'}
    (hW : IsWallModel κ v ρ (σ z') D y e) (hW' : IsWallModel κ v (σ ≫ ρ) z' D' y' e')
    (ι : C.frame.X.functionField →+* Z.functionField)
    (hι : ∀ f, ι (algebraMap (C.frame.X.presheaf.stalk (ρ (σ z'))) _ f) =
      algebraMap _ Z.functionField ((ρ.stalkMap (σ z')).hom f))
    (ι' : C.frame.X.functionField →+* Z'.functionField)
    (hι' : ∀ f, ι' (algebraMap (C.frame.X.presheaf.stalk ((σ ≫ ρ) z')) _ f) =
      algebraMap _ Z'.functionField (((σ ≫ ρ).stalkMap z').hom f))
    {c : C₀.frame.X.functionField} {d : ℤ} (hc : WallQuotient.IsFrac D y c d) :
    WallQuotient.IsFrac D' y' c d ∧
      (σ.stalkMap z').hom (e (WallQuotient.frac D y c d)) = e' (WallQuotient.frac D' y' c d) := by
  set L := laurentMap κ v
  have hL : Function.Injective L := hq.injective_laurentMap hκ hv hT
  set Ψ : Localization.AtPrime y →+* Z.functionField :=
    (algebraMap _ Z.functionField).comp e.toRingHom
  set Ψ' : Localization.AtPrime y' →+* Z'.functionField :=
    (algebraMap _ Z'.functionField).comp e'.toRingHom
  have hΛ : Function.Injective (ι.comp L) := ι.injective.comp hL
  have hΛ' : Function.Injective (ι'.comp L) := ι'.injective.comp hL
  have hΨ (d : D) : Ψ (algebraMap D _ d) = ι.comp L d :=
    algebraMap_wallModel hq hκ hv hT ρ (σ z') ι hι e hW.laurentMap_mk' d
  have hΨ' (d : D') : Ψ' (algebraMap D' _ d) = ι'.comp L d :=
    algebraMap_wallModel hq hκ hv hT (σ ≫ ρ) z' ι' hι' e' hW'.laurentMap_mk' d
  set a := LaurentPolynomial.C c * LaurentPolynomial.T d
  set w := e (WallQuotient.frac D y c d)
  have hw : algebraMap _ Z.functionField w = ι (L a) := WallQuotient.map_frac hΨ hΛ hc
  -- Write `Λ(c T^d) = f / h` with germs at `ρ σ z'`.
  obtain ⟨f, h, hh, hfh⟩ := IsFractionRing.div_surjective
    (A := C.frame.X.presheaf.stalk (ρ (σ z'))) (L a)
  have hh0 : algebraMap _ C.frame.X.functionField h ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hh
  have hwh : w * (ρ.stalkMap (σ z')).hom h = (ρ.stalkMap (σ z')).hom f := by
    refine IsFractionRing.injective (Z.presheaf.stalk (σ z')) Z.functionField ?_
    rw [map_mul, ← hι, ← hι, hw, ← map_mul, ← hfh, div_mul_cancel₀ _ hh0]
  -- Apply the stalk map of `σ`.
  set x := (σ.stalkMap z').hom w
  have hcomp (r : C.frame.X.presheaf.stalk (ρ (σ z'))) :
      ((σ ≫ ρ).stalkMap z').hom r = (σ.stalkMap z').hom ((ρ.stalkMap (σ z')).hom r) :=
    congrArg (fun φ => φ.hom r) (Scheme.Hom.stalkMap_comp σ ρ z')
  have hxh : x * ((σ ≫ ρ).stalkMap z').hom h = ((σ ≫ ρ).stalkMap z').hom f := by
    rw [hcomp, hcomp, ← map_mul, hwh]
  have hx : algebraMap _ Z'.functionField x = ι' (L a) := by
    have h1 : algebraMap _ Z'.functionField x *
        ι' (algebraMap (C.frame.X.presheaf.stalk ((σ ≫ ρ) z')) _ h) =
        ι' (algebraMap (C.frame.X.presheaf.stalk ((σ ≫ ρ) z')) _ f) := by
      rw [hι' h, hι' f, ← map_mul]
      exact congrArg (algebraMap _ Z'.functionField) hxh
    have h1' : algebraMap _ Z'.functionField x *
        ι' (algebraMap (C.frame.X.presheaf.stalk (ρ (σ z'))) _ h) =
        ι' (algebraMap (C.frame.X.presheaf.stalk (ρ (σ z'))) _ f) := h1
    rw [← hfh, map_div₀, ← h1', mul_div_cancel_right₀ _ ((map_ne_zero_iff _ ι'.injective).2 hh0)]
  have hx' : Ψ' (e'.symm x) = ι'.comp L a := by
    change algebraMap _ Z'.functionField (e' (e'.symm x)) = _
    rw [RingEquiv.apply_symm_apply, hx]
    rfl
  obtain ⟨hfr, hxe⟩ := WallQuotient.isFrac_of_map_eq hW'.isGraded hΨ' hΛ' hx'
  refine ⟨hfr, ?_⟩
  rw [← hxe, RingEquiv.apply_symm_apply]

/-- **The group `H_y` does not shrink at a point over the centre** (DS.4c, Lemma B2). Under the hypotheses of `IsWallModel.isFrac_of_comp`, `H_y ⊆ H_{y'}`. -/
theorem IsWallModel.unitDegrees_le_of_comp (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S)
    {Z Z' : Scheme.{u}} [IsIntegral Z] [IsIntegral Z'] {ρ : Z ⟶ C.frame.X} (σ : Z' ⟶ Z)
    (z' : Z') {e : Localization.AtPrime y ≃+* Z.presheaf.stalk (σ z')}
    {e' : Localization.AtPrime y' ≃+* Z'.presheaf.stalk z'}
    (hW : IsWallModel κ v ρ (σ z') D y e) (hW' : IsWallModel κ v (σ ≫ ρ) z' D' y' e')
    (ι : C.frame.X.functionField →+* Z.functionField)
    (hι : ∀ f, ι (algebraMap (C.frame.X.presheaf.stalk (ρ (σ z'))) _ f) =
      algebraMap _ Z.functionField ((ρ.stalkMap (σ z')).hom f))
    (ι' : C.frame.X.functionField →+* Z'.functionField)
    (hι' : ∀ f, ι' (algebraMap (C.frame.X.presheaf.stalk ((σ ≫ ρ) z')) _ f) =
      algebraMap _ Z'.functionField (((σ ≫ ρ).stalkMap z').hom f)) :
    WallQuotient.unitDegrees D y ≤ WallQuotient.unitDegrees D' y' := by
  rintro d ⟨c, hc0, hc, hc'⟩
  exact ⟨c, hc0, (hW.isFrac_of_comp hq hκ hv hT σ z' hW' ι hι ι' hι' hc).1,
    (hW.isFrac_of_comp hq hκ hv hT σ z' hW' ι hι ι' hι' hc').1⟩

/-- **The group `H_y` does not shrink on normalized blowups** (DS.4c, Lemma B2). Let `ρ : Z ⟶ X_T` and `ρ' : Z' ⟶ X_T` be normalized blowups along ideals with nowhere dense support, and `σ : Z' ⟶ Z` with `σ ≫ ρ = ρ'`. If `(D, y, e)` is a wall model at `σ z'` over `ρ` and `(D', y', e')` one at `z'` over `ρ'`, then `H_y ⊆ H_{y'}`. -/
theorem IsWallModel.unitDegrees_le_of_isNormalizedBlowup (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S)
    {Ξ Ξ' : C.frame.X.IdealSheafData} (hΞ : IsNowhereDense (Ξ.support : Set C.frame.X))
    (hΞ' : IsNowhereDense (Ξ'.support : Set C.frame.X)) {Z Z' : Scheme.{u}}
    {ρ : Z ⟶ C.frame.X} {ρ' : Z' ⟶ C.frame.X} (hρ : IsNormalizedBlowup ρ Ξ)
    (hρ' : IsNormalizedBlowup ρ' Ξ') (σ : Z' ⟶ Z) (hσ : σ ≫ ρ = ρ') (z' : Z')
    {e : Localization.AtPrime y ≃+* Z.presheaf.stalk (σ z')}
    {e' : Localization.AtPrime y' ≃+* Z'.presheaf.stalk z'}
    (hW : IsWallModel κ v ρ (σ z') D y e) (hW' : IsWallModel κ v ρ' z' D' y' e') :
    WallQuotient.unitDegrees D y ≤ WallQuotient.unitDegrees D' y' := by
  subst hσ
  have : LocallyOfFiniteType C.frame.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian C.frame.X := LocallyOfFiniteType.isLocallyNoetherian C.frame.toBase
  have hX := C.frame.isIntegrallyClosed
  have : IsIntegral Z := hρ.isIntegral hX hΞ
  have : IsIntegral Z' := hρ'.isIntegral hX hΞ'
  exact hW.unitDegrees_le_of_comp hq hκ hv hT σ z' hW'
    (hρ.functionFieldEquiv hX hΞ).toRingHom (hρ.functionFieldEquiv_algebraMap hX hΞ (σ z'))
    (hρ'.functionFieldEquiv hX hΞ').toRingHom (hρ'.functionFieldEquiv_algebraMap hX hΞ' z')

end LinkFrame.CubeFrame

end Singularity
