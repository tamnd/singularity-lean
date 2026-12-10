/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Spectrum.Maximal.Localization
import Singularity.AllFields.WeierstrassFunctionFieldTranslation
import Singularity.AllFields.WeierstrassPlaces

/-!
# Isomorphisms of function fields of elliptic curves that fix the point at infinity

This file is for Proposition 23.3.5 of the handbook (Volume 10, Section 23.3), on the route of
Steps 3 and 4 that does not use Appendix A.6.9. Let `E` and `E'` be elliptic curves over an
algebraically closed field `F`, and let `φ : F(E) ≃ F(E')` be an isomorphism of `F`-algebras
that carries the place at infinity of `E` to the place at infinity of `E'`. Then `φ` comes from
a change of coordinates: some `C` in `WeierstrassCurve.VariableChange F` has `C • E = E'`.

The proof has three steps.

1. `φ` maps the coordinate ring `F[x, y]` of `E` into that of `E'`. The coordinate ring is the
   intersection of the places at the affine points, and `φ` carries places at affine points to
   places at affine points, by the classification `eq_placeAtInfinity_or_eq_placeAt`.
2. `φ` preserves the order of pole at infinity, so `φ x = b x' + a` and `φ y = c y' + e x' + d`
   with `b ≠ 0`.
3. Comparing the two Weierstrass equations in the basis `1, y'` over `F[x']` gives `c ^ 2 = b ^ 3`
   and the formulas of a change of coordinates with `u = c / b`, `r = a`, `s = e / b` and `t = d`.

## Main results

* `Singularity.exists_algebraMap_eq_algEquiv`: `φ` maps the coordinate ring into the coordinate
  ring.
* `Singularity.exists_algEquiv_mk_C_X_Y`: the formulas for `φ x` and `φ y`.
* `Singularity.exists_variableChange_of_algEquiv`: `φ` comes from a change of coordinates.
-/

universe u

namespace Singularity

open Polynomial WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
open scoped Polynomial.Bivariate

variable {F : Type u} [Field F] {E E' : WeierstrassCurve F}

section Degree

/-! ### The order of pole at infinity of an element of the coordinate ring -/

lemma le_zero_of_two_nsmul_lt_two {d : WithBot ℕ} (h : 2 • d < 2) : d ≤ 0 := by
  rw [two_nsmul] at h
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe m =>
    have h' : m + m < 2 := by rw [← WithBot.coe_lt_coe]; push_cast; exact h
    exact WithBot.coe_le_coe.mpr (by omega)

lemma eq_bot_of_two_nsmul_add_three_lt_three {d : WithBot ℕ} (h : 2 • d + 3 < 3) : d = ⊥ := by
  rw [two_nsmul] at h
  induction d using WithBot.recBotCoe with
  | bot => rfl
  | coe m =>
    have h' : m + m + 3 < 3 := by rw [← WithBot.coe_lt_coe]; push_cast; exact h
    omega

lemma le_one_of_two_nsmul_le_three {d : WithBot ℕ} (h : 2 • d ≤ 3) : d ≤ 1 := by
  rw [two_nsmul] at h
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe m =>
    have h' : m + m ≤ 3 := by rw [← WithBot.coe_le_coe]; push_cast; exact h
    exact WithBot.coe_le_coe.mpr (by omega)

lemma le_zero_of_two_nsmul_add_three_le_three {d : WithBot ℕ} (h : 2 • d + 3 ≤ 3) : d ≤ 0 := by
  rw [two_nsmul] at h
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe m =>
    have h' : m + m + 3 ≤ 3 := by rw [← WithBot.coe_le_coe]; push_cast; exact h
    exact WithBot.coe_le_coe.mpr (by omega)

lemma two_lt_three_withBot : (2 : WithBot ℕ) < 3 := WithBot.coe_lt_coe.mpr (by norm_num)

lemma norm_mk_C_X : Algebra.norm F[X] (mk E.toAffine (C X)) = X ^ 2 := by
  have hx : mk E.toAffine (C X) = (X : F[X]) • (1 : E.toAffine.CoordinateRing) +
      (0 : F[X]) • mk E.toAffine Y := by
    rw [zero_smul, add_zero, smul, mul_one]
  rw [hx, norm_smul_basis]
  ring

lemma norm_mk_Y :
    Algebra.norm F[X] (mk E.toAffine Y) = -(X ^ 3 + C E.a₂ * X ^ 2 + C E.a₄ * X + C E.a₆) := by
  have hy : mk E.toAffine Y = (0 : F[X]) • (1 : E.toAffine.CoordinateRing) +
      (1 : F[X]) • mk E.toAffine Y := by
    rw [zero_smul, zero_add, one_smul]
  rw [hy, norm_smul_basis]
  ring

lemma degree_norm_mk_C_X_le : (Algebra.norm F[X] (mk E.toAffine (C X))).degree ≤ 2 := by
  rw [norm_mk_C_X]
  compute_degree

lemma degree_norm_mk_Y_le : (Algebra.norm F[X] (mk E.toAffine Y)).degree ≤ 3 := by
  rw [norm_mk_Y, degree_neg]
  compute_degree

lemma mk_C_X_ne_zero : mk E.toAffine (C X) ≠ 0 := fun h0 =>
  algebraMap_mk_X_notMem_placeAtInfinity E (by rw [h0, map_zero]; exact zero_mem _)

lemma mk_Y_ne_zero : mk E.toAffine Y ≠ 0 := fun h0 => one_ne_zero (smul_basis_eq_zero
  (show (0 : F[X]) • (1 : E.toAffine.CoordinateRing) + (1 : F[X]) • mk E.toAffine Y = 0 by
    rw [zero_smul, zero_add, one_smul, h0])).2

/-- An element of the coordinate ring with a pole of order less than `2` at infinity is a
constant. -/
lemma exists_eq_C_C_of_degree_norm_lt_two {a : E.toAffine.CoordinateRing}
    (h : (Algebra.norm F[X] a).degree < 2) : ∃ c : F, a = mk E.toAffine (C (C c)) := by
  obtain ⟨p, q, rfl⟩ := exists_smul_basis_eq a
  rw [degree_norm_smul_basis, max_lt_iff] at h
  have hq : q = 0 :=
    degree_eq_bot.mp (eq_bot_of_two_nsmul_add_three_lt_three (h.2.trans two_lt_three_withBot))
  refine ⟨p.coeff 0, ?_⟩
  conv_rhs => rw [← eq_C_of_degree_le_zero (le_zero_of_two_nsmul_lt_two h.1)]
  rw [hq, zero_smul, add_zero, smul, mul_one]

/-- An element of the coordinate ring with a pole of order less than `3` at infinity is a
polynomial of degree at most one in `x`. -/
lemma exists_eq_mk_C_of_degree_norm_lt_three {a : E.toAffine.CoordinateRing}
    (h : (Algebra.norm F[X] a).degree < 3) :
    ∃ b c : F, a = mk E.toAffine (C (C b * X + C c)) := by
  obtain ⟨p, q, rfl⟩ := exists_smul_basis_eq a
  rw [degree_norm_smul_basis, max_lt_iff] at h
  have hq : q = 0 := degree_eq_bot.mp (eq_bot_of_two_nsmul_add_three_lt_three h.2)
  refine ⟨p.coeff 1, p.coeff 0, ?_⟩
  conv_rhs => rw [← eq_X_add_C_of_degree_le_one (le_one_of_two_nsmul_le_three h.1.le)]
  rw [hq, zero_smul, add_zero, smul, mul_one]

/-- An element of the coordinate ring with a pole of order at most `3` at infinity has the form
`c y + e x + d`. -/
lemma exists_eq_mk_of_degree_norm_le_three {a : E.toAffine.CoordinateRing}
    (h : (Algebra.norm F[X] a).degree ≤ 3) :
    ∃ c e d : F, a = mk E.toAffine (C (C c) * Y + C (C e * X + C d)) := by
  obtain ⟨p, q, rfl⟩ := exists_smul_basis_eq a
  rw [degree_norm_smul_basis, max_le_iff] at h
  refine ⟨q.coeff 0, p.coeff 1, p.coeff 0, ?_⟩
  conv_rhs => rw [← eq_C_of_degree_le_zero (le_zero_of_two_nsmul_add_three_le_three h.2),
    ← eq_X_add_C_of_degree_le_one (le_one_of_two_nsmul_le_three h.1)]
  rw [smul, smul, mul_one, map_add, map_mul, add_comm]

/-- On the coordinate ring, the valuation at infinity compares the degrees of the norms. -/
lemma infinityValuation_algebraMap_le_iff (a : E.toAffine.CoordinateRing)
    {b : E.toAffine.CoordinateRing} (hb : b ≠ 0) :
    infinityValuation E (algebraMap _ E.toAffine.FunctionField a) ≤
        infinityValuation E (algebraMap _ E.toAffine.FunctionField b) ↔
      (Algebra.norm F[X] a).degree ≤ (Algebra.norm F[X] b).degree := by
  rw [infinityValuation_algebraMap, infinityValuation_algebraMap, infinityValuationAux_apply,
    infinityValuationAux_apply]
  exact inftyValuation_le_iff (by rwa [Ne, Algebra.norm_eq_zero_iff])

end Degree

section Places

/-! ### The coordinate ring is the intersection of the places at the affine points -/

lemma not_isUnit_mk_C_X : ¬ IsUnit (mk E.toAffine (C X)) := by
  intro hu
  have hn := hu.map (Algebra.norm F[X] (S := E.toAffine.CoordinateRing))
  rw [norm_mk_C_X] at hn
  exact not_isUnit_X ((isUnit_pow_iff two_ne_zero).mp hn)

lemma placeAt_ne_top {x₀ y₀ : F} (h : E.toAffine.Nonsingular x₀ y₀) : placeAt h ≠ ⊤ := by
  intro htop
  have hx0 : algebraMap _ E.toAffine.FunctionField (XClass E.toAffine x₀) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (XClass_ne_zero (W' := E.toAffine) x₀)
  have hmem : (algebraMap _ E.toAffine.FunctionField (XClass E.toAffine x₀))⁻¹ ∈ placeAt h := by
    rw [htop]; exact ValuationSubring.mem_top _
  obtain ⟨a, b, hb, hab⟩ := (mem_placeAt_iff h _).mp hmem
  apply hb
  have hba : algebraMap _ E.toAffine.FunctionField b =
      algebraMap _ E.toAffine.FunctionField (a * XClass E.toAffine x₀) := by
    rw [map_mul, ← hab, mul_comm _⁻¹, inv_mul_cancel_right₀ hx0]
  rw [IsFractionRing.injective _ _ hba]
  exact Ideal.mul_mem_left _ _ (XClass_mem_affinePointIdeal h)

/-- An element of `F(E)` that lies in the place at every affine point lies in the coordinate
ring. -/
theorem exists_algebraMap_eq_of_forall_mem_placeAt [IsAlgClosed F] [E.IsElliptic]
    (f : E.toAffine.FunctionField)
    (hf : ∀ (x₀ y₀ : F) (h : E.toAffine.Nonsingular x₀ y₀), f ∈ placeAt h) :
    ∃ a : E.toAffine.CoordinateRing, algebraMap _ _ a = f := by
  have hmem : f ∈ (⊥ : Subalgebra E.toAffine.CoordinateRing E.toAffine.FunctionField) := by
    rw [← MaximalSpectrum.iInf_localization_eq_bot, Algebra.mem_iInf]
    rintro ⟨I, hI⟩
    have := hI.isPrime
    have hI0 : I ≠ ⊥ := by
      rintro rfl
      obtain ⟨g, hg⟩ := (Ring.isField_iff_maximal_bot.mpr hI).mul_inv_cancel mk_C_X_ne_zero
      exact not_isUnit_mk_C_X (Units.mkOfMulEqOne _ _ hg).isUnit
    obtain ⟨x₀, y₀, h, rfl⟩ := exists_eq_affinePointIdeal I hI0
    exact hf x₀ y₀ h
  exact Algebra.mem_bot.mp hmem

/-- An isomorphism of function fields over `F` that preserves the place at infinity maps the
coordinate ring into the coordinate ring. -/
theorem exists_algebraMap_eq_algEquiv [IsAlgClosed F] [E.IsElliptic] [E'.IsElliptic]
    (φ : E.toAffine.FunctionField ≃ₐ[F] E'.toAffine.FunctionField)
    (hφ : ∀ f, φ f ∈ placeAtInfinity E' ↔ f ∈ placeAtInfinity E)
    (a : E.toAffine.CoordinateRing) :
    ∃ b : E'.toAffine.CoordinateRing, algebraMap _ _ b = φ (algebraMap _ _ a) := by
  refine exists_algebraMap_eq_of_forall_mem_placeAt _ fun x₀ y₀ h => ?_
  set V := (placeAt h).comap (φ : E.toAffine.FunctionField →+* E'.toAffine.FunctionField)
    with hVdef
  have hV : ∀ f, f ∈ V ↔ φ f ∈ placeAt h := fun f => Iff.rfl
  have hF : ∀ c : F, algebraMap F E.toAffine.FunctionField c ∈ V := fun c => by
    rw [hV, AlgEquiv.commutes, IsScalarTower.algebraMap_apply F E'.toAffine.CoordinateRing]
    exact algebraMap_mem_placeAt h _
  have hVtop : V ≠ ⊤ := by
    intro htop
    apply placeAt_ne_top h
    ext f
    refine ⟨fun _ => ValuationSubring.mem_top _, fun _ => ?_⟩
    have hf : φ.symm f ∈ V := by rw [htop]; exact ValuationSubring.mem_top _
    rwa [hV, AlgEquiv.apply_symm_apply] at hf
  rcases eq_placeAtInfinity_or_eq_placeAt V hF hVtop with hVi | ⟨x₁, y₁, h₁, hV₁⟩
  · exfalso
    apply algebraMap_mk_X_notMem_placeAtInfinity E'
    have hmem : φ.symm (algebraMap _ _ (mk E'.toAffine (C X))) ∈ V := by
      rw [hV, AlgEquiv.apply_symm_apply]
      exact algebraMap_mem_placeAt h _
    rwa [hVi, ← hφ, AlgEquiv.apply_symm_apply] at hmem
  · rw [← hV, hV₁]
    exact algebraMap_mem_placeAt h₁ a

end Places

section Change

/-! ### The change of coordinates -/

/-- An isomorphism of function fields over `F` that preserves the place at infinity preserves
the comparison of orders of pole at infinity. -/
lemma map_le_map_iff_of_algEquiv
    (φ : E.toAffine.FunctionField ≃ₐ[F] E'.toAffine.FunctionField)
    (hφ : ∀ f, φ f ∈ placeAtInfinity E' ↔ f ∈ placeAtInfinity E)
    {f g : E.toAffine.FunctionField} (hg : g ≠ 0) :
    infinityValuation E' (φ f) ≤ infinityValuation E' (φ g) ↔
      infinityValuation E f ≤ infinityValuation E g := by
  have hg' : φ g ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr hg
  have key := hφ (f / g)
  rw [mem_placeAtInfinity_iff, mem_placeAtInfinity_iff, map_div₀ φ,
    map_div₀ (infinityValuation E'), map_div₀ (infinityValuation E),
    div_le_one₀ ((Valuation.pos_iff _).mpr hg'), div_le_one₀ ((Valuation.pos_iff _).mpr hg)] at key
  exact key

/-- An isomorphism of function fields over `F` that preserves the place at infinity sends `x` to
`b x' + a` with `b ≠ 0` and `y` to `c y' + e x' + d`. -/
theorem exists_algEquiv_mk_C_X_Y [IsAlgClosed F] [E.IsElliptic] [E'.IsElliptic]
    (φ : E.toAffine.FunctionField ≃ₐ[F] E'.toAffine.FunctionField)
    (hφ : ∀ f, φ f ∈ placeAtInfinity E' ↔ f ∈ placeAtInfinity E) :
    ∃ b a c e d : F, b ≠ 0 ∧
      φ (algebraMap _ _ (mk E.toAffine (C X))) =
        algebraMap _ _ (mk E'.toAffine (C (C b * X + C a))) ∧
      φ (algebraMap _ _ (mk E.toAffine Y)) =
        algebraMap _ _ (mk E'.toAffine (C (C c) * Y + C (C e * X + C d))) := by
  have hφ' : ∀ f, φ.symm f ∈ placeAtInfinity E ↔ f ∈ placeAtInfinity E' := fun f => by
    rw [← hφ, AlgEquiv.apply_symm_apply]
  -- The image of `x`.
  obtain ⟨a₀, ha₀⟩ := exists_algebraMap_eq_algEquiv φ.symm hφ' (mk E'.toAffine (C X))
  obtain ⟨b₀, hb₀⟩ := exists_algebraMap_eq_algEquiv φ hφ (mk E.toAffine (C X))
  have ha₀2 : ¬ (Algebra.norm F[X] a₀).degree < 2 := by
    intro hlt
    obtain ⟨c, rfl⟩ := exists_eq_C_C_of_degree_norm_lt_two hlt
    apply algebraMap_mk_X_notMem_placeAtInfinity E'
    rw [← AlgEquiv.apply_symm_apply φ (algebraMap _ _ (mk E'.toAffine (C X))), ← ha₀,
      algebraMap_mk_C_C, AlgEquiv.commutes]
    exact algebraMap_mem_placeAtInfinity (E := E') c
  have ha₀0 : a₀ ≠ 0 := by
    rintro rfl
    apply ha₀2
    rw [(Algebra.norm_eq_zero_iff).mpr rfl, degree_zero]
    exact WithBot.bot_lt_coe 2
  have h1 := (infinityValuation_algebraMap_le_iff (mk E.toAffine (C X)) ha₀0).mpr
    (degree_norm_mk_C_X_le.trans (not_lt.mp ha₀2))
  rw [← map_le_map_iff_of_algEquiv φ hφ
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ha₀0), ha₀,
    AlgEquiv.apply_symm_apply, ← hb₀, infinityValuation_algebraMap_le_iff _ mk_C_X_ne_zero] at h1
  obtain ⟨b, a, rfl⟩ := exists_eq_mk_C_of_degree_norm_lt_three
    (h1.trans_lt (degree_norm_mk_C_X_le.trans_lt two_lt_three_withBot))
  have hb : b ≠ 0 := by
    rintro rfl
    apply algebraMap_mk_X_notMem_placeAtInfinity E
    rw [C_0, zero_mul, zero_add, algebraMap_mk_C_C, ← AlgEquiv.commutes φ] at hb₀
    rw [← φ.injective hb₀]
    exact algebraMap_mem_placeAtInfinity (E := E) a
  -- The image of `y`.
  obtain ⟨a₁, ha₁⟩ := exists_algebraMap_eq_algEquiv φ.symm hφ' (mk E'.toAffine Y)
  obtain ⟨b₁, hb₁⟩ := exists_algebraMap_eq_algEquiv φ hφ (mk E.toAffine Y)
  have ha₁3 : ¬ (Algebra.norm F[X] a₁).degree < 3 := by
    intro hlt
    obtain ⟨β, α, rfl⟩ := exists_eq_mk_C_of_degree_norm_lt_three hlt
    have hy : mk E'.toAffine Y = mk E'.toAffine (C (C (β * b) * X + C (β * a + α))) := by
      apply IsFractionRing.injective E'.toAffine.CoordinateRing E'.toAffine.FunctionField
      rw [← AlgEquiv.apply_symm_apply φ (algebraMap _ _ (mk E'.toAffine Y)), ← ha₁]
      simp only [map_add, map_mul, algebraMap_mk_C_C, AlgEquiv.commutes, ← hb₀]
      ring
    have h0 : (-(C (β * b) * X + C (β * a + α))) • (1 : E'.toAffine.CoordinateRing) +
        (1 : F[X]) • mk E'.toAffine Y = 0 := by
      simp only [smul, one_smul, hy, mul_one, map_neg, neg_add_cancel]
    exact one_ne_zero (smul_basis_eq_zero h0).2
  have ha₁0 : a₁ ≠ 0 := by
    rintro rfl
    apply ha₁3
    rw [(Algebra.norm_eq_zero_iff).mpr rfl, degree_zero]
    exact WithBot.bot_lt_coe 3
  have h2 := (infinityValuation_algebraMap_le_iff (mk E.toAffine Y) ha₁0).mpr
    (degree_norm_mk_Y_le.trans (not_lt.mp ha₁3))
  rw [← map_le_map_iff_of_algEquiv φ hφ
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ha₁0), ha₁,
    AlgEquiv.apply_symm_apply, ← hb₁, infinityValuation_algebraMap_le_iff _ mk_Y_ne_zero] at h2
  obtain ⟨c, e, d, rfl⟩ := exists_eq_mk_of_degree_norm_le_three (h2.trans degree_norm_mk_Y_le)
  exact ⟨b, a, c, e, d, hb, hb₀.symm, hb₁.symm⟩

lemma eq_zero_of_C_mul_X_pow_three_add {α β γ δ : F}
    (h : C α * X ^ 3 + C β * X ^ 2 + C γ * X + C δ = 0) : α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0 := by
  have h3 := congrArg (coeff · 3) h
  have h2 := congrArg (coeff · 2) h
  have h1 := congrArg (coeff · 1) h
  have h0 := congrArg (coeff · 0) h
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h3 h2 h1 h0
  norm_num at h3 h2 h1 h0
  exact ⟨h3, h2, h1, h0⟩

lemma eq_zero_of_C_mul_X_add_C {α β : F} (h : C α * X + C β = 0) : α = 0 ∧ β = 0 := by
  have h1 := congrArg (coeff · 1) h
  have h0 := congrArg (coeff · 0) h
  simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_zero] at h1 h0
  norm_num at h1 h0
  exact ⟨h1, h0⟩

/-- **An isomorphism of function fields fixing `O` is a change of coordinates.** Let `E` and `E'`
be elliptic curves over an algebraically closed field `F`. An isomorphism `F(E) ≃ F(E')` of
`F`-algebras that carries the place at infinity of `E` to that of `E'` comes from a change of
coordinates `C` with `C • E = E'`. -/
theorem exists_variableChange_of_algEquiv [IsAlgClosed F] [E.IsElliptic] [E'.IsElliptic]
    (φ : E.toAffine.FunctionField ≃ₐ[F] E'.toAffine.FunctionField)
    (hφ : ∀ f, φ f ∈ placeAtInfinity E' ↔ f ∈ placeAtInfinity E) :
    ∃ C : WeierstrassCurve.VariableChange F, C • E = E' := by
  obtain ⟨b, a, c, e, d, hb, hx, hy⟩ := exists_algEquiv_mk_C_X_Y φ hφ
  have h₁ : mk E.toAffine (Y ^ 2 + C (C E.a₁ * X + C E.a₃) * Y -
      C (X ^ 3 + C E.a₂ * X ^ 2 + C E.a₄ * X + C E.a₆)) = 0 := AdjoinRoot.mk_self
  have h₂ : mk E'.toAffine (Y ^ 2 + C (C E'.a₁ * X + C E'.a₃) * Y -
      C (X ^ 3 + C E'.a₂ * X ^ 2 + C E'.a₄ * X + C E'.a₆)) = 0 := AdjoinRoot.mk_self
  replace h₁ := congrArg (fun f => φ (algebraMap _ E.toAffine.FunctionField f)) h₁
  replace h₂ := congrArg (algebraMap _ E'.toAffine.FunctionField) h₂
  simp only [map_add, map_sub, map_mul, map_pow, map_zero, algebraMap_mk_C_C,
    AlgEquiv.commutes, hx, hy] at h₁ h₂
  have hPQ : (C (c ^ 2 - b ^ 3) * X ^ 3 +
      C (c ^ 2 * E'.a₂ + e ^ 2 + E.a₁ * b * e - 3 * b ^ 2 * a - E.a₂ * b ^ 2) * X ^ 2 +
      C (c ^ 2 * E'.a₄ + 2 * e * d + E.a₁ * (b * d + a * e) + E.a₃ * e - 3 * b * a ^ 2 -
        2 * E.a₂ * a * b - E.a₄ * b) * X +
      C (c ^ 2 * E'.a₆ + d ^ 2 + E.a₁ * a * d + E.a₃ * d - a ^ 3 - E.a₂ * a ^ 2 - E.a₄ * a -
        E.a₆)) • (1 : E'.toAffine.CoordinateRing) +
      (C (2 * c * e + E.a₁ * c * b - c ^ 2 * E'.a₁) * X +
        C (2 * c * d + E.a₁ * c * a + E.a₃ * c - c ^ 2 * E'.a₃)) • mk E'.toAffine Y = 0 := by
    apply IsFractionRing.injective E'.toAffine.CoordinateRing E'.toAffine.FunctionField
    simp only [smul, map_add, map_sub, map_mul, map_pow, map_zero, mul_one, map_ofNat,
      algebraMap_mk_C_C]
    linear_combination h₁ - algebraMap F E'.toAffine.FunctionField c ^ 2 * h₂
  obtain ⟨hP, hQ⟩ := smul_basis_eq_zero hPQ
  obtain ⟨p3, p2, p1, p0⟩ := eq_zero_of_C_mul_X_pow_three_add hP
  obtain ⟨q1, q0⟩ := eq_zero_of_C_mul_X_add_C hQ
  have hc : c ≠ 0 := by
    rintro rfl
    exact hb ((pow_eq_zero_iff three_ne_zero).mp (by linear_combination -p3))
  obtain ⟨u, hu, rfl, rfl⟩ : ∃ u : F, u ≠ 0 ∧ b = u ^ 2 ∧ c = u ^ 3 := by
    refine ⟨c / b, div_ne_zero hc hb, ?_, ?_⟩
    · field_simp
      linear_combination -p3
    · field_simp
      linear_combination -p3
  refine ⟨⟨Units.mk0 u hu, a, e / u ^ 2, d⟩, ?_⟩
  ext
  all_goals
    simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp
  · exact mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination q1)
  · linear_combination -p2
  · exact mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination q0)
  · linear_combination -p1
  · linear_combination -p0

end Change

end Singularity
