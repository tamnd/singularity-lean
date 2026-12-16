/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.MaxPivot

/-!
# Canonical curves

This file is step C1-10b of the canonical subgroup C1 of item F41 (S9) of the plan for the proof of
Statement F (issue #1434). A canonical curve for a set `J` of polynomials over `κ` is a one-parameter
subgroup `γ` of the stabilizer of `J` with a pivot `(a₀, l₀)` below the diagonal. Its coefficient of
`t` is `1` at the pivot and `0` at every earlier position in the key order, and it is normalised by
lower triangular twists: whenever `T₁` is admitted by a class `S` of ring maps `κ → E` and a lower
triangular `A` with nonzero diagonal carries the image of `J` under `T₂` to its image under `T₁`,

  `γ^{T₂}(t) A = A γ^{T₁}(ρ t)` with `ρ = A l₀ l₀ / A a₀ a₀`.

The twist is stated on coefficients, `γ^{T₂}_i A = ρ ^ i A γ^{T₁}_i`, and
`Singularity.Wound.map_mul_eq_iff` turns it into the polynomial form.

Over a separably closed field the canonical curve is the curve of maximal pivot
(`Singularity.Wound.CurveLevel.exists_maxPivot`) for the separable maps. For `T₁` separable, the
curve `δ = A⁻¹ γ^{T₂}(t) A γ^{T₁}(ρ t)⁻¹` is bounded over `T₁`. Its coefficient of `t` is
`A⁻¹ γ^{T₂}_1 A - ρ γ^{T₁}_1`, which vanishes before the pivot in the key order, and at the pivot
both terms are `ρ` (`Singularity.Wound.lowerTriangular_mul_mul_apply`). So `δ = 1` by the
maximality of the pivot over `T₁`, which is the twist. The map `T₂` need not be separable.

## Main definitions

* `Singularity.Wound.IsTwistNormal S J γ a₀ l₀`: the twist normalisation for the maps admitted by
  `S`.
* `Singularity.Wound.IsCanonicalCurve S J γ a₀ l₀`: `γ` is a lower unitriangular additive curve
  through `1` other than `1` that stabilizes `J`, with pivot `(a₀, l₀)`, and is twist normal.

## Main results

* `Singularity.Wound.exists_isCanonicalCurve_of_isSepClosed`: over a separably closed field, a set
  `J` stabilized by a lower unitriangular curve other than `1` has a canonical curve for the
  separable maps.
* `Singularity.Wound.inv_apply_self_of_isLowerTriangular`: the diagonal of the inverse of a lower
  triangular matrix is the inverse of its diagonal.
* `Singularity.Wound.map_mul_eq_iff`: the polynomial form of the twist and its form on coefficients
  agree.
* `Singularity.Wound.IsCanonicalCurve.twist_coeff` and `Singularity.Wound.IsCanonicalCurve.map_mul_eq`:
  the twist of a canonical curve, on coefficients and as polynomials.
* `Singularity.Wound.IsCanonicalCurve.mono`: a canonical curve for a class of maps is canonical for
  every smaller class.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

namespace Singularity

namespace Wound

universe u

variable {m : ℕ}

/-- The diagonal of the inverse of a lower triangular matrix with nonzero diagonal is the inverse of
its diagonal. -/
theorem inv_apply_self_of_isLowerTriangular {E : Type*} [Field E] {A : Matrix (Fin m) (Fin m) E}
    (hA : A.IsLowerTriangular) (hd : ∀ a, A a a ≠ 0) (a : Fin m) : A⁻¹ a a = (A a a)⁻¹ := by
  have hdet : IsUnit A.det := by
    rw [Matrix.det_of_isLowerTriangular A hA]
    exact IsUnit.prod_univ_iff.2 fun a => isUnit_iff_ne_zero.2 (hd a)
  let := A.invertibleOfIsUnitDet hdet
  have h := mul_apply_self_of_isLowerTriangular
    (Matrix.blockTriangular_inv_of_blockTriangular hA) hA a
  rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_apply_eq] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- Positions with the same key are equal. -/
theorem eq_of_levelKey_eq {a l b c : Fin m} (h : levelKey a l = levelKey b c) : a = b ∧ l = c := by
  simp only [levelKey, toLex_inj, Prod.mk.injEq] at h
  have := l.isLt
  have := c.isLt
  exact ⟨Fin.ext h.2, Fin.ext (by omega)⟩

/-- The twist `γ^{T₂}(t) A = A γ^{T₁}(ρ t)` holds as polynomials exactly when it holds on the
coefficients of every `t ^ i`. -/
theorem map_mul_eq_iff {κ E : Type*} [CommRing κ] [CommRing E] {γ : Matrix (Fin m) (Fin m) κ[X]}
    {T₁ T₂ : κ →+* E} {A : Matrix (Fin m) (Fin m) E} {ρ : E} :
    γ.map (Polynomial.map T₂) * A.map C =
        A.map C * (γ.map (Polynomial.map T₁)).map (eval₂RingHom C (C ρ * X)) ↔
      ∀ i : ℕ, γ.map (fun f => T₂ (f.coeff i)) * A =
        ρ ^ i • (A * γ.map fun f => T₁ (f.coeff i)) := by
  have key : ∀ i, coeffMatrix (γ.map (Polynomial.map T₂) * A.map C) i =
        γ.map (fun f => T₂ (f.coeff i)) * A ∧
      coeffMatrix (A.map C * (γ.map (Polynomial.map T₁)).map (eval₂RingHom C (C ρ * X))) i =
        ρ ^ i • (A * γ.map fun f => T₁ (f.coeff i)) := fun i => by
    rw [coeffMatrix_mul_C, coeffMatrix_C_mul, coeffMatrix_rescale, coeffMatrix_map,
      coeffMatrix_map, Matrix.mul_smul]
    exact ⟨rfl, rfl⟩
  constructor
  · intro h i
    rw [← (key i).1, ← (key i).2, h]
  · intro h
    exact coeffMatrix_injective fun i => by rw [(key i).1, (key i).2, h i]

variable {κ : Type u} [Field κ]

/-- **The twist normalisation** of `γ` with pivot `(a₀, l₀)` for the maps admitted by `S`: for every
`T₁` admitted by `S`, every `T₂`, and every lower triangular `A` with nonzero diagonal carrying the
image of `J` under `T₂` to its image under `T₁`, the coefficients of `t ^ i` satisfy
`γ^{T₂}_i A = ρ ^ i A γ^{T₁}_i` with `ρ = A l₀ l₀ / A a₀ a₀`. Only `T₁` has to be admitted. -/
def IsTwistNormal (S : ∀ (E : Type u) [Field E], (κ →+* E) → Prop)
    (J : Set (MvPolynomial (Fin m) κ)) (γ : Matrix (Fin m) (Fin m) κ[X]) (a₀ l₀ : Fin m) : Prop :=
  ∀ (E : Type u) [Field E] (T₁ T₂ : κ →+* E) (A : Matrix (Fin m) (Fin m) E),
    S E T₁ → A.IsLowerTriangular → (∀ a, A a a ≠ 0) → Carries T₁ T₂ J A → ∀ i : ℕ,
      γ.map (fun f => T₂ (f.coeff i)) * A =
        (A l₀ l₀ / A a₀ a₀) ^ i • (A * γ.map fun f => T₁ (f.coeff i))

/-- **A canonical curve** for `J` with pivot `(a₀, l₀)` and the maps admitted by `S`: a lower
unitriangular additive curve through `1`, other than `1`, stabilizing `J`, whose coefficient of `t`
is `1` at the pivot below the diagonal and `0` at every earlier position below the diagonal in the
key order, and which is twist normal. -/
structure IsCanonicalCurve (S : ∀ (E : Type u) [Field E], (κ →+* E) → Prop)
    (J : Set (MvPolynomial (Fin m) κ)) (γ : Matrix (Fin m) (Fin m) κ[X]) (a₀ l₀ : Fin m) :
    Prop where
  lowerUnitriangular : IsLowerUnitriangular γ
  stabilizes : Stabilizes C J γ
  additive : IsAdditiveCurve γ
  constantCoeff : coeffMatrix γ 0 = 1
  ne_one : γ ≠ 1
  pivot_lt : l₀ < a₀
  pivot_coeff : (γ a₀ l₀).coeff 1 = 1
  pivot_min : ∀ a l : Fin m, l < a → levelKey a l < levelKey a₀ l₀ → (γ a l).coeff 1 = 0
  twist : IsTwistNormal S J γ a₀ l₀

namespace IsCanonicalCurve

variable {S S' : ∀ (E : Type u) [Field E], (κ →+* E) → Prop} {J : Set (MvPolynomial (Fin m) κ)}
  {γ : Matrix (Fin m) (Fin m) κ[X]} {a₀ l₀ : Fin m}

/-- **The twist of a canonical curve**, on the coefficients of `t ^ i`. -/
theorem twist_coeff (hγ : IsCanonicalCurve S J γ a₀ l₀) {E : Type u} [Field E] {T₁ T₂ : κ →+* E}
    (h₁ : S E T₁) {A : Matrix (Fin m) (Fin m) E} (hA : A.IsLowerTriangular)
    (hd : ∀ a, A a a ≠ 0) (hc : Carries T₁ T₂ J A) (i : ℕ) :
    γ.map (fun f => T₂ (f.coeff i)) * A =
      (A l₀ l₀ / A a₀ a₀) ^ i • (A * γ.map fun f => T₁ (f.coeff i)) :=
  hγ.twist E T₁ T₂ A h₁ hA hd hc i

/-- **The twist of a canonical curve**, as polynomials: `γ^{T₂}(t) A = A γ^{T₁}(ρ t)` with
`ρ = A l₀ l₀ / A a₀ a₀`. -/
theorem map_mul_eq (hγ : IsCanonicalCurve S J γ a₀ l₀) {E : Type u} [Field E] {T₁ T₂ : κ →+* E}
    (h₁ : S E T₁) {A : Matrix (Fin m) (Fin m) E} (hA : A.IsLowerTriangular)
    (hd : ∀ a, A a a ≠ 0) (hc : Carries T₁ T₂ J A) :
    γ.map (Polynomial.map T₂) * A.map C =
      A.map C * (γ.map (Polynomial.map T₁)).map
        (eval₂RingHom C (C (A l₀ l₀ / A a₀ a₀) * X)) :=
  map_mul_eq_iff.2 (hγ.twist_coeff h₁ hA hd hc)

/-- A canonical curve for the maps admitted by `S` is canonical for every smaller class. -/
theorem mono (hγ : IsCanonicalCurve S J γ a₀ l₀)
    (h : ∀ (E : Type u) [Field E] (T : κ →+* E), S' E T → S E T) :
    IsCanonicalCurve S' J γ a₀ l₀ :=
  { hγ with twist := fun E _ T₁ T₂ A h₁ => hγ.twist E T₁ T₂ A (h E T₁ h₁) }

end IsCanonicalCurve

/-- **Canonical curves exist over a separably closed field** (step C1-10b of the canonical
subgroup). If a lower unitriangular curve through `1` other than `1` stabilizes `J`, then `J` has a
canonical curve for the separable maps. -/
theorem exists_isCanonicalCurve_of_isSepClosed {p : ℕ} [Fact p.Prime] [CharP κ p] [IsSepClosed κ]
    {J : Set (MvPolynomial (Fin m) κ)} (hJ : BoundedTotalDegree J)
    {γ₀ : Matrix (Fin m) (Fin m) κ[X]} (hu : IsLowerUnitriangular γ₀) (hs : Stabilizes C J γ₀)
    (h0 : coeffMatrix γ₀ 0 = 1) (hne : γ₀ ≠ 1) :
    ∃ γ a₀ l₀, IsCanonicalCurve (fun _ _ T => IsSeparableHom p T) J γ a₀ l₀ := by
  have hp : p.Prime := Fact.out
  have : ExpChar κ p := ExpChar.prime hp
  have := infinite_of_isSepClosed κ
  obtain ⟨L⟩ := exists_curveLevel p hp hJ hu hs h0 hne
  obtain ⟨γ, a₀, l₀, hb, hlt, hpiv, hmin, huni⟩ := L.exists_maxPivot hp hJ
  have hid : IsSeparableHom p (RingHom.id κ) := isSeparableHom_of_surjective p fun x => ⟨x, rfl⟩
  have hadd := hb.isAdditiveCurve hJ hid
  have hb' := hb
  unfold CurveLevel.IsBounded at hb'
  obtain ⟨hsγ, hγ0, hlγ, -⟩ := hb'
  have hγu : IsLowerUnitriangular γ := hlγ.isLowerUnitriangular L.one_le
  -- the coefficient of `t` of `γ` vanishes before the pivot
  have hN : ∀ b c : Fin m, levelKey b c < levelKey a₀ l₀ → coeffMatrix γ 1 b c = 0 := by
    intro b c hk
    rw [coeffMatrix_apply]
    rcases lt_or_ge c b with h | h
    · exact hmin b c h hk
    · rcases h.lt_or_eq with h | rfl
      · rw [hγu.apply_eq_zero h, coeff_zero]
      · simp [hγu.2 b, coeff_one]
  refine ⟨γ, a₀, l₀, hγu, by rwa [RingHom.comp_id] at hsγ, hadd, hγ0,
    ne_one_of_coeff_ne_zero hlt.ne' (by rw [hpiv]; exact one_ne_zero), hlt, hpiv, hmin, ?_⟩
  -- the twist, through `δ = A⁻¹ γ^{T₂}(t) A γ^{T₁}(ρ t)⁻¹`
  intro E _ T₁ T₂ A h₁ hA hd hc
  have := Infinite.of_injective T₁ T₁.injective
  have hdet : IsUnit A.det := by
    rw [Matrix.det_of_isLowerTriangular A hA]
    exact IsUnit.prod_univ_iff.2 fun a => isUnit_iff_ne_zero.2 (hd a)
  let := A.invertibleOfIsUnitDet hdet
  have hAi : A⁻¹.IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular hA
  set ρ := A l₀ l₀ / A a₀ a₀ with hρ
  have hb₁ := hb.map T₁
  have hb₂ := hb.map T₂
  rw [RingHom.comp_id] at hb₁ hb₂
  have hc' := hb₂.conj hJ hA hd hc
  have ht := hb₁.rescale ρ
  set c' := (A⁻¹).map C * γ.map (Polynomial.map T₂) * A.map C with hc'_def
  set γt := (γ.map (Polynomial.map T₁)).map (eval₂RingHom C (C ρ * X)) with hγt_def
  have hc'0 : coeffMatrix c' 0 = 1 := by unfold CurveLevel.IsBounded at hc'; exact hc'.2.1
  have ht' := ht
  unfold CurveLevel.IsBounded at ht'
  have htu : IsLowerUnitriangular γt := ht'.2.2.1.isLowerUnitriangular L.one_le
  obtain ⟨hti0, hti1⟩ := coeffMatrix_one_of_mul_eq_one ht'.2.1 htu.mul_inv
  have hδ : c' * γt⁻¹ = 1 := by
    refine huni E T₁ h₁ _ (hc'.mul (ht.inv hJ)) fun a l _ hk => ?_
    have e1 : ((c' * γt⁻¹) a l).coeff 1 = (A⁻¹ * (coeffMatrix γ 1).map T₂ * A) a l -
        ρ * T₁ (coeffMatrix γ 1 a l) := by
      rw [← coeffMatrix_apply, coeffMatrix_mul_one hc'0 hti0, hti1, hc'_def, hγt_def,
        coeffMatrix_C_mul_mul_C, coeffMatrix_rescale, coeffMatrix_map, coeffMatrix_map,
        Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, pow_one, Matrix.map_apply,
        smul_eq_mul, ← sub_eq_add_neg]
    rw [e1]
    rcases hk.lt_or_eq with hk | hk
    · rw [lowerTriangular_mul_mul_apply_eq_zero hAi hA (k := levelKey a₀ l₀)
        (fun b c h => by rw [Matrix.map_apply, hN b c h, map_zero]) hk, hN a l hk, map_zero,
        mul_zero, sub_zero]
    · obtain ⟨rfl, rfl⟩ := eq_of_levelKey_eq hk
      rw [lowerTriangular_mul_mul_apply hAi hA
        (fun b c h => by rw [Matrix.map_apply, hN b c h, map_zero]), Matrix.map_apply,
        coeffMatrix_apply, hpiv, map_one, map_one, mul_one, mul_one,
        inv_apply_self_of_isLowerTriangular hA hd, hρ, div_eq_inv_mul, sub_self]
  have hc't : c' = γt := by
    rw [← Matrix.mul_one c', ← htu.inv_mul, ← Matrix.mul_assoc, hδ, Matrix.one_mul]
  have hAA : A.map C * (A⁻¹).map C = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv A hdet, Matrix.map_one _ (map_zero C) (map_one C)]
  have key : γ.map (Polynomial.map T₂) * A.map C = A.map C * γt := by
    rw [← hc't, hc'_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAA, Matrix.one_mul]
  exact map_mul_eq_iff.1 key

end Wound

end Singularity
