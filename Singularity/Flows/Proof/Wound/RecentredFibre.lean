/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Large.Graded
import Singularity.Flows.Proof.Level.Isometric.OpenSurjective
import Singularity.Flows.Proof.Polydisc.FibreTranslate
import Singularity.Flows.Proof.Wound.UnitSubstitution

/-!
# Base change, volume and translates of universal fibres

Part of the descent on levels in the plan for Statement F (issue #1434, Handbook Section 19.3).
Let `Ψ` be a universal fibre over `B` for `η` and `y`, with coefficients in a valued field `P`.

* Base change. Along an isometric `k`-algebra map `i : P → Q`, the fibre `h ↦ i(Ψ(h))` is
  universal over `B` for `i ∘ η`: a contractive fibre in an isometric extension of `Q` is one in
  an isometric extension of `P`, so `Ψ` factors it.
* Volume. A contractive fibre `Ψ'` over `B` for `η` is `Ψ(τ)` for integral `τ` without constant
  terms, so the determinant of the linear part of `Ψ'` on `y` is that of `Ψ` times that of `τ`,
  and has absolute value at most that of `Ψ`. When the two are equal, the linear part of `τ` has
  a determinant of absolute value `1`, so `τ` has an integral inverse and `Ψ'` is universal.
* Translates. Over a spherically complete `P` and a point `a` of the open unit polydisc, the
  values `h ↦ Ψ(h)(a)` and the translates `h ↦ Ψ(h)(X + a)` of a contractive fibre are
  `k`-algebra maps. The translate is contractive for `g ∘ η` when `g` is isometric with
  `g(η(h)) = Ψ(h)(a)`, and over a large field such a `g` exists, trivial on the graded ring,
  because the values are close to `η`.

## Main results

* `Singularity.Model.IsUniversalFibre.mapAlgHom`: base change along an isometric map.
* `Singularity.Model.IsUniversalFibre.valuation_det_le`: the volume inequality.
* `Singularity.Model.IsUniversalFibre.of_valuation_det_le`: the volume equality.
* `Singularity.Model.translateFibre`, `Singularity.Model.IsContractiveFibre.translateFibre`: the
  translate of a contractive fibre.
* `Singularity.Model.IsContractiveFibre.exists_algEquiv`: the automorphism carrying `η` to the
  values at `a`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc Hull

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {w : Valuation P ℝ≥0} {B : IntermediateField k K}

section BaseChange

variable {Q : Type u} [Field Q] [Algebra k Q] {w' : Valuation Q ℝ≥0} {σ : Type*}

/-- A contractive fibre pushed along an isometric `k`-algebra map of the coefficients stays
contractive. -/
theorem IsContractiveFibre.mapAlgHom {ι : K →ₐ[k] P} {Ψ : K →ₐ[k] MvPowerSeries σ P}
    (hΨ : IsContractiveFibre w B ι Ψ) (i : P →ₐ[k] Q) (hi : ∀ x, w' (i x) = w x) :
    IsContractiveFibre w' B (i.comp ι) ((MvPowerSeries.mapAlgHom i).comp Ψ) where
  constantCoeff_eq h := by
    rw [AlgHom.comp_apply, mapAlgHom_apply, constantCoeff_map, hΨ.constantCoeff_eq]
    rfl
  valuation_coeff_le h u := by
    rw [AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
    exact ((hi (coeff u (Ψ h))).trans_le (hΨ.valuation_coeff_le h u)).trans (hi (ι h)).ge
  eq_C h hh := by
    rw [AlgHom.comp_apply, mapAlgHom_apply, hΨ.eq_C h hh, map_C]
    rfl

/-- **Base change.** A universal fibre pushed along an isometric `k`-algebra map of the
coefficients stays universal. -/
theorem IsUniversalFibre.mapAlgHom {m : ℕ} {η : K →ₐ[k] P} {y : Fin m → K}
    {Ψ : K →ₐ[k] MvPowerSeries (Fin m) P} (hΨ : IsUniversalFibre w B η y Ψ) (i : P →ₐ[k] Q)
    (hi : ∀ x, w' (i x) = w x) :
    IsUniversalFibre w' B (i.comp η) y ((MvPowerSeries.mapAlgHom i).comp Ψ) where
  isContractiveFibre := hΨ.isContractiveFibre.mapAlgHom i hi
  det_ne_zero := by
    change Matrix.det (Matrix.of fun a b => coeff (Finsupp.single b 1)
      (MvPowerSeries.map (i : P →+* Q) (Ψ (y a)))) ≠ 0
    rw [det_coeff_single_map (i : P →+* Q) fun a => Ψ (y a)]
    exact (map_ne_zero _).2 hΨ.det_ne_zero
  factor Q' _ _ w'' i' hi' m' Ψ' hΨ' := by
    obtain ⟨τ, hτ, hτΨ⟩ := hΨ.factor Q' w'' (i'.comp i) (fun x => (hi' (i x)).trans (hi x)) m'
      Ψ' (by rw [AlgHom.comp_assoc]; exact hΨ')
    refine ⟨τ, hτ, fun h => ?_⟩
    rw [hτΨ h]
    congr 1
    ext u
    simp [coeff_map]

end BaseChange

section Volume

variable {m : ℕ} {η : K →ₐ[k] P} {y : Fin m → K} {Ψ Ψ' : K →ₐ[k] MvPowerSeries (Fin m) P}

/-- A contractive fibre `Ψ'` is `Ψ(τ)` for integral `τ` without constant terms, and the
determinant of its linear part on `y` is that of `Ψ` times that of `τ`. -/
theorem IsUniversalFibre.exists_subst (hΨ : IsUniversalFibre w B η y Ψ)
    (hΨ' : IsContractiveFibre w B η Ψ') :
    ∃ τ : Fin m → MvPowerSeries (Fin m) P,
      (∀ l, constantCoeff (τ l) = 0 ∧ ∀ u, w (coeff u (τ l)) ≤ 1) ∧
      (∀ h, Ψ' h = subst τ (Ψ h)) ∧
      (Matrix.of fun a b => coeff (Finsupp.single b 1) (Ψ' (y a))).det =
        (Matrix.of fun a b => coeff (Finsupp.single b 1) (Ψ (y a))).det *
          (Matrix.of fun a b => coeff (Finsupp.single b 1) (τ a)).det := by
  obtain ⟨τ, hτ, hτΨ⟩ := hΨ.factor P w (AlgHom.id k P) (fun _ => rfl) m Ψ'
    (by rw [AlgHom.id_comp]; exact hΨ')
  have hτΨ' : ∀ h, Ψ' h = subst τ (Ψ h) := fun h => by
    rw [hτΨ h]
    congr 1
    ext u
    simp [coeff_map]
  refine ⟨τ, hτ, hτΨ', ?_⟩
  simp_rw [hτΨ']
  exact det_coeff_single_subst (fun l => (hτ l).1) fun a => Ψ (y a)

/-- **The volume inequality.** The linear part on `y` of a contractive fibre has a determinant of
absolute value at most that of a universal fibre. -/
theorem IsUniversalFibre.valuation_det_le (hΨ : IsUniversalFibre w B η y Ψ)
    (hΨ' : IsContractiveFibre w B η Ψ') :
    w (Matrix.of fun a b => coeff (Finsupp.single b 1) (Ψ' (y a))).det ≤
      w (Matrix.of fun a b => coeff (Finsupp.single b 1) (Ψ (y a))).det := by
  obtain ⟨τ, hτ, -, hdet⟩ := hΨ.exists_subst hΨ'
  rw [hdet, map_mul]
  exact mul_le_of_le_one_right zero_le
    (LineFlows.valuation_det_le_one w fun l b => (hτ l).2 _)

/-- When the volumes are equal, the substitution `τ` with `Ψ' = Ψ(τ)` is an automorphism of the
closed unit polydisc fixing the origin. -/
theorem IsUniversalFibre.exists_isUnitPolydiscAutomorphism (hΨ : IsUniversalFibre w B η y Ψ)
    (hΨ' : IsContractiveFibre w B η Ψ')
    (h : w (Matrix.of fun a b => coeff (Finsupp.single b 1) (Ψ (y a))).det ≤
      w (Matrix.of fun a b => coeff (Finsupp.single b 1) (Ψ' (y a))).det) :
    ∃ τ : Fin m → MvPowerSeries (Fin m) P, IsUnitPolydiscAutomorphism w τ ∧
      (∀ l, constantCoeff (τ l) = 0) ∧ ∀ h, Ψ' h = subst τ (Ψ h) := by
  obtain ⟨τ, hτ, hτΨ, hdet⟩ := hΨ.exists_subst hΨ'
  have h0 : 0 < w (Matrix.of fun a b => coeff (Finsupp.single b 1) (Ψ (y a))).det :=
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hΨ.det_ne_zero)
  have h1 : w (Matrix.of fun a b => coeff (Finsupp.single b 1) (τ a)).det ≤ 1 :=
    LineFlows.valuation_det_le_one w fun l b => (hτ l).2 _
  rw [hdet, map_mul] at h
  refine ⟨τ, ⟨fun l u => (hτ l).2 u, fun l => ?_, le_antisymm h1
    (le_of_mul_le_mul_left ((mul_one _).le.trans h) h0)⟩, fun l => (hτ l).1, hτΨ⟩
  rw [(hτ l).1, map_zero]
  exact zero_lt_one

/-- **The volume equality.** A contractive fibre whose linear part on `y` has a determinant of
absolute value at least that of a universal fibre is universal. -/
theorem IsUniversalFibre.of_valuation_det_le (hΨ : IsUniversalFibre w B η y Ψ)
    (hΨ' : IsContractiveFibre w B η Ψ')
    (h : w (Matrix.of fun a b => coeff (Finsupp.single b 1) (Ψ (y a))).det ≤
      w (Matrix.of fun a b => coeff (Finsupp.single b 1) (Ψ' (y a))).det) :
    IsUniversalFibre w B η y Ψ' := by
  obtain ⟨τ, hτ, hτ0, hτΨ⟩ := hΨ.exists_isUnitPolydiscAutomorphism hΨ' h
  obtain ⟨c, hc, hc0, hcτ, -⟩ := hτ.exists_inverse hτ0
  have hσ : IsUnitSubst w τ := ⟨hτ0, hτ.1, c, hc0, fun l => hc l, hcτ⟩
  have he : unitSubstFibre hσ Ψ = Ψ' := AlgHom.ext fun h => by
    rw [unitSubstFibre_apply, hτΨ h]
  exact he ▸ hΨ.unitSubst hσ

end Volume

section Translate

variable {m : ℕ} {ι : K →ₐ[k] P} {Ψ : K →ₐ[k] MvPowerSeries (Fin m) P}
  (hsc : IsSphericallyComplete w) {a : Fin m → P} (ha : InOpenUnitPolydisc w a)

/-- The values `h ↦ Ψ(h)(a)` of a contractive fibre at a point `a` of the open unit polydisc. -/
noncomputable def valueFibre (hΨ : IsContractiveFibre w B ι Ψ) : K →ₐ[k] P :=
  { valueRingHom hsc (Ψ : K →+* MvPowerSeries (Fin m) P)
      (fun h => isUnitBounded_of_le (hΨ.valuation_coeff_le h)) ha with
    commutes' := fun c => by
      show valueAt w a (Ψ (algebraMap k K c)) = algebraMap k P c
      rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, valueAt_C] }

/-- The value fibre at `h` is the value of `Ψ(h)` at `a`. -/
theorem valueFibre_apply (hΨ : IsContractiveFibre w B ι Ψ) (h : K) :
    valueFibre hsc ha hΨ h = valueAt w a (Ψ h) :=
  rfl

/-- The translates `h ↦ Ψ(h)(X + a)` of a contractive fibre by a point `a` of the open unit
polydisc. -/
noncomputable def translateFibre (hΨ : IsContractiveFibre w B ι Ψ) :
    K →ₐ[k] MvPowerSeries (Fin m) P :=
  have hs := isUnitPolydiscAutomorphism_pointShift ha
  have hb : ∀ h, IsUnitBounded w (Ψ h) := fun h => isUnitBounded_of_le (hΨ.valuation_coeff_le h)
  { toFun := fun h => comp w (pointShift a) (Ψ h)
    map_one' := (congrArg (comp w (pointShift a)) (map_one Ψ)).trans (comp_one _)
    map_mul' := fun f g => (congrArg (comp w (pointShift a)) (map_mul Ψ f g)).trans
      (comp_mul hsc hs.1 hs.2.1 (hb f) (hb g))
    map_zero' := by simpa using comp_C hsc hs.1 hs.2.1 (0 : P)
    map_add' := fun f g => (congrArg (comp w (pointShift a)) (map_add Ψ f g)).trans
      (comp_add hsc hs.1 hs.2.1 (hb f) (hb g))
    commutes' := fun c => by
      show comp w (pointShift a) (Ψ (algebraMap k K c)) = algebraMap k _ c
      rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]
      exact comp_C hsc hs.1 hs.2.1 _ }

/-- The translate fibre at `h` is the translate of `Ψ(h)` by `a`. -/
theorem translateFibre_apply (hΨ : IsContractiveFibre w B ι Ψ) (h : K) :
    translateFibre hsc ha hΨ h = comp w (pointShift a) (Ψ h) :=
  rfl

/-- The translate of a contractive fibre by `a` is contractive for `g ∘ ι`, when `g` is isometric
and carries `ι(h)` to the value `Ψ(h)(a)`. -/
theorem IsContractiveFibre.translateFibre (hΨ : IsContractiveFibre w B ι Ψ) (g : P →ₐ[k] P)
    (hgw : ∀ x, w (g x) = w x) (hg : ∀ h, g (ι h) = valueAt w a (Ψ h)) :
    IsContractiveFibre w B (g.comp ι) (Model.translateFibre hsc ha hΨ) where
  constantCoeff_eq h := by
    rw [translateFibre_apply,
      constantCoeff_comp_pointShift hsc ha (isUnitBounded_of_le (hΨ.valuation_coeff_le h))]
    exact (hg h).symm
  valuation_coeff_le h u := by
    rw [translateFibre_apply]
    exact (valuation_coeff_comp_le (isUnitPolydiscAutomorphism_pointShift ha).1
      (hΨ.valuation_coeff_le h) u).trans (hgw (ι h)).ge
  eq_C h hh := by
    have hgh := hg h
    rw [hΨ.eq_C h hh, valueAt_C] at hgh
    have hs := isUnitPolydiscAutomorphism_pointShift ha
    rw [translateFibre_apply, hΨ.eq_C h hh, comp_C hsc hs.1 hs.2.1]
    exact congrArg C hgh.symm

/-- Over a large valued field of characteristic `p`, some `k`-automorphism `g` trivial on the
graded ring carries `ι(h)` to the value `Ψ(h)(a)` of a contractive fibre. -/
theorem IsContractiveFibre.exists_algEquiv {p : ℕ} [Fact p.Prime] [CharP P p]
    (hP : IsLargeValuedField k w) (hΨ : IsContractiveFibre w B ι Ψ)
    (ha : InOpenUnitPolydisc w a) :
    ∃ g : P ≃ₐ[k] P, IsTrivialOnGraded w g ∧ ∀ h, g (ι h) = valueAt w a (Ψ h) := by
  obtain ⟨r, hr, har⟩ := ha.exists_le
  have hsc := hP.isSphericallyComplete
  have key : ∀ x, x ≠ 0 → w (valueFibre hsc ha hΨ x - ι x) < w (ι x) := fun x hx => by
    have hpos : 0 < w (ι x) :=
      pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ((map_ne_zero ι).2 hx))
    have hv := (hasValueAt_valueAt hsc (hΨ.valuation_coeff_le x) ha).
      valuation_sub_constantCoeff_le (hΨ.valuation_coeff_le x) hr.le har
    rw [hΨ.constantCoeff_eq] at hv
    rw [valueFibre_apply]
    exact hv.trans_lt (mul_lt_of_lt_one_right hpos hr)
  obtain ⟨g, hg, hgφ⟩ :=
    LargeField.exists_algEquiv_comp_eq (p := p) hP ι (valueFibre hsc ha hΨ) key
  exact ⟨g, hg, hgφ⟩

end Translate

end Model

end Singularity
