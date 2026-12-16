/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.BoundedCurve

/-!
# The curve of maximal pivot

This file is step C1-10a of the canonical subgroup C1 of item F41 (S9) of the plan for the proof of
Statement F (issue #1434). Positions below the diagonal are ordered by the key `levelKey`. The pivot
of a bounded curve other than `1` is the first position below the diagonal, in the key order, at
which its coefficient of `t` is not zero; it exists because a bounded curve over a separable map
whose coefficient of `t` vanishes is `1`.

Over a separably closed field `κ` there is a bounded curve whose pivot has the largest key, and
after the rescaling `t ↦ ρ t` its coefficient of `t` at the pivot is `1`. Its pivot is maximal over
every separable map `T : κ → E`, not only over `κ`: a bounded curve over `T` whose coefficient of `t`
vanishes at every position up to the pivot is `1`. Otherwise its own pivot comes later, and its
specialisation to `κ` (`Singularity.Wound.Stabilizes.exists_specialize`) is a bounded curve over `κ`
with the same pivot, which contradicts maximality.

## Main results

* `Singularity.Wound.CurveLevel.IsBounded.coeff_one_eq_zero_of_le`: the coefficient of `t` of a
  bounded curve vanishes on and above the diagonal.
* `Singularity.Wound.CurveLevel.IsBounded.exists_pivot`: a bounded curve over a separable map other
  than `1` has a pivot.
* `Singularity.Wound.CurveLevel.exists_maxPivot`: the curve of maximal pivot, normalised at its
  pivot, and the maximality over every separable map.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

namespace Singularity

namespace Wound

universe u

variable {m : ℕ} {κ : Type u} [Field κ] {p : ℕ} {J : Set (MvPolynomial (Fin m) κ)}

namespace CurveLevel

variable {L : CurveLevel p J}

/-- The coefficient of `t` of a bounded curve vanishes on and above the diagonal. -/
theorem IsBounded.coeff_one_eq_zero_of_le {E : Type u} [Field E] {T : κ →+* E}
    {c : Matrix (Fin m) (Fin m) E[X]} (hc : L.IsBounded T c) {a l : Fin m} (h : a ≤ l) :
    (c a l).coeff 1 = 0 := by
  unfold IsBounded at hc
  have hu := hc.2.2.1.isLowerUnitriangular L.one_le
  rcases h.lt_or_eq with h | rfl
  · rw [hu.apply_eq_zero h, coeff_zero]
  · simp [hu.2 a, coeff_one]

/-- **The pivot of a bounded curve.** A bounded curve other than `1` over a separable map has a
position below the diagonal where its coefficient of `t` is not zero and before which, in the key
order, it vanishes below the diagonal. -/
theorem IsBounded.exists_pivot [ExpChar κ p] (hp : p.Prime) (hJ : BoundedTotalDegree J)
    {E : Type u} [Field E] [Infinite E] {T : κ →+* E} (hT : IsSeparableHom p T)
    {c : Matrix (Fin m) (Fin m) E[X]} (hc : L.IsBounded T c) (hne : c ≠ 1) :
    ∃ a l : Fin m, l < a ∧ (c a l).coeff 1 ≠ 0 ∧
      ∀ a' l' : Fin m, l' < a' → levelKey a' l' < levelKey a l → (c a' l').coeff 1 = 0 := by
  classical
  obtain ⟨a, l, h⟩ : ∃ a l : Fin m, (c a l).coeff 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (IsBounded.eq_one_of_coeff_one hp hJ hT hc (Matrix.ext fun a l => by simp [h a l]))
  have hla : l < a := by
    by_contra hla
    exact h (hc.coeff_one_eq_zero_of_le (not_lt.1 hla))
  let s := Finset.univ.filter fun x : Fin m × Fin m => x.2 < x.1 ∧ (c x.1 x.2).coeff 1 ≠ 0
  obtain ⟨x, hx, hmin⟩ := s.exists_min_image (fun x => levelKey x.1 x.2) ⟨(a, l), by simp [s, hla, h]⟩
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  refine ⟨x.1, x.2, hx.1, hx.2, fun a' l' hl' hk => ?_⟩
  by_contra h'
  have hle : levelKey x.1 x.2 ≤ levelKey a' l' := hmin (a', l') (by simp [s, hl', h'])
  exact lt_irrefl _ (lt_of_le_of_lt hle hk)

/-- **The curve of maximal pivot** (step C1-10a of the canonical subgroup). Over a separably closed
field `κ` there is a bounded curve `γ` over `κ` with pivot `(a₀, l₀)`, normalised so that its
coefficient of `t` is `1` there, such that every bounded curve over a separable map `T : κ → E`
whose coefficient of `t` vanishes at every position below the diagonal up to `(a₀, l₀)` in the key
order is `1`. -/
theorem exists_maxPivot [IsSepClosed κ] [ExpChar κ p] (hp : p.Prime) (hJ : BoundedTotalDegree J)
    (L : CurveLevel p J) :
    ∃ (γ : Matrix (Fin m) (Fin m) κ[X]) (a₀ l₀ : Fin m), L.IsBounded (RingHom.id κ) γ ∧
      l₀ < a₀ ∧ (γ a₀ l₀).coeff 1 = 1 ∧
      (∀ a l : Fin m, l < a → levelKey a l < levelKey a₀ l₀ → (γ a l).coeff 1 = 0) ∧
      ∀ (E : Type u) [Field E] (T : κ →+* E), IsSeparableHom p T →
        ∀ δ : Matrix (Fin m) (Fin m) E[X], L.IsBounded T δ →
          (∀ a l : Fin m, l < a → levelKey a l ≤ levelKey a₀ l₀ → (δ a l).coeff 1 = 0) →
            δ = 1 := by
  classical
  have := infinite_of_isSepClosed κ
  have hid : IsSeparableHom p (RingHom.id κ) := isSeparableHom_of_surjective p fun x => ⟨x, rfl⟩
  -- the positions that are the pivot of a bounded curve over `κ`
  let P := Finset.univ.filter fun x : Fin m × Fin m => ∃ γ : Matrix (Fin m) (Fin m) κ[X],
    L.IsBounded (RingHom.id κ) γ ∧ x.2 < x.1 ∧ (γ x.1 x.2).coeff 1 ≠ 0 ∧
      ∀ a l : Fin m, l < a → levelKey a l < levelKey x.1 x.2 → (γ a l).coeff 1 = 0
  have hP : P.Nonempty := by
    obtain ⟨γ, hs, h0, hl, hd, hne⟩ := L.exists_curve
    have hb : L.IsBounded (RingHom.id κ) γ := by
      unfold IsBounded
      exact ⟨by rwa [RingHom.comp_id], h0, hl, hd⟩
    obtain ⟨a, l, hla, h1, hmin⟩ := hb.exists_pivot hp hJ hid hne
    exact ⟨(a, l), Finset.mem_filter.2 ⟨Finset.mem_univ _, γ, hb, hla, h1, hmin⟩⟩
  obtain ⟨x, hx, hmax⟩ := P.exists_max_image (fun x => levelKey x.1 x.2) hP
  simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨γ, hb, hlt, h1, hmin⟩ := hx
  have hcoeff : ∀ a l : Fin m,
      ((γ.map (eval₂RingHom C (C ((γ x.1 x.2).coeff 1)⁻¹ * X))) a l).coeff 1 =
        ((γ x.1 x.2).coeff 1)⁻¹ * (γ a l).coeff 1 := fun a l => by
    rw [Matrix.map_apply, coe_eval₂RingHom, coeff_eval₂_C_mul_X, pow_one]
  refine ⟨_, x.1, x.2, hb.rescale ((γ x.1 x.2).coeff 1)⁻¹, hlt, by rw [hcoeff, inv_mul_cancel₀ h1],
    fun a l hla hk => by rw [hcoeff, hmin a l hla hk, mul_zero], ?_⟩
  -- maximality over every separable map
  intro E _ T hT δ hδ hz
  by_contra hne
  have := Infinite.of_injective T T.injective
  obtain ⟨a, l, hla, hδ1, hδmin⟩ := hδ.exists_pivot hp hJ hT hne
  have hgt : levelKey x.1 x.2 < levelKey a l := by
    by_contra h
    exact hδ1 (hz a l hla (not_lt.1 h))
  unfold IsBounded at hδ
  obtain ⟨hs, h0, hl, hd⟩ := hδ
  obtain ⟨c₀, hs₀, hk₀, h⟩ := hs.exists_specialize p hp hJ hT hδ1
  have hb₀ : L.IsBounded (RingHom.id κ) c₀ := by
    unfold IsBounded
    exact ⟨by rwa [RingHom.comp_id], coeffMatrix_zero_eq_one_of_specialize h h0,
      HasLevel.of_specialize h hl, fun a l hal => natDegree_le_of_specialize h (hd a l hal)⟩
  have hmem : (a, l) ∈ P := Finset.mem_filter.2 ⟨Finset.mem_univ _, c₀, hb₀, hla, hk₀,
    fun a' l' hl' hk => coeff_eq_zero_of_specialize h (hδmin a' l' hl' hk)⟩
  have hle : levelKey a l ≤ levelKey x.1 x.2 := hmax _ hmem
  exact lt_irrefl _ (lt_of_le_of_lt hle hgt)

end CurveLevel

end Wound

end Singularity
