/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.AxSenTateLarge
import Singularity.Flows.Proof.Action.GapLift
import Singularity.Flows.Proof.Spectrum.RootCoefficients

/-!
# The branch point of a good point

This file is step 6 of the residue points of item F41 of the plan for Statement F (issue #1434).
Let `y` be a good point with gap `δ`, `π ∈ P₀` with `0 < |π| < 1` and `|δ_i| ≤ |π|`, and
`a = δ / π`. The lift `τ : E'(a) → P` of `ρ_z⁻¹` from the field `E' = ρ_z(KK)` keeps absolute
values, and the branch point `γ = τ(a)` is a common zero of the rescaled gap series `G_m(π X)` in
the closed unit polydisc.

The isometry is the uniqueness of the extension of an absolute value from a complete field to an
algebraic extension: `|τ(-)|` and `|-|` are two absolute values on `E'(a)` that agree on `E'`,
because `ρ_z` keeps absolute values. The zeros move along `τ`, which is the identity on `K'` after
`ρ_z`.

## Main results

* `Singularity.IsLargeValuedField.valuation_map_of_isAlgebraic`: a ring map from an algebraic
  extension of a closed subfield `E` of a large valued field that keeps the absolute values on `E`
  keeps all absolute values.
* `Singularity.Model.LevelData.valuation_branchLift`: the lift `τ` keeps absolute values.
* `Singularity.Model.LevelData.branchPoint`: the branch point `γ = τ(a)`.
* `Singularity.Model.LevelData.branchPoint_mem_zeros`: `γ` lies in the closed unit polydisc and
  is a common zero of the `G_m(π X)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace IsLargeValuedField

open Polydisc

variable {k P : Type*} [Field k] [Field P] [Algebra k P] {w : Valuation P ℝ≥0}
  (h : IsLargeValuedField k w)

include h in
/-- A subfield of a large valued field that is closed for `w` is sequentially complete. -/
theorem isSequentiallyComplete_comap_of_isValuedClosed {E : Subfield P}
    (hE : IsValuedClosed w (E : Set P)) : IsSequentiallyComplete (w.comap E.subtype) := by
  intro a ha
  obtain ⟨x, hx⟩ := Arc.isSequentiallyComplete_of_isSphericallyComplete h.isSphericallyComplete
    (fun i => (a i : P)) fun ε hε => by
      obtain ⟨N, hN⟩ := ha ε hε
      exact ⟨N, fun i j hi hj => by simpa using hN i j hi hj⟩
  have hxE : x ∈ E := hE fun ε hε => by
    obtain ⟨N, hN⟩ := hx ε hε
    exact ⟨a N, (a N).2, by rw [Valuation.map_sub_swap]; exact hN N le_rfl⟩
  exact ⟨⟨x, hxE⟩, fun ε hε => by
    obtain ⟨N, hN⟩ := hx ε hε
    exact ⟨N, fun i hi => by simpa using hN i hi⟩⟩

include h in
/-- **Isometry of algebraic lifts.** Let `E` be a subfield of a large valued field `P`, closed for
`w` and with an element of absolute value neither `0` nor `1`, and `L` an algebraic extension of
`E` inside `P`. A ring map `τ : L → P` that keeps the absolute values of the elements of `E`
keeps all absolute values. -/
theorem valuation_map_of_isAlgebraic {E : Subfield P} (hE : IsValuedClosed w (E : Set P))
    (hnt : ∃ e ∈ E, w e ≠ 0 ∧ w e ≠ 1) {L : IntermediateField E P} [Algebra.IsAlgebraic E L]
    (τ : L →+* P) (hτ : ∀ e : E, w (τ (algebraMap E L e)) = w e) (x : L) :
    w (τ x) = w x := by
  obtain ⟨e, he, he0, he1⟩ := hnt
  have key := Spectrum.eq_of_comap_eq_of_isAlgebraic (B := E) (K := L)
    (h.isSequentiallyComplete_comap_of_isValuedClosed hE) ⟨⟨e, he⟩, he0, he1⟩
    (v₁ := w.comap τ) (v₂ := w.comap (algebraMap L P))
    (Valuation.ext fun e => by simpa using hτ e) (Valuation.ext fun e => rfl)
  exact congrArg (fun v : Valuation L ℝ≥0 => v x) key

end IsLargeValuedField

namespace Model

open Polydisc Hull Arc

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n} {κ : QuotientKind}

namespace LevelData

variable (Y : LevelData p w η t j hj κ) {y : Y.T.adjoinClosureSubring →+* P}
  {z₀ : Fin n → P} {z : Fin n ⊕ Fin 0 → P}

/-- **The lift keeps absolute values.** For `π ∈ K'` with `0 < |π| < 1`, the lift
`τ : E'(a) → P` of `ρ_z⁻¹` keeps absolute values. -/
theorem valuation_branchLift (hz : InOpenUnitPolydisc w z) {π : Y.T.K'} (hπ0 : (π : P) ≠ 0)
    (hπ : w (π : P) < 1) (hA : Algebra.IsAlgebraic (Y.gapField hz) (Y.branchField hz y z₀ π))
    (x : Y.branchField hz y z₀ π) : w (Y.branchLift hz hA x) = w x := by
  refine Y.T.isLarge.valuation_map_of_isAlgebraic (Y.isValuedClosed_gapField hz)
    ⟨Y.taylorValueAt hz (Subfield.inclusion Y.T.K'_le π), ⟨_, rfl⟩, ?_, ?_⟩ _ ?_ x
  · rw [Y.valuation_taylorValueAt]
    exact (Valuation.ne_zero_iff w).2 hπ0
  · rw [Y.valuation_taylorValueAt]
    exact hπ.ne
  · rintro ⟨_, e, rfl⟩
    rw [Y.branchLift_taylorValueAt]
    exact (Y.valuation_taylorValueAt hz e).symm

/-- The branch point `γ = τ(a)` of the lift `τ`. -/
def branchPoint (hz : InOpenUnitPolydisc w z) {π : Y.T.K'}
    (hA : Algebra.IsAlgebraic (Y.gapField hz) (Y.branchField hz y z₀ π)) : Fin j → P :=
  fun i => Y.branchLift hz hA
    ⟨Y.gapRoot y z₀ π i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩

variable [Fact p.Prime] [CharP P p] [CharP Y.T.K' p]

/-- **The branch point is a zero.** For `π ∈ P₀` with `0 < |π| < 1` and `|δ_i| ≤ |π|`, the branch
point `γ` lies in the closed unit polydisc and is a common zero of the `G_m(π X)`. -/
theorem branchPoint_mem_zeros
    (hy : IsBoundedCloseToInclusion w Y.T.K' Y.T.adjoinClosureSubring y) (hP : Y.HasPData y z₀)
    {π : Y.T.K'} (hπP : (π : P) ∈ Y.T.P₀) (hπ0 : (π : P) ≠ 0) (hπ : w (π : P) < 1)
    (hδ : ∀ i, w (Y.gapShift y z₀ i) ≤ w (π : P))
    (hA : Algebra.IsAlgebraic (Y.gapField (inOpenUnitPolydisc_tangentPoint hP.1))
      (Y.branchField (inOpenUnitPolydisc_tangentPoint hP.1) y z₀ π)) :
    (∀ i, w (Y.branchPoint _ hA i) ≤ 1) ∧
      ∀ m, valueAt w (Y.branchPoint _ hA) (map Y.T.K'.subtype (Y.scaledGap π m)) = 0 := by
  have hz := inOpenUnitPolydisc_tangentPoint hP.1
  have hiso := Y.valuation_branchLift hz hπ0 hπ hA
  refine ⟨fun i => (hiso _).trans_le (Y.valuation_gapRoot_le hδ i), fun m => ?_⟩
  let L := Y.branchField hz y z₀ π
  let ψ : Y.T.K' →+* L := (algebraMap (Y.gapField hz) L).comp
    ((Y.taylorValueAt hz).rangeRestrictField.comp (Subfield.inclusion Y.T.K'_le))
  have hψ : (Y.branchLift hz hA).comp ψ = Y.T.K'.subtype :=
    RingHom.ext fun c => Y.branchLift_taylorValueAt hz hA _
  have hψP : ∀ c, algebraMap L P (ψ c) = Y.taylorValueAt hz (Subfield.inclusion Y.T.K'_le c) :=
    fun c => rfl
  let a : Fin j → L := fun i =>
    ⟨Y.gapRoot y z₀ π i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩
  have ha : ∀ i, algebraMap L P (a i) = Y.gapRoot y z₀ π i := fun i => rfl
  have h1 : HasValueAt (w.comap (algebraMap L P)) a (map ψ (Y.scaledGap π m)) 0 := fun ε hε => by
    obtain ⟨S, hS⟩ := Y.hasValueAt_gapRoot_scaledGap hy hP hπP hπ0 m ε hε
    refine ⟨S, fun T hT => ?_⟩
    rw [Valuation.comap_apply, map_sub, map_zero, map_sum]
    simpa only [map_mul, coeff_map, Finsupp.prod, map_prod, map_pow, hψP, ha,
      RingHom.comp_apply] using hS T hT
  have h2 := h1.map (Y.branchLift hz hA) fun x => hiso x
  have hm : map (Y.branchLift hz hA) (map ψ (Y.scaledGap π m)) =
      map Y.T.K'.subtype (Y.scaledGap π m) := by
    ext u
    rw [coeff_map, coeff_map, coeff_map, ← hψ, RingHom.comp_apply]
  rw [map_zero, hm] at h2
  exact h2.valueAt_eq

end LevelData

end Model

end Singularity
