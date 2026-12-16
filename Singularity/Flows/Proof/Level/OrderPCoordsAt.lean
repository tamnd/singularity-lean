/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.OrderPCoords
import Singularity.Flows.Proof.Level.DeckOrderP
import Singularity.Flows.Proof.Level.DeckPointSup

/-!
# Artin-Schreier coordinates for an automorphism of order `p`, centred at a point

This file is step Q3r of Lemma Q of the plan for Statement F (issue #1434). It is step Q3 (`Singularity.Polydisc.exists_coords_of_orderP`) with the displacement measured at a point `b` of the open unit polydisc instead of the origin. Let `τ` be a unit polydisc automorphism over a spherically complete field `P` of characteristic `p`, with `τ^p = id`, and let `π = τ(b)_(a₀) - b_(a₀)` bound the displacement of `τ`. Then there are coordinates `V` of the closed unit polydisc, vanishing at the origin, in which `τ` acts by `V a₀ ↦ V a₀ + π` and fixes the other coordinates.

## Main definitions

* `Singularity.Polydisc.pointShift`: the translation `X ↦ X + b` of the closed unit polydisc.

## Main results

* `Singularity.Polydisc.isUnitPolydiscAutomorphism_pointShift`: a translation by a point of the open unit polydisc is an automorphism of the closed unit polydisc.
* `Singularity.Polydisc.constantCoeff_comp`: the constant term of `f ∘ δ` is the value of `f` at `δ(0)`.
* `Singularity.Polydisc.IsUnitPolydiscAutomorphism.iterate`: the iterates of an automorphism are automorphisms.
* `Singularity.Polydisc.exists_coords_of_orderP_at`: the coordinates `V`.

## Proof

Conjugate `τ` by the translation `T = X + b`: the family `τ' = T⁻¹ ∘ τ ∘ T`, that is `τ'(x) = τ(x + b) - b`, is an automorphism of order `p` with `τ'(0)_(a₀) = π`, and `τ' - X = (τ - X) ∘ T` has the same bound `|π|` on its coefficients. Step Q3 gives coordinates `V'` for `τ'`, and `V = V' ∘ T⁻¹` minus its constant terms are coordinates for `τ`, since `T⁻¹ ∘ τ = τ' ∘ T⁻¹`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

section Shift

/-- The translation `X ↦ X + b` of the closed unit polydisc. -/
def pointShift (b : Fin j → P) : Fin j → MvPowerSeries (Fin j) P :=
  fun m => X m + C (b m)

/-- A translation by a point of the open unit polydisc is an automorphism of the closed unit
polydisc. -/
theorem isUnitPolydiscAutomorphism_pointShift {b : Fin j → P} (hb : InOpenUnitPolydisc w b) :
    IsUnitPolydiscAutomorphism w (pointShift b) := by
  classical
  have hX := isUnitPolydiscAutomorphism_X (P := P) w (j := j)
  refine ⟨fun m u => ?_, fun m => by simpa [pointShift] using hb m, ?_⟩
  · rw [pointShift, map_add]
    exact (w.map_add _ _).trans (max_le (hasIntegralCoeffs_X w m u) (hasIntegralCoeffs_C (hb m).le u))
  · have e : (Matrix.of fun a c => coeff (Finsupp.single c 1) (pointShift b a)) =
        Matrix.of fun a c => coeff (Finsupp.single c 1) (X a : MvPowerSeries (Fin j) P) := by
      ext a c
      simp [pointShift, coeff_C]
    rw [e]
    exact hX.2.2

variable (hsc : IsSphericallyComplete w) {δ : Fin j → MvPowerSeries (Fin j) P}
include hsc

/-- Composing `X m + C c` with `δ` gives `δ m + C c`. -/
theorem comp_X_add_C (hδ : ∀ m, HasIntegralCoeffs w (δ m)) (hδ0 : ∀ m, w (constantCoeff (δ m)) < 1)
    (m : Fin j) (c : P) : comp w δ (X m + C c) = δ m + C c := by
  rw [comp_add hsc hδ hδ0 (hasIntegralCoeffs_X w m).isUnitBounded
    (isUnitBounded_of_le (C := w c) fun u => by rw [coeff_C]; split_ifs <;> simp),
    comp_X_apply, comp_C hsc hδ hδ0]

/-- Composing a translation with `δ` translates `δ`. -/
theorem compFamily_pointShift (hδ : ∀ m, HasIntegralCoeffs w (δ m))
    (hδ0 : ∀ m, w (constantCoeff (δ m)) < 1) (b : Fin j → P) :
    compFamily w δ (pointShift b) = fun m => δ m + C (b m) :=
  funext fun m => comp_X_add_C hsc hδ hδ0 m (b m)

/-- The constant term of `f ∘ δ` is the value of `f` at `δ(0)`. -/
theorem constantCoeff_comp (hδ : ∀ m, HasIntegralCoeffs w (δ m))
    (hδ0 : ∀ m, w (constantCoeff (δ m)) < 1) {f : MvPowerSeries (Fin j) P}
    (hf : IsUnitBounded w f) :
    constantCoeff (comp w δ f) = valueAt w (fun m => constantCoeff (δ m)) f := by
  have h0 : InOpenUnitPolydisc w (0 : Fin j → P) := fun i => by simp
  have h := valueAt_comp hsc hδ hδ0 hf h0
  simp only [(hasValueAt_zero _).valueAt_eq] at h
  exact h

omit hsc in
/-- Associativity of composition for automorphisms of the closed unit polydisc. -/
theorem IsUnitPolydiscAutomorphism.comp_compFamily (hsc : IsSphericallyComplete w)
    {δ' : Fin j → MvPowerSeries (Fin j) P} (hδ : IsUnitPolydiscAutomorphism w δ)
    (hδ' : IsUnitPolydiscAutomorphism w δ') {f : MvPowerSeries (Fin j) P}
    (hf : IsUnitBounded w f) : comp w (Polydisc.compFamily w δ δ') f = comp w δ (comp w δ' f) :=
  Polydisc.comp_compFamily hsc (fun m => hδ.1 m) hδ.2.1 (fun m => hδ'.1 m) hδ'.2.1 hf

omit hsc in
/-- The iterates of an automorphism of the closed unit polydisc are automorphisms. -/
theorem IsUnitPolydiscAutomorphism.iterate (hsc : IsSphericallyComplete w)
    (hδ : IsUnitPolydiscAutomorphism w δ) (k : ℕ) :
    IsUnitPolydiscAutomorphism w ((Polydisc.compFamily w δ)^[k] fun m => X m) := by
  induction k with
  | zero => exact isUnitPolydiscAutomorphism_X w
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hδ.compFamily hsc ih

end Shift

section Coords

variable {p : ℕ} [Fact p.Prime] [CharP P p] {τ : Fin j → MvPowerSeries (Fin j) P} {a₀ : Fin j}
  {π : P}

/-- **Artin-Schreier coordinates centred at a point** (step Q3r of Lemma Q). If `τ^p = id`, `b` is
a point of the open unit polydisc, `π = τ(b)_(a₀) - b_(a₀)` and the displacement of `τ` is at most
`|π|`, there are coordinates `V` of the closed unit polydisc, vanishing at the origin, with
`τ* (V a₀) = V a₀ + π` and `τ* (V c) = V c` for `c ≠ a₀`. -/
theorem exists_coords_of_orderP_at (hsc : IsSphericallyComplete w)
    (hτ : IsUnitPolydiscAutomorphism w τ) (hπ0 : π ≠ 0) (hdisp : displacementNorm w τ ≤ w π)
    (hp : (compFamily w τ)^[p] (fun m => X m) = fun m => X m) {b : Fin j → P}
    (hb : InOpenUnitPolydisc w b) (hπ : valueAt w b (τ a₀) - b a₀ = π) :
    ∃ V : Fin j → MvPowerSeries (Fin j) P, IsUnitPolydiscAutomorphism w V ∧
      (∀ m, constantCoeff (V m) = 0) ∧ comp w τ (V a₀) = V a₀ + C π ∧
      ∀ c, c ≠ a₀ → comp w τ (V c) = V c := by
  classical
  -- the translations `T = X + b` and `T' = X - b`
  have hb' : InOpenUnitPolydisc w (-b) := fun m => by simpa using hb m
  set T := pointShift b with hTdef
  set T' := pointShift (-b) with hT'def
  have hT := isUnitPolydiscAutomorphism_pointShift hb
  have hT' := isUnitPolydiscAutomorphism_pointShift hb'
  have hTT' : compFamily w T T' = fun m => X m := by
    rw [hT'def, compFamily_pointShift hsc hT.1 hT.2.1]
    ext1 m
    simp [pointShift]
  have hT'T : compFamily w T' T = fun m => X m := by
    rw [hTdef, compFamily_pointShift hsc hT'.1 hT'.2.1]
    ext1 m
    simp [pointShift]
  have hτi : ∀ m, HasIntegralCoeffs w (τ m) := hτ.1
  -- the conjugate `τ' = T⁻¹ ∘ τ ∘ T`
  set τ' := compFamily w T (compFamily w τ T') with hτ'def
  have hτ' : IsUnitPolydiscAutomorphism w τ' := hT.compFamily hsc (hτ.compFamily hsc hT')
  have hτT' : compFamily w τ T' = fun m => τ m + C (-b m) := by
    rw [hT'def, compFamily_pointShift hsc hτ.1 hτ.2.1]
    rfl
  have hτ'm : ∀ m, τ' m = comp w T (τ m) + C (-b m) := fun m => by
    rw [hτ'def, compFamily, hτT', comp_add hsc hT.1 hT.2.1 (hτi m).isUnitBounded
      (isUnitBounded_of_le (C := w (-b m)) fun u => by rw [coeff_C]; split_ifs <;> simp),
      comp_C hsc hT.1 hT.2.1]
  have hTX : ∀ m, comp w T (X m) = X m + C (b m) := fun m => by
    rw [comp_X_apply]
    rfl
  -- `τ'` is centred: `τ'(0)_(a₀) = π`
  have hπ' : constantCoeff (τ' a₀) = π := by
    rw [hτ'm, map_add, constantCoeff_comp hsc hT.1 hT.2.1 (hτi a₀).isUnitBounded, constantCoeff_C,
      ← hπ, sub_eq_add_neg]
    congr 2
    ext1 m
    simp [pointShift]
  -- the displacement of `τ'` is at most `|π|`
  have hdisp' : displacementNorm w τ' ≤ w π := by
    refine Real.iSup_le (fun m => unitNorm_le_of_forall_le (w π).2 fun u => ?_) (w π).2
    have e : τ' m - X m = comp w T (τ m - X m) := by
      rw [hτ'm, comp_sub hsc hT.1 hT.2.1 (hτi m).isUnitBounded
        (hasIntegralCoeffs_X w m).isUnitBounded, hTX, map_neg]
      ring
    rw [e]
    exact_mod_cast valuation_coeff_comp_le hT.1
      (valuation_coeff_sub_X_le_of_displacementNorm_le hτi hdisp m) u
  -- `T⁻¹ ∘ τ = τ' ∘ T⁻¹`
  have hconj : compFamily w τ T' = compFamily w T' τ' := by
    ext1 m
    change comp w τ (T' m) = comp w T' (comp w T (comp w τ (T' m)))
    rw [← IsUnitPolydiscAutomorphism.comp_compFamily hsc hT' hT
        (HasIntegralCoeffs.comp hτi (hT'.1 m)).isUnitBounded, hT'T,
      comp_X]
  -- `T⁻¹ ∘ τ^k = τ'^k ∘ T⁻¹`
  have hiter : ∀ k, compFamily w ((compFamily w τ)^[k] fun m => X m) T' =
      compFamily w T' ((compFamily w τ')^[k] fun m => X m) := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      rw [compFamily_X_left, compFamily_X_right]
    | succ k ih =>
      have hk := IsUnitPolydiscAutomorphism.iterate hsc hτ k
      have hk' := IsUnitPolydiscAutomorphism.iterate hsc hτ' k
      ext1 m
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      calc comp w (compFamily w τ ((compFamily w τ)^[k] fun m => X m)) (T' m)
          = comp w τ (comp w ((compFamily w τ)^[k] fun m => X m) (T' m)) :=
            IsUnitPolydiscAutomorphism.comp_compFamily hsc hτ hk
              (HasIntegralCoeffs.isUnitBounded (hT'.1 m))
        _ = comp w τ (comp w T' (((compFamily w τ')^[k] fun m => X m) m)) := by
            rw [← compFamily, ih, compFamily]
        _ = comp w (compFamily w T' τ') (((compFamily w τ')^[k] fun m => X m) m) := by
            rw [← hconj, IsUnitPolydiscAutomorphism.comp_compFamily hsc hτ hT'
              (HasIntegralCoeffs.isUnitBounded (hk'.1 m))]
        _ = comp w T' (comp w τ' (((compFamily w τ')^[k] fun m => X m) m)) :=
            IsUnitPolydiscAutomorphism.comp_compFamily hsc hT' hτ'
              (HasIntegralCoeffs.isUnitBounded (hk'.1 m))
  -- `τ'` has order dividing `p`
  have hp' : (compFamily w τ')^[p] (fun m => X m) = fun m => X m := by
    have h := hiter p
    rw [hp, compFamily_X_left] at h
    have hk' := IsUnitPolydiscAutomorphism.iterate hsc hτ' p
    ext1 m
    calc ((compFamily w τ')^[p] fun m => X m) m
        = comp w (compFamily w T T') (((compFamily w τ')^[p] fun m => X m) m) := by
          rw [hTT', comp_X]
      _ = comp w T (T' m) := by
          rw [IsUnitPolydiscAutomorphism.comp_compFamily hsc hT hT'
            (HasIntegralCoeffs.isUnitBounded (hk'.1 m)), h]
          rfl
      _ = X m := by
          change compFamily w T T' m = X m
          rw [hTT']
  -- the coordinates `V'` of `τ'`, and `V = V' ∘ T⁻¹` minus its constant terms
  obtain ⟨V', hV', -, hV'a, hV'b⟩ := exists_coords_of_orderP hsc hτ' hπ0 hdisp' hp' hπ'
  set U := compFamily w T' V' with hUdef
  have hU : IsUnitPolydiscAutomorphism w U := hT'.compFamily hsc hV'
  have hτU : ∀ m, comp w τ (U m) = comp w T' (comp w τ' (V' m)) := fun m => by
    change comp w τ (comp w T' (V' m)) = _
    have h1 := IsUnitPolydiscAutomorphism.comp_compFamily hsc hτ hT'
      (HasIntegralCoeffs.isUnitBounded (hV'.1 m))
    have h2 := IsUnitPolydiscAutomorphism.comp_compFamily hsc hT' hτ'
      (HasIntegralCoeffs.isUnitBounded (hV'.1 m))
    rw [hconj] at h1
    exact h1.symm.trans h2
  have hτC : ∀ c : P, comp w τ (C c) = C c := comp_C hsc hτi hτ.2.1
  refine ⟨fun m => U m - C (constantCoeff (U m)), IsUnitPolydiscAutomorphism.sub_constantCoeff hU,
    fun m => by simp,
    ?_, fun c hc => ?_⟩
  · rw [comp_sub hsc hτi hτ.2.1 (HasIntegralCoeffs.isUnitBounded (hU.1 a₀))
      (isUnitBounded_of_le (C := 1) (hasIntegralCoeffs_C (hU.2.1 a₀).le)), hτC, hτU, hV'a,
      comp_add hsc hT'.1 hT'.2.1 (HasIntegralCoeffs.isUnitBounded (hV'.1 a₀))
        (isUnitBounded_of_le (C := w π) fun u => by rw [coeff_C]; split_ifs <;> simp),
      comp_C hsc hT'.1 hT'.2.1]
    change comp w T' (V' a₀) + C π - _ = comp w T' (V' a₀) - _ + C π
    ring
  · rw [comp_sub hsc hτi hτ.2.1 (HasIntegralCoeffs.isUnitBounded (hU.1 c))
      (isUnitBounded_of_le (C := 1) (hasIntegralCoeffs_C (hU.2.1 c).le)), hτC, hτU, hV'b c hc]
    rfl

end Coords

end Polydisc

end Singularity
