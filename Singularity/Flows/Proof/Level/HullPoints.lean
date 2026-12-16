/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.NullValues
import Singularity.Flows.Proof.Level.Hull
import Singularity.Flows.Proof.Large.Graded

/-!
# Points of the closed unit polydisc for a strict expansion

This file is part of item F20b of the plan for Statement F (issue #1434). Let
`ex : M → P[[X_0, ..., X_{m-1}]]` be a strict expansion of `η` (`Singularity.Hull.IsStrictExpansion`):
every `ex(h)` is restricted on the closed unit polydisc, its constant term is `η(h)`, and for
`h ≠ 0` every other coefficient is smaller than `|η(h)|`. Every polydisc hull gives one
(`Singularity.Hull.PolydiscHull.isStrictExpansion`). For a big extension `E` of `P` and a point `z`
of the closed unit polydisc of `E`, the values `ex(h)(z)` are `g(η(h))` for a `k`-automorphism `g`
of `E` that is trivial on the graded ring. These are the first two parts of the field
`exists_equiv` of a polydisc hull.

## Main results

* `Singularity.Hull.IsStrictExpansion.valueHom`: the evaluation `h ↦ ex(h)(z)`, a `k`-algebra map.
* `Singularity.Hull.IsStrictExpansion.valuation_valueHom_sub_lt`: `|ex(h)(z) - η(h)| < |η(h)|` for
  `h ≠ 0`.
* `Singularity.Hull.IsStrictExpansion.exists_algEquiv_hasValueAt`: the automorphism `g`.

## The argument

The values `ex(h)(z)` exist and are multiplicative by `Level/NullValues.lean`, so
`h ↦ ex(h)(z)` is a `k`-algebra map `φ`. For `h ≠ 0` only finitely many coefficients of `ex(h)`
are at least `|η(h)| / 2`, and the nonconstant ones among them are below `|η(h)|`, so a single
`c' < |η(h)|` bounds every nonconstant coefficient. Then `|φ(h) - η(h)| ≤ c'`. The extension
theorem for embeddings close to `η` in a large valued field
(`Singularity.LargeField.exists_algEquiv_comp_eq`) gives `g` with `g ∘ η = φ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Hull

open Polydisc

section Strict

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]

/-- The map `ex : M → P[[X_0, ..., X_{m-1}]]` is a strict expansion of `η` for the absolute value
`w`: every `ex(h)` is restricted on the closed unit polydisc, its constant term is `η(h)`, and for
`h ≠ 0` every other coefficient of `ex(h)` has absolute value less than `|η(h)|`. -/
structure IsStrictExpansion (w : Valuation P ℝ≥0) (η : K →ₐ[k] P) {M : IntermediateField k K}
    {m : ℕ} (ex : M →ₐ[k] MvPowerSeries (Fin m) P) : Prop where
  /-- Every `ex(h)` is restricted on the closed unit polydisc. -/
  isUnitRestricted : ∀ h, IsUnitRestricted w (ex h)
  /-- The constant term of `ex(h)` is `η(h)`. -/
  constantCoeff_eq : ∀ h, constantCoeff (ex h) = η h
  /-- For `h ≠ 0` the nonconstant coefficients of `ex(h)` are smaller than `|η(h)|`. -/
  valuation_coeff_lt : ∀ h : M, h ≠ 0 → ∀ u, u ≠ 0 → w (coeff u (ex h)) < w (η h)

variable {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}

/-- The expansion of a polydisc hull is strict. -/
theorem PolydiscHull.isStrictExpansion {B₀ : IntermediateField k K}
    (H : PolydiscHull w η M B₀ m) : IsStrictExpansion w η H.ex :=
  ⟨H.isUnitRestricted, H.constantCoeff_ex, H.valuation_coeff_lt⟩

namespace IsStrictExpansion

variable {ex : M →ₐ[k] MvPowerSeries (Fin m) P} (hE : IsStrictExpansion w η ex)
  (E : BigIsometricExtension k w) {z : Fin m → E.Q} (hz : ∀ l, E.val (z l) ≤ 1)

include hE

/-- The coefficients of the image of `ex(h)` in a big extension tend to `0`. -/
theorem tendsToZero_coeff_map (h : M) :
    TendsToZero E.val fun u => coeff u (MvPowerSeries.map (E.i : P →+* E.Q) (ex h)) :=
  (hE.isUnitRestricted h).tendsToZero_coeff.coeff_map _ fun x => E.val_i x

include hz

/-- The image of `ex(h)` in a big extension has a value at every point `z` of the closed unit
polydisc. -/
theorem hasValueAt_valueAt (h : M) :
    HasValueAt E.val z (MvPowerSeries.map (E.i : P →+* E.Q) (ex h))
      (valueAt E.val z (MvPowerSeries.map (E.i : P →+* E.Q) (ex h))) := by
  obtain ⟨y, hy⟩ := exists_hasValueAt_of_tendsToZero E.isLarge.isSphericallyComplete
    (hE.tendsToZero_coeff_map E h) hz
  rwa [hy.valueAt_eq]

/-- The evaluation `h ↦ ex(h)(z)` at a point `z` of the closed unit polydisc of a big extension,
a `k`-algebra map `M → E`. -/
def valueHom : M →ₐ[k] E.Q where
  toFun h := valueAt E.val z (MvPowerSeries.map (E.i : P →+* E.Q) (ex h))
  map_one' := by simpa using (hasValueAt_C (w := E.val) z (1 : E.Q)).valueAt_eq
  map_mul' x y := by
    simp only [map_mul]
    exact (HasValueAt.mul_of_tendsToZero E.isLarge.isSphericallyComplete
      (hE.tendsToZero_coeff_map E x) (hE.tendsToZero_coeff_map E y) hz
      (hE.hasValueAt_valueAt E hz x) (hE.hasValueAt_valueAt E hz y)).valueAt_eq
  map_zero' := by simpa using (hasValueAt_C (w := E.val) z (0 : E.Q)).valueAt_eq
  map_add' x y := by
    simp only [map_add]
    exact ((hE.hasValueAt_valueAt E hz x).add (hE.hasValueAt_valueAt E hz y)).valueAt_eq
  commutes' c := by
    simp only [AlgHom.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.map_C,
      AlgHom.coe_toRingHom, valueAt_C]

/-- `ex(h)` has the value `φ(h)` at `z`, for the evaluation `φ`. -/
theorem hasValueAt_valueHom (h : M) :
    HasValueAt E.val z (MvPowerSeries.map (E.i : P →+* E.Q) (ex h)) (hE.valueHom E hz h) :=
  hE.hasValueAt_valueAt E hz h

/-- **Strict closeness.** For `h ≠ 0` the value `ex(h)(z)` is within less than `|η(h)|` of
`η(h)`. -/
theorem valuation_valueHom_sub_lt {h : M} (h0 : h ≠ 0) :
    E.val (hE.valueHom E hz h - E.i (η h)) < E.val (E.i (η h)) := by
  have hη : 0 < w (η h) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2
    ((map_ne_zero η).2 fun e => h0 (Subtype.ext e)))
  -- One bound `c' < |η(h)|` for all nonconstant coefficients.
  obtain ⟨c', hc', hle⟩ := (hE.tendsToZero_coeff_map E h).exists_lt_forall_le 0 hη
    fun u hu => by
      show E.val (coeff u (MvPowerSeries.map (E.i : P →+* E.Q) (ex h))) < w (η h)
      rw [MvPowerSeries.coeff_map]
      exact (E.val_i _).trans_lt (hE.valuation_coeff_lt h h0 u hu)
  -- Remove the constant term.
  set a : E.Q := (E.i : P →+* E.Q) (η h)
  have hv := (hE.hasValueAt_valueHom E hz h).add (hasValueAt_C z (-a))
  have hc : constantCoeff (MvPowerSeries.map (E.i : P →+* E.Q) (ex h)) = a := by
    rw [← coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map,
      coeff_zero_eq_constantCoeff_apply,
      hE.constantCoeff_eq]
  have hb : ∀ u, E.val (coeff u (MvPowerSeries.map (E.i : P →+* E.Q) (ex h) + C (-a))) ≤ c' := by
    intro u
    by_cases hu : u = 0
    · subst hu
      rw [map_add, coeff_zero_eq_constantCoeff_apply, hc, coeff_zero_C, add_neg_cancel, map_zero]
      exact zero_le
    · rw [map_add, coeff_C, ite_eq_right hu, add_zero]
      exact hle u hu
  have hsub := HasValueAt.valuation_sub_constantCoeff_le hb le_rfl hz hv
  rw [map_add, hc, constantCoeff_C, add_neg_cancel, sub_zero, mul_one, ← sub_eq_add_neg] at hsub
  calc E.val (hE.valueHom E hz h - E.i (η h)) ≤ c' := hsub
    _ < w (η h) := hc'
    _ = E.val (E.i (η h)) := (E.val_i _).symm

/-- **Points of the closed unit polydisc.** Let `ex` be a strict expansion of `η` over a field
`P` of characteristic `p`. For every big extension `E` of `P` and every point `z` of the closed
unit polydisc of `E` there is a `k`-automorphism `g` of `E`, trivial on the graded ring, with
`ex(h)(z) = g(η(h))` for every `h`. -/
theorem exists_algEquiv_hasValueAt {p : ℕ} [Fact p.Prime] [CharP P p] :
    ∃ g : E.Q ≃ₐ[k] E.Q, IsTrivialOnGraded E.val g ∧
      ∀ h : M, HasValueAt E.val z (MvPowerSeries.map (E.i : P →+* E.Q) (ex h)) (g (E.i (η h))) := by
  have : CharP E.Q p := charP_of_injective_ringHom (E.i : P →+* E.Q).injective p
  obtain ⟨g, hg, hgφ⟩ := LargeField.exists_algEquiv_comp_eq E.isLarge
    ((E.i.comp η).comp M.val) (hE.valueHom E hz) fun x hx => hE.valuation_valueHom_sub_lt E hz hx
  refine ⟨g, hg, fun h => ?_⟩
  rw [show g (E.i (η h)) = hE.valueHom E hz h from hgφ h]
  exact hE.hasValueAt_valueHom E hz h

end IsStrictExpansion

/-- **Points of a polydisc hull.** For every point `z` of the closed unit polydisc of a big
extension there is a `k`-automorphism `g`, trivial on the graded ring, with `ex(h)(z) = g(η(h))`
for every `h`; this uses only the strictness of the expansion of the hull. -/
theorem PolydiscHull.exists_algEquiv_hasValueAt {p : ℕ} [Fact p.Prime] [CharP P p]
    {B₀ : IntermediateField k K} (H : PolydiscHull w η M B₀ m) (E : BigIsometricExtension k w)
    {z : Fin m → E.Q} (hz : ∀ l, E.val (z l) ≤ 1) :
    ∃ g : E.Q ≃ₐ[k] E.Q, IsTrivialOnGraded E.val g ∧
      ∀ h : M, HasValueAt E.val z (MvPowerSeries.map (E.i : P →+* E.Q) (H.ex h)) (g (E.i (η h))) :=
  H.isStrictExpansion.exists_algEquiv_hasValueAt (p := p) E hz

end Strict

end Hull

end Singularity
