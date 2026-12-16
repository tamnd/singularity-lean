/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Hensel.Closure
import Singularity.Monomialization.OneVariable.Henselian
import Singularity.Valuation.T1HenselExtension

/-!
# Conjugate isometric subfields

Let `Ω` be an algebraically closed field with a valuation `w` with values in `ℝ≥0`, and let `F` be an intermediate field of `Ω / k`. The field `F` is conjugate isometric (`Singularity.Hensel.IsConjIsometric w F`) if conjugate elements over `F` have the same value: `w b = w a` for each `a` integral over `F` and each root `b` of the minimal polynomial of `a`. This file proves that this property is the same as being henselian, in the form the later files use.

* A henselian subfield is conjugate isometric (`Singularity.Hensel.isConjIsometric_of_isHenselianIn`). For separable `a` this is `Singularity.valuation_aeval_eq_of_isConjRoot`. In general a power `a ^ m` is separable, with `b ^ m` a conjugate of it (`exists_isSeparable_pow_isConjRoot`), so `w b ^ m = w a ^ m`.
* So the henselization, the separable limits of `F`, is conjugate isometric (`Singularity.Hensel.isConjIsometric_sepLimits`).
* A conjugate isometric field is its own henselization (`Singularity.Hensel.IsConjIsometric.sepLimits_eq`). A separable limit `a` of `F` outside `F` would have a conjugate `a' ≠ a`. For `c ∈ F` with `w (a - c) < w (a - a')`, the conjugate `a' - c` of `a - c` has the same value, so `w (a - a') ≤ w (a - c)`, a contradiction.
* Hence a conjugate isometric field is henselian, and so is each algebraic extension of it (`Singularity.isHenselianIn_restrictScalars_of_isAlgebraic`), which is again conjugate isometric (`Singularity.Hensel.IsConjIsometric.of_le`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open IntermediateField Polynomial
open scoped NNReal

namespace Singularity.Hensel

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

/-- Conjugates over `F` have the same value: if `a` is integral over `F` and `b` is a root of the minimal polynomial of `a` over `F`, then `w b = w a`. -/
def IsConjIsometric (F : IntermediateField k Ω) : Prop :=
  ∀ a b : Ω, IsIntegral F a → aeval b (minpoly F a) = 0 → w b = w a

variable {w} {F L : IntermediateField k Ω}

/-- Over a conjugate isometric field, conjugates have the same distance to each element of the field. -/
theorem IsConjIsometric.map_sub (h : IsConjIsometric w F) {a b : Ω} (ha : IsIntegral F a)
    (hab : IsConjRoot F a b) (c : F) : w (b - c) = w (a - c) := by
  have h2 := hab.sub_algebraMap c
  rw [IntermediateField.algebraMap_apply] at h2
  refine h _ _ (ha.sub isIntegral_algebraMap) ?_
  rw [show minpoly F (a - c) = minpoly F (b - c) from h2]
  exact minpoly.aeval F _

variable [IsAlgClosed Ω]

/-- **A henselian field is conjugate isometric.** This is Proposition 13.3.2 (H3) of Volume 10, the first half, for an algebraically closed `Ω`. -/
theorem isConjIsometric_of_isHenselianIn (hF : IsHenselianIn w F) : IsConjIsometric w F := by
  intro a b ha hb
  have : HenselianLocalRing (w.valuationSubring.comap (algebraMap F Ω)) := hF
  obtain ⟨m, hm, hsep, hconj⟩ :=
    Monomialization.exists_isSeparable_pow_isConjRoot ha (isConjRoot_of_aeval_eq_zero ha hb)
  have key := valuation_aeval_eq_of_isConjRoot w hsep (IsAlgClosed.splits _) hconj X
  rw [aeval_X, aeval_X, map_pow, map_pow] at key
  exact (pow_left_inj₀ zero_le zero_le hm.ne').1 key

variable (w F) in
/-- The henselization `Singularity.henselization w F` is conjugate isometric. -/
theorem isConjIsometric_henselization : IsConjIsometric w (henselization w F) :=
  isConjIsometric_of_isHenselianIn (isHenselizationIn_henselization w F).isHenselianIn

variable (w F) in
/-- The separable limits of `F`, its henselization, are conjugate isometric. -/
theorem isConjIsometric_sepLimits : IsConjIsometric w (sepLimits w F) := by
  rw [sepLimits_eq_henselization]
  exact isConjIsometric_henselization w F

/-- **A conjugate isometric field is its own henselization.** -/
theorem IsConjIsometric.sepLimits_eq (h : IsConjIsometric w F) : sepLimits w F = F := by
  refine le_antisymm (fun a ha => ?_) (le_sepLimits w F)
  obtain ⟨hs, hl⟩ := mem_sepLimits.1 ha
  by_contra haF
  have hbot : a ∉ (⊥ : Subalgebra F Ω) := fun hb => by
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hb
    exact haF c.2
  obtain ⟨a', hne, hconj⟩ :=
    (notMem_iff_exists_ne_and_isConjRoot hs (IsAlgClosed.splits _)).1 hbot
  obtain ⟨c, hc, hac⟩ := hl (w (a - a')) ((w.pos_iff).2 (sub_ne_zero.2 hne))
  have e := h.map_sub hs.isIntegral hconj ⟨c, hc⟩
  have hle : w (a - a') ≤ w (a - c) := by
    rw [show a - a' = (a - c) - (a' - c) by ring]
    exact (w.map_sub _ _).trans (by rw [e, max_self])
  exact lt_irrefl _ (hac.trans_le hle)

/-- A conjugate isometric field is henselian. -/
theorem IsConjIsometric.isHenselianIn (h : IsConjIsometric w F) : IsHenselianIn w F := by
  have hH := (isHenselizationIn_henselization w F).isHenselianIn
  rwa [← sepLimits_eq_henselization, h.sepLimits_eq] at hH

/-- **Conjugate isometry goes up.** If `F` is conjugate isometric and each element of `L ⊇ F` is integral over `F`, then `L` is conjugate isometric. -/
theorem IsConjIsometric.of_le (h : IsConjIsometric w F) (hFL : F ≤ L)
    (hL : ∀ a ∈ L, IsIntegral F a) : IsConjIsometric w L := by
  set L' := IntermediateField.extendScalars hFL
  have : Algebra.IsAlgebraic F L' := ⟨fun y =>
    (isAlgebraic_algHom_iff L'.val Subtype.val_injective).1 (hL y y.2).isAlgebraic⟩
  have hH := isHenselianIn_restrictScalars_of_isAlgebraic w h.isHenselianIn L'
  rw [IntermediateField.extendScalars_restrictScalars] at hH
  exact isConjIsometric_of_isHenselianIn hH

/-- **Conjugate isometry and henselization.** A subfield of an algebraically closed `Ω` is conjugate isometric if and only if it is its own henselization. -/
theorem isConjIsometric_iff_sepLimits_eq : IsConjIsometric w F ↔ sepLimits w F = F :=
  ⟨IsConjIsometric.sepLimits_eq, fun h => h ▸ isConjIsometric_sepLimits w F⟩

end Singularity.Hensel
