/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.DichotomySplit
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.MvPowerSeries.Expand

/-!
# The Frobenius root of a fibre

Let `M' ≤ M` be intermediate fields of `K / k` in characteristic `p`, with `h^q ∈ M'` for every
`h ∈ M`, where `q = p^N`. Let `Φ0 : M' → P[[X]]` be a `k`-algebra map into the series over a
perfect field `P`. The Frobenius root of `Φ0` sends `h ∈ M` to the series `Φ0(h^q)` with the
`q`-th root taken of every coefficient. It is a `k`-algebra map on `M`, because `h ↦ h^q` is a ring
map and the `q`-th root undoes the `q`-th power on the constants.

When `Φ0` is a contractive fibre over `k`, so is its Frobenius root: the constant term of the
root is `η(h^q)^(1/q) = η(h)`, and `|a^(1/q)| ≤ |η(h)|` exactly when `|a| ≤ |η(h)|^q`. On `M'`
the root is the expansion of `Φ0` by `q`, since the `q`-th power of a series in characteristic
`p` is its expansion by `q` with the `q`-th power taken of every coefficient.

This is item F36 (Vis) of the plan for Statement F (issue #1434), step 7 of the model from a
kernel chart.

## Main definitions

* `Singularity.Model.subfieldPowHom`: the ring map `h ↦ h^q` from `M` to `M'`.
* `Singularity.Model.frobeniusRootFibre`: the Frobenius root of `Φ0`.

## Main results

* `Singularity.Model.isContractiveFibre_frobeniusRootFibre`: the root of a contractive fibre over
  `k` is one.
* `Singularity.Model.frobeniusRootFibre_inclusion`: on `M'` the root is the expansion of `Φ0`.
* `Singularity.Model.exists_isContractiveFibre_expand_eq`: the two together.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity.Model

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar K p] [ExpChar P p] [PerfectRing P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P}
  {σ : Type*} {M M' : IntermediateField k K} {N : ℕ}

variable (p N) in
/-- The ring map `h ↦ h^(p^N)` from `M` to an intermediate field `M'` that contains the `p^N`-th
powers of the elements of `M`. -/
def subfieldPowHom (hM : ∀ h ∈ M, h ^ p ^ N ∈ M') : M →+* M' where
  toFun h := ⟨(h : K) ^ p ^ N, hM h h.2⟩
  map_one' := Subtype.ext (one_pow _)
  map_mul' x y := Subtype.ext (mul_pow (x : K) y _)
  map_zero' := Subtype.ext (zero_pow (pow_ne_zero N (expChar_ne_zero K p)))
  map_add' x y := Subtype.ext (add_pow_expChar_pow (x : K) y p N)

theorem coe_subfieldPowHom (hM : ∀ h ∈ M, h ^ p ^ N ∈ M') (h : M) :
    (subfieldPowHom p N hM h : K) = (h : K) ^ p ^ N :=
  rfl

private theorem iterateRoot_pow (x : P) :
    (iterateFrobeniusEquiv P p N).symm.toRingHom (x ^ p ^ N) = x :=
  (iterateFrobeniusEquiv P p N).symm_apply_apply x

private theorem pow_iterateRoot (x : P) :
    (iterateFrobeniusEquiv P p N).symm.toRingHom x ^ p ^ N = x :=
  (iterateFrobeniusEquiv P p N).apply_symm_apply x

variable (p N) in
/-- **The Frobenius root of a fibre.** It sends `h ∈ M` to the series `Φ0(h^(p^N))` with the
`p^N`-th root taken of every coefficient. -/
def frobeniusRootFibre (hM : ∀ h ∈ M, h ^ p ^ N ∈ M') (Φ0 : M' →ₐ[k] MvPowerSeries σ P) :
    M →ₐ[k] MvPowerSeries σ P :=
  { (map (iterateFrobeniusEquiv P p N).symm.toRingHom).comp
      (Φ0.toRingHom.comp (subfieldPowHom p N hM)) with
    commutes' := fun r => by
      show map (σ := σ) (iterateFrobeniusEquiv P p N).symm.toRingHom
        (Φ0 (subfieldPowHom p N hM (algebraMap k M r))) = _
      rw [show subfieldPowHom p N hM (algebraMap k M r) = algebraMap k M' (r ^ p ^ N) from
          Subtype.ext (map_pow (algebraMap k K) r _).symm, AlgHom.commutes,
        MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, MvPowerSeries.map_C,
        map_pow, iterateRoot_pow] }

variable (hM : ∀ h ∈ M, h ^ p ^ N ∈ M') (Φ0 : M' →ₐ[k] MvPowerSeries σ P)

theorem frobeniusRootFibre_apply (h : M) : frobeniusRootFibre p N hM Φ0 h =
    map (iterateFrobeniusEquiv P p N).symm.toRingHom (Φ0 (subfieldPowHom p N hM h)) :=
  rfl

/-- **On `M'` the root is the expansion** of `Φ0` by `p^N`. -/
theorem frobeniusRootFibre_inclusion (hle : M' ≤ M) (h : M') :
    frobeniusRootFibre p N hM Φ0 (IntermediateField.inclusion hle h) =
      expand (p ^ N) (pow_ne_zero N (expChar_ne_zero P p)) (Φ0 h) := by
  have e : subfieldPowHom p N hM (IntermediateField.inclusion hle h) = h ^ p ^ N :=
    Subtype.ext rfl
  have hid : (iterateFrobeniusEquiv P p N).symm.toRingHom.comp (iterateFrobenius P p N) =
      RingHom.id P := RingHom.ext fun x => iterateRoot_pow (p := p) (N := N) x
  rw [frobeniusRootFibre_apply, e, map_pow,
    ← map_iterateFrobenius_expand p (expChar_ne_zero P p) (Φ0 h) N, MvPowerSeries.map_map, hid,
    MvPowerSeries.map_id, RingHom.id_apply]

variable {hM Φ0}

/-- **The root of a contractive fibre over `k` is a contractive fibre over `k`.** -/
theorem isContractiveFibre_frobeniusRootFibre
    (hΦ0 : IsContractiveFibre w ⊥ (η.comp M'.val) Φ0) :
    IsContractiveFibre w ⊥ (η.comp M.val) (frobeniusRootFibre p N hM Φ0) where
  constantCoeff_eq h := by
    rw [frobeniusRootFibre_apply, MvPowerSeries.constantCoeff_map, hΦ0.constantCoeff_eq]
    exact (congrArg (iterateFrobeniusEquiv P p N).symm.toRingHom
      (map_pow η (h : K) (p ^ N))).trans (iterateRoot_pow _)
  valuation_coeff_le h u := by
    rw [frobeniusRootFibre_apply, MvPowerSeries.coeff_map]
    have h2 : w ((iterateFrobeniusEquiv P p N).symm.toRingHom
        (coeff u (Φ0 (subfieldPowHom p N hM h)))) ^ p ^ N ≤ w (η (h : K)) ^ p ^ N := by
      rw [← Valuation.map_pow, ← Valuation.map_pow, ← map_pow η, pow_iterateRoot]
      exact hΦ0.valuation_coeff_le _ u
    exact le_of_pow_le_pow_left₀ (pow_ne_zero N (expChar_ne_zero P p)) zero_le h2
  eq_C h hh := by
    obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hh
    rw [AlgHom.commutes, AlgHom.commutes, MvPowerSeries.algebraMap_apply]

/-- **The Frobenius root** (step 7): a contractive fibre over `k` on `M` that is the expansion of
`Φ0` by `p^N` on `M'`. -/
theorem exists_isContractiveFibre_expand_eq (hle : M' ≤ M) (hM : ∀ h ∈ M, h ^ p ^ N ∈ M')
    (hΦ0 : IsContractiveFibre w ⊥ (η.comp M'.val) Φ0) :
    ∃ R : M →ₐ[k] MvPowerSeries σ P, IsContractiveFibre w ⊥ (η.comp M.val) R ∧
      ∀ h : M', R (IntermediateField.inclusion hle h) =
        expand (p ^ N) (pow_ne_zero N (expChar_ne_zero P p)) (Φ0 h) :=
  ⟨_, isContractiveFibre_frobeniusRootFibre (hM := hM) hΦ0, frobeniusRootFibre_inclusion hM Φ0 hle⟩

end Singularity.Model
