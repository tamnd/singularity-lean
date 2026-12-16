/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Localization.AsSubring

/-!
# The subring `R[1/a]` of the fraction field

For Statement P (node SG0V10110G), on issue #1432: the subring that the flow clause of closure frames reads the
flows on. Let `R` be a domain with fraction field `K` and `a ≠ 0` in `R`. Then `awayOfField K a ha` is the
localization `R[1/a]` as an `R`-subalgebra of `K`, built by `Localization.subalgebra.ofField` at the powers of `a`,
so it carries the `IsLocalization` instance. A ring map `ψ : R → L` to a field with `ψ a ≠ 0` extends to it in
exactly one way. The closure frames use it with `R` the local ring of `X` at a point and `a` a generator of the
boundary there.

## Main results

* `Singularity.awayOfField`: the subalgebra `R[1/a]` of `K`.
* `Singularity.mem_awayOfField`: its elements are the quotients `b / a ^ n`.
* `Singularity.liftAwayOfField`, `Singularity.liftAwayOfField_unique`: the extension of a ring map `ψ` with
  `ψ a ≠ 0`, and its uniqueness.
-/

namespace Singularity

variable {R : Type*} (K : Type*) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  (a : R) (ha : a ≠ 0)

/-- The subring `R[1/a]` of the fraction field `K`: the localization of `R` at the powers of `a`, as an
`R`-subalgebra of `K`. -/
noncomputable def awayOfField : Subalgebra R K :=
  Localization.subalgebra.ofField K (Submonoid.powers a) (powers_le_nonZeroDivisors_of_noZeroDivisors ha)

instance isLocalization_awayOfField : IsLocalization (Submonoid.powers a) (awayOfField K a ha) :=
  Localization.subalgebra.isLocalization_ofField K _ _

variable {K a ha}

/-- The elements of `R[1/a]` are the quotients `b / a ^ n` with `b ∈ R`. -/
theorem mem_awayOfField {x : K} :
    x ∈ awayOfField K a ha ↔ ∃ (b : R) (n : ℕ), x = algebraMap R K b * (algebraMap R K a ^ n)⁻¹ := by
  change (∃ (b s : R) (_ : s ∈ Submonoid.powers a), x = algebraMap R K b * (algebraMap R K s)⁻¹) ↔ _
  constructor
  · rintro ⟨b, s, hs, rfl⟩
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hs
    exact ⟨b, n, by rw [map_pow]⟩
  · rintro ⟨b, n, rfl⟩
    exact ⟨b, a ^ n, ⟨n, rfl⟩, by rw [map_pow]⟩

/-- The inverse of `a` lies in `R[1/a]`. -/
theorem inv_algebraMap_mem_awayOfField : (algebraMap R K a)⁻¹ ∈ awayOfField K a ha :=
  mem_awayOfField.2 ⟨1, 1, by rw [map_one, one_mul, pow_one]⟩

variable (K a ha) {L : Type*} [Field L] (ψ : R →+* L)

/-- The extension to `R[1/a]` of a ring map `ψ : R → L` to a field with `ψ a ≠ 0`. -/
noncomputable def liftAwayOfField (hψ : ψ a ≠ 0) : awayOfField K a ha →+* L :=
  IsLocalization.lift (M := Submonoid.powers a) (g := ψ) fun y => by
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).1 y.2
    rw [← hn, map_pow]
    exact (pow_ne_zero n hψ).isUnit

variable {K a ha ψ} {hψ : ψ a ≠ 0}

/-- The extension `liftAwayOfField` agrees with `ψ` on `R`. -/
theorem liftAwayOfField_algebraMap (b : R) :
    liftAwayOfField K a ha ψ hψ (algebraMap R (awayOfField K a ha) b) = ψ b :=
  IsLocalization.lift_eq _ b

/-- A ring map on `R[1/a]` that agrees with `ψ` on `R` is the extension `liftAwayOfField`. -/
theorem liftAwayOfField_unique {ρ : awayOfField K a ha →+* L} (hρ : ∀ b, ρ (algebraMap R _ b) = ψ b) :
    ρ = liftAwayOfField K a ha ψ hψ :=
  (IsLocalization.lift_unique _ hρ).symm

end Singularity
