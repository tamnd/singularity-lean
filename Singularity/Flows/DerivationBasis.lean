/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Taylor
import Singularity.Monomialization.PBasis.Kunz

/-!
# The derivations of a `p`-basis

This file completes Corollary 18.2.6(c) of Volume 10. Let `B` be a finite `p`-basis of `K`. The coefficient of `X_b` in the Taylor map `T_B` is the derivation `∂_b` (`Singularity.IsRingPBasis.coeff_single_taylor`), and `∂_b b' = δ_{b b'}` (`Singularity.IsRingPBasis.derivation_coord`). Here we prove the second half of (c): the `∂_b` form the basis of `Der(K)` dual to `B`.

The proof goes through the differentials. The `db` form a basis of `Ω_K` (`Singularity.IsRingPBasis.kaehlerBasis`), and `Der(K) = Hom_K(Ω_K, K)`, so the dual basis of `(db)` is a basis of `Der(K)`. Its member at `b` takes `db'` to `δ_{b b'}`, so it is `∂_b`. The statements hold for a `p`-basis of any ring `R` of characteristic `p`, with `Der(R)` the absolute derivations `Derivation ℤ R R`.

## Main definitions

* `Singularity.IsRingPBasis.derivationBasis`: the basis `(∂_b)` of `Der(R)`.

## Main results

* `Singularity.IsRingPBasis.derivationBasis_apply`: Corollary 18.2.6(c), the member at `b` of the basis is the derivation `∂_b` of the `p`-basis.
* `Singularity.IsRingPBasis.derivationBasis_repr`: the basis is dual to `B`, the coordinate of `D` at `b` is `D b`.
* `Singularity.IsRingPBasis.eq_sum_derivation`: every derivation is `D = ∑_b D(b) ∂_b`.
* `Singularity.IsRingPBasis.coeff_single_taylor_eq_derivationBasis`: Corollary 18.2.6(c), the coefficient of `X_b` in `T_B` is the member at `b` of the basis.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity

namespace IsRingPBasis

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]
  [CharP R p] {x : ι → R}

omit [Fintype ι] [DecidableEq ι] in
/-- Every integer is a `p`-th power in a ring of characteristic `p`. -/
theorem exists_pow_eq_algebraMap_int (a : ℤ) : ∃ b : R, b ^ p = algebraMap ℤ R a :=
  ⟨a, by rw [← frobenius_def, map_intCast, eq_intCast]⟩

/-- Corollary 18.2.6(c): the derivations `∂_b` of a finite `p`-basis form a basis of `Der(R)`. It is the dual basis of the basis `(db)` of `Ω_R`, through `Der(R) = Hom_R(Ω_R, R)`. -/
noncomputable def derivationBasis (hB : IsRingPBasis p x) : Module.Basis ι R (Derivation ℤ R R) :=
  hB.kaehlerBasis.dualBasis.map (KaehlerDifferential.linearMapEquivDerivation ℤ R)

/-- Corollary 18.2.6(c): the member at `b` of `derivationBasis` is the derivation `∂_b` of the `p`-basis. -/
theorem derivationBasis_apply (hB : IsRingPBasis p x) (i : ι) :
    hB.derivationBasis i = hB.derivation exists_pow_eq_algebraMap_int i := by
  apply (KaehlerDifferential.linearMapEquivDerivation ℤ R).symm.injective
  rw [derivationBasis, Module.Basis.map_apply, LinearEquiv.symm_apply_apply]
  refine hB.kaehlerBasis.ext fun j => ?_
  rw [Module.Basis.dualBasis_apply_self, hB.kaehlerBasis_apply]
  change _ = (hB.derivation exists_pow_eq_algebraMap_int i).liftKaehlerDifferential
    (KaehlerDifferential.D ℤ R (x j))
  rw [Derivation.liftKaehlerDifferential_comp_D, derivation_coord]
  rcases eq_or_ne i j with rfl | h
  · rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- The basis `(∂_b)` is dual to `B`: the coordinate of a derivation `D` at `b` is `D b`. -/
theorem derivationBasis_repr (hB : IsRingPBasis p x) (D : Derivation ℤ R R) (i : ι) :
    hB.derivationBasis.repr D i = D (x i) := by
  rw [derivationBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    Module.Basis.dualBasis_repr, hB.kaehlerBasis_apply]
  exact D.liftKaehlerDifferential_comp_D (x i)

/-- Every derivation of `R` is `D = ∑_b D(b) ∂_b`. -/
theorem eq_sum_derivation (hB : IsRingPBasis p x) (D : Derivation ℤ R R) :
    D = ∑ i, D (x i) • hB.derivation exists_pow_eq_algebraMap_int i := by
  conv_lhs => rw [← hB.derivationBasis.sum_repr D]
  simp only [derivationBasis_repr, derivationBasis_apply]

/-- A derivation of `R` is determined by its values on a finite `p`-basis. -/
theorem derivation_ext (hB : IsRingPBasis p x) {D D' : Derivation ℤ R R}
    (h : ∀ i, D (x i) = D' (x i)) : D = D' :=
  hB.derivationBasis.repr.injective (Finsupp.ext fun i => by
    rw [derivationBasis_repr, derivationBasis_repr, h])

/-- Corollary 18.2.6(c): for a finite `p`-basis of a field, the coefficient of `X_b` in the Taylor map is the member at `b` of the basis `(∂_b)` of `Der(K)` dual to `B`. -/
theorem coeff_single_taylor_eq_derivationBasis {K : Type*} [Field K] [CharP K p] {x : ι → K}
    (hx : IsRingPBasis p x) (i : ι) (f : K) :
    MvPowerSeries.coeff (Finsupp.single i 1) (hx.taylor f) = hx.derivationBasis i f := by
  rw [hx.coeff_single_taylor, derivationBasis_apply, derivation_apply]

end IsRingPBasis

end Singularity
