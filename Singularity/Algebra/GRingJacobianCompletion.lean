/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CohenQuotient
import Singularity.Algebra.CohenRegular
import Singularity.Algebra.CompleteUniversallyCatenary
import Singularity.Algebra.GRingCharZero
import Singularity.Algebra.GRingJacobianMinors
import Singularity.Algebra.GRingQuotient

/-!
# Complete local rings containing `ℚ` are G-rings

Let `k` be a field of characteristic `0` and let `A` be a regular Noetherian `k`-algebra with
Jacobian minors at every prime (`Singularity.Algebra.HasJacobianMinorsAt`): for each prime `Q`
there are `f_0, ..., f_{r-1} ∈ Q`, an element `s ∉ Q` with `s Q ⊆ (f)` and `k`-derivations
`δ_l` of `A` with `det (δ_l f_j) ∉ Q`. This file shows that `A` is a G-ring, and applies this to
the power series rings over a field of characteristic `0` and to the complete Noetherian local
rings containing `ℚ`. This is stage G5 of the proof of [Mat89, Theorem 32.4] in characteristic
`0`, for complete local rings.

The argument is the one of `Singularity.Algebra.isRegularLocalRing_formalFibre_mvPolynomial`.
Let `P` be a prime of `A`, let `L = A_P` and let `L̂` be its completion. Let `𝔔` be a prime of
`L̂` over the prime `p` of `L`, and let `Q` be the prime of `A` under `𝔔`. The derivations `δ_l`
extend to `L` and then to `L̂` (`Singularity.Algebra.localizationDerivation`,
`Singularity.Algebra.adicCompletionDerivation`), so the determinant of `(δ_l f_j)` in `L̂` is not
in `𝔔`. The ring `L̂` is regular, hence so is `L̂_𝔔`, and the Jacobian criterion
(`Singularity.Algebra.isRegularLocalRing_quotient_of_derivations`) shows that `L̂_𝔔 / (f)` is
regular. As `s` is a unit of `L̂_𝔔`, the ideal `(f) L̂_𝔔` is `Q L̂_𝔔 = p L̂_𝔔`. So the local rings
of the formal fibres of `L` are regular, and `A` is a G-ring by
`Singularity.Algebra.isGRing_of_formalFibre_of_charZero`.

For `K[[X_1, ..., X_n]]` with `K` a field of characteristic `0`, the Jacobian minors exist by
`Singularity.Algebra.hasJacobianMinorsAt_mvPowerSeries`. A complete Noetherian local ring `A`
whose residue field has characteristic `0` has a coefficient field `K`
(`Singularity.Algebra.exists_field_algebra_of_charZero`), and by the theorem of Cohen it is a
quotient of `K[[X_1, ..., X_n]]`
(`Singularity.Algebra.exists_surjective_mvPowerSeries_of_coefficientField`).
Quotients of Noetherian G-rings are G-rings (`Singularity.Algebra.IsGRing.of_surjective`).

## Main results

* `Singularity.Algebra.isRegularLocalRing_formalFibre_of_hasJacobianMinorsAt`: the local rings
  `L̂_𝔔 / p L̂_𝔔` of the formal fibres of `L = A_P` are regular.
* `Singularity.Algebra.isGRing_of_hasJacobianMinorsAt`: a regular Noetherian algebra over a field
  of characteristic `0` with Jacobian minors at every prime is a G-ring.
* `Singularity.Algebra.isGRing_mvPowerSeries_of_charZero`: `K[[X_1, ..., X_n]]` is a G-ring for a
  field `K` of characteristic `0`.
* `Singularity.Algebra.isGRing_of_isAdicComplete_of_charZero`: a complete Noetherian local ring
  whose residue field has characteristic `0` is a G-ring.

## References

* [Mat89] H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1989.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open IsLocalRing Ideal

namespace Singularity.Algebra

/-- **The local rings of the formal fibres, from Jacobian minors.** Let `A` be a regular
`k`-algebra with Jacobian minors at every prime. Let `P` be a prime of `A`, let
`L = A_P` and let `L̂` be its completion. For each prime `𝔔` of `L̂` over the prime `p` of `L`,
the ring `L̂_𝔔 / p L̂_𝔔` is a regular local ring. -/
theorem isRegularLocalRing_formalFibre_of_hasJacobianMinorsAt {k A : Type*} [CommRing k]
    [CommRing A] [Algebra k A] [IsRegularRing A]
    (hJ : ∀ (Q : Ideal A) [Q.IsPrime], HasJacobianMinorsAt k Q) (P : Ideal A) [P.IsPrime]
    (𝔔 : Ideal (AdicCompletion (maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P)))
    [𝔔.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime 𝔔 ⧸
      (𝔔.comap (algebraMap (Localization.AtPrime P)
        (AdicCompletion (maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P)))).map
          (algebraMap (Localization.AtPrime P) (Localization.AtPrime 𝔔))) := by
  set L := Localization.AtPrime P
  set B := AdicCompletion (maximalIdeal L) L
  set Q := 𝔔.comap (algebraMap A B)
  have hQ : Q = (𝔔.comap (algebraMap L B)).comap (algebraMap A L) := by
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
  -- The fibre ideal is the extension of `Q`.
  have hfib : (𝔔.comap (algebraMap L B)).map (algebraMap L (Localization.AtPrime 𝔔)) =
      Q.map (algebraMap A (Localization.AtPrime 𝔔)) := by
    conv_lhs => rw [← IsLocalization.map_under P.primeCompl L (𝔔.comap (algebraMap L B))]
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
    exact (congrArg (Ideal.map (algebraMap A (Localization.AtPrime 𝔔))) hQ).symm
  obtain ⟨r, f, δ₀, s, hf, hs, hsQ, hdet⟩ := hJ Q
  -- The extended derivations.
  let F : Fin r → B := fun j => algebraMap A B (f j)
  let δ : Fin r → Derivation k B B :=
    fun l => adicCompletionDerivation (maximalIdeal L)
      (localizationDerivation P.primeCompl L (δ₀ l))
  have hδ : ∀ l g, δ l (algebraMap A B g) = algebraMap A B (δ₀ l g) := by
    intro l g
    rw [IsScalarTower.algebraMap_apply A L B, IsScalarTower.algebraMap_apply A L B (δ₀ l g)]
    exact (adicCompletionDerivation_algebraMap (maximalIdeal L) _ _).trans
      (congrArg _ (localizationDerivation_algebraMap P.primeCompl L (δ₀ l) g))
  have hM : derivationMatrix δ F = (algebraMap A B).mapMatrix (derivationMatrix δ₀ f) := by
    ext j l
    simp only [derivationMatrix, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, F,
      hδ]
  have hdet' : (derivationMatrix δ F).det ∉ 𝔔 := by
    rw [hM, ← RingHom.map_det]
    exact hdet
  -- The ring `L̂_𝔔` is regular.
  have : IsNoetherianRing L := IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  have : IsRegularLocalRing L := IsRegularRing.isRegularLocalRing_localization P
  have : IsNoetherianRing B := isNoetherianRing_adicCompletion (maximalIdeal L)
  have : IsRegularLocalRing B := (isRegularLocalRing_adicCompletion_iff L).mpr inferInstance
  have : IsRegularLocalRing (Localization.AtPrime 𝔔) := isRegularLocalRing_localization 𝔔
  have hreg := isRegularLocalRing_quotient_of_derivations 𝔔 F (adjugateDerivation δ F)
    (fun j => hf j) (fun i j hij => by simp [adjugateDerivation_apply, ne_of_lt hij])
    (fun i => by simpa [adjugateDerivation_apply] using hdet')
  -- The ideal `(f) L̂_𝔔` is `Q L̂_𝔔`.
  have hspan : (span (Set.range f)).map (algebraMap A (Localization.AtPrime 𝔔)) =
      (span (Set.range F)).map (algebraMap B (Localization.AtPrime 𝔔)) := by
    rw [IsScalarTower.algebraMap_eq A B (Localization.AtPrime 𝔔), ← Ideal.map_map,
      Ideal.map_span, ← Set.range_comp]
    rfl
  have hEq : (span (Set.range F)).map (algebraMap B (Localization.AtPrime 𝔔)) =
      Q.map (algebraMap A (Localization.AtPrime 𝔔)) := by
    refine le_antisymm ?_ ?_
    · rw [← hspan]
      exact Ideal.map_mono (span_le.mpr fun _ ⟨j, hj⟩ => hj ▸ hf j)
    · refine Ideal.map_le_iff_le_comap.mpr fun x hx => ?_
      have hu : IsUnit (algebraMap A (Localization.AtPrime 𝔔) s) := by
        rw [IsScalarTower.algebraMap_apply A B (Localization.AtPrime 𝔔)]
        exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime 𝔔) 𝔔 _).mpr hs
      rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ hu, ← map_mul, ← hspan]
      exact mem_map_of_mem _ (hsQ x hx)
  rw [hfib, ← hEq]
  exact hreg

/-- **Regular rings with Jacobian minors are G-rings.** Let `k` be a field of characteristic `0`
and let `A` be a regular Noetherian `k`-algebra with Jacobian minors at every prime. Then `A` is a
G-ring. -/
theorem isGRing_of_hasJacobianMinorsAt {k A : Type u} [Field k] [CharZero k] [CommRing A]
    [Algebra k A] [IsRegularRing A]
    (hJ : ∀ (Q : Ideal A) [Q.IsPrime], HasJacobianMinorsAt k Q) : IsGRing A :=
  isGRing_of_formalFibre_of_charZero (k := k) fun P _ 𝔔 _ =>
    isRegularLocalRing_formalFibre_of_hasJacobianMinorsAt hJ P 𝔔

/-- **Power series rings in characteristic `0` are G-rings.** Let `K` be a field of
characteristic `0`. Then `K[[X_1, ..., X_n]]` is a G-ring. -/
theorem isGRing_mvPowerSeries_of_charZero (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    IsGRing (MvPowerSeries (Fin n) K) := by
  have hreg := isRegularLocalRing_mvPowerSeries_of_field K n
  have : IsRegularRing (MvPowerSeries (Fin n) K) := isRegularRing_of_isRegularLocalRing hreg
  exact isGRing_of_hasJacobianMinorsAt (k := K) fun Q _ => hasJacobianMinorsAt_mvPowerSeries K n Q

/-- **Complete local rings containing `ℚ` are G-rings** (stage G5 of [Mat89, Theorem 32.4] in
characteristic `0`, for complete local rings). Let `A` be a Noetherian local ring, complete for
the `𝔪`-adic topology, whose residue field has characteristic `0`. Then `A` is a G-ring. The ring
`A` has a coefficient field `K`, and by the theorem of Cohen it is a quotient of a power series
ring over `K`, which is a G-ring. -/
theorem isGRing_of_isAdicComplete_of_charZero (A : Type u) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] [CharZero (ResidueField A)] :
    IsGRing A := by
  obtain ⟨K, _, _, hK⟩ := exists_field_algebra_of_charZero (R := A)
  obtain ⟨φ, hφ⟩ := exists_surjective_mvPowerSeries_of_coefficientField hK
  have : CharZero K := ((residue A).comp (algebraMap K A)).charZero
  exact (isGRing_mvPowerSeries_of_charZero K _).of_surjective φ.toRingHom hφ

end Singularity.Algebra
