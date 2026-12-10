/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.GRingCharZeroJacobian
import Singularity.Algebra.DerivationCompletion
import Singularity.Algebra.CompletionCores
import Singularity.Algebra.RegularLocalization
import Singularity.Algebra.GRingCharZeroFiniteType

/-!
# The formal fibres of a polynomial ring over a perfect field

Let `k` be a perfect field, let `A = k[X_i : i ∈ σ]` with `σ` finite, let `P` be a prime of `A`,
let `L = A_P` and let `L̂` be its completion. This file shows that, for each prime `𝔔` of `L̂`
over the prime `p` of `L`, the ring `L̂_𝔔 / p L̂_𝔔` is a regular local ring. These rings are the
local rings of the formal fibres of `L`, so the formal fibres of `L` are regular. This is the main
step of the proof that a polynomial ring over a field of characteristic `0` is a G-ring
([Mat89, Theorem 32.6]).

The proof uses the Jacobian criterion in `L̂`. Let `Q` be the prime of `A` under `𝔔`. Take
`f_0, ..., f_{r-1} ∈ Q`, an element `s ∉ Q` with `s Q ⊆ (f)` and derivations
`δ_l = ∑_i N_{i l} ∂/∂X_i` with `det (δ_l f_j) ∉ Q`
(`Singularity.Algebra.exists_derivationMatrix_det_not_mem`). The partial derivatives extend to
`L̂` (`Singularity.Algebra.completionPDeriv`), so the derivations `δ_l` extend too. The ring `L̂`
is regular, hence so is `L̂_𝔔`, and the Jacobian criterion
(`Singularity.Algebra.isRegularLocalRing_quotient_of_derivations`) shows that `L̂_𝔔 / (f)` is
regular. As `s` is a unit of `L̂_𝔔`, the ideal `(f) L̂_𝔔` is `Q L̂_𝔔 = p L̂_𝔔`.

With `Singularity.Algebra.isGRing_of_finiteType_of_formalFibre` this shows that every finitely
generated algebra over a field of characteristic `0` is a G-ring.

## Main results

* `Singularity.Algebra.isRegularLocalRing_formalFibre_mvPolynomial`: the ring `L̂_𝔔 / p L̂_𝔔` is
  a regular local ring.
* `Singularity.Algebra.isGRing_of_finiteType_of_charZero`: a finitely generated algebra over a
  field of characteristic `0` is a G-ring.

## References

* [Mat89] H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1989.
-/

universe u

open IsLocalRing Ideal MvPolynomial

namespace Singularity.Algebra

variable {k : Type*} [Field k] [PerfectField k] {σ : Type*} [Fintype σ]

/-- **The local rings of the formal fibres of a polynomial ring.** Let `k` be a perfect field, let
`P` be a prime of `A = k[X_i : i ∈ σ]` with `σ` finite, let `L = A_P` and let `L̂` be its
completion. For each prime `𝔔` of `L̂` over the prime `p` of `L`, the ring `L̂_𝔔 / p L̂_𝔔` is a
regular local ring. -/
theorem isRegularLocalRing_formalFibre_mvPolynomial (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (𝔔 : Ideal (AdicCompletion (maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P)))
    [𝔔.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime 𝔔 ⧸
      (𝔔.comap (algebraMap (Localization.AtPrime P)
        (AdicCompletion (maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P)))).map
          (algebraMap (Localization.AtPrime P) (Localization.AtPrime 𝔔))) := by
  set L := Localization.AtPrime P
  set B := AdicCompletion (maximalIdeal L) L
  set Q := 𝔔.comap (algebraMap (MvPolynomial σ k) B)
  have hQ : Q = (𝔔.comap (algebraMap L B)).comap (algebraMap (MvPolynomial σ k) L) := by
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
  -- The fibre ideal is the extension of `Q`.
  have hfib : (𝔔.comap (algebraMap L B)).map (algebraMap L (Localization.AtPrime 𝔔)) =
      Q.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime 𝔔)) := by
    conv_lhs => rw [← IsLocalization.map_under P.primeCompl L (𝔔.comap (algebraMap L B))]
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
    exact (congrArg (Ideal.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime 𝔔))) hQ).symm
  obtain ⟨r, f, N, s, hf, hs, hsQ, hdet⟩ := exists_derivationMatrix_det_not_mem Q
  -- The extended derivations.
  let F : Fin r → B := fun j => algebraMap (MvPolynomial σ k) B (f j)
  let δ : Fin r → Derivation k B B :=
    fun l => ∑ i, algebraMap (MvPolynomial σ k) B (N i l) • completionPDeriv P i
  have hδ : ∀ l g, δ l (algebraMap (MvPolynomial σ k) B g) =
      algebraMap (MvPolynomial σ k) B ((∑ i, N i l • pderiv i) g) := by
    intro l g
    simp only [δ, derivation_sum_apply, Derivation.smul_apply, smul_eq_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (completionPDeriv_algebraMap P i g)
  have hM : derivationMatrix δ F = (algebraMap (MvPolynomial σ k) B).mapMatrix
      (derivationMatrix (fun l => ∑ i, N i l • pderiv i) f) := by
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
  have hspan : (span (Set.range f)).map (algebraMap (MvPolynomial σ k) (Localization.AtPrime 𝔔)) =
      (span (Set.range F)).map (algebraMap B (Localization.AtPrime 𝔔)) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial σ k) B (Localization.AtPrime 𝔔), ← Ideal.map_map,
      Ideal.map_span, ← Set.range_comp]
    rfl
  have hEq : (span (Set.range F)).map (algebraMap B (Localization.AtPrime 𝔔)) =
      Q.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime 𝔔)) := by
    refine le_antisymm ?_ ?_
    · rw [← hspan]
      exact Ideal.map_mono (span_le.mpr fun _ ⟨j, hj⟩ => hj ▸ hf j)
    · refine Ideal.map_le_iff_le_comap.mpr fun x hx => ?_
      have hu : IsUnit (algebraMap (MvPolynomial σ k) (Localization.AtPrime 𝔔) s) := by
        rw [IsScalarTower.algebraMap_apply (MvPolynomial σ k) B (Localization.AtPrime 𝔔)]
        exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime 𝔔) 𝔔 _).mpr hs
      rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ hu, ← map_mul, ← hspan]
      exact mem_map_of_mem _ (hsQ x hx)
  rw [hfib, ← hEq]
  exact hreg

/-- **Finitely generated algebras over a field of characteristic `0` are G-rings**
([Mat89, Theorem 32.6]). -/
theorem isGRing_of_finiteType_of_charZero {K A : Type u} [Field K] [CharZero K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] : IsGRing A :=
  isGRing_of_finiteType_of_formalFibre fun _ P _ 𝔔 _ =>
    isRegularLocalRing_formalFibre_mvPolynomial (k := K) (σ := Fin _) P 𝔔

end Singularity.Algebra
