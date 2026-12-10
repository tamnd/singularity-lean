/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.GRingCharZero
import Singularity.Control.LogChartNear

/-!
# Face charts of the localizations of a log chart in characteristic 0

Let `R` be a Noetherian local ring that contains `ℚ`, with a log chart `C = (Q, e)`. This file
proves that for every prime `𝔭` of `R` the images of the `e^a` in `R_𝔭` form a face chart along
the face `C.face 𝔭` (Kato [Kat94, (7.1)] at the ring level). This is the ring level input of
Appendix A.3.2 (`KatoChartNear`) of Volume 10 of the handbook in characteristic 0: it is the
hypothesis `hface` of `exists_chartNear_of_isFaceChart` and `exists_chartNbhd_of_isFaceChart`.

The proof is the one of `LogChart.isFaceChart_localization` in characteristic `p`, with the base
field `ℚ` in place of `𝔽_p`. The one step that used characteristic `p` is the regularity of `R_𝔭`
off the boundary. There `κ[Q ⊕ ℕ^c]` has to be a G-ring for the residue field `κ` of `R̂`. In
characteristic `p` this holds since `κ` is F-finite. In characteristic 0 it holds since `κ[Q ⊕ ℕ^c]`
is of finite type over the field `κ` of characteristic 0 (Matsumura 32.6,
`Algebra.isGRing_of_finiteType_of_charZero`).

## Main results

* `LogChart.isRegularLocalRing_localization_of_forall_mono_notMem_of_charZero`: `R_𝔭` is regular
  when `𝔭` contains no monomial and `R` contains `ℚ`.
* `LogChart.isFaceChart_localization_of_charZero`: the localizations of a log chart of a Noetherian
  local ring that contains `ℚ` are face charts.
* `LogChart.isRegularLocalRing_localization_of_forall_mono_notMem_of_charZero_residueField`,
  `LogChart.isFaceChart_localization_of_charZero_residueField`: the same two results for a
  Noetherian local ring whose residue field has characteristic 0, which contains `ℚ`.
-/

open IsLocalRing

universe u

namespace Singularity

namespace LogChart

variable {R : Type u} [CommRing R] [IsLocalRing R] {P : Ideal R} (C : LogChart R P)

/-- **A log regular local ring is regular off its boundary** (a step of the proof of Appendix A.3.2
of Volume 10 of the handbook, in characteristic 0). Let `R` be a Noetherian local ring that
contains `ℚ`, with a log chart `C`, and `𝔭` a prime of `R` that contains no monomial `e^a`. Then
`R_𝔭` is a regular local ring: the residue field `κ` of `R̂` has characteristic 0, so `κ[Q ⊕ ℕ^c]`
is a G-ring. -/
theorem isRegularLocalRing_localization_of_forall_mono_notMem_of_charZero [Algebra ℚ R]
    [IsNoetherianRing R] (𝔭 : Ideal R) [𝔭.IsPrime] (h𝔭 : ∀ a, C.mono a ∉ 𝔭) :
    IsRegularLocalRing (Localization.AtPrime 𝔭) := by
  let Rh := AdicCompletion (maximalIdeal R) R
  let K := ResidueField Rh
  let _ : Algebra ℚ K :=
    (((ResidueField.map (algebraMap R Rh)).comp (residue R)).comp (algebraMap ℚ R)).toAlgebra
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  exact C.isRegularLocalRing_localization_of_forall_mono_notMem_of_isGRing ℚ
    (Singularity.Algebra.isGRing_of_finiteType_of_charZero (K := K)) 𝔭 h𝔭

/-- **A log chart localizes to a face chart in characteristic 0** (Kato [Kat94, (7.1)] at the ring
level). For a log chart `C = (Q, e)` of a Noetherian local ring `R` that contains `ℚ` and a prime
`𝔭` of `R`, the images of the `e^a` in `R_𝔭` form a face chart along the face `C.face 𝔭`. -/
theorem isFaceChart_localization_of_charZero [Algebra ℚ R] [IsNoetherianRing R] (𝔭 : Ideal R)
    [𝔭.IsPrime] :
    IsFaceChart (fun a => algebraMap R (Localization.AtPrime 𝔭) (C.mono a)) (C.face 𝔭)
      (P.map (algebraMap R (Localization.AtPrime 𝔭))) where
  isFaceOf := C.isFaceOf_face 𝔭
  map_zero := by simp only [C.mono_zero, map_one]
  map_add a b := by simp only [C.mono_add, map_mul]
  isUnit_iff := C.isUnit_algebraMap_mono_iff 𝔭
  mem_nonZeroDivisors := C.algebraMap_mono_mem_nonZeroDivisors 𝔭
  isRegular := by
    let I := C.stratumIdeal 𝔭
    have h𝔭 : ∀ a, (C.stratumChart ℚ 𝔭).mono a ∉ 𝔭.map (Ideal.Quotient.mk I) :=
      fun a h => by
        rw [show (C.stratumChart ℚ 𝔭).mono a = _ from C.stratumChart_mono ℚ 𝔭 a,
          Ideal.mem_quotient_iff_mem (C.stratumIdeal_le 𝔭)] at h
        exact (C.coe_mem_face_iff _).1 (Face.mem_monoid.1 a.2) h
    have := (C.stratumChart ℚ 𝔭).isRegularLocalRing_localization_of_forall_mono_notMem_of_charZero
      (𝔭.map (Ideal.Quotient.mk I)) h𝔭
    rw [Face.chartIdeal, C.span_algebraMap_mono_eq_map_stratumIdeal 𝔭]
    exact IsRegularLocalRing.of_ringEquiv (C.stratumLocalizationEquiv 𝔭).symm
  dim_eq := by
    obtain ⟨c, hc, hdim⟩ := C.exists_ringKrullDim_quotient_map_stratumIdeal 𝔭 ℚ
    have hr := Face.quotRank_add_rank C.isToric (C.isFaceOf_face 𝔭)
    have hle := Face.rank_le (C.face 𝔭)
    refine ⟨c, ?_, ?_⟩
    · rw [Face.chartIdeal, C.span_algebraMap_mono_eq_map_stratumIdeal 𝔭]
      exact hc
    · rw [← hdim]
      congr 2
      omega
  radical_eq := by
    obtain ⟨a₀, h₀, -⟩ := C.radical_eq
    exact ⟨⟨a₀, h₀.1⟩, Face.isInteriorElement_quotProj h₀, radical_map_eq_of_isInteriorElement h₀ _⟩

/-- **A log regular local ring is regular off its boundary, in equal characteristic 0** (a step of
the proof of Appendix A.3.2 of Volume 10 of the handbook). Let `R` be a Noetherian local ring whose
residue field has characteristic 0, with a log chart `C`, and `𝔭` a prime of `R` that contains no
monomial `e^a`. Then `R_𝔭` is a regular local ring. Such a ring contains `ℚ`
(`nonempty_algebraRat_of_charZero_residueField`), so this is
`isRegularLocalRing_localization_of_forall_mono_notMem_of_charZero`. -/
theorem isRegularLocalRing_localization_of_forall_mono_notMem_of_charZero_residueField
    [IsNoetherianRing R] [CharZero (ResidueField R)] (𝔭 : Ideal R) [𝔭.IsPrime]
    (h𝔭 : ∀ a, C.mono a ∉ 𝔭) : IsRegularLocalRing (Localization.AtPrime 𝔭) := by
  obtain ⟨_⟩ := nonempty_algebraRat_of_charZero_residueField R
  exact C.isRegularLocalRing_localization_of_forall_mono_notMem_of_charZero 𝔭 h𝔭

/-- **A log chart localizes to a face chart in equal characteristic 0** (Kato [Kat94, (7.1)] at the
ring level). For a log chart `C = (Q, e)` of a Noetherian local ring `R` whose residue field has
characteristic 0 and a prime `𝔭` of `R`, the images of the `e^a` in `R_𝔭` form a face chart along
the face `C.face 𝔭`. Such a ring contains `ℚ` (`nonempty_algebraRat_of_charZero_residueField`), so
this is `isFaceChart_localization_of_charZero`. -/
theorem isFaceChart_localization_of_charZero_residueField [IsNoetherianRing R]
    [CharZero (ResidueField R)] (𝔭 : Ideal R) [𝔭.IsPrime] :
    IsFaceChart (fun a => algebraMap R (Localization.AtPrime 𝔭) (C.mono a)) (C.face 𝔭)
      (P.map (algebraMap R (Localization.AtPrime 𝔭))) := by
  obtain ⟨_⟩ := nonempty_algebraRat_of_charZero_residueField R
  exact C.isFaceChart_localization_of_charZero 𝔭

end LogChart

end Singularity
