/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Singularity.Algebra.FlatAscent
import Singularity.Algebra.GRingCharZeroFiniteType

/-!
# Regular maps in characteristic 0

Let `A → B` be a homomorphism of rings with `B` Noetherian. When `A` is an algebra over a field of characteristic `0`, the map is regular if and only if it is flat and, for each prime `Q` of `B` over the prime `q` of `A`, the ring `B_Q ⧸ q B_Q` is a regular local ring. This file proves that criterion and the calculus of regular maps that the proof of Theorem 32.4 of [Mat89] uses, over a field of characteristic `0`: regular maps compose ([Mat89, Theorem 32.1 (i)]), they descend along faithfully flat maps ([Mat89, Theorem 32.1 (ii)]), and they pass to local rings. This is stage G1 of the proof of clause 2 of Theorem 6.2.4 of Volume 10 of the handbook.

## Main results

* `IsRegularAlgebra.isRegularLocalRing_quotient`: for a regular map `A → B`, with `B` Noetherian, and a prime `Q` of `B` over `q`, the ring `B_Q ⧸ q B_Q` is a regular local ring.
* `isRegularAlgebra_iff_of_charZero`: the criterion above.
* `isRegularLocalRing_quotient_map_of_flat` and `isRegularLocalRing_quotient_of_flat`: flat ascent and descent of regularity for `L ⧸ I → M ⧸ I M`, where `L → M` is a flat local homomorphism.
* `IsRegularAlgebra.trans_of_charZero`: the composition of two regular maps is regular.
* `IsRegularAlgebra.of_comp_of_charZero`: if `A → C` is regular and `C` is faithfully flat over `B`, then `A → B` is regular.
* `IsRegularAlgebra.localization_of_charZero`: if `B → C` is regular, then so is `B_Q → C_R` for each prime `R` of `C` over `Q`.

## The argument

Let `R` be a prime of `C` over the prime `Q` of `B` and the prime `q` of `A`. The map `B_Q ⧸ q B_Q → C_R ⧸ q C_R` is the base change of the flat local map `B_Q → C_R`, so it is flat and local, and its closed fibre is `C_R ⧸ Q C_R`. Flat ascent ([Mat89, Theorem 23.7 (ii)]) and flat descent ([Mat89, Theorem 23.7 (i)]) of regularity give composition and descent. The local rings of the localization `C_R` are the local rings of `C` at the primes inside `R`, and this gives the statement on local rings.

## The choices

[Mat89] proves Theorem 32.1 in any characteristic, with the geometric regularity of the fibres. Over a field of characteristic `0`, a Noetherian algebra over a field is geometrically regular when it is regular (`isGeometricallyRegular_of_isRegularRing_of_charZero`), so the statements here only ask for the regularity of the local rings of the fibres. Descent assumes that `B` is flat over `A`; [Mat89] deduces it from the flatness of `C`.

## References

* [Mat89] H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1989.
-/

open IsLocalRing Algebra.TensorProduct

universe u

namespace Singularity.Algebra

/-! ### The local rings of the fibres -/

section Fibre

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- The ideal `q B_Q` is proper, for a prime `Q` of `B` over the prime `q` of `A`. -/
theorem map_comap_ne_top (Q : Ideal B) [Q.IsPrime] :
    (Q.comap (algebraMap A B)).map (algebraMap A (Localization.AtPrime Q)) ≠ ⊤ :=
  ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top (Ideal.map_le_iff_le_comap.2 fun a ha => by
    rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply A B (Localization.AtPrime Q)]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q _).2 ha)

/-- Let `B` be a regular `A`-algebra with `B` Noetherian, and let `Q` be a prime of `B` over the prime `p` of `A`. Then `B_Q ⧸ p B_Q` is a regular local ring. It is the local ring of the fibre `κ(p) ⊗_A B` at the prime over `Q` (`Ideal.Fiber.localizationAlgEquivQuotient`), and the fibre is a regular ring. -/
theorem IsRegularAlgebra.isRegularLocalRing_quotient_of_liesOver [IsNoetherianRing B]
    (h : IsRegularAlgebra A B) (p : Ideal A) [p.IsPrime] (Q : Ideal B) [Q.IsPrime]
    [Q.LiesOver p] :
    IsRegularLocalRing (Localization.AtPrime Q ⧸ p.map (algebraMap A (Localization.AtPrime Q))) := by
  have := isNoetherianRing_fiber (B := B) p
  have hreg := isRegularRing_iff.1 (h.2 p).isRegularRing
  obtain ⟨q, hq⟩ : ∃ q : PrimeSpectrum (p.Fiber B),
      q.asIdeal.comap (includeRight (R := A) (A := p.ResidueField) (B := B)) = Q := by
    let x : p.primesOver B := ⟨Q, inferInstance, inferInstance⟩
    refine ⟨PrimeSpectrum.primesOverOrderIsoFiber A B p x, ?_⟩
    have := congrArg Subtype.val ((PrimeSpectrum.primesOverOrderIsoFiber A B p).symm_apply_apply x)
    rwa [PrimeSpectrum.coe_primesOverOrderIsoFiber_symm_apply] at this
  subst hq
  let _ := Localization.AtPrime.algebraOfLiesOver p
    (q.asIdeal.comap (includeRight (R := A) (A := p.ResidueField) (B := B)))
  have := hreg q.asIdeal
  have e : Localization.AtPrime q.asIdeal ≃+* _ :=
    (Ideal.Fiber.localizationAlgEquivQuotient p q.asIdeal).toRingEquiv
  exact IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime q.asIdeal) e

/-- **The local rings of the fibres of a regular map.** Let `B` be a regular `A`-algebra with `B` Noetherian and let `Q` be a prime of `B` over the prime `q` of `A`. Then `B_Q ⧸ q B_Q` is a regular local ring. -/
theorem IsRegularAlgebra.isRegularLocalRing_quotient [IsNoetherianRing B]
    (h : IsRegularAlgebra A B) (Q : Ideal B) [Q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime Q ⧸
      (Q.comap (algebraMap A B)).map (algebraMap A (Localization.AtPrime Q))) :=
  have : Q.LiesOver (Q.comap (algebraMap A B)) := ⟨rfl⟩
  h.isRegularLocalRing_quotient_of_liesOver _ Q

/-- **Regular maps in characteristic `0`.** Let `k` be a field of characteristic `0`, let `A` be a `k`-algebra and let `B` be a Noetherian `A`-algebra. Then `B` is a regular `A`-algebra if and only if it is flat over `A` and `B_Q ⧸ q B_Q` is a regular local ring for each prime `Q` of `B`, with `q` the prime of `A` under `Q`. -/
theorem isRegularAlgebra_iff_of_charZero (k : Type u) [Field k] [CharZero k] [Algebra k A]
    [IsNoetherianRing B] :
    IsRegularAlgebra A B ↔ Module.Flat A B ∧ ∀ (Q : Ideal B) [Q.IsPrime],
      IsRegularLocalRing (Localization.AtPrime Q ⧸
        (Q.comap (algebraMap A B)).map (algebraMap A (Localization.AtPrime Q))) :=
  ⟨fun h => ⟨h.1, fun Q _ => h.isRegularLocalRing_quotient Q⟩, fun h =>
    have := h.1
    isRegularAlgebra_of_isRegularLocalRing_quotient_of_charZero (k := k) h.2⟩

end Fibre

/-! ### Flat local maps modulo an ideal -/

section Quotient

variable {L M : Type u} [CommRing L] [CommRing M] [Algebra L M] [IsLocalRing L] [IsLocalRing M]
  [IsLocalHom (algebraMap L M)] (I : Ideal L)

/-- For a local homomorphism `L → M` and a proper ideal `I` of `L`, the ring `M ⧸ I M` is local. -/
theorem isLocalRing_quotient_map (hI : I ≠ ⊤) : IsLocalRing (M ⧸ I.map (algebraMap L M)) :=
  have : Nontrivial (M ⧸ I.map (algebraMap L M)) := Ideal.Quotient.nontrivial_iff.2
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal M).ne_top
      ((Ideal.map_mono (le_maximalIdeal hI)).trans map_maximalIdeal_le_maximalIdeal))
  .of_surjective' _ Ideal.Quotient.mk_surjective

/-- For a local homomorphism `L → M` and an ideal `I` of `L`, the map `L ⧸ I → M ⧸ I M` is local. -/
theorem isLocalHom_quotient_map [IsLocalRing (M ⧸ I.map (algebraMap L M))] :
    IsLocalHom (algebraMap (L ⧸ I) (M ⧸ I.map (algebraMap L M))) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.algebraMap_quotient_map_quotient] at hx
  by_cases hy : IsUnit y
  · exact hy.map _
  · have h := Ideal.mem_map_of_mem (Ideal.Quotient.mk (I.map (algebraMap L M)))
      (map_nonunit (algebraMap L M) y ((mem_maximalIdeal y).2 hy))
    rw [map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective] at h
    exact absurd hx ((mem_maximalIdeal _).1 h)

omit [IsLocalRing M] [IsLocalHom (algebraMap L M)] in
/-- The image of the maximal ideal of `L ⧸ I` in `M ⧸ I M` is the image of `𝔪_L M`. -/
theorem map_maximalIdeal_quotient [IsLocalRing (L ⧸ I)] :
    (maximalIdeal (L ⧸ I)).map (algebraMap (L ⧸ I) (M ⧸ I.map (algebraMap L M))) =
      ((maximalIdeal L).map (algebraMap L M)).map (Ideal.Quotient.mk (I.map (algebraMap L M))) := by
  rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
    Ideal.map_map, Ideal.map_map]
  congr 1

variable [IsNoetherianRing M] [Module.Flat L M]

/-- **Flat ascent modulo an ideal.** Let `L → M` be a flat local homomorphism of local rings, with `M` Noetherian, and let `I` be a proper ideal of `L`. If `L ⧸ I` and the closed fibre `M ⧸ 𝔪_L M` are regular local rings, then so is `M ⧸ I M`. The map `L ⧸ I → M ⧸ I M` is flat and local with closed fibre `M ⧸ 𝔪_L M`, so flat ascent applies (`isRegularLocalRing_of_flat_of_closedFibre`). -/
theorem isRegularLocalRing_quotient_map_of_flat (hI : I ≠ ⊤) [IsRegularLocalRing (L ⧸ I)]
    [IsRegularLocalRing (M ⧸ (maximalIdeal L).map (algebraMap L M))] :
    IsRegularLocalRing (M ⧸ I.map (algebraMap L M)) := by
  have := isLocalRing_quotient_map (M := M) I hI
  have := isLocalHom_quotient_map (M := M) I
  have : Module.Flat (L ⧸ I) (M ⧸ I.map (algebraMap L M)) := flat_quotient_map_algebraMap I
  have hle : I.map (algebraMap L M) ≤ (maximalIdeal L).map (algebraMap L M) :=
    Ideal.map_mono (le_maximalIdeal hI)
  have : IsRegularLocalRing ((M ⧸ I.map (algebraMap L M)) ⧸
      (maximalIdeal (L ⧸ I)).map (algebraMap (L ⧸ I) (M ⧸ I.map (algebraMap L M)))) := by
    rw [map_maximalIdeal_quotient]
    exact IsRegularLocalRing.of_ringEquiv ((Ideal.quotEquivOfEq (sup_eq_right.2 hle).symm).trans
      (DoubleQuot.quotQuotEquivQuotSup _ _).symm)
  exact isRegularLocalRing_of_flat_of_closedFibre (A := L ⧸ I)

omit [IsNoetherianRing M] in
/-- **Flat descent modulo an ideal.** Let `L → M` be a flat local homomorphism of local rings, with `L` Noetherian, and let `I` be a proper ideal of `L`. If `M ⧸ I M` is a regular local ring, then so is `L ⧸ I`. The map `L ⧸ I → M ⧸ I M` is flat and local, so flat descent applies (`isRegularLocalRing_of_flat`). -/
theorem isRegularLocalRing_quotient_of_flat [IsNoetherianRing L] (hI : I ≠ ⊤)
    [IsRegularLocalRing (M ⧸ I.map (algebraMap L M))] : IsRegularLocalRing (L ⧸ I) := by
  have : Nontrivial (L ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have : IsLocalRing (L ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have := isLocalHom_quotient_map (M := M) I
  have : Module.Flat (L ⧸ I) (M ⧸ I.map (algebraMap L M)) := flat_quotient_map_algebraMap I
  exact isRegularLocalRing_of_flat (B := M ⧸ I.map (algebraMap L M))

end Quotient

/-! ### Composition, descent and localization -/

section Calculus

variable (k : Type u) {A B C : Type u} [Field k] [CharZero k] [CommRing A] [CommRing B]
  [CommRing C] [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]

/-- The local ring `C_R` over `B_Q`, for a prime `R` of `C` over the prime `Q` of `B`: the map is local, and `B_Q` and `C_R` are Noetherian when `B` and `C` are. -/
private theorem localization_setup [IsNoetherianRing B] [IsNoetherianRing C] (Q : Ideal B)
    [Q.IsPrime] (R : Ideal C) [R.IsPrime] [R.LiesOver Q] :
    letI := Localization.AtPrime.algebraOfLiesOver Q R
    IsNoetherianRing (Localization.AtPrime Q) ∧ IsNoetherianRing (Localization.AtPrime R) ∧
      IsLocalHom (algebraMap (Localization.AtPrime Q) (Localization.AtPrime R)) :=
  ⟨IsLocalization.isNoetherianRing Q.primeCompl _ inferInstance,
    IsLocalization.isNoetherianRing R.primeCompl _ inferInstance,
    Localization.isLocalHom_localRingHom Q R (algebraMap B C) Ideal.LiesOver.over⟩

/-- For a prime `R` of `C` over the prime `Q` of `B`, the ideal `q C_R`, for the prime `q` of `A` under `Q`, is the image of `q B_Q`. -/
private theorem map_comap_localization (Q : Ideal B) [Q.IsPrime] (R : Ideal C) [R.IsPrime]
    [R.LiesOver Q] :
    letI := Localization.AtPrime.algebraOfLiesOver Q R
    ((Q.comap (algebraMap A B)).map (algebraMap A (Localization.AtPrime Q))).map
      (algebraMap (Localization.AtPrime Q) (Localization.AtPrime R)) =
        (R.comap (algebraMap A C)).map (algebraMap A (Localization.AtPrime R)) := by
  let _ := Localization.AtPrime.algebraOfLiesOver Q R
  have hq : R.comap (algebraMap A C) = Q.comap (algebraMap A B) := by
    rw [Ideal.over_def R Q, Ideal.under_def, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
  rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq, hq]

/-- **Regular maps compose** ([Mat89, Theorem 32.1 (i)], over a field of characteristic `0`). Let `k` be a field of characteristic `0`, `A` a `k`-algebra, and `A → B → C` regular maps with `B` and `C` Noetherian. Then `A → C` is regular. For a prime `R` of `C` over `Q` in `B` and `q` in `A`, the map `B_Q ⧸ q B_Q → C_R ⧸ q C_R` is flat and local, with regular source and closed fibre `C_R ⧸ Q C_R`, so flat ascent applies. -/
theorem IsRegularAlgebra.trans_of_charZero [Algebra k A] [IsNoetherianRing B] [IsNoetherianRing C]
    (hAB : IsRegularAlgebra A B) (hBC : IsRegularAlgebra B C) : IsRegularAlgebra A C := by
  have := hAB.1
  have := hBC.1
  have : Module.Flat A C := Module.Flat.trans A B C
  refine isRegularAlgebra_of_isRegularLocalRing_quotient_of_charZero (k := k) fun R _ => ?_
  obtain ⟨Q, hQ⟩ : ∃ Q : Ideal B, R.comap (algebraMap B C) = Q := ⟨_, rfl⟩
  have : Q.IsPrime := by rw [← hQ]; infer_instance
  have : R.LiesOver Q := ⟨by rw [Ideal.under_def, hQ]⟩
  let _ := Localization.AtPrime.algebraOfLiesOver Q R
  obtain ⟨_, _, _⟩ := localization_setup Q R
  have := hAB.isRegularLocalRing_quotient Q
  have : IsRegularLocalRing (Localization.AtPrime R ⧸
      (maximalIdeal (Localization.AtPrime Q)).map (algebraMap _ (Localization.AtPrime R))) := by
    have := hBC.isRegularLocalRing_quotient R
    rwa [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq,
      ← hQ]
  have h := isRegularLocalRing_quotient_map_of_flat (M := Localization.AtPrime R) _
    (map_comap_ne_top (A := A) Q)
  rwa [map_comap_localization] at h

/-- **Regular maps descend along faithfully flat maps** ([Mat89, Theorem 32.1 (ii)], over a field of characteristic `0`). Let `k` be a field of characteristic `0`, `A` a `k`-algebra and `A → B → C` maps with `B` and `C` Noetherian, `B` flat over `A` and `C` faithfully flat over `B`. If `A → C` is regular, then so is `A → B`. For a prime `Q` of `B` over `q`, pick a prime `R` of `C` over `Q`. The map `B_Q ⧸ q B_Q → C_R ⧸ q C_R` is flat and local, with regular target, so flat descent applies. -/
theorem IsRegularAlgebra.of_comp_of_charZero [Algebra k A] [IsNoetherianRing B]
    [IsNoetherianRing C] [Module.Flat A B] [Module.FaithfullyFlat B C] (h : IsRegularAlgebra A C) :
    IsRegularAlgebra A B := by
  refine isRegularAlgebra_of_isRegularLocalRing_quotient_of_charZero (k := k) fun Q _ => ?_
  obtain ⟨R, _, _⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := C) Q
  let _ := Localization.AtPrime.algebraOfLiesOver Q R
  obtain ⟨_, _, _⟩ := localization_setup Q R
  have := h.isRegularLocalRing_quotient R
  rw [← map_comap_localization (A := A) Q R] at this
  exact isRegularLocalRing_quotient_of_flat (M := Localization.AtPrime R) _
    (map_comap_ne_top (A := A) Q)

/-- **Regular maps pass to local rings.** Let `k` be a field of characteristic `0`, `B` a `k`-algebra and `C` a regular Noetherian `B`-algebra. For a prime `R` of `C` over the prime `Q` of `B`, the map `B_Q → C_R` is regular. The local ring of `C_R` at a prime `R'` is the local ring of `C` at the prime `P` under `R'`, and the image of the prime of `B_Q` under `R'` in it is the image of the prime `P ∩ B` of `B`. -/
theorem IsRegularAlgebra.localization_of_charZero [Algebra k B] [IsNoetherianRing C]
    (h : IsRegularAlgebra B C) (Q : Ideal B) [Q.IsPrime] (R : Ideal C) [R.IsPrime]
    [R.LiesOver Q] :
    letI := Localization.AtPrime.algebraOfLiesOver Q R
    IsRegularAlgebra (Localization.AtPrime Q) (Localization.AtPrime R) := by
  let _ := Localization.AtPrime.algebraOfLiesOver Q R
  have := h.1
  have : IsNoetherianRing (Localization.AtPrime R) :=
    IsLocalization.isNoetherianRing R.primeCompl _ inferInstance
  refine isRegularAlgebra_of_isRegularLocalRing_quotient_of_charZero (k := k) fun R' _ => ?_
  let e := IsLocalization.localizationLocalizationAtPrimeIsoLocalization R.primeCompl R'
  have hreg := h.isRegularLocalRing_quotient (R'.comap (algebraMap C (Localization.AtPrime R)))
  have hcomap : R'.comap (algebraMap (Localization.AtPrime Q) (Localization.AtPrime R)) =
      ((R'.comap (algebraMap C (Localization.AtPrime R))).comap (algebraMap B C)).map
        (algebraMap B (Localization.AtPrime Q)) := by
    rw [← IsLocalization.map_under Q.primeCompl (Localization.AtPrime Q)
      (R'.comap (algebraMap (Localization.AtPrime Q) (Localization.AtPrime R)))]
    simp only [Ideal.under_def, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
  have hmap : (R'.comap (algebraMap (Localization.AtPrime Q) (Localization.AtPrime R))).map
      (algebraMap (Localization.AtPrime Q) (Localization.AtPrime R')) =
        (((R'.comap (algebraMap C (Localization.AtPrime R))).comap (algebraMap B C)).map
          (algebraMap B (Localization.AtPrime (R'.comap (algebraMap C
            (Localization.AtPrime R)))))).map
          (e : Localization.AtPrime (R'.comap (algebraMap C (Localization.AtPrime R))) →+*
            Localization.AtPrime R') := by
    rw [hcomap]
    simp only [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
    congr 1
    refine RingHom.ext fun b => ?_
    show _ = e (algebraMap B _ b)
    rw [IsScalarTower.algebraMap_apply B C
      (Localization.AtPrime (R'.comap (algebraMap C (Localization.AtPrime R)))), AlgEquiv.commutes,
      ← IsScalarTower.algebraMap_apply]
  rw [hmap]
  exact IsRegularLocalRing.of_ringEquiv (Ideal.quotientEquiv _ _ e.toRingEquiv rfl)

end Calculus

end Singularity.Algebra
