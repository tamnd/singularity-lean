/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.GRingQuotient
import Mathlib.RingTheory.EssentialFiniteness

/-!
# Quotients and localizations of excellent rings

This file proves parts of Volume 1, Theorem 5.2.8, part 2, of the handbook. Each quotient and each localization of a quasi-excellent ring is quasi-excellent, and each quotient and each localization of an excellent ring is excellent.

For a quotient `A ⧸ I`, a finitely generated `A ⧸ I`-algebra is a finitely generated `A`-algebra. So the J-2 and the universally catenary properties pass to `A ⧸ I`. The G-ring property passes to `A ⧸ I` by Theorem 5.1.7, part 1.

A localization `M⁻¹A` is not a finitely generated `A`-algebra in general. But a finitely generated `M⁻¹A`-algebra `C` is essentially of finite type over `A`. Thus `C` is a localization `T⁻¹B` of a finitely generated `A`-algebra `B`. For a prime `Q` of `C` with preimage `q` in `B`, the local ring `C_Q` is isomorphic to `B_q`. So the regular locus of `C` is the preimage of the regular locus of `B`, and it is open if the regular locus of `B` is open. The primes of `C` form a part of the primes of `B` that is closed under going down. So a maximal chain of primes of `C` gives a maximal chain of primes of `B` with the same length, and `C` is catenary if `B` is catenary.

## Main results

* `Singularity.Algebra.IsJ2.of_surjective`: a quotient of a J-2 ring is J-2.
* `Singularity.Algebra.IsQuasiExcellent.of_surjective`, `Singularity.Algebra.IsQuasiExcellent.quotient`: a quotient of a quasi-excellent ring is quasi-excellent.
* `Singularity.Algebra.IsExcellent.of_surjective`, `Singularity.Algebra.IsExcellent.quotient`: a quotient of an excellent ring is excellent.
* `Singularity.Algebra.regularLocus_eq_preimage_of_isLocalization`: if `C` is a localization of `B`, then the regular locus of `C` is the preimage of the regular locus of `B`.
* `Singularity.Algebra.IsJ1.of_isLocalization`: a localization of a J-1 ring is J-1.
* `Singularity.Algebra.IsCatenary.of_isLocalization`: a localization of a catenary ring is catenary.
* `Singularity.Algebra.IsJ2.of_isLocalization`, `Singularity.Algebra.IsJ2.localization`: a localization of a J-2 ring is J-2.
* `Singularity.Algebra.IsUniversallyCatenary.of_isLocalization`, `Singularity.Algebra.IsUniversallyCatenary.localization`: a localization of a universally catenary ring is universally catenary.
* `Singularity.Algebra.IsQuasiExcellent.of_isLocalization`, `Singularity.Algebra.IsQuasiExcellent.localization`: a localization of a quasi-excellent ring is quasi-excellent.
* `Singularity.Algebra.IsExcellent.of_isLocalization`, `Singularity.Algebra.IsExcellent.localization`: a localization of an excellent ring is excellent.
* `Singularity.Algebra.IsQuasiExcellent.of_finiteType`, `Singularity.Algebra.IsExcellent.of_finiteType`: a finitely generated algebra over a quasi-excellent (or excellent) ring is quasi-excellent (or excellent) if it is a G-ring.

## What is not proved

The G-ring property of a finitely generated algebra over a G-ring is Theorem 5.1.7, part 2. It is not proved. So for a finitely generated algebra `B` over a quasi-excellent or an excellent ring, this file asks that `B` is a G-ring. The other properties of `B` (Noetherian, J-2, universally catenary) are proved in `Singularity/Algebra/ExcellenceCores.lean`.

## References

* [EGA4] A. Grothendieck, J. Dieudonné, Éléments de géométrie algébrique IV, Section 7.8.
* [Mat89] H. Matsumura, Commutative Ring Theory, Section 32.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Algebra

/-! ### Quotients -/

/-- Let `A` be a J-2 ring and let `f : A → B` be a surjective homomorphism. Then `B` is J-2. A finitely generated `B`-algebra is a finitely generated `A`-algebra. -/
theorem IsJ2.of_surjective {A B : Type u} [CommRing A] [CommRing B] (h : IsJ2 A) (f : A →+* B)
    (hf : Function.Surjective f) : IsJ2 B := by
  let _ : Algebra A B := f.toAlgebra
  have : Algebra.FiniteType A B := RingHom.FiniteType.of_surjective f hf
  exact h.of_finiteType B

/-- Let `A` be a quasi-excellent ring and let `f : A → B` be a surjective homomorphism. Then `B` is quasi-excellent (Theorem 5.2.8, part 2, for quotients). -/
theorem IsQuasiExcellent.of_surjective {A B : Type u} [CommRing A] [CommRing B]
    (h : IsQuasiExcellent A) (f : A →+* B) (hf : Function.Surjective f) : IsQuasiExcellent B := by
  have := h.isNoetherianRing
  exact ⟨isNoetherianRing_of_surjective A B f hf, h.isGRing.of_surjective f hf,
    h.isJ2.of_surjective f hf⟩

/-- Let `A` be a quasi-excellent ring and let `I` be an ideal of `A`. Then `A ⧸ I` is quasi-excellent. -/
theorem IsQuasiExcellent.quotient {A : Type u} [CommRing A] (h : IsQuasiExcellent A)
    (I : Ideal A) : IsQuasiExcellent (A ⧸ I) :=
  h.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

/-- Let `A` be an excellent ring and let `f : A → B` be a surjective homomorphism. Then `B` is excellent (Theorem 5.2.8, part 2, for quotients). -/
theorem IsExcellent.of_surjective {A B : Type u} [CommRing A] [CommRing B] (h : IsExcellent A)
    (f : A →+* B) (hf : Function.Surjective f) : IsExcellent B :=
  ⟨h.isQuasiExcellent.of_surjective f hf, h.isUniversallyCatenary.of_surjective f hf⟩

/-- Let `A` be an excellent ring and let `I` be an ideal of `A`. Then `A ⧸ I` is excellent. -/
theorem IsExcellent.quotient {A : Type u} [CommRing A] (h : IsExcellent A) (I : Ideal A) :
    IsExcellent (A ⧸ I) :=
  h.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

/-! ### Localizations: the regular locus -/

section Localization

variable {B C : Type u} [CommRing B] [CommRing C] [Algebra B C] (T : Submonoid B)
  [IsLocalization T C]

include T in
/-- Let `C` be a localization of `B` at a submonoid `T`. Then the regular locus of `C` is the preimage of the regular locus of `B` in `Spec C`. For a prime `Q` of `C` with preimage `q` in `B`, the local ring `C_Q` is isomorphic to `B_q`. -/
theorem regularLocus_eq_preimage_of_isLocalization :
    regularLocus C = PrimeSpectrum.comap (algebraMap B C) ⁻¹' regularLocus B := by
  ext Q
  have : IsLocalization.AtPrime (Localization.AtPrime Q.asIdeal)
      (Q.asIdeal.comap (algebraMap B C)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization T _ Q.asIdeal
  let e : Localization.AtPrime (Q.asIdeal.comap (algebraMap B C)) ≃+*
      Localization.AtPrime Q.asIdeal :=
    (IsLocalization.algEquiv (Q.asIdeal.comap (algebraMap B C)).primeCompl _
      (Localization.AtPrime Q.asIdeal)).toRingEquiv
  change IsRegularLocalRing (Localization.AtPrime Q.asIdeal) ↔
    IsRegularLocalRing (Localization.AtPrime (Q.asIdeal.comap (algebraMap B C)))
  exact ⟨fun _ => IsRegularLocalRing.of_ringEquiv e.symm,
    fun _ => IsRegularLocalRing.of_ringEquiv e⟩

include T in
/-- Let `C` be a localization of a J-1 ring `B`. Then `C` is J-1. -/
theorem IsJ1.of_isLocalization (h : IsJ1 B) : IsJ1 C := by
  unfold IsJ1
  rw [regularLocus_eq_preimage_of_isLocalization T]
  exact h.preimage (PrimeSpectrum.continuous_comap _)

/-! ### Localizations: chains of primes -/

include T in
/-- Let `C` be a localization of `B`. Two primes of `C` satisfy `P ≤ Q` if and only if their preimages in `B` satisfy the same relation. -/
theorem comap_le_comap_iff_of_isLocalization (P Q : PrimeSpectrum C) :
    PrimeSpectrum.comap (algebraMap B C) P ≤ PrimeSpectrum.comap (algebraMap B C) Q ↔ P ≤ Q :=
  (IsLocalization.orderEmbedding T C).le_iff_le

include T in
/-- Let `C` be a localization of `B`. Then the map `Spec C → Spec B` is strictly monotone. -/
theorem strictMono_comap_of_isLocalization :
    StrictMono (PrimeSpectrum.comap (algebraMap B C)) :=
  fun P Q hPQ => lt_of_le_not_ge ((comap_le_comap_iff_of_isLocalization T P Q).mpr hPQ.le)
    fun h => hPQ.not_ge ((comap_le_comap_iff_of_isLocalization T Q P).mp h)

include T in
/-- Let `C` be a localization of `B`. If `Q` covers `P` in `Spec C`, then the preimage of `Q` covers the preimage of `P` in `Spec B`. A prime of `B` below the preimage of `Q` is disjoint from `T`, so it is the preimage of a prime of `C`. -/
theorem covBy_comap_of_isLocalization {P Q : PrimeSpectrum C} (hPQ : P ⋖ Q) :
    PrimeSpectrum.comap (algebraMap B C) P ⋖ PrimeSpectrum.comap (algebraMap B C) Q := by
  refine ⟨strictMono_comap_of_isLocalization T hPQ.lt, fun ⦃r⦄ hPr hrQ => ?_⟩
  have hle : r.asIdeal ≤ (PrimeSpectrum.comap (algebraMap B C) Q).asIdeal := hrQ.le
  have hd : Disjoint (T : Set B) r.asIdeal := by
    refine Set.disjoint_left.mpr fun t ht htr => ?_
    have htQ : algebraMap B C t ∈ Q.asIdeal := Ideal.mem_comap.mp (hle htr)
    exact Q.2.ne_top (Q.asIdeal.eq_top_of_isUnit_mem htQ (IsLocalization.map_units C ⟨t, ht⟩))
  let R : PrimeSpectrum C :=
    ⟨r.asIdeal.map (algebraMap B C),
      IsLocalization.isPrime_of_isPrime_disjoint T C r.asIdeal r.2 hd⟩
  have hR : PrimeSpectrum.comap (algebraMap B C) R = r :=
    PrimeSpectrum.ext (IsLocalization.under_map_of_isPrime_disjoint T C r.2 hd)
  have hlt : ∀ X Y : PrimeSpectrum C,
      PrimeSpectrum.comap (algebraMap B C) X < PrimeSpectrum.comap (algebraMap B C) Y → X < Y :=
    fun X Y hXY => lt_of_le_not_ge ((comap_le_comap_iff_of_isLocalization T X Y).mp hXY.le)
      fun h => hXY.not_ge ((comap_le_comap_iff_of_isLocalization T Y X).mpr h)
  rw [← hR] at hPr hrQ
  exact hPQ.2 (hlt P R hPr) (hlt R Q hrQ)

include T in
/-- Let `C` be a localization of a catenary ring `B`. Then `C` is catenary. A maximal chain of primes of `C` maps to a maximal chain of primes of `B` with the same length. -/
theorem IsCatenary.of_isLocalization (h : IsCatenary B) : IsCatenary C := by
  intro s t hs ht hh hl
  have hm := strictMono_comap_of_isLocalization (C := C) T
  exact h (s.map _ hm) (t.map _ hm) (fun i => covBy_comap_of_isLocalization T (hs i))
    (fun i => covBy_comap_of_isLocalization T (ht i)) (by simp [hh]) (by simp [hl])

end Localization

/-! ### Localizations of excellent rings -/

/-- Let `L` be a localization of `A` at a submonoid `M`, and let `C` be a finitely generated `L`-algebra. Then `C` is a localization of a finitely generated `A`-subalgebra of `C`. -/
theorem exists_finiteType_isLocalization_of_isLocalization {A L : Type u} [CommRing A]
    [CommRing L] [Algebra A L] (M : Submonoid A) [IsLocalization M L] (C : Type u) [CommRing C]
    [Algebra L C] [Algebra.FiniteType L C] :
    ∃ (_ : Algebra A C) (B : Subalgebra A C) (T : Submonoid B), Algebra.FiniteType A B ∧
      IsLocalization T C := by
  let _ : Algebra A C := ((algebraMap L C).comp (algebraMap A L)).toAlgebra
  have : IsScalarTower A L C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType A L := Algebra.EssFiniteType.of_isLocalization L M
  have : Algebra.EssFiniteType A C := Algebra.EssFiniteType.comp A L C
  exact ⟨_, Algebra.EssFiniteType.subalgebra A C, Algebra.EssFiniteType.submonoid A C,
    inferInstance, inferInstance⟩

/-- Let `A` be a J-2 ring and let `L` be a localization of `A` at a submonoid `M`. Then `L` is J-2. A finitely generated `L`-algebra is a localization of a finitely generated `A`-algebra. -/
theorem IsJ2.of_isLocalization {A : Type u} [CommRing A] (h : IsJ2 A) (M : Submonoid A)
    (L : Type u) [CommRing L] [Algebra A L] [IsLocalization M L] : IsJ2 L := by
  intro C _ _ _
  obtain ⟨_, B, T, _, _⟩ := exists_finiteType_isLocalization_of_isLocalization M (L := L) C
  exact (h B).of_isLocalization T

/-- Let `A` be a J-2 ring and let `M` be a submonoid of `A`. Then `M⁻¹A` is J-2. -/
theorem IsJ2.localization {A : Type u} [CommRing A] (h : IsJ2 A) (M : Submonoid A) :
    IsJ2 (Localization M) :=
  h.of_isLocalization M _

/-- Let `A` be a universally catenary ring and let `L` be a localization of `A` at a submonoid `M`. Then `L` is universally catenary. -/
theorem IsUniversallyCatenary.of_isLocalization {A : Type u} [CommRing A]
    (h : IsUniversallyCatenary A) (M : Submonoid A) (L : Type u) [CommRing L] [Algebra A L]
    [IsLocalization M L] : IsUniversallyCatenary L := by
  intro C _ _ _
  obtain ⟨_, B, T, _, _⟩ := exists_finiteType_isLocalization_of_isLocalization M (L := L) C
  exact (h B).of_isLocalization T

/-- Let `A` be a universally catenary ring and let `M` be a submonoid of `A`. Then `M⁻¹A` is universally catenary. -/
theorem IsUniversallyCatenary.localization {A : Type u} [CommRing A]
    (h : IsUniversallyCatenary A) (M : Submonoid A) : IsUniversallyCatenary (Localization M) :=
  h.of_isLocalization M _

/-- Let `A` be a quasi-excellent ring and let `L` be a localization of `A` at a submonoid `M`. Then `L` is quasi-excellent (Theorem 5.2.8, part 2, for localizations). -/
theorem IsQuasiExcellent.of_isLocalization {A : Type u} [CommRing A] (h : IsQuasiExcellent A)
    (M : Submonoid A) (L : Type u) [CommRing L] [Algebra A L] [IsLocalization M L] :
    IsQuasiExcellent L :=
  ⟨IsLocalization.isNoetherianRing M L h.isNoetherianRing, h.isGRing.of_isLocalization M L,
    h.isJ2.of_isLocalization M L⟩

/-- Let `A` be a quasi-excellent ring and let `M` be a submonoid of `A`. Then `M⁻¹A` is quasi-excellent. -/
theorem IsQuasiExcellent.localization {A : Type u} [CommRing A] (h : IsQuasiExcellent A)
    (M : Submonoid A) : IsQuasiExcellent (Localization M) :=
  h.of_isLocalization M _

/-- Let `A` be an excellent ring and let `L` be a localization of `A` at a submonoid `M`. Then `L` is excellent (Theorem 5.2.8, part 2, for localizations). -/
theorem IsExcellent.of_isLocalization {A : Type u} [CommRing A] (h : IsExcellent A)
    (M : Submonoid A) (L : Type u) [CommRing L] [Algebra A L] [IsLocalization M L] :
    IsExcellent L :=
  ⟨h.isQuasiExcellent.of_isLocalization M L, h.isUniversallyCatenary.of_isLocalization M L⟩

/-- Let `A` be an excellent ring and let `M` be a submonoid of `A`. Then `M⁻¹A` is excellent. -/
theorem IsExcellent.localization {A : Type u} [CommRing A] (h : IsExcellent A)
    (M : Submonoid A) : IsExcellent (Localization M) :=
  h.of_isLocalization M _

/-! ### Finitely generated algebras -/

/-- Let `A` be a quasi-excellent ring and let `B` be a finitely generated `A`-algebra. If `B` is a G-ring, then `B` is quasi-excellent. The G-ring property of `B` is Theorem 5.1.7, part 2, and it is not proved. -/
theorem IsQuasiExcellent.of_finiteType {A : Type u} [CommRing A] (h : IsQuasiExcellent A)
    (B : Type u) [CommRing B] [Algebra A B] [Algebra.FiniteType A B] (hB : IsGRing B) :
    IsQuasiExcellent B :=
  ⟨(h.isJ2_of_finiteType B).1, hB, (h.isJ2_of_finiteType B).2⟩

/-- Let `A` be an excellent ring and let `B` be a finitely generated `A`-algebra. If `B` is a G-ring, then `B` is excellent. The G-ring property of `B` is Theorem 5.1.7, part 2, and it is not proved. -/
theorem IsExcellent.of_finiteType {A : Type u} [CommRing A] (h : IsExcellent A) (B : Type u)
    [CommRing B] [Algebra A B] [Algebra.FiniteType A B] (hB : IsGRing B) : IsExcellent B :=
  ⟨h.isQuasiExcellent.of_finiteType B hB, h.isUniversallyCatenary_of_finiteType B⟩

end Singularity.Algebra
