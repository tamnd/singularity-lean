/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.GRingCharZeroFiniteType

/-!
# Geometric regularity under a finitely generated field extension

Let `k` be a field, let `B` be a `k`-algebra and let `K` be a field extension of `k`. This file
proves that `B ⊗_k K` is a regular ring when `B` is regular, `K / k` is separable and
`B ⊗_k K` is Noetherian, which holds when `K / k` is finitely generated. Conversely, `B` is
regular when it is Noetherian and `B ⊗_k K` is regular, since `B ⊗_k K` is faithfully flat over
`B`. Over a field `k` of characteristic `0`, every extension is separable and geometric regularity
over `k` (Definition 5.1.1 of Volume 1) is regularity. So `B` is geometrically regular over `k` if
and only if `K ⊗_k B` is geometrically regular over `K`, for a finitely generated extension `K` of
`k` and a Noetherian `B`. This is one step of the proof that a finitely generated algebra over a
Noetherian G-ring is a G-ring ([Mat89, Theorem 32.4]), over a field of characteristic `0`.

## Main results

* `Singularity.Algebra.isNoetherianRing_tensorProduct_of_essFiniteType`: `B ⊗_k K` is Noetherian
  when `B` is Noetherian and `K / k` is finitely generated.
* `Singularity.Algebra.isRegularRing_tensorProduct_of_isTranscendentalSeparable`: `B ⊗_k K` is
  regular when `B` is regular, `K / k` is separable and `B ⊗_k K` is Noetherian.
* `Singularity.Algebra.isRegularRing_tensorProduct_of_essFiniteType`: the same when `K / k` is
  separable and finitely generated.
* `Singularity.Algebra.isRegularRing_of_isRegularRing_tensorProduct`: `B` is regular when it is
  Noetherian, `K / k` is separable and `B ⊗_k K` is regular.
* `Singularity.Algebra.isRegularRing_tensorProduct_iff`: the two together.
* `Singularity.Algebra.isGeometricallyRegular_iff_isRegularRing_of_charZero`: over a field of
  characteristic `0`, geometric regularity is regularity.
* `Singularity.Algebra.IsGeometricallyRegular.tensorProduct_of_charZero`: over a field `k` of
  characteristic `0`, if `B` is geometrically regular over `k` and `K / k` is finitely generated,
  then `K ⊗_k B` is geometrically regular over `K`.
* `Singularity.Algebra.IsGeometricallyRegular.of_tensorProduct_of_charZero`: the converse, for a
  Noetherian `B` and any extension `K` of `k`.
* `Singularity.Algebra.isGeometricallyRegular_tensorProduct_iff_of_charZero`: the two together.

## The argument

The ring `B ⊗_k K` is essentially of finite type over `B` when `K / k` is finitely generated, so it
is Noetherian when `B` is. For a prime `Q` of `B ⊗_k K` over the prime `P` of `B`, the local ring
of `B ⊗_k K` at `Q` is regular if and only if `B_P` is, by separable base change
(`isRegularLocalRing_localization_tensorProduct_iff`). Every prime of `B` lies under a prime of
`B ⊗_k K`, because `K` is free and nonzero over `k`, so `B ⊗_k K` is faithfully flat over `B`. In
characteristic `0`, a regular `K`-algebra is geometrically regular over `K`
(`isGeometricallyRegular_of_isRegularRing_of_charZero`), and `K ⊗_k B` is `B ⊗_k K`.

## What is not proved

In characteristic `p`, geometric regularity is not regularity, and the base change along a
finitely generated extension needs the reduction to purely inseparable extensions of
[EGA IV, 6.7]. It is not proved here.

## References

* [Mat89] H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1989.
* [EGA IV] A. Grothendieck, *Éléments de géométrie algébrique IV*, Publ. Math. IHÉS, 1964 to 1967.
-/

open TensorProduct

universe u

namespace Singularity.Algebra

section Separable

variable {k K B : Type u} [Field k] [Field K] [Algebra k K] [CommRing B] [Algebra k B]

/-- Let `B` be a Noetherian `k`-algebra and let `K` be a finitely generated field extension of
`k`. Then `B ⊗_k K` is Noetherian: it is essentially of finite type over `B`. -/
theorem isNoetherianRing_tensorProduct_of_essFiniteType [Algebra.EssFiniteType k K]
    [IsNoetherianRing B] : IsNoetherianRing (B ⊗[k] K) :=
  Algebra.EssFiniteType.isNoetherianRing B _

/-- **Separable base change keeps regularity.** Let `K / k` be a separable field extension and
let `B` be a regular `k`-algebra such that `B ⊗_k K` is Noetherian. Then `B ⊗_k K` is a regular
ring. Its local ring at a prime `Q` is regular because the local ring of `B` at the prime under
`Q` is (`isRegularLocalRing_localization_tensorProduct_iff`). -/
theorem isRegularRing_tensorProduct_of_isTranscendentalSeparable
    [Algebra.IsTranscendentalSeparable k K] [IsRegularRing B] [IsNoetherianRing (B ⊗[k] K)] :
    IsRegularRing (B ⊗[k] K) := by
  rw [isRegularRing_iff]
  intro Q _
  exact (isRegularLocalRing_localization_tensorProduct_iff (K₀ := k) (K := K) (A := B) Q).mp
    inferInstance

/-- Let `K / k` be a separable field extension that is finitely generated, and let `B` be a
regular `k`-algebra. Then `B ⊗_k K` is a regular ring. -/
theorem isRegularRing_tensorProduct_of_essFiniteType [Algebra.IsTranscendentalSeparable k K]
    [Algebra.EssFiniteType k K] [IsRegularRing B] : IsRegularRing (B ⊗[k] K) := by
  have := isNoetherianRing_tensorProduct_of_essFiniteType (k := k) (K := K) (B := B)
  exact isRegularRing_tensorProduct_of_isTranscendentalSeparable

/-- **Regularity descends along a separable base change.** Let `K / k` be a separable field
extension and let `B` be a Noetherian `k`-algebra such that `B ⊗_k K` is a regular ring. Then
`B` is a regular ring. The ring `B ⊗_k K` is faithfully flat over `B`, since `K` is free and
nonzero over `k`, so each prime `P` of `B` lies under a prime `Q` of `B ⊗_k K`, and `B_P` is
regular because the local ring at `Q` is (`isRegularLocalRing_localization_tensorProduct_iff`). -/
theorem isRegularRing_of_isRegularRing_tensorProduct [Algebra.IsTranscendentalSeparable k K]
    [IsNoetherianRing B] [IsRegularRing (B ⊗[k] K)] : IsRegularRing B := by
  rw [isRegularRing_iff]
  intro P _
  obtain ⟨Q, _, hQ⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := B ⊗[k] K) P
  have hP : Q.comap (algebraMap B (B ⊗[k] K)) = P := (Ideal.over_def Q P).symm
  subst hP
  exact (isRegularLocalRing_localization_tensorProduct_iff (K₀ := k) (K := K) (A := B) Q).mpr
    inferInstance

/-- Let `K / k` be a separable field extension that is finitely generated, and let `B` be a
Noetherian `k`-algebra. Then `B ⊗_k K` is a regular ring if and only if `B` is. -/
theorem isRegularRing_tensorProduct_iff [Algebra.IsTranscendentalSeparable k K]
    [Algebra.EssFiniteType k K] [IsNoetherianRing B] :
    IsRegularRing (B ⊗[k] K) ↔ IsRegularRing B :=
  ⟨fun _ => isRegularRing_of_isRegularRing_tensorProduct (k := k) (K := K),
    fun _ => isRegularRing_tensorProduct_of_essFiniteType⟩

end Separable

section CharZero

variable {k K B : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] [CommRing B]
  [Algebra k B]

/-- Over a field `k` of characteristic `0`, a `k`-algebra is geometrically regular if and only if
it is a regular ring. -/
theorem isGeometricallyRegular_iff_isRegularRing_of_charZero :
    IsGeometricallyRegular k B ↔ IsRegularRing B :=
  ⟨IsGeometricallyRegular.isRegularRing,
    fun _ => isGeometricallyRegular_of_isRegularRing_of_charZero⟩

/-- **Geometric regularity under a finitely generated field extension, in characteristic `0`.**
Let `k` be a field of characteristic `0`, let `B` be a geometrically regular `k`-algebra and let
`K` be a finitely generated field extension of `k`. Then `K ⊗_k B` is geometrically regular over
`K`. The ring `B` is regular, `K / k` is separable, so `B ⊗_k K` is regular
(`isRegularRing_tensorProduct_of_essFiniteType`), and a regular algebra over the field `K` of
characteristic `0` is geometrically regular. -/
theorem IsGeometricallyRegular.tensorProduct_of_charZero [Algebra.EssFiniteType k K]
    (h : IsGeometricallyRegular k B) : IsGeometricallyRegular K (K ⊗[k] B) := by
  have := h.isRegularRing
  have : IsRegularRing (B ⊗[k] K) := isRegularRing_tensorProduct_of_essFiniteType
  have : IsRegularRing (K ⊗[k] B) :=
    IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm k B K).toRingEquiv
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  exact isGeometricallyRegular_of_isRegularRing_of_charZero

/-- Let `k` be a field of characteristic `0`, let `B` be a Noetherian `k`-algebra and let `K` be
a field extension of `k` such that `K ⊗_k B` is geometrically regular over `K`. Then `B` is
geometrically regular over `k`. The ring `B ⊗_k K` is regular, so `B` is regular
(`isRegularRing_of_isRegularRing_tensorProduct`). -/
theorem IsGeometricallyRegular.of_tensorProduct_of_charZero [IsNoetherianRing B]
    (h : IsGeometricallyRegular K (K ⊗[k] B)) : IsGeometricallyRegular k B := by
  have := h.isRegularRing
  have : IsRegularRing (B ⊗[k] K) :=
    IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm k K B).toRingEquiv
  have : IsRegularRing B := isRegularRing_of_isRegularRing_tensorProduct (k := k) (K := K)
  exact isGeometricallyRegular_of_isRegularRing_of_charZero

/-- Let `k` be a field of characteristic `0`, let `B` be a Noetherian `k`-algebra and let `K` be
a finitely generated field extension of `k`. Then `K ⊗_k B` is geometrically regular over `K` if
and only if `B` is geometrically regular over `k`. -/
theorem isGeometricallyRegular_tensorProduct_iff_of_charZero [Algebra.EssFiniteType k K]
    [IsNoetherianRing B] : IsGeometricallyRegular K (K ⊗[k] B) ↔ IsGeometricallyRegular k B :=
  ⟨IsGeometricallyRegular.of_tensorProduct_of_charZero, fun h => h.tensorProduct_of_charZero⟩

end CharZero

end Singularity.Algebra
