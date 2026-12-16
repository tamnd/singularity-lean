/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.Completion
import Singularity.Algebra.CompletionCores
import Singularity.Algebra.CoefficientFieldSmooth
import Singularity.Algebra.PowerSeriesFlat

/-!
# The Frobenius of a regular local ring is flat

This file proves one direction of map node SG0000000N, the theorem of Kunz. Let `(R, m, κ)` be a regular local ring of prime characteristic `p`. Then the Frobenius `F : R → R` is flat. This is one direction of the local case of Volume 1, Theorem 6.4.7 of the handbook.

The proof follows the handbook. Let `ι : R → R̂` be the `m`-adic completion.

* The ring `R̂` is a regular local ring (`Singularity.Algebra.isRegularLocalRing_adicCompletion_iff`). It is complete and separated for the topology of its maximal ideal, by an instance of Mathlib. The map `ι` is injective, so `R̂` has characteristic `p`.
* The Cohen structure theorem (`Singularity.Algebra.nonempty_ringEquiv_mvPowerSeries_of_charP`) gives `R̂ ≅ κ̂[[X_1, ..., X_d]]`, with `κ̂` the residue field of `R̂`.
* The Frobenius of `κ̂[[X_1, ..., X_d]]` is flat (`Singularity.Algebra.frobenius_mvPowerSeries_flat`). A ring isomorphism commutes with the Frobenius, so the Frobenius of `R̂` is flat.
* The map `ι` commutes with the Frobenius. So `ι ∘ F_R = F_R̂ ∘ ι` is flat, because `R̂` is flat over `R`.
* The ring `R̂` is faithfully flat over `R` (`Singularity.Algebra.faithfullyFlat_adicCompletion`). Descent of flatness (`Singularity.Algebra.flat_of_faithfullyFlat_of_flat`) then shows that `F_R` is flat.

## Main results

* `Singularity.Algebra.flat_of_comp_of_faithfullyFlat`: let `f : A → B` be a ring map and let `C` be a faithfully flat `B`-algebra. If `B → C` composed with `f` is flat, then `f` is flat.
* `Singularity.Algebra.flat_frobenius_of_ringEquiv`: flatness of the Frobenius is invariant under ring isomorphisms.
* `Singularity.Algebra.flat_frobenius_of_isRegularLocalRing`: the Frobenius of a regular local ring of characteristic `p` is flat.

## References

* [Kun69] E. Kunz, Characterizations of regular local rings of characteristic p, Amer. J. Math. 91 (1969).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Algebra

open IsLocalRing

/-- Descent of flatness for ring maps (Volume 1, Lemma 6.4.6 of the handbook). Let `f : A → B` be a ring map and let `C` be a faithfully flat `B`-algebra. If the composite `A → B → C` is flat, then `f` is flat. -/
theorem flat_of_comp_of_faithfullyFlat {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra B C] [Module.FaithfullyFlat B C] (f : A →+* B)
    (h : ((algebraMap B C).comp f).Flat) : f.Flat := by
  let _ : Algebra A B := f.toAlgebra
  let _ : Algebra A C := ((algebraMap B C).comp f).toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Flat A C := h
  exact flat_of_faithfullyFlat_of_flat A B C

/-- Let `e : A ≃+* B` be a ring isomorphism of rings of exponential characteristic `p`. If the Frobenius of `A` is flat, then the Frobenius of `B` is flat. The reason is that `F_B = e ∘ F_A ∘ e⁻¹`. -/
theorem flat_frobenius_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (p : ℕ)
    [ExpChar A p] [ExpChar B p] (e : A ≃+* B) (h : (frobenius A p).Flat) :
    (frobenius B p).Flat := by
  have he : frobenius B p =
      (e.toRingHom.comp (frobenius A p)).comp e.symm.toRingHom := by
    ext x
    simp [frobenius_def]
  rw [he]
  exact RingHom.Flat.comp (.of_bijective e.symm.bijective)
    (RingHom.Flat.comp h (.of_bijective e.bijective))

attribute [local instance] charP_mvPowerSeries

/-- One direction of the theorem of Kunz, in the local case (Volume 1, Theorem 6.4.7 of the handbook). Let `R` be a regular local ring of prime characteristic `p`. Then the Frobenius of `R` is flat. The proof uses the completion `R̂`, the Cohen structure theorem for `R̂`, the flatness of the Frobenius of a power series ring over a field, and descent of flatness along `R → R̂`. -/
theorem flat_frobenius_of_isRegularLocalRing {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] : (frobenius R p).Flat := by
  let S := AdicCompletion (maximalIdeal R) R
  have : Module.FaithfullyFlat R S := (faithfullyFlat_adicCompletion.{u, u} R).1
  have hinj : Function.Injective (algebraMap R S) := (adicCompletion_isLocalRing R).2.2.2
  have : CharP S p := charP_of_injective_algebraMap hinj p
  have : IsRegularLocalRing S := (isRegularLocalRing_adicCompletion_iff R).mpr inferInstance
  have : CharP (ResidueField S) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
    rw [← map_natCast (residue S), CharP.cast_eq_zero, map_zero])
  obtain ⟨e⟩ := nonempty_ringEquiv_mvPowerSeries_of_charP (R := S) p
  have hS : (frobenius S p).Flat :=
    flat_frobenius_of_ringEquiv p e (frobenius_mvPowerSeries_flat _ p)
  have hcomm : (algebraMap R S).comp (frobenius R p) = (frobenius S p).comp (algebraMap R S) := by
    ext x
    simp [frobenius_def]
  refine flat_of_comp_of_faithfullyFlat (C := S) (frobenius R p) ?_
  rw [hcomm]
  exact RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr inferInstance) hS

end Singularity.Algebra
