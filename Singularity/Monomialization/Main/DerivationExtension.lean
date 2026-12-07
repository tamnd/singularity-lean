/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Extension of derivations along separable algebraic extensions

The fact (D1) of Section 17.1 of Volume 10 of the handbook: if `F'/F` is separable algebraic, every derivation `D : F → Ω` has exactly one extension to a derivation `D' : F' → Ω`. The proof here goes through Kähler differentials. A separable algebraic extension of fields is formally étale (`Algebra.FormallyEtale.of_isSeparable` in Mathlib), and for a formally étale `S`-algebra `T` the module `Ω[T/R]` is the base change of `Ω[S/R]` to `T` (`KaehlerDifferential.isBaseChange_of_formallyEtale`). So `R`-derivations of `T` into a `T`-module are the same as `R`-derivations of `S` into it. The same holds for a localization `S → T`, which is formally étale too; Lemma 17.1.2 uses this for `k[t] → k(t)`.

## Main results

* `existsUnique_derivation_of_formallyEtale`: along a formally étale `S`-algebra `T`, every `R`-derivation of `S` into a `T`-module extends uniquely to `T`.
* `existsUnique_derivation_of_isSeparable`: (D1), the case of a separable algebraic extension of fields.
* `existsUnique_derivation_of_isLocalization`: the case of a localization.
-/

namespace Singularity.Monomialization

variable {R S T M : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  [Algebra S T] [IsScalarTower R S T] [AddCommGroup M] [Module T M] [Module S M] [Module R M]
  [IsScalarTower S T M] [IsScalarTower R S M] [IsScalarTower R T M]

/-- Along a formally étale `S`-algebra `T`, every `R`-derivation `D` of `S` into a `T`-module `M` has exactly one extension to an `R`-derivation of `T` into `M`. -/
theorem existsUnique_derivation_of_formallyEtale [Algebra.FormallyEtale S T]
    (D : Derivation R S M) :
    ∃! D' : Derivation R T M, ∀ s, D' (algebraMap S T s) = D s := by
  have h := KaehlerDifferential.isBaseChange_of_formallyEtale R S T
  refine ⟨(h.lift D.liftKaehlerDifferential).compDer (KaehlerDifferential.D R T), fun s => ?_,
    fun D' hD' => ?_⟩
  · show h.lift D.liftKaehlerDifferential (KaehlerDifferential.D R T (algebraMap S T s)) = D s
    rw [← KaehlerDifferential.map_D R R S T, h.lift_eq,
      Derivation.liftKaehlerDifferential_comp_D]
  · have key : h.lift D.liftKaehlerDifferential = D'.liftKaehlerDifferential := by
      refine h.algHom_ext' _ _ (Derivation.liftKaehlerDifferential_unique
        ((h.lift D.liftKaehlerDifferential).restrictScalars S ∘ₗ KaehlerDifferential.map R R S T)
        (D'.liftKaehlerDifferential.restrictScalars S ∘ₗ KaehlerDifferential.map R R S T)
        (Derivation.ext fun s => ?_))
      show h.lift D.liftKaehlerDifferential
          (KaehlerDifferential.map R R S T (KaehlerDifferential.D R S s)) =
        D'.liftKaehlerDifferential (KaehlerDifferential.map R R S T (KaehlerDifferential.D R S s))
      rw [h.lift_eq, Derivation.liftKaehlerDifferential_comp_D, KaehlerDifferential.map_D,
        Derivation.liftKaehlerDifferential_comp_D, hD']
    rw [← D'.liftKaehlerDifferential_comp, key]

/-- (D1) of Section 17.1: along a separable algebraic extension of fields `F'/F`, every `R`-derivation `D` of `F` into an `F'`-module `M` has exactly one extension to an `R`-derivation of `F'` into `M`. -/
theorem existsUnique_derivation_of_isSeparable {F F' : Type*} [Field F] [Field F'] [Algebra R F]
    [Algebra R F'] [Algebra F F'] [IsScalarTower R F F'] [Module F' M] [Module F M]
    [IsScalarTower F F' M] [IsScalarTower R F M] [IsScalarTower R F' M] [Algebra.IsSeparable F F']
    (D : Derivation R F M) :
    ∃! D' : Derivation R F' M, ∀ s, D' (algebraMap F F' s) = D s :=
  haveI := Algebra.FormallyEtale.of_isSeparable F F'
  existsUnique_derivation_of_formallyEtale D

/-- Along a localization `T` of `S`, every `R`-derivation `D` of `S` into a `T`-module `M` has exactly one extension to an `R`-derivation of `T` into `M`. -/
theorem existsUnique_derivation_of_isLocalization (N : Submonoid S) [IsLocalization N T]
    (D : Derivation R S M) :
    ∃! D' : Derivation R T M, ∀ s, D' (algebraMap S T s) = D s :=
  haveI := Algebra.FormallyEtale.of_isLocalization (Rₘ := T) N
  existsUnique_derivation_of_formallyEtale D

end Singularity.Monomialization
