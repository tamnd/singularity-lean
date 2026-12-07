/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Algebra.Defs

/-!
# The Frobenius push-forward

Let `R` be a ring of prime characteristic `p`. The module `F_* R` of Volume 1, Section 6.1 of the handbook is the ring `R` as an `R`-algebra through the Frobenius `r ↦ r ^ p`. In Lean it is the type synonym `FrobeniusPushforward R p`, with the action `a • x = a ^ p * x`.

## Main definitions

* `Singularity.Algebra.FrobeniusPushforward R p`: the ring `R` as an `R`-algebra through the Frobenius.
* `Singularity.Algebra.FrobeniusPushforward.of`: the identity map from `R` to `F_* R`.
-/

universe u

namespace Singularity.Algebra

/-- The ring `R` as an `R`-algebra through the Frobenius `r ↦ r ^ p`. This is the module `F_* R`. -/
def FrobeniusPushforward (R : Type u) (_p : ℕ) : Type u := R

namespace FrobeniusPushforward

variable (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

instance : CommRing (FrobeniusPushforward R p) := inferInstanceAs (CommRing R)

/-- The identity map from `R` to `F_* R`. -/
def of : R ≃+* FrobeniusPushforward R p := RingEquiv.refl R

instance : Algebra R (FrobeniusPushforward R p) :=
  ((of R p).toRingHom.comp (frobenius R p)).toAlgebra

variable {R p}

theorem smul_of (a b : R) : a • of R p b = of R p (a ^ p * b) := rfl

theorem symm_smul (a : R) (x : FrobeniusPushforward R p) :
    (of R p).symm (a • x) = a ^ p * (of R p).symm x := rfl

end FrobeniusPushforward

end Singularity.Algebra
