/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Flat.Stability

/-!
# Flatness of a monoid algebra of a product

Let `R → k` be a flat ring map and `M`, `N` commutative monoids. This file proves that `k[M × N]` is flat over `R[M]`, by the map `r e^m ↦ r e^(m, 0)`. The ring `k[M × N]` is `k[N][M]`, the base change of `k[N]` from `R` to `R[M]`, and `k[N]` is flat over `R`. Step 1 of the proof of Theorem 9.1.4 of Volume 10 of the handbook uses it for `R = 𝔽_p`, `k` the residue field and `M × N = Q ⊕ ℕ^c`: the ring `κ[Q ⊕ ℕ^c]` is flat over `𝔽_p[Q]`.

## Main definitions

* `prodInclAlgHom R k M N`: the map `R[M] → k[M × N]`, `r e^m ↦ r e^(m, 0)`.

## Main results

* `flat_prodInclAlgHom`: if `k` is flat over `R`, then `k[M × N]` is flat over `R[M]`.
-/

namespace Singularity.Algebra

open AddMonoidAlgebra

variable (R k : Type*) [CommRing R] [CommRing k] [Algebra R k] (M N : Type*) [AddCommMonoid M]
  [AddCommMonoid N]

/-- The map `R[M] → k[M × N]` with `r e^m ↦ r e^(m, 0)`: the map `R[M] → k[N][M]` of the coefficients, followed by `k[N][M] ≅ k[M × N]`. -/
noncomputable def prodInclAlgHom : AddMonoidAlgebra R M →ₐ[R] AddMonoidAlgebra k (M × N) :=
  (curryAlgEquiv R (A := k) (M := M) (N := N)).symm.toAlgHom.comp
    (mapAlgHom M (Algebra.ofId R (AddMonoidAlgebra k N)))

@[simp]
theorem prodInclAlgHom_single (m : M) (r : R) :
    prodInclAlgHom R k M N (single m r) = single (m, 0) (algebraMap R k r) := by
  simp [prodInclAlgHom]

open scoped AlgebraMonoidAlgebra in
/-- **`k[M × N]` is flat over `R[M]`** if `k` is flat over `R`. The ring `k[N][M]` is the base change of the flat `R`-module `k[N]` to `R[M]`. -/
theorem flat_prodInclAlgHom [Module.Flat R k] : (prodInclAlgHom R k M N).toRingHom.Flat := by
  have : Module.Flat R (AddMonoidAlgebra k N) := Module.Flat.trans R k _
  have : Module.Flat (AddMonoidAlgebra R M) (AddMonoidAlgebra (AddMonoidAlgebra k N) M) :=
    Module.Flat.isBaseChange (R := R) (S := AddMonoidAlgebra R M) (M := AddMonoidAlgebra k N)
      (N := AddMonoidAlgebra (AddMonoidAlgebra k N) M) (h := Algebra.IsPushout.out)
  have h1 : (mapAlgHom M (Algebra.ofId R (AddMonoidAlgebra k N))).toRingHom.Flat :=
    RingHom.flat_algebraMap_iff.mpr this
  exact h1.comp (RingHom.Flat.of_bijective
    (curryAlgEquiv R (A := k) (M := M) (N := N)).symm.bijective)

end Singularity.Algebra
