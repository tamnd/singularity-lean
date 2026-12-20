/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Unramified.Field

/-!
# Separability from the vanishing of derivations

A finite extension of fields `K / F` such that every `F`-derivation of `K` into `K` is zero is
separable. The derivations vanish, so the module of Kaehler differentials `Ω[K/F]` is zero, and
`K / F` is formally unramified, hence separable by Mathlib.

The lemma was first proved for the perturbation of generators
(`Singularity/Valuation/T3PerturbGenerators.lean`). It sits here, with Mathlib imports only, so
that files of the main line can use it.

## Main results

* `Singularity.isSeparable_of_forall_derivation_eq_zero`: a finite field extension with no nonzero
  derivation is separable.
-/

namespace Singularity

/-- **No derivation gives separability.** Let `K/F` be a finite extension of fields such that each derivation of `K` over `F` with values in `K` is zero. Then `K/F` is separable. The module `Ω[K/F]` is zero, so `K/F` is formally unramified. -/
theorem isSeparable_of_forall_derivation_eq_zero {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] (h : ∀ D : Derivation F K K, D = 0) : Algebra.IsSeparable F K := by
  have hD : ∀ a : K, KaehlerDifferential.D F K a = 0 := fun a =>
    (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => by
      have := DFunLike.congr_fun (h (φ.compDer (KaehlerDifferential.D F K))) a
      simpa using this
  have : Subsingleton (KaehlerDifferential F K) := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    have hx : x ∈ Submodule.span K (Set.range (KaehlerDifferential.D F K)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    have hle : Submodule.span K (Set.range (KaehlerDifferential.D F K)) ≤ ⊥ := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      simp [hD a]
    simpa using hle hx
  have : Algebra.FormallyUnramified F K := ⟨inferInstance⟩
  exact Algebra.FormallyUnramified.isSeparable F K

end Singularity
