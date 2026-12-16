/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.FiniteFreeResolution
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.RingTheory.Finiteness.Prod

/-!
# A projective module with a finite free resolution is stably free

Let `M` be a projective `R`-module with a finite free resolution
`0 → Fₙ → ⋯ → F₀ → M → 0`. This file proves that `M` is stably free: there is a finite free
module `F` such that `M × F` is free. The proof of [Mat89, Theorem 20.3] uses this result.
The proof of Kaplansky of the theorem of Auslander and Buchsbaum uses this result for an
invertible ideal, which is then free by the top exterior power.
Volume 1, Section 1.3 of the handbook states this theorem without proof (node
SG00000023).

## Main results

* `HasFiniteFreeResolution.isStablyFree`: a projective module with a finite free resolution is
  stably free.

## The proof

The proof is by induction on the length `n`. If `n = 0`, then `M` is free. If `n > 0`, then
`M ≅ Rᵏ ⧸ N` with `N` a module that has a finite free resolution of length `n - 1`. The map
`Rᵏ → M` has a section, because `M` is projective. Thus `Rᵏ ≅ N × M`, and `N` is projective.
By induction, `N × Q` is free for a finite free module `Q`. Then `M × (N × Q) ≅ Rᵏ × Q` is free,
and `N × Q` is finite and free, so `M` is stably free.

## References

* [Mat89] H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1989.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Algebra

namespace HasFiniteFreeResolution

variable {R : Type u} [CommRing R]

/-- A projective module with a finite free resolution is stably free. -/
theorem isStablyFree {n : ℕ} : ∀ {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Projective R M], HasFiniteFreeResolution R n M → Module.IsStablyFree R M := by
  induction n with
  | zero =>
    intro M _ _ _ h
    obtain ⟨k, ⟨e⟩⟩ := zero_iff.mp h
    have : Module.Free R M := Module.Free.of_equiv e.symm
    infer_instance
  | succ n ih =>
    intro M _ _ _ h
    obtain ⟨k, N, hN, ⟨e⟩⟩ := succ_iff.mp h
    -- The map `Rᵏ → M` onto `M` and its kernel `N`.
    let π : (Fin k → R) →ₗ[R] M := e.symm.toLinearMap ∘ₗ N.mkQ
    have hπ : Function.Surjective π := e.symm.surjective.comp N.mkQ_surjective
    have hex : Function.Exact N.subtype π := by
      rw [LinearMap.exact_iff]
      ext y
      simp [π]
    -- The section of `π` gives `Rᵏ ≅ N × M`.
    obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
    let E : (Fin k → R) ≃ₗ[R] N × M :=
      (hex.splitSurjectiveEquiv N.injective_subtype ⟨s, hs⟩).1
    have : Module.Projective R N :=
      Module.Projective.of_split (E.symm.toLinearMap ∘ₗ LinearMap.inl R N M)
        (LinearMap.fst R N M ∘ₗ E.toLinearMap) (by ext x; simp)
    have : Module.IsStablyFree R N := ih hN
    have : Module.Finite R N := hN.finite
    obtain ⟨Q, _, _, _, _, _⟩ := Module.IsStablyFree.exist_free_prod R N
    -- `M × (N × Q) ≅ Rᵏ × Q` is free.
    let E' : (M × (N × Q)) ≃ₗ[R] ((Fin k → R) × Q) :=
      (LinearEquiv.prodAssoc R M N Q).symm ≪≫ₗ
        ((LinearEquiv.prodComm R M N).prodCongr (LinearEquiv.refl R Q)) ≪≫ₗ
        (E.symm.prodCongr (LinearEquiv.refl R Q))
    have : Module.Free R (M × (N × Q)) := Module.Free.of_equiv E'.symm
    exact Module.IsStablyFree.of_free_prod R M (N × Q)

end HasFiniteFreeResolution

end Singularity.Algebra
