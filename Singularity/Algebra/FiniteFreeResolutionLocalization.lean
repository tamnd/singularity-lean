/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.FiniteFreeResolution
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Localization of finite free resolutions

Let `T` be a submonoid of `R` and let `S` be the localization of `R` at `T`. This file proves
that the localization of a module with a finite free resolution of length `n` over `R` has a
finite free resolution of length `n` over `S`. Localization is exact, so it keeps the exact
sequence `0 → Fₙ → ⋯ → F₀ → M → 0`, and the localization of `Rᵏ` is `Sᵏ`. The proof of
Kaplansky of the theorem of Auslander and Buchsbaum uses this result to move a resolution from
a regular local ring `R` to `R[1/x]` ([Mat89, Theorem 20.3]).
Volume 1, Section 1.3 of the handbook states this theorem without proof (node
SG00000023).

## Main results

* `HasFiniteFreeResolution.of_isLocalizedModule`: let `f : M → M'` be a localization of
  `R`-modules at `T`, with `M'` a module over `S`. If `M` has a finite free resolution of
  length `n` over `R`, then `M'` has a finite free resolution of length `n` over `S`.
* `HasFiniteFreeResolution.localizedModule`: the same result for `LocalizedModule T M` over
  `Localization T`.

## The proof

The proof is by induction on `n`. The map `Rᵏ → Sᵏ` is a localization at `T`. If
`M ≅ Rᵏ ⧸ N`, then the localization of `M` is `Sᵏ ⧸ N'` with `N'` the localization of `N` in
`Sᵏ` (`Submodule.localized'`), and the induction hypothesis applies to `N → N'`.

## References

* [Mat89] H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1989.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Algebra

namespace HasFiniteFreeResolution

variable {R : Type u} [CommRing R] (T : Submonoid R) {S : Type u} [CommRing S] [Algebra R S]
  [IsLocalization T S]

/-- The map `Rᵏ → Sᵏ` given by the algebra map in each coordinate. -/
noncomputable abbrev piAlgebraMap (S : Type u) [CommRing S] [Algebra R S] (k : ℕ) :
    (Fin k → R) →ₗ[R] (Fin k → S) :=
  LinearMap.pi fun i => Algebra.linearMap R S ∘ₗ LinearMap.proj i

instance (k : ℕ) : IsLocalizedModule T (piAlgebraMap S k) :=
  IsLocalizedModule.pi T fun _ => Algebra.linearMap R S

/-- Let `f : M → M'` be a localization of `R`-modules at `T`, with `M'` a module over the
localization `S` of `R` at `T`. If `M` has a finite free resolution of length `n` over `R`, then
`M'` has a finite free resolution of length `n` over `S`. -/
theorem of_isLocalizedModule {n : ℕ} : ∀ {M M' : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] [Module S M'] [IsScalarTower R S M']
    (f : M →ₗ[R] M') [IsLocalizedModule T f],
    HasFiniteFreeResolution R n M → HasFiniteFreeResolution S n M' := by
  induction n with
  | zero =>
    intro M M' _ _ _ _ _ _ f _ h
    obtain ⟨k, ⟨e⟩⟩ := zero_iff.mp h
    have : IsLocalizedModule T (f ∘ₗ e.symm.toLinearMap) :=
      IsLocalizedModule.of_linearEquiv_right T f e.symm
    exact zero_iff.mpr ⟨k, ⟨(IsLocalizedModule.linearEquiv T (f ∘ₗ e.symm.toLinearMap)
      (piAlgebraMap S k)).extendScalarsOfIsLocalization T S⟩⟩
  | succ n ih =>
    intro M M' _ _ _ _ _ _ f _ h
    obtain ⟨k, N, hN, ⟨e⟩⟩ := succ_iff.mp h
    let g : (Fin k → R) →ₗ[R] (Fin k → S) := piAlgebraMap S k
    let N' : Submodule S (Fin k → S) := N.localized' S T g
    have hN' : HasFiniteFreeResolution S n N' := ih (N.toLocalized' S T g) hN
    let q := N.toLocalizedQuotient' S T g
    have : IsLocalizedModule T (q ∘ₗ e.toLinearMap) :=
      IsLocalizedModule.of_linearEquiv_right T q e
    exact succ_iff.mpr ⟨k, N', hN', ⟨(IsLocalizedModule.linearEquiv T f
      (q ∘ₗ e.toLinearMap)).extendScalarsOfIsLocalization T S⟩⟩

/-- The localization of a module with a finite free resolution of length `n` has a finite free
resolution of length `n` over the localization of the ring. -/
theorem localizedModule {n : ℕ} {M : Type u} [AddCommGroup M] [Module R M]
    (h : HasFiniteFreeResolution R n M) :
    HasFiniteFreeResolution (Localization T) n (LocalizedModule T M) :=
  of_isLocalizedModule T (LocalizedModule.mkLinearMap T M) h

end HasFiniteFreeResolution

end Singularity.Algebra
