/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.GlobalDimension

/-!
# Finite free resolutions

A finite free resolution of length `n` of an `R`-module `M` is an exact sequence
`0 → Fₙ → ⋯ → F₁ → F₀ → M → 0` with each `Fᵢ` finite and free. This file gives the notion in a
recursive form and proves that each finite module over a regular local ring has a finite free
resolution. The result is a step in the proof of Kaplansky of the theorem of Auslander and
Buchsbaum: a regular local ring is factorial ([Mat89, Theorem 20.3]). Volume 1, Section 1.3 of
the handbook states this theorem without proof (node SG00000023), and the existence of the
resolutions uses the bound on the projective dimension of Volume 1, Section 1.6 (the theorem of
Serre).

## Main definitions

* `HasFiniteFreeResolution R n M`: the module `M` has a finite free resolution of length `n`.
  If `n = 0`, then `M` is isomorphic to `Rᵏ` for some `k`. If `n > 0`, then `M` is isomorphic to
  a quotient `Rᵏ ⧸ N` with `N` a submodule that has a finite free resolution of length `n - 1`.

## Main results

* `HasFiniteFreeResolution.of_linearEquiv`, `HasFiniteFreeResolution.mono` and
  `HasFiniteFreeResolution.finite`: the property is invariant under isomorphism, it holds for
  each length larger than a length where it holds, and the module is finite.
* `hasFiniteFreeResolution_of_hasProjectiveDimensionLT`: over a Noetherian local ring, a finite
  module of projective dimension less than `n + 1` has a finite free resolution of length `n`.
* `hasFiniteFreeResolution_of_isRegularLocalRing` and `exists_hasFiniteFreeResolution`: over a
  regular local ring of dimension `d`, each finite module has a finite free resolution of
  length `d`.

## Implementation notes

All the modules are in the universe of the ring, because the recursion uses the submodules of
`Fin k → R`.

## References

* [Mat89] H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1989.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open CategoryTheory

namespace Singularity.Algebra

/-- The module `M` has a finite free resolution of length `n`. For `n = 0`, the module `M` is
isomorphic to `Fin k → R` for some `k`. For `n + 1`, the module `M` is isomorphic to a quotient
of `Fin k → R` by a submodule that has a finite free resolution of length `n`. -/
def HasFiniteFreeResolution (R : Type u) [CommRing R] :
    ℕ → (M : Type u) → [AddCommGroup M] → [Module R M] → Prop
  | 0, M, _, _ => ∃ k : ℕ, Nonempty (M ≃ₗ[R] (Fin k → R))
  | n + 1, M, _, _ => ∃ (k : ℕ) (N : Submodule R (Fin k → R)),
      HasFiniteFreeResolution R n N ∧ Nonempty (M ≃ₗ[R] (Fin k → R) ⧸ N)

namespace HasFiniteFreeResolution

variable {R : Type u} [CommRing R] {M P : Type u} [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P]

theorem zero_iff :
    HasFiniteFreeResolution R 0 M ↔ ∃ k : ℕ, Nonempty (M ≃ₗ[R] (Fin k → R)) :=
  Iff.rfl

theorem succ_iff {n : ℕ} :
    HasFiniteFreeResolution R (n + 1) M ↔ ∃ (k : ℕ) (N : Submodule R (Fin k → R)),
      HasFiniteFreeResolution R n N ∧ Nonempty (M ≃ₗ[R] (Fin k → R) ⧸ N) :=
  Iff.rfl

/-- The property is invariant under a linear isomorphism. -/
theorem of_linearEquiv {n : ℕ} (h : HasFiniteFreeResolution R n M) (e : M ≃ₗ[R] P) :
    HasFiniteFreeResolution R n P := by
  cases n with
  | zero =>
    obtain ⟨k, ⟨f⟩⟩ := zero_iff.mp h
    exact zero_iff.mpr ⟨k, ⟨e.symm.trans f⟩⟩
  | succ n =>
    obtain ⟨k, N, hN, ⟨f⟩⟩ := succ_iff.mp h
    exact succ_iff.mpr ⟨k, N, hN, ⟨e.symm.trans f⟩⟩

/-- A finite free module has a finite free resolution of length `0`. -/
theorem zero_of_free [Module.Free R M] [Module.Finite R M] : HasFiniteFreeResolution R 0 M := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton M := Module.subsingleton R M
    exact zero_iff.mpr ⟨0, ⟨LinearEquiv.ofSubsingleton _ _⟩⟩
  · exact zero_iff.mpr ⟨_, ⟨(Module.finBasis R M).equivFun⟩⟩

/-- A resolution of length `n` gives a resolution of length `n + 1`. -/
theorem succ {n : ℕ} (h : HasFiniteFreeResolution R n M) :
    HasFiniteFreeResolution R (n + 1) M := by
  induction n generalizing M with
  | zero =>
    obtain ⟨k, ⟨e⟩⟩ := zero_iff.mp h
    exact succ_iff.mpr ⟨k, ⊥, zero_iff.mpr ⟨0, ⟨LinearEquiv.ofSubsingleton _ _⟩⟩,
      ⟨e.trans (Submodule.quotEquivOfEqBot ⊥ rfl).symm⟩⟩
  | succ n ih =>
    obtain ⟨k, N, hN, he⟩ := succ_iff.mp h
    exact succ_iff.mpr ⟨k, N, ih hN, he⟩

/-- A resolution of length `n` gives a resolution of each length `m ≥ n`. -/
theorem mono {n m : ℕ} (hnm : n ≤ m) (h : HasFiniteFreeResolution R n M) :
    HasFiniteFreeResolution R m M := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- A module with a finite free resolution is finite. -/
theorem finite {n : ℕ} (h : HasFiniteFreeResolution R n M) : Module.Finite R M := by
  cases n with
  | zero =>
    obtain ⟨k, ⟨e⟩⟩ := zero_iff.mp h
    exact Module.Finite.equiv e.symm
  | succ n =>
    obtain ⟨k, N, -, ⟨e⟩⟩ := succ_iff.mp h
    exact Module.Finite.equiv e.symm

end HasFiniteFreeResolution

section Existence

variable {R : Type u} [CommRing R]

/-- Over a Noetherian local ring, a finite module of projective dimension less than `n + 1` has a
finite free resolution of length `n`. A finite projective module over a local ring is free,
and the kernel of a map `Rᵏ → M` onto `M` has a smaller projective dimension. -/
theorem hasFiniteFreeResolution_of_hasProjectiveDimensionLT [IsLocalRing R] [IsNoetherianRing R]
    (n : ℕ) : ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      HasProjectiveDimensionLT (ModuleCat.of R M) (n + 1) → HasFiniteFreeResolution R n M := by
  induction n with
  | zero =>
    intro M _ _ _ h
    have : Module.Projective R M :=
      (IsProjective.iff_projective (R := R) M).mpr
        (projective_iff_hasProjectiveDimensionLT_one.mpr h)
    have : Module.Free R M := Module.free_of_flat_of_isLocalRing
    exact HasFiniteFreeResolution.zero_of_free
  | succ n ih =>
    intro M _ _ _ h
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
    have hS : f.shortComplexKer.ShortExact := LinearMap.shortExact_shortComplexKer hf
    have hK : HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.ker f)) (n + 1) :=
      (hS.hasProjectiveDimensionLT_X₃_iff n
        (inferInstanceAs (Projective (ModuleCat.of R (Fin k → R))))).mp h
    exact HasFiniteFreeResolution.succ_iff.mpr
      ⟨k, LinearMap.ker f, ih _ hK, ⟨(f.quotKerEquivOfSurjective hf).symm⟩⟩

/-- Over a regular local ring of dimension `d`, each finite module has a finite free resolution
of length `d`. -/
theorem hasFiniteFreeResolution_of_isRegularLocalRing [IsRegularLocalRing R] {d : ℕ}
    (hd : ringKrullDim R = d) (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    HasFiniteFreeResolution R d M :=
  hasFiniteFreeResolution_of_hasProjectiveDimensionLT d M
    (hasProjectiveDimensionLT_of_isRegularLocalRing d R hd M)

/-- Over a regular local ring, each finite module has a finite free resolution. -/
theorem exists_hasFiniteFreeResolution [IsRegularLocalRing R] (M : Type u) [AddCommGroup M]
    [Module R M] [Module.Finite R M] : ∃ n, HasFiniteFreeResolution R n M := by
  obtain ⟨d, hd⟩ := exists_ringKrullDim_eq_natCast R
  exact ⟨d, hasFiniteFreeResolution_of_isRegularLocalRing hd M⟩

end Existence

end Singularity.Algebra
