/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Lipman.NormalSurface
import Singularity.Scheme.RegularLocusJ2
import Singularity.Scheme.BlowupSequence

/-!
# Normal excellent surfaces

Handbook: Volume 4, Section 1.2 (Normal surfaces).

The last sentence of Volume 4, Theorem 1.2.4 of the handbook says that the theorem holds for each normal excellent surface. The theorem `Singularity.finite_isClosed_compl_regularLocus` takes the openness of `Reg(X)` as a hypothesis. This file proves that hypothesis for an excellent scheme, so the last sentence holds with no hypothesis.

## Main results

* `Singularity.regularLocus_isOpen_of_isExcellentScheme`: the regular locus of an excellent scheme is open. The ring of sections of each affine open is quasi-excellent, so it is J-1.
* `Singularity.finite_isClosed_compl_regularLocus_of_isExcellentScheme`: Theorem 1.2.4 for a normal excellent Noetherian scheme of dimension at most 2. `Sing(X)` is a finite set of closed points, and the local ring at each of them has dimension 2.
-/

open AlgebraicGeometry

universe u

namespace Singularity

/-- The regular locus of an excellent scheme is open. Each point lies in an affine open `U`, and `Γ(X, U)` is excellent, so it is quasi-excellent and J-1 (Volume 1, Definition 5.2.7 of the handbook). -/
theorem regularLocus_isOpen_of_isExcellentScheme {X : Scheme.{u}} (hX : IsExcellentScheme X) :
    IsOpen (regularLocus X) :=
  regularLocus_isOpen_of_isJ1_cover X fun x => by
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
    exact ⟨U, hU, hxU, (hX ⟨U, hU⟩).isQuasiExcellent.isJ1⟩

/-- **Theorem 1.2.4 for a normal excellent surface** (Volume 4, Theorem 1.2.4 of the handbook, the last sentence). Let `X` be an excellent Noetherian scheme of dimension at most 2 such that each local ring is an integrally closed domain. Then `Sing(X) = X \ Reg(X)` is a finite set of closed points, and the local ring at each of them has dimension 2. -/
theorem finite_isClosed_compl_regularLocus_of_isExcellentScheme {X : Scheme.{u}} [IsNoetherian X]
    (hX : IsExcellentScheme X) (hdim : topologicalKrullDim X ≤ 2)
    (hd : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) :
    (regularLocus X)ᶜ.Finite ∧ (∀ x ∈ (regularLocus X)ᶜ, IsClosed ({x} : Set X)) ∧
      ∀ x ∈ (regularLocus X)ᶜ, ringKrullDim (X.presheaf.stalk x) = 2 :=
  finite_isClosed_compl_regularLocus hdim hd hn (regularLocus_isOpen_of_isExcellentScheme hX)

end Singularity
