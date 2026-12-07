/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.PBasis.Basic
import Singularity.Algebra.PBasisRing
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Defs

/-!
# The freeness theorem of Kunz

This file states Theorem 3.4.4 of Volume 10 of the handbook as a named input. It is not proved here. Theorem 3.4.5, the excellence theorem of Kunz, is the named input `Singularity.Algebra.KunzExcellence` of `Singularity/Algebra/KunzExcellence.lean`. That file is outside the main line, because the definition of an excellent ring (`Singularity/Algebra/ExcellenceCores.lean`) is.

## Main definition

* `Singularity.KunzFreeness p`: Theorem 3.4.4. Let `(R, 𝔫, κ)` be an F-finite regular local ring of characteristic `p`, let `u_1, ..., u_N` be a regular system of parameters, and let `b̃_1, ..., b̃_ε ∈ R` lift a `p`-basis of `κ`. Then the family `u, b̃` is a `p`-basis of `R` (`IsRingPBasis`): the monomials `u^α b̃^β` with exponents below `p` are a basis of `R` over `R^p`.

## Status

The book proves Theorem 3.4.4: the monomials generate by Nakayama's lemma, and they are independent because the completion is a power series ring over a coefficient field that contains the `b̃_j` (Theorems 3.5.2 and 3.5.3). The library proves the case of a perfect residue field, `ε = 0`, for a regular local ring essentially of finite type over a perfect field `k` with residue field `k` (`Singularity.Algebra.isRingPBasis_of_isRegularLocalRing`). The general case needs the Cohen structure theorem with a coefficient field through prescribed lifts, which is not in Lean yet, so it is a named input.

The first theorem of Kunz, Theorem 3.4.3, is proved: `Singularity.Algebra.isRegularRing_iff_flat_frobenius`.

## References

* [Kunz69] E. Kunz, Characterizations of regular local rings of characteristic p, Amer. J. Math. 91 (1969).
-/

universe u

open IsLocalRing

namespace Singularity

/-- **Theorem 3.4.4 (Kunz, freeness for regular local rings)**, as a named input. Let `R` be an F-finite regular local ring of characteristic `p` in the universe `u`. Let `u_1, ..., u_N` generate the maximal ideal, with `N = dim R`, and let `b̃_1, ..., b̃_ε ∈ R` be such that their residues are a `p`-basis of the residue field. Then `u_1, ..., u_N, b̃_1, ..., b̃_ε` is a `p`-basis of `R`: each element of `R` is a sum `∑ g_c ^ p u^α b̃^β` over exponents below `p`, with unique coefficients `g_c ^ p`. The characteristic of the residue field is an instance argument, so that `IsRingPBasis` applies to it. -/
def KunzFreeness (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R] [CharP R p] [CharP (ResidueField R) p],
    IsFFinite R p →
    ∀ (N ε : ℕ) (x : Fin N → R) (b : Fin ε → R),
      Ideal.span (Set.range x) = maximalIdeal R → ringKrullDim R = N →
      IsRingPBasis p (fun j => residue R (b j)) → IsRingPBasis p (Sum.elim x b)

end Singularity
