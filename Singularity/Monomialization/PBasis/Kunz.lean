/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.PBasis.Basic
import Singularity.Algebra.RegularPBasis

/-!
# The freeness theorem of Kunz

This file proves Theorem 3.4.4 of Volume 10 of the handbook. Theorem 3.4.5, the excellence theorem of Kunz, is the named input `Singularity.Algebra.KunzExcellence` of `Singularity/Algebra/KunzExcellence.lean`. That file is outside the main line, because the definition of an excellent ring (`Singularity/Algebra/ExcellenceCores.lean`) is.

## Main result

* `Singularity.isRingPBasis_sumElim_of_isFFinite`: Theorem 3.4.4. Let `(R, 𝔫, κ)` be an F-finite regular local ring of characteristic `p`, let `u_1, ..., u_N` be a regular system of parameters, and let `b̃_1, ..., b̃_ε ∈ R` lift a `p`-basis of `κ`. Then the family `u, b̃` is a `p`-basis of `R` (`IsRingPBasis`): the monomials `u^α b̃^β` with exponents below `p` are a basis of `R` over `R^p`.

## The proof

The monomials generate `F_* R` by Nakayama's lemma, as in the book. Each element of `R` is in `R^p[b̃]` modulo `𝔫`, because the residues of the `b̃_j` are a `p`-basis of `κ`. So each element is in `R^p[u, b̃]` modulo `𝔫^N` for each `N`, hence modulo `(u_1^p, ..., u_N^p)`.

For the independence, the book passes to the completion and a coefficient field through the `b̃_j`. Here we use instead the first theorem of Kunz, Theorem 3.4.3, which is proved (`Singularity.Algebra.isRegularRing_iff_flat_frobenius`). The module `F_* R` is flat, so it is enough that the monomials are independent modulo `𝔫 F_* R = (u_1^p, ..., u_N^p)` over `κ`. This is proved by induction on `N`, dividing by `u_1` in `R / (u_2^p, ..., u_N^p)`. The general algebra is `Singularity.Algebra.isRingPBasis_sumElim` of `Singularity/Algebra/RegularPBasis.lean`.

## References

* [Kunz69] E. Kunz, Characterizations of regular local rings of characteristic p, Amer. J. Math. 91 (1969).
-/

universe u

open IsLocalRing Finset

namespace Singularity

variable {p : ℕ} [Fact p.Prime]

/-- **Theorem 3.4.4 (Kunz, freeness for regular local rings).** Let `R` be an F-finite regular local ring of characteristic `p`. Let `u_1, ..., u_N` generate the maximal ideal, with `N = dim R`, and let `b̃_1, ..., b̃_ε ∈ R` be such that their residues are a `p`-basis of the residue field. Then `u_1, ..., u_N, b̃_1, ..., b̃_ε` is a `p`-basis of `R`: each element of `R` is a sum `∑ g_c ^ p u^α b̃^β` over exponents below `p`, with unique coefficients `g_c ^ p`. The characteristic of the residue field is an instance argument, so that `IsRingPBasis` applies to it. -/
theorem isRingPBasis_sumElim_of_isFFinite {R : Type u} [CommRing R] [IsRegularLocalRing R]
    [CharP R p] [CharP (ResidueField R) p] (hF : IsFFinite R p) {N ε : ℕ} (x : Fin N → R)
    (b : Fin ε → R) (hx : Ideal.span (Set.range x) = maximalIdeal R) (hd : ringKrullDim R = N)
    (hb : IsRingPBasis p fun j => residue R (b j)) : IsRingPBasis p (Sum.elim x b) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : Module.Finite R (Algebra.FrobeniusPushforward R p) := hF
  refine Algebra.isRingPBasis_sumElim x hx hd b (fun g hg β => ?_) fun f => ?_
  · -- The `b̃_j` are independent modulo `𝔫`, since their residues are a `p`-basis.
    have e : ∑ β, residue R (g β) ^ p * taylorMonomial (fun j => residue R (b j))
        (fun l => (β l : ℕ)) = ∑ β, (0 : (Fin ε → Fin p) → ResidueField R) β ^ p *
          taylorMonomial (fun j => residue R (b j)) fun l => (β l : ℕ) := by
      simp only [Pi.zero_apply, zero_pow hp, zero_mul, sum_const_zero]
      rw [← residue_eq_zero_iff] at hg
      rw [← hg]
      simp only [map_sum, map_mul, map_pow, taylorMonomial, map_prod]
    have h := hb.unique (fun β => residue R (g β)) 0 e β
    rw [Pi.zero_apply, zero_pow hp, pow_eq_zero_iff hp] at h
    rwa [← residue_eq_zero_iff]
  · -- Each element is in `R^p[b̃]` modulo `𝔫`, since the residues of the `b̃_j` span `κ`.
    obtain ⟨g, hg⟩ := mem_frobeniusAdjoin.mp (hb.mem (residue R f))
    choose g' hg' using fun c => residue_surjective (R := R) (g c)
    refine ⟨∑ c, g' c ^ p * taylorMonomial b fun l => (c l : ℕ), mem_frobeniusAdjoin.mpr ⟨g', rfl⟩,
      ?_⟩
    rw [← residue_eq_zero_iff, map_sub, hg, map_sum, sub_eq_zero]
    refine sum_congr rfl fun c _ => ?_
    simp only [map_mul, map_pow, taylorMonomial, map_prod, hg']

end Singularity
