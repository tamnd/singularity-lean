/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Singularity.Algebra.CohenMapExists

/-!
# The Cohen ring of a field is unique

This file proves the uniqueness part of Volume 1, Theorem 4.4.9, part 1 of the handbook for each field of characteristic `p`. The field need not be perfect. Let `C` and `C'` be Cohen rings for a field `k`. Thus `C` and `C'` are discrete valuation rings, their maximal ideals are `(p)`, they are complete for their maximal ideals, and there are isomorphisms `e : C/m ≃ k` and `e' : C'/m' ≃ k`. Then there is a ring isomorphism `ψ : C ≃ C'` that is compatible with `e` and `e'`. For a perfect field, the file `Singularity/Algebra/CohenUnique.lean` proves this with Witt vectors.

The definition of a Cohen ring is the one of `Singularity.Algebra.padicInt_isCohenRing` and `Singularity.Algebra.wittVector_isCohenRing`.

The proof follows the handbook. By Theorem 29.2 of Matsumura, which is `Singularity.Algebra.exists_isLocalHom_residue_of_maximalIdeal_eq_span`, there is a local homomorphism `φ : C → C'` that induces `e'⁻¹ ∘ e` on the residue fields. This step uses that `C'` is complete. We prove that each ring map `φ` with this property is bijective.

The map `φ` is injective. Each nonzero `x` in `C` is `u p ^ n` with `u` a unit, because `p` is a uniformizer of `C`. Then `φ(x) = φ(u) p ^ n`, and `φ(u)` is a unit. The element `p` of `C'` is not zero, because the maximal ideal `(p)` of the discrete valuation ring `C'` is not zero. Since `C'` is a domain, `φ(x)` is not zero.

The map `φ` is surjective. The image of the ideal `(p)` of `C` is the maximal ideal `(p)` of `C'`. The map `C → C'/(p)` is surjective, because the map of residue fields is surjective. The ring `C` is complete for `(p)`, and `C'` is separated for `(p)`, because `C'` is a Noetherian local ring. So `φ` is surjective by the lemma `surjective_of_mk_map_comp_surjective` of Mathlib. This lemma constructs the preimage step by step modulo `p ^ n`, as in the handbook.

## Main results

* `Singularity.Algebra.injective_ringHom_of_maximalIdeal_eq_span`: each ring map from a discrete valuation ring with maximal ideal `(p)` to a domain in which `p` is not zero is injective.
* `Singularity.Algebra.surjective_ringHom_of_isCohenRing`: a ring map `C → C'` between two discrete valuation rings with maximal ideal `(p)` that induces a surjection of residue fields is surjective, if `C` is complete.
* `Singularity.Algebra.bijective_ringHom_of_isCohenRing`: such a map is bijective.
* `Singularity.Algebra.exists_ringEquiv_of_isCohenRing_of_charP`: Volume 1, Theorem 4.4.9, part 1, the uniqueness. Two Cohen rings for a field `k` are isomorphic, by an isomorphism that is compatible with the residue fields.
* `Singularity.Algebra.nonempty_ringEquiv_of_isCohenRing_of_charP`: two Cohen rings for a field `k` are isomorphic.

## What is not proved

The isomorphism `ψ` is not unique in general when `k` is not perfect, and its uniqueness is not stated. Part 3 of Theorem 4.4.9 is in the file `Singularity/Algebra/CohenRegularStructure.lean`.

## References

* [Coh46] I. S. Cohen, On the structure and ideal theory of complete local rings.
* [Mat86] H. Matsumura, Commutative ring theory, Theorem 29.2.
* [Stacks] The Stacks Project, Tag 0328.
-/

open IsLocalRing

namespace Singularity.Algebra

universe u v w

section Bijective

variable (p : ℕ) {C : Type v} [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
  {C' : Type w} [CommRing C'] [IsDomain C']

/-- Let `C` be a discrete valuation ring with maximal ideal `(p)`, and let `C'` be a domain in which `p` is not zero. Then each ring map `φ : C → C'` is injective. Each nonzero `x` in `C` is `u p ^ n` with `u` a unit, so `φ(x) = φ(u) p ^ n` is not zero. -/
theorem injective_ringHom_of_maximalIdeal_eq_span (hC : maximalIdeal C = Ideal.span {(p : C)})
    (hp0 : (p : C') ≠ 0) (φ : C →+* C') : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hne
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 hC)
  rw [map_mul, map_pow, map_natCast] at hx
  rcases mul_eq_zero.1 hx with h | h
  · exact ((u.isUnit).map φ).ne_zero h
  · exact pow_ne_zero n hp0 h

variable [IsDiscreteValuationRing C'] [IsAdicComplete (maximalIdeal C) C]

/-- Let `C` and `C'` be discrete valuation rings with maximal ideal `(p)`, and let `C` be complete. Let `φ : C → C'` be a ring map that induces a surjection `ι` of residue fields. Then `φ` is surjective. The map `C → C'/(p)` is surjective, `C` is complete for `(p)` and `C'` is separated for `(p)`. The ring `C'` need not be complete. -/
theorem surjective_ringHom_of_isCohenRing (hC : maximalIdeal C = Ideal.span {(p : C)})
    (hC' : maximalIdeal C' = Ideal.span {(p : C')}) (φ : C →+* C')
    (ι : ResidueField C →+* ResidueField C') (hι : Function.Surjective ι)
    (hφ : ∀ x, residue C' (φ x) = ι (residue C x)) : Function.Surjective φ := by
  have : IsAdicComplete (Ideal.span {(p : C)}) C := by
    rw [← hC]
    infer_instance
  have hmap : (Ideal.span {(p : C)}).map φ = maximalIdeal C' := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast, hC']
  have : IsHausdorff ((Ideal.span {(p : C)}).map φ) C' := by
    rw [hmap]
    infer_instance
  refine surjective_of_mk_map_comp_surjective (I := Ideal.span {(p : C)}) φ fun z => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨a, ha⟩ := hι (residue C' y)
  obtain ⟨x, rfl⟩ := residue_surjective a
  refine ⟨x, ?_⟩
  rw [RingHom.comp_apply, Ideal.Quotient.eq, hmap, ← residue_eq_zero_iff, map_sub, sub_eq_zero,
    hφ, ha]

/-- Let `C` and `C'` be discrete valuation rings with maximal ideal `(p)`, and let `C` be complete. Then each ring map `φ : C → C'` that induces a surjection of residue fields is bijective. The ring `C'` need not be complete. -/
theorem bijective_ringHom_of_isCohenRing (hC : maximalIdeal C = Ideal.span {(p : C)})
    (hC' : maximalIdeal C' = Ideal.span {(p : C')}) (φ : C →+* C')
    (ι : ResidueField C →+* ResidueField C') (hι : Function.Surjective ι)
    (hφ : ∀ x, residue C' (φ x) = ι (residue C x)) : Function.Bijective φ := by
  have hp0 : (p : C') ≠ 0 := by
    intro h
    apply IsDiscreteValuationRing.not_a_field C'
    rw [hC', h, Ideal.span_singleton_eq_bot]
  exact ⟨injective_ringHom_of_maximalIdeal_eq_span p hC hp0 φ,
    surjective_ringHom_of_isCohenRing p hC hC' φ ι hι hφ⟩

end Bijective

section Unique

variable (p : ℕ) [Fact p.Prime] {k : Type u} [Field k]
  {C : Type v} [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
  [IsAdicComplete (maximalIdeal C) C]
  {C' : Type w} [CommRing C'] [IsDomain C'] [IsDiscreteValuationRing C']
  [IsAdicComplete (maximalIdeal C') C']

/-- Volume 1, Theorem 4.4.9 of the handbook, part 1, the uniqueness. Let `k` be a field, and let `C` and `C'` be Cohen rings for `k`, with isomorphisms `e : C/m ≃ k` and `e' : C'/m' ≃ k`. Then there is a ring isomorphism `ψ : C ≃ C'` that is compatible with `e` and `e'`. The field `k` need not be perfect. Its characteristic is `p`, because the maximal ideal of `C` is `(p)`. -/
theorem exists_ringEquiv_of_isCohenRing_of_charP (hC : maximalIdeal C = Ideal.span {(p : C)})
    (hC' : maximalIdeal C' = Ideal.span {(p : C')}) (e : ResidueField C ≃+* k)
    (e' : ResidueField C' ≃+* k) :
    ∃ ψ : C ≃+* C', ∀ y : C, e' (residue C' (ψ y)) = e (residue C y) := by
  let ι : ResidueField C →+* ResidueField C' := (e.trans e'.symm).toRingHom
  have hι : Function.Surjective ι := (e.trans e'.symm).surjective
  obtain ⟨φ, -, hφ⟩ := exists_isLocalHom_residue_of_maximalIdeal_eq_span p hC (R := C') ι
  refine ⟨RingEquiv.ofBijective φ (bijective_ringHom_of_isCohenRing p hC hC' φ ι hι hφ),
    fun y => ?_⟩
  change e' (residue C' (φ y)) = e (residue C y)
  rw [hφ]
  exact e'.apply_symm_apply (e (residue C y))

/-- Volume 1, Theorem 4.4.9 of the handbook, part 1, the uniqueness, in the form of the four claims of `Singularity.Algebra.wittVector_isCohenRing`. Let `k` be a field. Let `C` and `C'` be complete discrete valuation rings with maximal ideal `(p)` and with residue fields that are isomorphic to `k`. Then `C` is isomorphic to `C'`. -/
theorem nonempty_ringEquiv_of_isCohenRing_of_charP (hC : maximalIdeal C = Ideal.span {(p : C)})
    (hC' : maximalIdeal C' = Ideal.span {(p : C')}) (he : Nonempty (ResidueField C ≃+* k))
    (he' : Nonempty (ResidueField C' ≃+* k)) : Nonempty (C ≃+* C') := by
  obtain ⟨e⟩ := he
  obtain ⟨e'⟩ := he'
  obtain ⟨ψ, -⟩ := exists_ringEquiv_of_isCohenRing_of_charP p hC hC' e e'
  exact ⟨ψ⟩

end Unique

end Singularity.Algebra
