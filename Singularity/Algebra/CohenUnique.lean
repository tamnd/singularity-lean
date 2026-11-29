/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Singularity.Algebra.CohenWittLift

/-!
# The Cohen ring of a perfect field is unique

This file proves the uniqueness part of Volume 1, Theorem 4.4.9, part 1 of the handbook for a perfect field. Let `k` be a perfect field of characteristic `p`. Let `C` be a Cohen ring for `k`. Thus `C` is a discrete valuation ring, its maximal ideal is `(p)`, it is complete for its maximal ideal, and its residue field is isomorphic to `k`. Then `C` is isomorphic to the ring `W(k)` of Witt vectors of `k`, by an isomorphism that is compatible with the residue fields. So two Cohen rings for `k` are isomorphic.

The definition of a Cohen ring is the one of `Singularity.Algebra.padicInt_isCohenRing` and `Singularity.Algebra.wittVector_isCohenRing`.

The proof follows the handbook. The completeness of `C` is used only for the existence of `φ`. Fix an isomorphism `e : C/m ≃ k`. By `Singularity.Algebra.exists_isLocalHom_wittVector`, there is a ring map `φ : W(k) → C` such that `e` sends the residue of `φ(x)` to the coordinate `x_0`. We prove that each ring map `φ` with this property is bijective.

The map `φ` is injective. Each nonzero `x` in `W(k)` is `p ^ n u` with `u` a unit. Then `φ(x) = p ^ n φ(u)`, and `φ(u)` is a unit. The element `p` of `C` is not zero, because the maximal ideal `(p)` of the discrete valuation ring `C` is not zero. Since `C` is a domain, `φ(x)` is not zero.

The map `φ` is surjective. The image of the ideal `(p)` of `W(k)` is the maximal ideal `(p)` of `C`. The map `W(k) → C/(p)` is surjective, because for `y` in `C` the Teichmüller lift of `e(y mod p)` maps to `y mod p`. The ring `W(k)` is complete for `(p)`, and `C` is separated for `(p)`, because `C` is a Noetherian local ring. So `φ` is surjective by the lemma `surjective_of_mk_map_comp_surjective` of Mathlib. This lemma constructs the preimage step by step modulo `p ^ n`, as in the handbook.

## Main results

* `Singularity.Algebra.natCast_ne_zero_of_maximalIdeal_eq_span`: in a discrete valuation ring with maximal ideal `(p)`, the element `p` is not zero.
* `Singularity.Algebra.injective_ringHom_wittVector_of_natCast_ne_zero`: each ring map from `W(k)` to a domain in which `p` is not zero is injective.
* `Singularity.Algebra.surjective_ringHom_wittVector_of_isCohenRing`: a ring map `W(k) → C` that is compatible with the residue fields is surjective. Here `C` is a discrete valuation ring with maximal ideal `(p)`, and it need not be complete.
* `Singularity.Algebra.bijective_ringHom_wittVector_of_isCohenRing`: such a map is bijective.
* `Singularity.Algebra.exists_ringEquiv_wittVector_of_isCohenRing`: there is an isomorphism `W(k) ≃ C` that is compatible with the residue fields.
* `Singularity.Algebra.nonempty_ringEquiv_wittVector_of_isCohenRing`: each Cohen ring for `k` is isomorphic to `W(k)`.
* `Singularity.Algebra.exists_ringEquiv_of_isCohenRing`: two Cohen rings for `k` are isomorphic, by an isomorphism that is compatible with the residue fields.

## What is not proved

The uniqueness of the Cohen ring of a field that is not perfect is not proved. Part 3 of Theorem 4.4.9 and the claim of part 2 that `R` is a quotient of `C[[X_1, ..., X_n]]` are not proved.

## References

* [Coh46] I. S. Cohen, On the structure and ideal theory of complete local rings.
* [Ser79] J.-P. Serre, Local fields, Chapter II, Section 5.
-/

open IsLocalRing

namespace Singularity.Algebra

universe u v w

section Injective

variable (p : ℕ) [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]

local notation "𝕎" => WittVector p

omit [Fact p.Prime] in
/-- In a discrete valuation ring `C` with maximal ideal `(p)`, the element `p` is not zero. The maximal ideal of a discrete valuation ring is not zero. -/
theorem natCast_ne_zero_of_maximalIdeal_eq_span {C : Type v} [CommRing C] [IsDomain C]
    [IsDiscreteValuationRing C] (hC : maximalIdeal C = Ideal.span {(p : C)}) : (p : C) ≠ 0 := by
  intro h
  apply IsDiscreteValuationRing.not_a_field C
  rw [hC, h, Ideal.span_singleton_eq_bot]

/-- Let `k` be a perfect field of characteristic `p`, and let `C` be a domain in which `p` is not zero. Then each ring map `φ : W(k) → C` is injective. Each nonzero `x` in `W(k)` is `p ^ n u` with `u` a unit, so `φ(x) = p ^ n φ(u)` is not zero. -/
theorem injective_ringHom_wittVector_of_natCast_ne_zero {C : Type v} [CommRing C] [IsDomain C]
    (hp0 : (p : C) ≠ 0) (φ : 𝕎 k →+* C) : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hne
  obtain ⟨n, b, rfl⟩ := WittVector.exists_eq_pow_p_mul' (p := p) x hne
  rw [map_mul, map_pow, map_natCast] at hx
  rcases mul_eq_zero.1 hx with h | h
  · exact pow_ne_zero n hp0 h
  · exact ((b.isUnit).map φ).ne_zero h

end Injective

section Cohen

variable (p : ℕ) [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  {C : Type v} [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
  [IsAdicComplete (maximalIdeal C) C]

local notation "𝕎" => WittVector p

omit [IsAdicComplete (maximalIdeal C) C] in
/-- Let `k` be a perfect field of characteristic `p`, and let `C` be a discrete valuation ring with maximal ideal `(p)` and with an isomorphism `e : C/m ≃ k`. Let `φ : W(k) → C` be a ring map such that `e` sends the residue of `φ(x)` to `x_0` for each `x`. Then `φ` is surjective. The map `W(k) → C/(p)` is surjective, `W(k)` is complete for `(p)` and `C` is separated for `(p)`. The proof does not use that `C` is complete, because each Noetherian local ring is separated for its maximal ideal. -/
theorem surjective_ringHom_wittVector_of_isCohenRing (hC : maximalIdeal C = Ideal.span {(p : C)})
    (e : ResidueField C ≃+* k) (φ : 𝕎 k →+* C) (hφ : ∀ x : 𝕎 k, e (residue C (φ x)) = x.coeff 0) :
    Function.Surjective φ := by
  have hmap : (Ideal.span {(p : 𝕎 k)}).map φ = maximalIdeal C := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast, hC]
  have : IsHausdorff ((Ideal.span {(p : 𝕎 k)}).map φ) C := by
    rw [hmap]
    infer_instance
  refine surjective_of_mk_map_comp_surjective (I := Ideal.span {(p : 𝕎 k)}) φ fun z => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨WittVector.teichmuller p (e (residue C y)), ?_⟩
  rw [RingHom.comp_apply, Ideal.Quotient.eq, hmap, ← residue_eq_zero_iff, map_sub, sub_eq_zero]
  apply e.injective
  rw [hφ, WittVector.teichmuller_coeff_zero]

omit [IsAdicComplete (maximalIdeal C) C] in
/-- Let `k` be a perfect field of characteristic `p`, and let `C` be a discrete valuation ring with maximal ideal `(p)` and with an isomorphism `e : C/m ≃ k`. The ring `C` need not be complete. Then each ring map `φ : W(k) → C` such that `e` sends the residue of `φ(x)` to `x_0` for each `x` is bijective. -/
theorem bijective_ringHom_wittVector_of_isCohenRing (hC : maximalIdeal C = Ideal.span {(p : C)})
    (e : ResidueField C ≃+* k) (φ : 𝕎 k →+* C) (hφ : ∀ x : 𝕎 k, e (residue C (φ x)) = x.coeff 0) :
    Function.Bijective φ :=
  ⟨injective_ringHom_wittVector_of_natCast_ne_zero p
      (natCast_ne_zero_of_maximalIdeal_eq_span p hC) φ,
    surjective_ringHom_wittVector_of_isCohenRing p hC e φ hφ⟩

/-- Volume 1, Theorem 4.4.9 of the handbook, part 1, the uniqueness for a perfect field. Let `k` be a perfect field of characteristic `p`, and let `C` be a Cohen ring for `k`, with an isomorphism `e : C/m ≃ k`. Then there is a ring isomorphism `ψ : W(k) ≃ C` such that `e` sends the residue of `ψ(x)` to the coordinate `x_0`. Thus `ψ` induces `e⁻¹` on the residue fields. -/
theorem exists_ringEquiv_wittVector_of_isCohenRing (hC : maximalIdeal C = Ideal.span {(p : C)})
    (e : ResidueField C ≃+* k) :
    ∃ ψ : 𝕎 k ≃+* C, ∀ x : 𝕎 k, e (residue C (ψ x)) = x.coeff 0 := by
  have : CharP (ResidueField C) p :=
    charP_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective p
  obtain ⟨φ, -, hφ⟩ := exists_isLocalHom_wittVector p e
  exact ⟨RingEquiv.ofBijective φ (bijective_ringHom_wittVector_of_isCohenRing p hC e φ hφ), hφ⟩

/-- Volume 1, Theorem 4.4.9 of the handbook, part 1, the uniqueness for a perfect field, in the form of the four claims of `Singularity.Algebra.wittVector_isCohenRing`. Let `k` be a perfect field of characteristic `p`. Let `C` be a complete discrete valuation ring with maximal ideal `(p)` and with a residue field that is isomorphic to `k`. Then `C` is isomorphic to `W(k)`. -/
theorem nonempty_ringEquiv_wittVector_of_isCohenRing (hC : maximalIdeal C = Ideal.span {(p : C)})
    (he : Nonempty (ResidueField C ≃+* k)) : Nonempty (𝕎 k ≃+* C) := by
  obtain ⟨e⟩ := he
  obtain ⟨ψ, -⟩ := exists_ringEquiv_wittVector_of_isCohenRing p hC e
  exact ⟨ψ⟩

/-- Volume 1, Theorem 4.4.9 of the handbook, part 1, the uniqueness for a perfect field, for two Cohen rings. Let `k` be a perfect field of characteristic `p`, and let `C` and `C'` be Cohen rings for `k`, with isomorphisms `e : C/m ≃ k` and `e' : C'/m' ≃ k`. Then there is a ring isomorphism `ψ : C ≃ C'` that is compatible with `e` and `e'`. Both rings are isomorphic to `W(k)`. -/
theorem exists_ringEquiv_of_isCohenRing {C' : Type w} [CommRing C'] [IsDomain C']
    [IsDiscreteValuationRing C'] [IsAdicComplete (maximalIdeal C') C']
    (hC : maximalIdeal C = Ideal.span {(p : C)}) (hC' : maximalIdeal C' = Ideal.span {(p : C')})
    (e : ResidueField C ≃+* k) (e' : ResidueField C' ≃+* k) :
    ∃ ψ : C ≃+* C', ∀ y : C, e' (residue C' (ψ y)) = e (residue C y) := by
  obtain ⟨α, hα⟩ := exists_ringEquiv_wittVector_of_isCohenRing p hC e
  obtain ⟨β, hβ⟩ := exists_ringEquiv_wittVector_of_isCohenRing p hC' e'
  refine ⟨α.symm.trans β, fun y => ?_⟩
  rw [RingEquiv.trans_apply, hβ, ← hα, RingEquiv.apply_symm_apply]

end Cohen

end Singularity.Algebra
