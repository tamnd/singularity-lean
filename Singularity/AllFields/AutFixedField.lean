/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# The fixed field of the automorphisms of an algebraically closed field

For Proposition 23.3.5 of Volume 10 of the handbook (map node SG0V10230H). Let `k ⊆ Ω` be algebraically closed fields. An element of `Ω` outside `k` is moved by some automorphism of `Ω` over `k`, so the elements of `Ω` fixed by every automorphism over `k` are those of `k`. The proof of the proposition uses this to show that the `j`-invariant of a curve over `Ω` that comes from a curve over `k` lies in `k`.

The proof: an element `x` outside `k` is transcendental over `k`, so it lies in a transcendence basis `t` of `Ω` over `k`, and `Ω` is an algebraic closure of `k[t]`. The automorphism of the polynomial ring `k[t]` with `x ↦ x + 1` that fixes the other elements of `t` extends to an automorphism of `Ω`.

## Main results

* `exists_algEquiv_apply_ne`: an element of `Ω` outside `k` is moved by an automorphism of `Ω` over `k`.
* `mem_range_of_forall_algEquiv_apply_eq`: an element of `Ω` fixed by every automorphism of `Ω` over `k` lies in `k`.
-/

open MvPolynomial

namespace Singularity

variable {k Ω : Type*} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]

/-- For `k` algebraically closed, an element of a field `Ω ⊇ k` outside `k` is transcendental over
`k`. -/
theorem transcendental_of_not_mem_range {x : Ω} (hx : x ∉ Set.range (algebraMap k Ω)) :
    Transcendental k x := by
  intro halg
  have hint : IsIntegral k x := halg.isIntegral
  exact hx (minpoly.mem_range_of_degree_eq_one k x
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hint)))

variable [IsAlgClosed Ω]

/-- The automorphism of `k[t]` with `X i₀ ↦ X i₀ + 1` that fixes the other variables. -/
noncomputable def mvPolynomialShift {ι : Type*} [DecidableEq ι] (i₀ : ι) :
    MvPolynomial ι k ≃ₐ[k] MvPolynomial ι k :=
  AlgEquiv.ofAlgHom (aeval fun i ↦ if i = i₀ then X i + 1 else X i)
    (aeval fun i ↦ if i = i₀ then X i - 1 else X i)
    (algHom_ext fun i ↦ by by_cases h : i = i₀ <;> simp [h])
    (algHom_ext fun i ↦ by by_cases h : i = i₀ <;> simp [h])

/-- An element of `Ω` outside `k` is moved by an automorphism of `Ω` over `k`. -/
theorem exists_algEquiv_apply_ne {x : Ω} (hx : x ∉ Set.range (algebraMap k Ω)) :
    ∃ σ : Ω ≃ₐ[k] Ω, σ x ≠ x := by
  classical
  have hind : AlgebraicIndepOn k id ({x} : Set Ω) :=
    algebraicIndependent_unique_type_iff.mpr (transcendental_of_not_mem_range hx)
  obtain ⟨t, hxt, ht⟩ := exists_isTranscendenceBasis_superset hind
  let i₀ : t := ⟨x, hxt rfl⟩
  let A := Algebra.adjoin k (Set.range ((↑) : t → Ω))
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let e : A ≃ₐ[k] A := ht.1.aevalEquiv.symm.trans ((mvPolynomialShift i₀).trans ht.1.aevalEquiv)
  let σ₀ : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω e.toRingEquiv
  have hσ₀ (a : A) : σ₀ (algebraMap A Ω a) = algebraMap A Ω (e a) :=
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω e.toRingEquiv a
  refine ⟨AlgEquiv.ofRingEquiv (f := σ₀) fun c ↦ ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply k A Ω, hσ₀, AlgEquiv.commutes]
  · have hx₀ : algebraMap A Ω (ht.1.aevalEquiv (X i₀)) = x := by
      change ((ht.1.aevalEquiv (X i₀) : A) : Ω) = x
      rw [AlgebraicIndependent.aevalEquiv_apply_coe, aeval_X]
    have he : e (ht.1.aevalEquiv (X i₀)) = ht.1.aevalEquiv (X i₀ + 1) := by
      simp [e, mvPolynomialShift]
    have hσx : σ₀ x = x + 1 := by
      rw [← hx₀, hσ₀, he, map_add, map_one, map_add, map_one]
    simp [hσx]

/-- An element of `Ω` fixed by every automorphism of `Ω` over `k` lies in `k`. -/
theorem mem_range_of_forall_algEquiv_apply_eq {x : Ω} (hx : ∀ σ : Ω ≃ₐ[k] Ω, σ x = x) :
    x ∈ Set.range (algebraMap k Ω) := by
  by_contra h
  obtain ⟨σ, hσ⟩ := exists_algEquiv_apply_ne h
  exact hσ (hx σ)

end Singularity
