/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.PBasis.Taylor
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Unramified.Basic

/-!
# Sections of the residue map through prescribed lifts

This file proves the core of Theorem 3.5.3(a) of Volume 10 of the handbook. Let `(A, 𝔪, κ)` be a local ring of characteristic `p` that is complete and separated for the `𝔪`-adic topology. Let `x` be a finite `p`-basis of `κ` (`IsRingPBasis`), and let `β i ∈ A` lift `x i`. Then the residue map `A → κ` has a unique ring section `s : κ → A` with `s (x i) = β i`. Its image is the coefficient field `C(β)` of the book; the statements about coefficient fields are in `Singularity/Algebra/CoefficientFieldLift.lean`.

## Main results

* `Singularity.IsRingPBasis.formallySmooth`, `Singularity.IsRingPBasis.formallyUnramified`: let `x` be a finite `p`-basis of a field `K`, and let `K` be an algebra over `𝔽_p[X_i]` with `X_i ↦ x i`. Then `K` is formally smooth and formally unramified over `𝔽_p[X_i]`. This is Lemma 3.2.11 for square-zero kernels, in the language of Mathlib.
* `Singularity.IsRingPBasis.existsUnique_section`: Theorem 3.5.3(a), as the existence and uniqueness of the section `s`.

## The proof

The book builds maps `s_j : κ → A/𝔪^j` one step at a time with Lemma 3.2.11 (`IsRingPBasis.existsUnique_lift`) and passes to the limit. Here Lemma 3.2.11 gives the two lifting properties of the first item, and Mathlib does the induction and the limit: `Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete` for the existence and `Algebra.FormallyUnramified.ext_of_iInf` for the uniqueness. A ring map `κ → A` with `x i ↦ β i` is the same as an `𝔽_p[X_i]`-algebra map, for the algebra structures `X_i ↦ x i` and `X_i ↦ β i`.

## What is not here

The book allows an infinite `p`-basis; here it is finite. The case of a `p`-basis of any cardinality is `Singularity.IsPBasisSet.existsUnique_section` in `Singularity/Monomialization/PBasis/RelativeFrobenius.lean`. Part (c) of Theorem 3.5.3, the perfect case, is in Volume 1: `Singularity.Algebra.IsCoefficientField.eq` and `Singularity.Algebra.exists_ringHom_residue_section_of_perfectRing`. Part (d) is `Singularity.Algebra.exists_ringEquiv_coefficientField_change`.
-/

open IsLocalRing MvPolynomial

namespace Singularity

variable {p : ℕ} [hp : Fact p.Prime] {ι : Type*}

/-- Two ring maps out of `𝔽_p[X_i]` that agree on the variables are equal. -/
theorem mvPolynomial_zmod_ringHom_ext {B : Type*} [CommSemiring B]
    {f g : MvPolynomial ι (ZMod p) →+* B} (h : ∀ i, f (X i) = g (X i)) : f = g :=
  ringHom_ext' (Subsingleton.elim _ _) h

/-- In a ring `B`, an element of an ideal `I` with `I ^ 2 = 0` has `p`-th power zero. -/
theorem pow_eq_zero_of_mem_ker_mk {B : Type*} [CommRing B] {I : Ideal B} (hI : I ^ 2 = ⊥)
    (a : B) (ha : a ∈ RingHom.ker (Ideal.Quotient.mk I)) : a ^ p = 0 := by
  rw [Ideal.mk_ker] at ha
  have h2 : a ^ 2 = 0 := by
    simpa [hI] using Ideal.pow_mem_pow ha 2
  rw [← Nat.add_sub_cancel' hp.out.two_le, pow_add, h2, zero_mul]

variable {K : Type*} [Field K] [CharP K p] {x : ι → K}
  [Algebra (MvPolynomial ι (ZMod p)) K]

/-- A nontrivial algebra over `𝔽_p[X_i]` has characteristic `p`. -/
theorem charP_of_mvPolynomial_zmod (B : Type*) [CommRing B] [Nontrivial B]
    [Algebra (MvPolynomial ι (ZMod p)) B] : CharP B p :=
  ((algebraMap (MvPolynomial ι (ZMod p)) B).comp C).charP_iff_charP p |>.1 inferInstance

variable [Fintype ι] [DecidableEq ι]

/-- **Lemma 3.2.11, existence, for square-zero kernels.** Let `x` be a finite `p`-basis of `K`, and let `K` be an algebra over `𝔽_p[X_i]` with `X_i ↦ x i`. Then `K` is formally smooth over `𝔽_p[X_i]`. -/
theorem IsRingPBasis.formallySmooth (hx : IsRingPBasis p x)
    (hX : ∀ i, algebraMap (MvPolynomial ι (ZMod p)) K (X i) = x i) :
    Algebra.FormallySmooth (MvPolynomial ι (ZMod p)) K := by
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI f => ?_
  rcases subsingleton_or_nontrivial B with hB | hB
  · have : Subsingleton (B ⧸ I) := Ideal.Quotient.mk_surjective.subsingleton
    exact ⟨default, AlgHom.ext fun _ => Subsingleton.elim _ _⟩
  have := charP_of_mvPolynomial_zmod (p := p) (ι := ι) B
  obtain ⟨φ, ⟨hφ, hφx⟩, -⟩ := hx.existsUnique_lift (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective (fun a => pow_eq_zero_of_mem_ker_mk hI a) f.toRingHom
    (fun i => algebraMap _ B (X i)) fun i => by
      rw [← hX i, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, f.commutes]
      rfl
  have hc : φ.comp (algebraMap _ K) = algebraMap (MvPolynomial ι (ZMod p)) B :=
    mvPolynomial_zmod_ringHom_ext fun i => by simp [hX, hφx]
  exact ⟨{ φ with commutes' := fun r => congr($hc r) }, AlgHom.ext fun a => congr($hφ a)⟩

/-- **Lemma 3.2.11, uniqueness, for square-zero kernels.** Let `x` be a finite `p`-basis of `K`, and let `K` be an algebra over `𝔽_p[X_i]` with `X_i ↦ x i`. Then `K` is formally unramified over `𝔽_p[X_i]`. -/
theorem IsRingPBasis.formallyUnramified (hx : IsRingPBasis p x)
    (hX : ∀ i, algebraMap (MvPolynomial ι (ZMod p)) K (X i) = x i) :
    Algebra.FormallyUnramified (MvPolynomial ι (ZMod p)) K := by
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro B _ _ I hI g₁ g₂ h
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact Subsingleton.elim _ _
  have := charP_of_mvPolynomial_zmod (p := p) (ι := ι) B
  have key : ∀ (g : K →ₐ[MvPolynomial ι (ZMod p)] B) i,
      (g : K →+* B) (x i) = algebraMap _ B (X i) := fun g i => by
    rw [← hX i, AlgHom.coe_toRingHom, g.commutes]
  obtain ⟨φ, -, huniq⟩ := hx.existsUnique_lift (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective (fun a => pow_eq_zero_of_mem_ker_mk hI a)
    ((Ideal.Quotient.mkₐ _ I).comp g₁).toRingHom (fun i => algebraMap _ B (X i))
    fun i => by
      rw [← key g₁ i]
      rfl
  have e₁ := huniq g₁ ⟨rfl, key g₁⟩
  have e₂ := huniq g₂ ⟨RingHom.ext fun a => congr($h.symm a), key g₂⟩
  exact AlgHom.toRingHom_injective (e₁.trans e₂.symm)

/-- **Theorem 3.5.3(a), the section.** Let `(A, 𝔪, κ)` be a local ring of characteristic `p` that is complete and separated for the `𝔪`-adic topology. Let `x` be a finite `p`-basis of `κ` and let `β i ∈ A` lift `x i`. Then there is a unique ring map `s : κ → A` with `s a + 𝔪 = a` for all `a` and `s (x i) = β i` for all `i`. The completeness gives the existence, and the separatedness the uniqueness. -/
theorem IsRingPBasis.existsUnique_section {A : Type*} [CommRing A] [IsLocalRing A] [CharP A p]
    [CharP (ResidueField A) p] [IsAdicComplete (maximalIdeal A) A] {x : ι → ResidueField A}
    (hx : IsRingPBasis p x) (β : ι → A) (hβ : ∀ i, residue A (β i) = x i) :
    ∃! s : ResidueField A →+* A, (∀ a, residue A (s a) = a) ∧ ∀ i, s (x i) = β i := by
  let _ : Algebra (ZMod p) A := ZMod.algebra A p
  let _ : Algebra (MvPolynomial ι (ZMod p)) A := (aeval β).toAlgebra
  let _ : Algebra (MvPolynomial ι (ZMod p)) (ResidueField A) :=
    ((residue A).comp (algebraMap (MvPolynomial ι (ZMod p)) A)).toAlgebra
  have hX : ∀ i, algebraMap (MvPolynomial ι (ZMod p)) (ResidueField A) (X i) = x i := fun i => by
    simp [RingHom.algebraMap_toAlgebra, hβ]
  have hβX : ∀ i, algebraMap (MvPolynomial ι (ZMod p)) A (X i) = β i := fun i => by
    simp [RingHom.algebraMap_toAlgebra]
  -- a ring map `κ → A` with `x i ↦ β i` is an algebra map
  have hc : ∀ s : ResidueField A →+* A, (∀ i, s (x i) = β i) →
      s.comp (algebraMap _ (ResidueField A)) = algebraMap (MvPolynomial ι (ZMod p)) A :=
    fun s hs => mvPolynomial_zmod_ringHom_ext fun i => by simp [hX, hβX, hs]
  let toAlgHom : ∀ s : ResidueField A →+* A, (∀ i, s (x i) = β i) →
      ResidueField A →ₐ[MvPolynomial ι (ZMod p)] A :=
    fun s hs => { s with commutes' := fun r => congr($(hc s hs) r) }
  have := hx.formallySmooth hX
  have := hx.formallyUnramified hX
  let f : ResidueField A →ₐ[MvPolynomial ι (ZMod p)] A ⧸ maximalIdeal A :=
    { RingHom.id (ResidueField A) with commutes' := fun _ => rfl }
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (I := maximalIdeal A) f
  refine ⟨g, ⟨fun a => congr($hg a), fun i => by rw [← hX i]; exact (g.commutes _).trans (hβX i)⟩,
    fun s ⟨hs, hsx⟩ => ?_⟩
  have hbot : ⨅ n : ℕ, maximalIdeal A ^ n = ⊥ := by
    simpa [smul_eq_mul, Ideal.mul_top] using
      (IsAdicComplete.toIsHausdorff : IsHausdorff (maximalIdeal A) A).iInf_pow_smul
  have := Algebra.FormallyUnramified.ext_of_iInf (maximalIdeal A) hbot (g₁ := toAlgHom s hsx) (g₂ := g)
    fun a => (hs a).trans (congr($hg a)).symm
  exact congr(($this : ResidueField A →+* A))

end Singularity
