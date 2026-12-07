/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.FrobeniusPushforward
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The relative Frobenius and lifting to complete rings

Let `p` be a prime and `A → R` a map of rings of characteristic `p`. The relative Frobenius of `R` over `A` is the ring map

  `Φ : F_*A ⊗_A R → R`, `a ⊗ g ↦ a g^p`,

of Volume 10, Section 9.1 of the handbook, before Theorem 9.1.4. Here `F_*A` is an `A`-module through the Frobenius, and `Φ` is a ring map because `α^p a ⊗ g` and `a ⊗ α g` have the same image. When the generators of `A` are elements `e^a`, `y_l`, `b_m` of `R`, the book says that they form a log `p`-basis of `R` if `Φ` is bijective.

This file proves the argument of Step 3 of the proof of Theorem 9.1.4 for any `A → R` with `Φ` bijective: a ring map from `R` to a complete separated `A`-algebra `S` is determined by its reduction modulo the ideal of definition, and every ring map to the quotient lifts. The book builds the lifts modulo `𝔫^(p^n)` one step at a time; here the steps are the infinitesimal lifting properties of Mathlib, and Mathlib passes to the limit.

## Main definitions

* `Singularity.Algebra.relativeFrobenius p A R`: the relative Frobenius `Φ : F_*A ⊗_A R → R`.

## Main results

* `Singularity.Algebra.relativeFrobenius_tmul`: `Φ (a ⊗ g) = a g^p`.
* `Singularity.Algebra.existsUnique_of_bijective_relativeFrobenius`: if `Φ` is bijective, then `R` is the pushout of `A → R` along the Frobenius of `A`. Given ring maps `ψ : A → T` and `χ : R → T` with `χ(a) = ψ(a^p)` for `a ∈ A`, there is exactly one ring map `u : R → T` that restricts to `ψ` on `A` and sends `g^p` to `χ(g)`.
* `Singularity.Algebra.formallySmooth_of_bijective_relativeFrobenius`, `Singularity.Algebra.formallyUnramified_of_bijective_relativeFrobenius`: if `Φ` is bijective, then `R` is formally smooth and formally unramified over `A`.
* `Singularity.Algebra.existsUnique_lift_of_bijective_relativeFrobenius`: if `Φ` is bijective and `S` is an `A`-algebra, complete and separated for the `𝔫`-adic topology, then each `A`-algebra map `R → S/𝔫` lifts to exactly one `A`-algebra map `R → S` (Theorem 9.1.4, Step 3).

## The proof

Let `B → B/I` be a surjection of `A`-algebras with `I^2 = 0`, and let `f : R → B/I` be an `A`-algebra map. The ring `B` has characteristic `p`, and `(x + n)^p = x^p` for `n ∈ I`, so `x ↦ (lift of f x)^p` is a ring map `χ : R → B`. It satisfies `χ(a) = a^p` on `A`. The pushout property gives a ring map `u : R → B` with `u = id` on `A` and `u(g^p) = χ(g)`, and the uniqueness in the pushout property, applied in `B/I`, shows that `u` lifts `f`. Two lifts `u, u'` of `f` both satisfy `u(g^p) = u(g)^p = χ(g)`, so they are equal. These are the two infinitesimal lifting properties, and `Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete` and `Algebra.FormallyUnramified.ext_of_iInf` give the lifting to complete rings.
-/

open TensorProduct

namespace Singularity.Algebra

variable (p : ℕ) [Fact p.Prime] (A R : Type*) [CommRing A] [CommRing R] [CharP A p] [CharP R p]
  [Algebra A R]

/-- The relative Frobenius `Φ : F_*A ⊗_A R → R`, `a ⊗ g ↦ a g^p`. The target is an `A`-algebra through `α ↦ α^p`, and `Φ` is the map of the tensor product given by `A → R` on `F_*A` and the Frobenius on `R`. -/
noncomputable def relativeFrobenius : FrobeniusPushforward A p ⊗[A] R →+* R :=
  letI : Algebra A (FrobeniusPushforward R p) :=
    ((algebraMap R (FrobeniusPushforward R p)).comp (algebraMap A R)).toAlgebra
  let f : FrobeniusPushforward A p →ₐ[A] FrobeniusPushforward R p :=
    { (FrobeniusPushforward.of R p).toRingHom.comp
        ((algebraMap A R).comp (FrobeniusPushforward.of A p).symm.toRingHom) with
      commutes' := fun a => by
        change algebraMap A R (a ^ p) = algebraMap A R a ^ p
        rw [map_pow] }
  let g : R →ₐ[A] FrobeniusPushforward R p :=
    { algebraMap R (FrobeniusPushforward R p) with commutes' := fun _ => rfl }
  (FrobeniusPushforward.of R p).symm.toRingHom.comp
    (Algebra.TensorProduct.lift f g fun _ _ => Commute.all _ _).toRingHom

variable {p A R}

/-- `Φ (a ⊗ g) = a g^p`. -/
@[simp]
theorem relativeFrobenius_tmul (a : A) (g : R) :
    relativeFrobenius p A R (FrobeniusPushforward.of A p a ⊗ₜ g) = algebraMap A R a * g ^ p := by
  simp only [relativeFrobenius, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, Algebra.TensorProduct.lift_tmul]
  rfl

/-- The pushout property of `R` when the relative Frobenius is bijective. Let `ψ : A → T` and `χ : R → T` be ring maps with `χ(a) = ψ(a^p)` for `a ∈ A`. Then there is exactly one ring map `u : R → T` with `u(a) = ψ(a)` for `a ∈ A` and `u(g^p) = χ(g)` for `g ∈ R`. -/
theorem existsUnique_of_bijective_relativeFrobenius
    (h : Function.Bijective (relativeFrobenius p A R)) {T : Type*} [CommRing T] (ψ : A →+* T)
    (χ : R →+* T) (hc : ∀ a, χ (algebraMap A R a) = ψ (a ^ p)) :
    ∃! u : R →+* T, u.comp (algebraMap A R) = ψ ∧ ∀ g, u (g ^ p) = χ g := by
  let e := RingEquiv.ofBijective _ h
  let _ : Algebra A T := (χ.comp (algebraMap A R)).toAlgebra
  let ψ' : FrobeniusPushforward A p →ₐ[A] T :=
    { ψ.comp (FrobeniusPushforward.of A p).symm.toRingHom with
      commutes' := fun a => by
        change ψ (a ^ p) = χ (algebraMap A R a)
        rw [hc] }
  let χ' : R →ₐ[A] T := { χ with commutes' := fun _ => rfl }
  let L := Algebra.TensorProduct.lift ψ' χ' fun _ _ => Commute.all _ _
  have hL : ∀ a g, L (FrobeniusPushforward.of A p a ⊗ₜ g) = ψ a * χ g := fun a g => by
    simp only [L, Algebra.TensorProduct.lift_tmul]
    rfl
  have he : ∀ x, e x = relativeFrobenius p A R x := fun _ => rfl
  have hA : ∀ a, e.symm (algebraMap A R a) = FrobeniusPushforward.of A p a ⊗ₜ 1 := fun a => by
    rw [RingEquiv.symm_apply_eq, he, relativeFrobenius_tmul, one_pow, mul_one]
  have hP : ∀ g : R, e.symm (g ^ p) = FrobeniusPushforward.of A p 1 ⊗ₜ g := fun g => by
    rw [RingEquiv.symm_apply_eq, he, relativeFrobenius_tmul, map_one, one_mul]
  refine ⟨L.toRingHom.comp e.symm.toRingHom, ⟨RingHom.ext fun a => ?_, fun g => ?_⟩, ?_⟩
  · change L (e.symm (algebraMap A R a)) = ψ a
    rw [hA, hL, map_one, mul_one]
  · change L (e.symm (g ^ p)) = χ g
    rw [hP, hL, map_one, one_mul]
  · rintro u ⟨hu₁, hu₂⟩
    have key : ∀ x, u (e x) = L x := fun x => by
      induction x using TensorProduct.inductionOn with
      | tmul a g =>
        change u (relativeFrobenius p A R (FrobeniusPushforward.of A p
          ((FrobeniusPushforward.of A p).symm a) ⊗ₜ g)) = L (FrobeniusPushforward.of A p
          ((FrobeniusPushforward.of A p).symm a) ⊗ₜ g)
        rw [relativeFrobenius_tmul, hL, map_mul, hu₂, ← RingHom.comp_apply, hu₁]
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    refine RingHom.ext fun g => ?_
    change u g = L (e.symm g)
    rw [← key, RingEquiv.apply_symm_apply]

/-- A nontrivial algebra over a ring of characteristic `p` has characteristic `p`. -/
theorem charP_of_algebra (B : Type*) [CommRing B] [Nontrivial B] [Algebra A B] : CharP B p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by rw [← map_natCast (algebraMap A B), CharP.cast_eq_zero,
    map_zero])

variable (p) in
/-- In a ring of characteristic `p`, the Frobenius kills an ideal `I` with `I^2 = 0`, so it factors through `B/I`: `x + I ↦ x^p`. -/
noncomputable def frobeniusQuotient (B : Type*) [CommRing B] [CharP B p] (I : Ideal B)
    (hI : I ^ 2 = ⊥) : B ⧸ I →+* B :=
  Ideal.Quotient.lift I (frobenius B p) fun n hn => by
    have h2 : n ^ 2 = 0 := by simpa [hI] using Ideal.pow_mem_pow hn 2
    rw [frobenius_def, ← Nat.sub_add_cancel (Fact.out : p.Prime).two_le, pow_add, h2, mul_zero]

theorem frobeniusQuotient_mk {B : Type*} [CommRing B] [CharP B p] {I : Ideal B} (hI : I ^ 2 = ⊥)
    (x : B) : frobeniusQuotient p B I hI (Ideal.Quotient.mk I x) = x ^ p := rfl

theorem mk_frobeniusQuotient {B : Type*} [CommRing B] [CharP B p] {I : Ideal B} (hI : I ^ 2 = ⊥)
    (y : B ⧸ I) : Ideal.Quotient.mk I (frobeniusQuotient p B I hI y) = y ^ p := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [frobeniusQuotient_mk, map_pow]

/-- If the relative Frobenius is bijective, then `R` is formally smooth over `A`. -/
theorem formallySmooth_of_bijective_relativeFrobenius
    (h : Function.Bijective (relativeFrobenius p A R)) : Algebra.FormallySmooth A R := by
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI f => ?_
  rcases subsingleton_or_nontrivial B with hB | hB
  · have : Subsingleton (B ⧸ I) := Ideal.Quotient.mk_surjective.subsingleton
    let g : R →ₐ[A] B :=
      { toFun := fun _ => 0
        map_one' := Subsingleton.elim _ _
        map_mul' := fun _ _ => Subsingleton.elim _ _
        map_zero' := rfl
        map_add' := fun _ _ => Subsingleton.elim _ _
        commutes' := fun _ => Subsingleton.elim _ _ }
    exact ⟨g, AlgHom.ext fun _ => Subsingleton.elim _ _⟩
  have := charP_of_algebra (p := p) (A := A) B
  let F := frobeniusQuotient p B I hI
  obtain ⟨u, ⟨hu₁, hu₂⟩, -⟩ := existsUnique_of_bijective_relativeFrobenius h (algebraMap A B)
    (F.comp f.toRingHom) fun a => by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        AlgHom.commutes, F, map_pow]
      rw [← Ideal.Quotient.mk_algebraMap, frobeniusQuotient_mk]
  let u' : R →ₐ[A] B := { u with commutes' := fun a => congr($hu₁ a) }
  refine ⟨u', ?_⟩
  -- both `mk ∘ u` and `f` are the pushout map for `algebraMap A (B/I)` and `f ∘ Frobenius`
  obtain ⟨w, -, hw⟩ := existsUnique_of_bijective_relativeFrobenius h (algebraMap A (B ⧸ I))
    (f.toRingHom.comp (frobenius R p)) fun a => by
      simp only [RingHom.comp_apply, frobenius_def, map_pow, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, AlgHom.commutes]
  have e₁ := hw ((Ideal.Quotient.mk I).comp u) ⟨RingHom.ext fun a => by
      simp only [RingHom.comp_apply, ← RingHom.comp_apply u, hu₁, Ideal.Quotient.mk_algebraMap],
    fun g => by
      rw [RingHom.comp_apply, hu₂]
      simp only [RingHom.comp_apply, F, mk_frobeniusQuotient, frobenius_def,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_pow]⟩
  have e₂ := hw f.toRingHom ⟨RingHom.ext fun a => by simp, fun g => by simp [frobenius_def]⟩
  exact AlgHom.ext fun g => congr($(e₁.trans e₂.symm) g)

/-- If the relative Frobenius is bijective, then `R` is formally unramified over `A`. -/
theorem formallyUnramified_of_bijective_relativeFrobenius
    (h : Function.Bijective (relativeFrobenius p A R)) : Algebra.FormallyUnramified A R := by
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro B _ _ I hI g₁ g₂ hg
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact AlgHom.ext fun _ => Subsingleton.elim _ _
  have := charP_of_algebra (p := p) (A := A) B
  let F := frobeniusQuotient p B I hI
  obtain ⟨w, -, hw⟩ := existsUnique_of_bijective_relativeFrobenius h (algebraMap A B)
    (F.comp ((Ideal.Quotient.mk I).comp g₁.toRingHom)) fun a => by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        AlgHom.commutes, F, frobeniusQuotient_mk, map_pow]
  have key : ∀ g : R →ₐ[A] B, (Ideal.Quotient.mkₐ A I).comp g = (Ideal.Quotient.mkₐ A I).comp g₁ →
      g.toRingHom = w := fun g hg' => hw g.toRingHom ⟨RingHom.ext fun a => by simp, fun x => by
        have := congr($hg' x)
        simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_pow, F,
          ← this, frobeniusQuotient_mk]⟩
  exact AlgHom.toRingHom_injective ((key g₁ rfl).trans (key g₂ hg.symm).symm)

/-- **Theorem 9.1.4, Step 3, for a bijective relative Frobenius.** Let `S` be an `A`-algebra that is complete and separated for the `𝔫`-adic topology. If the relative Frobenius of `R` over `A` is bijective, then each `A`-algebra map `u : R → S/𝔫` lifts to exactly one `A`-algebra map `R → S`. -/
theorem existsUnique_lift_of_bijective_relativeFrobenius
    (h : Function.Bijective (relativeFrobenius p A R)) {S : Type*} [CommRing S] [Algebra A S]
    (𝔫 : Ideal S) [IsAdicComplete 𝔫 S] (u : R →ₐ[A] S ⧸ 𝔫) :
    ∃! v : R →ₐ[A] S, (Ideal.Quotient.mkₐ A 𝔫).comp v = u := by
  have := formallySmooth_of_bijective_relativeFrobenius h
  have := formallyUnramified_of_bijective_relativeFrobenius h
  obtain ⟨v, hv⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (I := 𝔫) u
  refine ⟨v, hv, fun v' hv' => ?_⟩
  have hbot : ⨅ n : ℕ, 𝔫 ^ n = ⊥ := by
    simpa [smul_eq_mul, Ideal.mul_top] using
      (IsAdicComplete.toIsHausdorff : IsHausdorff 𝔫 S).iInf_pow_smul
  exact Algebra.FormallyUnramified.ext_of_iInf 𝔫 hbot fun x => congr($(hv'.trans hv.symm) x)

end Singularity.Algebra
