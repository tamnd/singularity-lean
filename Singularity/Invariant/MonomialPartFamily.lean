/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Associated
import Singularity.Invariant.MonomialPart

/-!
# The monomial part of an ideal for several divisors at once

This file proves Volume 2, Lemma 3.3.7 of the handbook (monomial part) for a finite family of components at the same time, in a local form. The file `Singularity/Invariant/MonomialPart.lean` proves the lemma for one component.

Let `R` be a commutative ring and let `s` be a finite set of indices. For `i ∈ s` let `t i` be a prime element of `R`. It plays the role of a local equation of a component `D` of the divisors. We assume that `t i` does not divide `t j` for `i ≠ j`, so the components are distinct. For an ideal `I` let `c i` be the largest `c` with `I ⊆ (t i ^ c)`, as in `Singularity.divOrd`. The monomial part is `M(I) = (∏ i, t i ^ c i)`, and the nonmonomial part `N(I)` is the ideal of all `x` with `(∏ i, t i ^ c i) * x ∈ I`.

The key step is that `t i ^ n i ∣ x` for each `i ∈ s` implies `∏ i, t i ^ n i ∣ x`. This holds because the `t i` are prime and pairwise do not divide each other.

## Main results

* `Singularity.prod_pow_dvd_of_forall_pow_dvd`: the key step.
* `Singularity.familyMonoPart_mul_familyNonmonoPart`: part (1), `I = M(I) * N(I)`.
* `Singularity.not_familyNonmonoPart_le`: part (1), `N(I)` is not contained in `(t i)` for each `i ∈ s`.
* `Singularity.eq_familyNonmonoPart_of_mul`: part (1), the decomposition is unique. If `I = (∏ i, t i ^ a i) * N'` and `N'` is not contained in any `(t i)`, then `c i = a i` for each `i ∈ s` and `N' = N(I)`.
* `Singularity.familyNonmonoPart_span_prod_pow_mul`: part (2) for coefficients `g ≥ 0`, `N((∏ i, t i ^ g i) * B) = N(B)`.
* `Singularity.familyNonmonoPart_eq_of_span_prod_pow_mul_eq`: part (2) for integer coefficients. Write `G = a - b` with `a, b ≥ 0`. The condition `A = O(-G) B` says `(∏ i, t i ^ b i) * A = (∏ i, t i ^ a i) * B`. Then `N(A) = N(B)`.
* `Singularity.le_familyNonmonoPart`: part (3), `B ⊆ N(B)`.

## What is not proved

We do not prove the sheaf form on a smooth variety. In particular we do not prove that `c_D` is the order of `I` at the generic point of `D`, and we do not glue the local forms. The existence of each `c i` is a hypothesis (`Singularity.HasDivOrd`). It holds in a Noetherian domain by `Singularity.hasDivOrd_of_noetherian`.

## References

* [Kol07] J. Kollár, Lectures on resolution of singularities, Annals of Mathematics Studies 166, Chapter 3.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity

open Ideal

section MonomialPartFamily

variable {R : Type*} [CommRing R] {ι : Type*}

/-- The generator `∏ i ∈ s, t i ^ c i` of the monomial part, with `c i = divOrd (t i) I`. -/
noncomputable def familyMonoGen (s : Finset ι) (t : ι → R) (I : Ideal R) : R :=
  ∏ i ∈ s, t i ^ divOrd (t i) I

/-- The monomial part `M(I) = (∏ i ∈ s, t i ^ c i)` of Lemma 3.3.7 for the family `t`. -/
noncomputable def familyMonoPart (s : Finset ι) (t : ι → R) (I : Ideal R) : Ideal R :=
  span {familyMonoGen s t I}

/-- The nonmonomial part `N(I)` of Lemma 3.3.7 for the family `t`: the ideal of all `x` with `(∏ i ∈ s, t i ^ c i) * x ∈ I`. -/
noncomputable def familyNonmonoPart (s : Finset ι) (t : ι → R) (I : Ideal R) : Ideal R where
  carrier := {x | familyMonoGen s t I * x ∈ I}
  add_mem' := fun {x y} (hx : familyMonoGen s t I * x ∈ I) (hy : familyMonoGen s t I * y ∈ I) =>
    show familyMonoGen s t I * (x + y) ∈ I by rw [mul_add]; exact I.add_mem hx hy
  zero_mem' := by simp
  smul_mem' := fun c x (hx : familyMonoGen s t I * x ∈ I) =>
    show familyMonoGen s t I * (c * x) ∈ I by rw [mul_left_comm]; exact I.mul_mem_left c hx

theorem mem_familyNonmonoPart {s : Finset ι} {t : ι → R} {I : Ideal R} {x : R} :
    x ∈ familyNonmonoPart s t I ↔ familyMonoGen s t I * x ∈ I :=
  Iff.rfl

variable [IsDomain R]

/-- Let the `t i` with `i ∈ s` be prime, and let `t i` not divide `t j` for `i ≠ j`. If `t i ^ n i` divides `x` for each `i ∈ s`, then `∏ i ∈ s, t i ^ n i` divides `x`. -/
theorem prod_pow_dvd_of_forall_pow_dvd {s : Finset ι} {t : ι → R} (hp : ∀ i ∈ s, Prime (t i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ t i ∣ t j) {n : ι → ℕ} {x : R}
    (hx : ∀ i ∈ s, t i ^ n i ∣ x) : ∏ i ∈ s, t i ^ n i ∣ x := by
  classical
  revert hp hd hx
  revert x
  induction s using Finset.induction_on with
  | empty =>
    intro x _ _ _
    simp
  | insert a s ha ih =>
    intro x hp hd hx
    obtain ⟨y, rfl⟩ := hx a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha]
    refine mul_dvd_mul_left _ (@ih y (fun i hi => hp i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
      ?_)
    intro i hi
    have hi' : i ∈ insert a s := Finset.mem_insert_of_mem hi
    have hia : i ≠ a := fun h => ha (by rw [← h]; exact hi)
    have hnd : ¬ t i ∣ t a ^ n a := fun h =>
      hd i hi' a (Finset.mem_insert_self a s) hia ((hp i hi').dvd_of_dvd_pow h)
    exact (hp i hi').pow_dvd_of_dvd_mul_left (n i) hnd (hx i hi')

/-- Each element of `I` is a multiple of `∏ i ∈ s, t i ^ c i`. -/
theorem le_span_familyMonoGen {s : Finset ι} {t : ι → R} (hp : ∀ i ∈ s, Prime (t i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ t i ∣ t j) {I : Ideal R}
    (h : ∀ i ∈ s, HasDivOrd (t i) I) : I ≤ span {familyMonoGen s t I} := by
  intro x hx
  rw [mem_span_singleton]
  unfold familyMonoGen
  exact prod_pow_dvd_of_forall_pow_dvd (n := fun i => divOrd (t i) I) hp hd
    fun i hi => mem_span_singleton.mp (le_span_pow_divOrd (h i hi) hx)

/-- **Volume 2, Lemma 3.3.7 (1)**, for a family of components: `I = M(I) * N(I)`. -/
theorem familyMonoPart_mul_familyNonmonoPart {s : Finset ι} {t : ι → R}
    (hp : ∀ i ∈ s, Prime (t i)) (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ t i ∣ t j) {I : Ideal R}
    (h : ∀ i ∈ s, HasDivOrd (t i) I) :
    familyMonoPart s t I * familyNonmonoPart s t I = I := by
  ext x
  rw [familyMonoPart, mem_span_singleton_mul]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hx
    obtain ⟨z, rfl⟩ := mem_span_singleton.mp (le_span_familyMonoGen hp hd h hx)
    exact ⟨z, hx, rfl⟩

/-- **Volume 2, Lemma 3.3.7 (1)**, for a family of components: `N(I)` is not contained in the ideal `(t i)` of a component, for each `i ∈ s`. -/
theorem not_familyNonmonoPart_le {s : Finset ι} {t : ι → R} (hp : ∀ i ∈ s, Prime (t i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ t i ∣ t j) {I : Ideal R}
    (h : ∀ i ∈ s, HasDivOrd (t i) I) {i : ι} (hi : i ∈ s) :
    ¬ familyNonmonoPart s t I ≤ span {t i} := by
  intro hN
  apply not_le_span_pow_divOrd_succ (h i hi)
  intro x hx
  obtain ⟨z, rfl⟩ := mem_span_singleton.mp (le_span_familyMonoGen hp hd h hx)
  have hz : z ∈ familyNonmonoPart s t I := hx
  obtain ⟨w, rfl⟩ := mem_span_singleton.mp (hN hz)
  obtain ⟨k, hk⟩ : t i ^ divOrd (t i) I ∣ familyMonoGen s t I := by
    unfold familyMonoGen
    exact Finset.dvd_prod_of_mem (fun j => t j ^ divOrd (t j) I) hi
  rw [hk]
  exact mem_span_singleton.mpr ⟨k * w, by ring⟩

/-- **Volume 2, Lemma 3.3.7 (1)**, for a family of components: the decomposition is unique. If `I = (∏ i ∈ s, t i ^ a i) * N'` and `N'` is not contained in `(t i)` for each `i ∈ s`, then `c i = a i` for each `i ∈ s` and `N' = N(I)`. -/
theorem eq_familyNonmonoPart_of_mul {s : Finset ι} {t : ι → R} (hp : ∀ i ∈ s, Prime (t i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ t i ∣ t j) {I N' : Ideal R} {a : ι → ℕ}
    (hI : I = span {∏ i ∈ s, t i ^ a i} * N') (hN' : ∀ i ∈ s, ¬ N' ≤ span {t i}) :
    (∀ i ∈ s, divOrd (t i) I = a i) ∧ N' = familyNonmonoPart s t I := by
  classical
  have hP : ∏ i ∈ s, t i ^ a i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (hp i hi).ne_zero
  have hdo : ∀ i ∈ s, divOrd (t i) I = a i := by
    intro i hi
    have hsplit : t i ^ a i * ∏ j ∈ s.erase i, t j ^ a j = ∏ j ∈ s, t j ^ a j :=
      Finset.mul_prod_erase s (fun j => t j ^ a j) hi
    have hQ : ¬ t i ∣ ∏ j ∈ s.erase i, t j ^ a j := by
      apply (hp i hi).not_dvd_finsetProd
      intro j hj hdvd
      exact hd i hi j (Finset.mem_of_mem_erase hj) (Ne.symm (Finset.ne_of_mem_erase hj))
        ((hp i hi).dvd_of_dvd_pow hdvd)
    refine divOrd_eq_of ?_ ?_
    · have hle1 : span {∏ j ∈ s, t j ^ a j} * N' ≤ span {∏ j ∈ s, t j ^ a j} :=
        Submodule.mul_le.mpr fun x hx y _ => Ideal.mul_mem_right y _ hx
      have hle2 : span {∏ j ∈ s, t j ^ a j} ≤ span {t i ^ a i} :=
        span_singleton_le_span_singleton.mpr ⟨_, hsplit.symm⟩
      rw [hI]
      exact hle1.trans hle2
    · intro hle
      apply hN' i hi
      intro z hz
      have hmem : (∏ j ∈ s, t j ^ a j) * z ∈ I := hI ▸ mem_span_singleton_mul.mpr ⟨z, hz, rfl⟩
      obtain ⟨w, hw⟩ := mem_span_singleton.mp (hle hmem)
      have hta : t i ^ a i ≠ 0 := pow_ne_zero _ (hp i hi).ne_zero
      have hw' : (∏ j ∈ s.erase i, t j ^ a j) * z = t i * w :=
        mul_left_cancel₀ hta (by
          calc t i ^ a i * ((∏ j ∈ s.erase i, t j ^ a j) * z)
              = (∏ j ∈ s, t j ^ a j) * z := by rw [← mul_assoc, hsplit]
            _ = t i ^ (a i + 1) * w := hw
            _ = t i ^ a i * (t i * w) := by ring)
      exact mem_span_singleton.mpr (((hp i hi).dvd_or_dvd ⟨w, hw'⟩).resolve_left hQ)
  refine ⟨hdo, ?_⟩
  have hgen : familyMonoGen s t I = ∏ i ∈ s, t i ^ a i := by
    unfold familyMonoGen
    exact Finset.prod_congr rfl fun i hi => by rw [hdo i hi]
  ext z
  rw [mem_familyNonmonoPart, hgen]
  constructor
  · intro hz
    exact hI ▸ mem_span_singleton_mul.mpr ⟨z, hz, rfl⟩
  · intro hz
    rw [hI, mem_span_singleton_mul] at hz
    obtain ⟨z', hz', he⟩ := hz
    rwa [← mul_left_cancel₀ hP he]

/-- **Volume 2, Lemma 3.3.7 (2)**, for a family of components and coefficients `g ≥ 0`: `N((∏ i ∈ s, t i ^ g i) * B) = N(B)`. -/
theorem familyNonmonoPart_span_prod_pow_mul {s : Finset ι} {t : ι → R}
    (hp : ∀ i ∈ s, Prime (t i)) (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ t i ∣ t j) {B : Ideal R}
    (hB : ∀ i ∈ s, HasDivOrd (t i) B) (g : ι → ℕ) :
    familyNonmonoPart s t (span {∏ i ∈ s, t i ^ g i} * B) = familyNonmonoPart s t B := by
  have hI : span {∏ i ∈ s, t i ^ g i} * B =
      span {∏ i ∈ s, t i ^ (g i + divOrd (t i) B)} * familyNonmonoPart s t B := by
    conv_lhs => rw [← familyMonoPart_mul_familyNonmonoPart hp hd hB]
    rw [familyMonoPart, familyMonoGen, ← mul_assoc, span_singleton_mul_span_singleton]
    simp only [pow_add, Finset.prod_mul_distrib]
  exact ((eq_familyNonmonoPart_of_mul (a := fun i => g i + divOrd (t i) B) hp hd hI
    fun i hi => not_familyNonmonoPart_le hp hd hB hi).2).symm

/-- **Volume 2, Lemma 3.3.7 (2)**, for a family of components and integer coefficients. Let `G = a - b` with `a, b ≥ 0`, and let `A = O(-G) B`, that is `(∏ i ∈ s, t i ^ b i) * A = (∏ i ∈ s, t i ^ a i) * B`. Then `N(A) = N(B)`. -/
theorem familyNonmonoPart_eq_of_span_prod_pow_mul_eq {s : Finset ι} {t : ι → R}
    (hp : ∀ i ∈ s, Prime (t i)) (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ t i ∣ t j) {A B : Ideal R}
    (hA : ∀ i ∈ s, HasDivOrd (t i) A) (hB : ∀ i ∈ s, HasDivOrd (t i) B) {a b : ι → ℕ}
    (h : span {∏ i ∈ s, t i ^ b i} * A = span {∏ i ∈ s, t i ^ a i} * B) :
    familyNonmonoPart s t A = familyNonmonoPart s t B := by
  rw [← familyNonmonoPart_span_prod_pow_mul hp hd hA b, h,
    familyNonmonoPart_span_prod_pow_mul hp hd hB a]

end MonomialPartFamily

/-- **Volume 2, Lemma 3.3.7 (3)**, for a family of components: `B ⊆ N(B)`. -/
theorem le_familyNonmonoPart {R ι : Type*} [CommRing R] (s : Finset ι) (t : ι → R)
    (B : Ideal R) : B ≤ familyNonmonoPart s t B :=
  fun _ hx => B.mul_mem_left _ hx

end Singularity
