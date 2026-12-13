/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.Tower

/-!
# Roots of separable polynomials under specialisation

This file is part of the canonical subgroup C1 of item F41 (S9) of the plan for the proof of Statement F (issue #1434). The specialisation step of C1 moves a point of a variety over `κ` with coordinates in a separable extension to a point with coordinates in `κ`, for a separably closed `κ`. After a primitive element `θ` and a ring `O` of coefficients are chosen, it comes down to the following statement about polynomials over `O`, which needs no field theory beyond the existence of roots.

Let `ev : O → κ` be a ring map into a separably closed field and `f` a monic polynomial over `O` of positive degree with a Bezout identity `a f + b f' = 1`. The image of `f` under `ev` is monic of the same degree and separable, so it has a root `ρ` in `κ`. Evaluation at `ρ` extends `ev` to `O[X]` and kills `f`. If every polynomial over `O` that vanishes at `θ` is a multiple of `f`, the extension kills every such polynomial, and it sends a polynomial `P` to a unit whenever `P R - 1` vanishes at `θ` for some `R`.

When `O` is a subring of a field `F` and `f` maps to the minimal polynomial of `θ` over `F`, every polynomial over `O` that vanishes at `θ` is a multiple of `f`. Division by the monic `f` replaces the integral closure and the Bezout identity replaces the discriminant.

## Main results

* `Singularity.Wound.exists_ringHom_polynomial_eq_zero`: an extension of `ev` to `O[X]` that kills `f`.
* `Singularity.Wound.dvd_of_aeval_eq_zero_of_map_eq_minpoly`: polynomials over `O` vanishing at `θ` are multiples of `f`.
* `Singularity.Wound.exists_ringHom_polynomial_of_dvd`: an extension of `ev` that kills every polynomial vanishing at `θ` and is nonzero on every polynomial invertible at `θ`.
-/

open Polynomial

namespace Singularity

namespace Wound

/-- **A root under specialisation.** A monic polynomial `f` of positive degree over `O` with a
Bezout identity `a f + b f' = 1` has, under a ring map `ev` from `O` to a separably closed field,
an extension of `ev` to `O[X]` that kills `f`: evaluation at a root of the image of `f`. -/
theorem exists_ringHom_polynomial_eq_zero {O κ : Type*} [CommRing O] [Field κ] [IsSepClosed κ]
    (ev : O →+* κ) {f a b : O[X]} (hf : f.Monic) (hd : 0 < f.natDegree)
    (hab : a * f + b * derivative f = 1) :
    ∃ φ : O[X] →+* κ, φ.comp C = ev ∧ φ f = 0 := by
  have hdeg : (f.map ev).natDegree = f.natDegree := hf.natDegree_map ev
  have hsep : (f.map ev).Separable := by
    rw [separable_def]
    refine ⟨a.map ev, b.map ev, ?_⟩
    rw [derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hab,
      Polynomial.map_one]
  have hne : (f.map ev).degree ≠ 0 := by
    rw [degree_eq_natDegree (hf.map ev).ne_zero, hdeg]
    exact_mod_cast hd.ne'
  obtain ⟨ρ, hρ⟩ := IsSepClosed.exists_root (f.map ev) hne hsep
  refine ⟨eval₂RingHom ev ρ, ?_, ?_⟩
  · ext x
    simp
  · rw [coe_eval₂RingHom, ← eval_map]
    exact hρ

/-- **Division by a minimal polynomial.** Let `O` be a subring of a field `F` and `f` a monic
polynomial over `O` whose image is the minimal polynomial of `θ` over `F`. Then every polynomial
over `O` that vanishes at `θ` is a multiple of `f`. -/
theorem dvd_of_aeval_eq_zero_of_map_eq_minpoly {O F L : Type*} [CommRing O] [Field F] [Field L]
    [Algebra O F] [Algebra F L] [Algebra O L] [IsScalarTower O F L]
    (hinj : Function.Injective (algebraMap O F)) {θ : L} {f : O[X]} (hf : f.Monic)
    (hmin : f.map (algebraMap O F) = minpoly F θ) {P : O[X]} (hP : aeval θ P = 0) : f ∣ P := by
  have := (algebraMap O F).domain_nontrivial
  have hfθ : aeval θ f = 0 := by
    rw [← aeval_map_algebraMap F, hmin, minpoly.aeval]
  have hr : aeval θ (P %ₘ f) = 0 := by
    have h := modByMonic_add_div P f
    rw [← h, map_add, map_mul, hfθ, zero_mul, add_zero] at hP
    exact hP
  rw [← modByMonic_eq_zero_iff_dvd hf]
  by_contra hne
  have hne' : (P %ₘ f).map (algebraMap O F) ≠ 0 := by
    rwa [Ne, Polynomial.map_eq_zero_iff hinj]
  have hle := minpoly.degree_le_of_ne_zero F θ hne'
    (by rw [aeval_map_algebraMap]; exact hr)
  rw [← hmin, hf.degree_map (algebraMap O F)] at hle
  have hlt := degree_modByMonic_lt P hf
  rw [degree_map_eq_of_injective hinj] at hle
  exact absurd (lt_of_le_of_lt hle hlt) (lt_irrefl _)

/-- **Specialisation of the relations of `θ`.** Let `f` be a monic polynomial of positive degree
over `O` with a Bezout identity `a f + b f' = 1`, such that every polynomial over `O` vanishing at
`θ` is a multiple of `f`. Then a ring map `ev` from `O` to a separably closed field extends to
`O[X]` so that every polynomial vanishing at `θ` goes to `0`, and every `P` with `P R - 1`
vanishing at `θ` for some `R` goes to a nonzero element. -/
theorem exists_ringHom_polynomial_of_dvd {O κ L : Type*} [CommRing O] [Field κ] [IsSepClosed κ]
    [CommRing L] [Algebra O L] (ev : O →+* κ) {θ : L} {f a b : O[X]} (hf : f.Monic)
    (hd : 0 < f.natDegree) (hab : a * f + b * derivative f = 1)
    (hdvd : ∀ P : O[X], aeval θ P = 0 → f ∣ P) :
    ∃ φ : O[X] →+* κ, φ.comp C = ev ∧ (∀ P : O[X], aeval θ P = 0 → φ P = 0) ∧
      ∀ P R : O[X], aeval θ (P * R - 1) = 0 → φ P ≠ 0 := by
  obtain ⟨φ, hφC, hφf⟩ := exists_ringHom_polynomial_eq_zero ev hf hd hab
  have hker : ∀ P : O[X], aeval θ P = 0 → φ P = 0 := fun P hP => by
    obtain ⟨q, rfl⟩ := hdvd P hP
    rw [map_mul, hφf, zero_mul]
  refine ⟨φ, hφC, hker, fun P R h hP => ?_⟩
  have h1 := hker _ h
  rw [map_sub, map_mul, hP, zero_mul, map_one, zero_sub, neg_eq_zero] at h1
  exact one_ne_zero h1

end Wound

end Singularity
