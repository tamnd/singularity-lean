/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.FiniteType

/-!
# Injectivity of a Frobenius-type map by a rank count

Volume 10, Theorem 9.1.4, Step 2 of the handbook, the injectivity half. The relative Frobenius `Φ : F_*A ⊗_A R → R` is surjective, and the book shows that it is injective by comparing ranks over the fraction field `K` of `R`: both sides have rank `[K : K^p]` over `K`, and the source has no `R`-torsion.

This file proves that rank argument for any ring `P` in place of `F_*A ⊗_A R`. Let `R` be a domain of characteristic `p` with fraction field `K`, let `j : R → P` and `Φ : P → R` be ring maps with `Φ (j r) = r^p`, and let `Φ` be surjective. Suppose that `P` has no `R`-torsion, and that a finite family `v_1, ..., v_N` of `P` spans `P` over `R` up to torsion: for each `x ∈ P` some `s ≠ 0` has `j(s) x` in the span of the `v_i`. If `N = [K : K^p]`, then `Φ` is injective.

## Main results

* `Singularity.Algebra.linearIndependent_of_span_of_card_eq_finrank`: under these hypotheses the elements `Φ(v_i)` of `K` are linearly independent over `K^p`.
* `Singularity.Algebra.injective_of_span_of_card_eq_finrank`: under these hypotheses `Φ` is injective.

## The proof

Each `y ∈ K` is `a / b = a b^(p-1) / b^p` with `a, b ∈ R`. Write `a b^(p-1) = Φ(x)` and `j(s) x = Σ j(c_i) v_i`. Applying `Φ` gives `s^p a b^(p-1) = Σ c_i^p Φ(v_i)`, so `y = Σ (c_i / (s b))^p Φ(v_i)`. So the `N` elements `Φ(v_i)` span `K` over `K^p`, and as `N = [K : K^p]` they are linearly independent. If `Φ(x) = 0`, then `Σ c_i^p Φ(v_i) = 0`, so all `c_i` vanish, `j(s) x = 0`, and `x = 0` since `P` has no torsion.
-/

namespace Singularity.Algebra

open Module

variable {p : ℕ} [hp : Fact p.Prime] {R P : Type*} [CommRing R] [IsDomain R] [CharP R p]
  [CommRing P] (j : R →+* P) (Φ : P →+* R) {ι : Type*} [Fintype ι] (v : ι → P)

include hp in
/-- Theorem 9.1.4, Step 2 of Volume 10 of the handbook, the rank count. Let `j : R → P` and `Φ : P → R` be ring maps with `Φ (j r) = r^p` and `Φ` surjective, where `R` is a domain of characteristic `p` with fraction field `K`. If a finite family `v` spans `P` over `R` up to torsion and has `[K : K^p]` members, then the elements `Φ(v_i)` are linearly independent over `K^p`. -/
theorem linearIndependent_of_span_of_card_eq_finrank (hΦj : ∀ r, Φ (j r) = r ^ p)
    (hΦ : Function.Surjective Φ)
    (hspan : ∀ x : P, ∃ s : R, s ≠ 0 ∧ ∃ c : ι → R, j s * x = ∑ i, j (c i) * v i)
    (hcard : Fintype.card ι =
      finrank (frobenius (FractionRing R) p).fieldRange (FractionRing R)) :
    LinearIndependent (frobenius (FractionRing R) p).fieldRange
      fun i => algebraMap R (FractionRing R) (Φ (v i)) := by
  have : CharP (FractionRing R) p :=
    charP_of_injective_algebraMap (IsFractionRing.injective R (FractionRing R)) p
  have hmem : ∀ a : FractionRing R, a ^ p ∈ (frobenius (FractionRing R) p).fieldRange := fun a => ⟨a, rfl⟩
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ hcard
  rintro y -
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) y
  obtain ⟨x, hx⟩ := hΦ (a * b ^ (p - 1))
  obtain ⟨s, hs, c, h⟩ := hspan x
  have h' := congrArg (fun y => algebraMap R (FractionRing R) (Φ y)) h
  simp only [map_mul, map_sum, hΦj, map_pow, hx] at h'
  have hs' : algebraMap R (FractionRing R) s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hs
  have hb' : algebraMap R (FractionRing R) b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hpb : algebraMap R (FractionRing R) b ^ p = algebraMap R (FractionRing R) b ^ (p - 1) * algebraMap R (FractionRing R) b := by
    rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
  have hsb : algebraMap R (FractionRing R) s ^ p * algebraMap R (FractionRing R) b ^ p ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hs') (pow_ne_zero _ hb')
  have e : ∀ i, (algebraMap R (FractionRing R) (c i) / (algebraMap R (FractionRing R) s * algebraMap R (FractionRing R) b)) ^ p *
      algebraMap R (FractionRing R) (Φ (v i)) = algebraMap R (FractionRing R) (c i) ^ p * algebraMap R (FractionRing R) (Φ (v i)) /
        (algebraMap R (FractionRing R) s ^ p * algebraMap R (FractionRing R) b ^ p) := fun i => by
    rw [div_pow, mul_pow, div_mul_eq_mul_div]
  have hy : algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b = ∑ i,
      (algebraMap R (FractionRing R) (c i) / (algebraMap R (FractionRing R) s * algebraMap R (FractionRing R) b)) ^ p *
        algebraMap R (FractionRing R) (Φ (v i)) := by
    rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_div, ← h', eq_div_iff hsb,
      div_mul_eq_mul_div, div_eq_iff hb', hpb]
    ring
  rw [hy]
  refine Submodule.sum_mem _ fun i _ => ?_
  exact Submodule.smul_mem _ (⟨_, hmem _⟩ : (frobenius (FractionRing R) p).fieldRange)
    (Submodule.subset_span ⟨i, rfl⟩)

include hp in
/-- Theorem 9.1.4, Step 2 of Volume 10 of the handbook, injectivity by the rank count. Let `R` be a domain of characteristic `p` with fraction field `K`, and let `j : R → P` and `Φ : P → R` be ring maps with `Φ (j r) = r^p` and `Φ` surjective. If `P` has no `R`-torsion and a finite family of `[K : K^p]` elements spans `P` over `R` up to torsion, then `Φ` is injective. -/
theorem injective_of_span_of_card_eq_finrank (hΦj : ∀ r, Φ (j r) = r ^ p)
    (hΦ : Function.Surjective Φ) (htors : ∀ r : R, r ≠ 0 → ∀ x : P, j r * x = 0 → x = 0)
    (hspan : ∀ x : P, ∃ s : R, s ≠ 0 ∧ ∃ c : ι → R, j s * x = ∑ i, j (c i) * v i)
    (hcard : Fintype.card ι =
      finrank (frobenius (FractionRing R) p).fieldRange (FractionRing R)) :
    Function.Injective Φ := by
  have : CharP (FractionRing R) p :=
    charP_of_injective_algebraMap (IsFractionRing.injective R (FractionRing R)) p
  have hli := linearIndependent_of_span_of_card_eq_finrank j Φ v hΦj hΦ hspan hcard
  rw [injective_iff_map_eq_zero]
  intro x hx0
  obtain ⟨s, hs, c, h⟩ := hspan x
  have h' := congrArg (fun y => algebraMap R (FractionRing R) (Φ y)) h
  simp only [map_mul, map_sum, hΦj, map_pow, hx0, mul_zero, map_zero] at h'
  have hc : ∀ i, c i = 0 := by
    intro i
    have := Fintype.linearIndependent_iff.mp hli
      (fun i => ⟨algebraMap R (FractionRing R) (c i) ^ p, ⟨algebraMap R (FractionRing R) (c i), rfl⟩⟩)
      h'.symm i
    have h0 : algebraMap R (FractionRing R) (c i) ^ p = 0 := congrArg Subtype.val this
    exact (map_eq_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mp (pow_eq_zero_iff hp.out.ne_zero |>.mp h0)
  apply htors s hs
  rw [h]
  simp [hc]

end Singularity.Algebra
