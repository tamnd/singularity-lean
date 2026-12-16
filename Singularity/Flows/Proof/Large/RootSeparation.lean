/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Basic.NNReal.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Valuation.Basic

/-!
# Separation of the roots of a monic polynomial

For the countable covering of the polydisc hull of a level model (item F26-3e of the plan for the proof of Statement F), two roots of a monic polynomial over an algebraically closed valued field must be equal as soon as they are closer than the bound given by the derivative at one of them. This is the Krasner step of Step 4 of the route for F26-3: an embedding close enough to the hull agrees with it on a primitive element, and so everywhere.

Let `F` be monic of degree `d` with coefficients of absolute value at most `R ≥ 1`. Every root of `F` has absolute value at most `R`, since otherwise the leading term dominates the others. Over an algebraically closed field `F` splits, so `F'(a)` is the product of the `a - ρ` over the other roots `ρ`, each of absolute value at most `R`. If `b ≠ a` is a root, it is one of these `ρ`, so `|F'(a)| ≤ |a - b| R^(d - 2)`.

## Main results

* `Singularity.LargeField.valuation_le_of_isRoot`: the roots of a monic polynomial with coefficients of absolute value at most `R ≥ 1` have absolute value at most `R`.
* `Singularity.LargeField.eq_of_valuation_sub_lt`: two roots `a`, `b` of such a polynomial over an algebraically closed field with `|a - b| R^(d - 2) < |F'(a)|` are equal.
* `Singularity.LargeField.ringHom_eq_of_valuation_sub_lt`: two ring maps of a simple algebraic extension `M(y)` into an algebraically closed valued field that agree on `M` are equal when their values at `y` are close in the same sense for the minimal polynomial of `y`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

namespace Singularity.LargeField

variable {Q : Type*} [Field Q] (w : Valuation Q ℝ≥0)

/-- **The roots are bounded by the coefficients.** Let `F` be a monic polynomial whose coefficients have absolute value at most `R`, with `1 ≤ R`. Then every root `ρ` of `F` has `|ρ| ≤ R`: if `|ρ| > R`, the term `ρ^d` is larger than every other term of `F(ρ)`. -/
theorem valuation_le_of_isRoot {F : Q[X]} (hF : F.Monic) {R : ℝ≥0} (hR : 1 ≤ R)
    (hc : ∀ i, w (F.coeff i) ≤ R) {ρ : Q} (hρ : F.IsRoot ρ) : w ρ ≤ R := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  have h1 : 1 < w ρ := hR.trans_lt hlt
  have hρ0 : 0 < w ρ := zero_lt_one.trans h1
  have hsum : ρ ^ F.natDegree + ∑ i ∈ Finset.range F.natDegree, F.coeff i * ρ ^ i = 0 := by
    have h := hρ.eq_zero
    rwa [eval_eq_sum_range, Finset.sum_range_succ, hF.coeff_natDegree, one_mul,
      add_comm] at h
  have hlt' : w (∑ i ∈ Finset.range F.natDegree, F.coeff i * ρ ^ i) < w (ρ ^ F.natDegree) := by
    refine w.map_sum_lt ?_ fun i hi => ?_
    · rw [map_pow]
      exact (pow_pos hρ0 _).ne'
    · rw [map_mul, map_pow, map_pow]
      calc w (F.coeff i) * w ρ ^ i ≤ R * w ρ ^ i := mul_le_mul_of_nonneg_right (hc i) zero_le
        _ < w ρ * w ρ ^ i := mul_lt_mul_of_pos_right hlt (pow_pos hρ0 i)
        _ = w ρ ^ (i + 1) := (pow_succ' _ _).symm
        _ ≤ w ρ ^ F.natDegree := pow_le_pow_right₀ h1.le (Finset.mem_range.1 hi)
  rw [eq_neg_of_add_eq_zero_left hsum, Valuation.map_neg] at hlt'
  exact lt_irrefl _ hlt'

/-- **Root separation (Krasner).** Let `Q` be an algebraically closed field with a valuation `w`, and `F` a monic polynomial of degree `d` over `Q` whose coefficients have absolute value at most `R`, with `1 ≤ R`. If `a` and `b` are roots of `F` with `|a - b| R^(d - 2) < |F'(a)|`, then `a = b`. Indeed `F'(a)` is the product of the `a - ρ` over the roots `ρ` of `F` other than `a`, each factor has absolute value at most `R`, and `b` would be one of the `ρ`. -/
theorem eq_of_valuation_sub_lt [IsAlgClosed Q] {F : Q[X]} (hF : F.Monic) {R : ℝ≥0}
    (hR : 1 ≤ R) (hc : ∀ i, w (F.coeff i) ≤ R) {a b : Q} (ha : F.IsRoot a) (hb : F.IsRoot b)
    (hab : w (a - b) * R ^ (F.natDegree - 2) < w (F.derivative.eval a)) : a = b := by
  classical
  by_contra hne
  have hF0 : F ≠ 0 := hF.ne_zero
  have hsplit : F.Splits := IsAlgClosed.splits F
  have haR : a ∈ F.roots := (mem_roots hF0).2 ha
  have hbR : b ∈ F.roots.erase a :=
    (Multiset.mem_erase_of_ne (Ne.symm hne)).2 ((mem_roots hF0).2 hb)
  set s := (F.roots.erase a).erase b with hs
  have hcard : Multiset.card s = F.natDegree - 2 := by
    have hd := hsplit.natDegree_eq_card_roots
    rw [hs, Multiset.card_erase_of_mem hbR, Multiset.card_erase_of_mem haR, hd]
    simp only [Nat.pred_eq_sub_one]
    omega
  have hle : (s.map fun ρ => w (a - ρ)).prod ≤ R ^ (F.natDegree - 2) := by
    calc (s.map fun ρ => w (a - ρ)).prod ≤ R ^ Multiset.card (s.map fun ρ => w (a - ρ)) := by
          refine Multiset.prod_le_pow_card _ _ fun x hx => ?_
          obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 hx
          have hρF : F.IsRoot ρ :=
            (mem_roots hF0).1 (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hρ))
          exact (w.map_sub _ _).trans (max_le (valuation_le_of_isRoot w hF hR hc ha)
            (valuation_le_of_isRoot w hF hR hc hρF))
      _ = R ^ (F.natDegree - 2) := by rw [Multiset.card_map, hcard]
  rw [hsplit.eval_root_derivative hF haR, ← Multiset.prod_map_erase hbR, map_mul,
    map_multiset_prod, Multiset.map_map] at hab
  exact lt_irrefl _ (hab.trans_le (mul_le_mul_of_nonneg_left hle zero_le))

/-- **Krasner for ring maps.** Let `K = M(y)` with `y` integral over `M`, let `F` be the minimal polynomial of `y` over `M`, of degree `d`, and let `φ, ψ : K → Q` be ring maps into an algebraically closed field with a valuation `w` that agree on `M`. If the images under `φ` of the coefficients of `F` have absolute value at most `R`, with `1 ≤ R`, and `|φ(y) - ψ(y)| R^(d - 2) < |φ(F'(y))|`, then `φ = ψ`. Indeed `φ(y)` and `ψ(y)` are roots of the image of `F` under `φ`, so they are equal by `eq_of_valuation_sub_lt`, and `K` is generated by `y` over `M`. -/
theorem ringHom_eq_of_valuation_sub_lt {M K : Type*} [Field M] [Field K] [Algebra M K]
    [IsAlgClosed Q] {φ ψ : K →+* Q} (hM : φ.comp (algebraMap M K) = ψ.comp (algebraMap M K))
    {y : K} (hint : IsIntegral M y) (hy : IntermediateField.adjoin M {y} = ⊤) {R : ℝ≥0}
    (hR : 1 ≤ R) (hc : ∀ i, w (φ (algebraMap M K ((minpoly M y).coeff i))) ≤ R)
    (hlt : w (φ y - ψ y) * R ^ ((minpoly M y).natDegree - 2) <
      w (φ (aeval y (derivative (minpoly M y))))) : φ = ψ := by
  set G := (minpoly M y).map (φ.comp (algebraMap M K)) with hG
  have hmon : G.Monic := (minpoly.monic hint).map _
  have hroot : ∀ χ : K →+* Q, χ.comp (algebraMap M K) = φ.comp (algebraMap M K) →
      G.IsRoot (χ y) := by
    intro χ hχ
    show G.eval (χ y) = 0
    rw [hG, eval_map, ← hχ, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  have hder : G.derivative.eval (φ y) = φ (aeval y (derivative (minpoly M y))) := by
    rw [hG, derivative_map, eval_map, ← hom_eval₂, ← aeval_def]
  have hyy : φ y = ψ y := by
    refine eq_of_valuation_sub_lt w hmon hR (fun i => ?_) (hroot φ rfl) (hroot ψ hM.symm) ?_
    · rw [hG, coeff_map]
      exact hc i
    · have hdeg : G.natDegree = (minpoly M y).natDegree := natDegree_map _
      rwa [hdeg, hder]
  ext x
  have hx : x ∈ Algebra.adjoin M {y} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hy,
      IntermediateField.top_toSubalgebra]
    exact Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨g, rfl⟩ := (AlgHom.mem_range _).1 hx
  rw [aeval_def, hom_eval₂, hom_eval₂, hM, hyy]

end Singularity.LargeField
