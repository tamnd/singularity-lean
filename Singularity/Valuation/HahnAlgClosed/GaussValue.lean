/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Basic.Real.Basic

/-!
# The Gauss value of a polynomial over a Hahn field

This file is part of the Lean work on Target T5 (milestone S13, issue #678). It is the first step of the proof of Lemma 9.9.1, part 1, of the handbook (Volume 9): the Hahn field `HahnSeries ℝ K` over an algebraically closed field `K` is algebraically closed ([Kap42], MacLane).

Let `v = orderTop` be the valuation of `H = HahnSeries ℝ K`, with values in `WithTop ℝ`. For `γ ∈ ℝ` and `Q ∈ H[X]`, the Gauss value `gaussVal γ Q` is the minimum of `v(Q_i) + iγ` over the indices `i` of the nonzero coefficients. It is the value of `Q` for the Gauss valuation with `v(X) = γ`, and as a function of `γ` it is the tropical polynomial of `Q`.

## Main results

* `le_gaussVal_iff`: `m ≤ gaussVal γ Q` if and only if `m ≤ v(Q_i) + iγ` for each `i`.
* `gaussVal_add`, `gaussVal_sum` and `gaussVal_mul`: the Gauss value is an ultrametric value and `gaussVal γ (Q R) ≥ gaussVal γ Q + gaussVal γ R`.
* `gaussVal_mono`: the Gauss value increases with `γ`.
* `gaussVal_taylor`: if `γ ≤ v(d)`, then `gaussVal γ (Q(X + d)) = gaussVal γ Q`.
* `tropVal_eq_of_le`: for a polynomial `P` put `F_a(γ) = gaussVal γ (P(X + a))`. If `γ ≤ v(b - a)`, then `F_b(γ) = F_a(γ)`.

## References

* The handbook, Volume 9, Lemma 9.9.1.
* S. MacLane, The universality of formal power series fields, Bull. Amer. Math. Soc. 45 (1939).
* [Kap42] I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942).
-/

open Polynomial

namespace Singularity

namespace T5HahnAlgClosed

variable {K : Type*} [Field K]

/-! ### Values of sums -/

/-- The value of a sum, with a shift `c`. -/
theorem le_orderTop_add_add {m : WithTop ℝ} {c : WithTop ℝ} {x y : HahnSeries ℝ K}
    (hx : m ≤ x.orderTop + c) (hy : m ≤ y.orderTop + c) : m ≤ (x + y).orderTop + c := by
  refine le_trans ?_ (add_le_add HahnSeries.min_orderTop_le_orderTop_add (le_refl c))
  rw [← min_add_add_right]
  exact le_min hx hy

/-- The value of a finite sum, with a shift `c`. -/
theorem le_orderTop_sum_add {ι : Type*} {s : Finset ι} {f : ι → HahnSeries ℝ K} {m c : WithTop ℝ}
    (h : ∀ i ∈ s, m ≤ (f i).orderTop + c) : m ≤ (∑ i ∈ s, f i).orderTop + c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_orderTop_add_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The value of a finite sum. -/
theorem le_orderTop_sum {ι : Type*} {s : Finset ι} {f : ι → HahnSeries ℝ K} {m : WithTop ℝ}
    (h : ∀ i ∈ s, m ≤ (f i).orderTop) : m ≤ (∑ i ∈ s, f i).orderTop := by
  have := le_orderTop_sum_add (s := s) (f := f) (m := m) (c := 0) fun i hi => by
    simpa using h i hi
  simpa using this

/-! ### The Gauss value -/

/-- **The Gauss value.** For `γ ∈ ℝ` and `Q ∈ H[X]`, the minimum of `v(Q_i) + iγ` over the indices `i` of the nonzero coefficients of `Q`. It is `⊤` for `Q = 0`. -/
noncomputable def gaussVal (γ : ℝ) (Q : (HahnSeries ℝ K)[X]) : WithTop ℝ :=
  Q.support.inf fun i => (Q.coeff i).orderTop + ((i * γ : ℝ) : WithTop ℝ)

theorem le_gaussVal_iff {γ : ℝ} {Q : (HahnSeries ℝ K)[X]} {m : WithTop ℝ} :
    m ≤ gaussVal γ Q ↔ ∀ i : ℕ, m ≤ (Q.coeff i).orderTop + ((i * γ : ℝ) : WithTop ℝ) := by
  rw [gaussVal, Finset.le_inf_iff]
  refine ⟨fun h i => ?_, fun h i _ => h i⟩
  by_cases hi : i ∈ Q.support
  · exact h i hi
  · rw [Polynomial.notMem_support_iff.1 hi, HahnSeries.orderTop_zero, WithTop.top_add]
    exact le_top

theorem gaussVal_le (γ : ℝ) (Q : (HahnSeries ℝ K)[X]) (i : ℕ) :
    gaussVal γ Q ≤ (Q.coeff i).orderTop + ((i * γ : ℝ) : WithTop ℝ) :=
  le_gaussVal_iff.1 le_rfl i

/-- The Gauss value at the index `0`. -/
theorem gaussVal_le_coeff_zero (γ : ℝ) (Q : (HahnSeries ℝ K)[X]) :
    gaussVal γ Q ≤ (Q.coeff 0).orderTop := by
  simpa using gaussVal_le γ Q 0

theorem gaussVal_zero (γ : ℝ) : gaussVal γ (0 : (HahnSeries ℝ K)[X]) = ⊤ := by
  simp [gaussVal]

theorem gaussVal_add (γ : ℝ) (Q R : (HahnSeries ℝ K)[X]) :
    min (gaussVal γ Q) (gaussVal γ R) ≤ gaussVal γ (Q + R) := by
  rw [le_gaussVal_iff]
  intro i
  rw [coeff_add]
  exact le_orderTop_add_add ((min_le_left _ _).trans (gaussVal_le γ Q i))
    ((min_le_right _ _).trans (gaussVal_le γ R i))

theorem gaussVal_sum {ι : Type*} (γ : ℝ) {s : Finset ι} {f : ι → (HahnSeries ℝ K)[X]}
    {m : WithTop ℝ} (h : ∀ i ∈ s, m ≤ gaussVal γ (f i)) : m ≤ gaussVal γ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gaussVal_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) (gaussVal_add γ _ _)

theorem gaussVal_mul (γ : ℝ) (Q R : (HahnSeries ℝ K)[X]) :
    gaussVal γ Q + gaussVal γ R ≤ gaussVal γ (Q * R) := by
  rw [le_gaussVal_iff]
  intro i
  rw [coeff_mul]
  refine le_orderTop_sum_add fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [HahnSeries.orderTop_mul]
  have h1 := gaussVal_le γ Q x.1
  have h2 := gaussVal_le γ R x.2
  have hc : ((i * γ : ℝ) : WithTop ℝ) = ((x.1 * γ : ℝ) : WithTop ℝ) + ((x.2 * γ : ℝ) : WithTop ℝ) := by
    rw [← WithTop.coe_add, WithTop.coe_eq_coe, ← hx]
    push_cast
    ring
  rw [hc, add_add_add_comm]
  exact add_le_add h1 h2

theorem le_gaussVal_C (γ : ℝ) (c : HahnSeries ℝ K) : c.orderTop ≤ gaussVal γ (C c) := by
  rw [le_gaussVal_iff]
  intro i
  rcases i with _ | i
  · simp
  · simp

theorem le_gaussVal_X_add_C {γ : ℝ} {d : HahnSeries ℝ K} (hd : (γ : WithTop ℝ) ≤ d.orderTop) :
    (γ : WithTop ℝ) ≤ gaussVal γ (X + C d) := by
  rw [le_gaussVal_iff]
  intro i
  rcases i with _ | _ | i
  · simpa using hd
  · simp
  · simp [coeff_X]

theorem le_gaussVal_pow {γ : ℝ} {d : HahnSeries ℝ K} (hd : (γ : WithTop ℝ) ≤ d.orderTop) (k : ℕ) :
    ((k * γ : ℝ) : WithTop ℝ) ≤ gaussVal γ ((X + C d) ^ k) := by
  induction k with
  | zero =>
    have := le_gaussVal_C γ (1 : HahnSeries ℝ K)
    simpa using this
  | succ k ih =>
    rw [pow_succ]
    refine le_trans ?_ (gaussVal_mul γ _ _)
    have hc : (((k + 1 : ℕ) * γ : ℝ) : WithTop ℝ) = ((k * γ : ℝ) : WithTop ℝ) + (γ : WithTop ℝ) := by
      rw [← WithTop.coe_add, WithTop.coe_eq_coe]
      push_cast
      ring
    rw [hc]
    exact add_le_add ih (le_gaussVal_X_add_C hd)

/-- The Gauss value increases with `γ`. -/
theorem gaussVal_mono {γ γ' : ℝ} (h : γ ≤ γ') (Q : (HahnSeries ℝ K)[X]) :
    gaussVal γ Q ≤ gaussVal γ' Q := by
  rw [le_gaussVal_iff]
  intro i
  refine (gaussVal_le γ Q i).trans (add_le_add le_rfl ?_)
  exact WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg i))

/-- **The shift does not lower the Gauss value.** If `γ ≤ v(d)`, then `gaussVal γ Q ≤ gaussVal γ (Q(X + d))`. -/
theorem gaussVal_le_taylor {γ : ℝ} {d : HahnSeries ℝ K} (hd : (γ : WithTop ℝ) ≤ d.orderTop)
    (Q : (HahnSeries ℝ K)[X]) : gaussVal γ Q ≤ gaussVal γ (taylor d Q) := by
  rw [taylor_apply, comp_eq_sum_left, Polynomial.sum_def]
  refine gaussVal_sum γ fun k _ => ?_
  refine le_trans ?_ (gaussVal_mul γ _ _)
  exact (gaussVal_le γ Q k).trans (add_le_add (le_gaussVal_C γ _) (le_gaussVal_pow hd k))

/-- **The shift keeps the Gauss value.** If `γ ≤ v(d)`, then `gaussVal γ (Q(X + d)) = gaussVal γ Q`. -/
theorem gaussVal_taylor {γ : ℝ} {d : HahnSeries ℝ K} (hd : (γ : WithTop ℝ) ≤ d.orderTop)
    (Q : (HahnSeries ℝ K)[X]) : gaussVal γ (taylor d Q) = gaussVal γ Q := by
  refine le_antisymm ?_ (gaussVal_le_taylor hd Q)
  have hd' : (γ : WithTop ℝ) ≤ (-d).orderTop := by rwa [HahnSeries.orderTop_neg]
  have h := gaussVal_le_taylor hd' (taylor d Q)
  rwa [taylor_taylor, neg_add_cancel, taylor_zero'] at h

/-! ### The tropical polynomial at a point -/

/-- **The tropical polynomial of `P` at `a`.** `tropVal P a γ = gaussVal γ (P(X + a))`. The coefficients of `P(X + a)` are the Hasse derivatives of `P` at `a`, and the coefficient of index `0` is `P(a)`. -/
noncomputable def tropVal (P : (HahnSeries ℝ K)[X]) (a : HahnSeries ℝ K) (γ : ℝ) : WithTop ℝ :=
  gaussVal γ (taylor a P)

theorem tropVal_mono (P : (HahnSeries ℝ K)[X]) (a : HahnSeries ℝ K) {γ γ' : ℝ} (h : γ ≤ γ') :
    tropVal P a γ ≤ tropVal P a γ' :=
  gaussVal_mono h _

/-- **The tropical polynomial does not change near `a`.** If `γ ≤ v(b - a)`, then `F_b(γ) = F_a(γ)`. -/
theorem tropVal_eq_of_le (P : (HahnSeries ℝ K)[X]) {a b : HahnSeries ℝ K} {γ : ℝ}
    (h : (γ : WithTop ℝ) ≤ (b - a).orderTop) : tropVal P b γ = tropVal P a γ := by
  rw [tropVal, tropVal, ← gaussVal_taylor h (taylor a P), taylor_taylor, sub_add_cancel]

end T5HahnAlgClosed

end Singularity
