/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Singularity.Monomialization.Induction.GaussNorm

/-!
# Newton polygons and the zero count

Theorem 5.3.3 of Volume 10 of the handbook, for a field `K` with a valuation `v` to `ℝ≥0`, written multiplicatively as an absolute value, and a polynomial `P = ∑ P_j Y^j` over `K` that splits over `K`; every polynomial splits when `K` is algebraically closed, as `Ω` is. The valuation of `x ≠ 0` in the additive sense of the book is `-log |x|`.

## Main definitions

* `IsNewtonEdge v P s i i'`: Definition 5.3.1, the segment from abscissa `i` to abscissa `i'` is an edge of slope `s` of the Newton polygon of `P`.

## Main results

* `card_roots_filter_le`, `card_roots_filter_lt`: Theorem 5.3.3(b), `P` has `I_r(P)` roots in the closed disc `D(0, r)` and `i_r(P)` roots in the open disc `D^-(0, r)`, counted with multiplicity.
* `card_roots_filter_eq`: `P` has `I_r(P) - i_r(P)` roots of absolute value `r`.
* `isNewtonEdge_iff`: the edge of slope `s` of the Newton polygon runs from `i_r(P)` to `I_r(P)`, where `r = e^s`, and there is one exactly when `i_r(P) < I_r(P)`.
* `IsNewtonEdge.card_roots`, `exists_isNewtonEdge`: Theorem 5.3.3(c), an edge of slope `s` and horizontal length `ℓ` gives exactly `ℓ` roots of valuation `-s`, and every non-zero root is counted in this way.

Theorem 5.3.3(a) is `gaussNorm_mul`, `gaussIndex_mul` and `gaussIndexMin_mul`, and (d) is `valuation_eval_le_gaussNorm` and `valuation_eval_eq_gaussNorm`, in `GaussNorm.lean`. The multiplicity of the root `0` in (c) is the least `i` with `P_i ≠ 0`, which is Mathlib's `Polynomial.rootMultiplicity_zero_eq_natTrailingDegree`.

## Choices

The book defines the Newton polygon as the lower boundary of the convex hull of the points `(j, w_j)`, `w_j = -log |P_j|`, with `P_j ≠ 0`. Here an edge is given by its supporting line, as in the discussion after Definition 5.3.1: both ends lie on a line `w = w_i + s (x - i)`, every point lies on or above it, and the points on it have abscissa between `i` and `i'`. These are exactly the edges of the lower convex hull.

## The proof

The proof is the book's. Write `P = c ∏ (Y - τ_i)`. By (a) and Step 1, `I_r(P)` counts the `τ_i` with `|τ_i| ≤ r`, and `i_r(P)` those with `|τ_i| < r`; this is `gaussIndex_C_mul_prod` and `gaussIndexMin_C_mul_prod`. For `r = e^s`, `|P_j| r^j = e^{j s - w_j}`, so the indices `j` with `|P_j| r^j = ‖P‖_r` are those on the supporting line of slope `s`, which meets the point set between `i_r(P)` and `I_r(P)`.
-/

open Polynomial NNReal

namespace Singularity.Monomialization

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0)

/-- Definition 5.3.1, an edge of the Newton polygon: the segment from abscissa `i` to abscissa `i' > i` is an edge of slope `s` of the lower boundary of the convex hull of the points `(j, w_j)`, `w_j = -log |P_j|`, with `P_j ≠ 0`. It is given by its supporting line: `P_i` and `P_i'` are non-zero, `(i', w_i')` lies on the line `w = w_i + s (x - i)`, every point lies on or above this line, and the points on it have abscissa between `i` and `i'`. -/
def IsNewtonEdge (P : K[X]) (s : ℝ) (i i' : ℕ) : Prop :=
  i < i' ∧ P.coeff i ≠ 0 ∧ P.coeff i' ≠ 0 ∧
    -Real.log (v (P.coeff i')) = -Real.log (v (P.coeff i)) + s * ((i' : ℝ) - i) ∧
    ∀ j, P.coeff j ≠ 0 → -Real.log (v (P.coeff i)) + s * ((j : ℝ) - i) ≤ -Real.log (v (P.coeff j)) ∧
      (-Real.log (v (P.coeff j)) = -Real.log (v (P.coeff i)) + s * ((j : ℝ) - i) → i ≤ j ∧ j ≤ i')

variable {v}

/-- Theorem 5.3.3(b), closed discs: a non-zero polynomial `P` that splits over `K` has exactly `I_r(P)` roots in the closed disc `D(0, r)`, counted with multiplicity. -/
theorem card_roots_filter_le {P : K[X]} (hP : P ≠ 0) (hs : Splits P) {r : ℝ≥0} (hr : 0 < r) :
    Multiset.card (P.roots.filter fun τ => v τ ≤ r) = gaussIndex v r P := by
  conv_rhs => rw [hs.eq_prod_roots]
  rw [gaussIndex_C_mul_prod hr (leadingCoeff_ne_zero.2 hP)]

/-- Theorem 5.3.3(b), open discs: a non-zero polynomial `P` that splits over `K` has exactly `i_r(P)` roots in the open disc `D^-(0, r)`, counted with multiplicity. -/
theorem card_roots_filter_lt {P : K[X]} (hP : P ≠ 0) (hs : Splits P) {r : ℝ≥0} (hr : 0 < r) :
    Multiset.card (P.roots.filter fun τ => v τ < r) = gaussIndexMin v r P := by
  conv_rhs => rw [hs.eq_prod_roots]
  rw [gaussIndexMin_C_mul_prod hr (leadingCoeff_ne_zero.2 hP)]

/-- Step 5 of the proof of Theorem 5.3.3: a non-zero polynomial `P` that splits over `K` has exactly `I_r(P) - i_r(P)` roots of absolute value `r`, counted with multiplicity. -/
theorem card_roots_filter_eq {P : K[X]} (hP : P ≠ 0) (hs : Splits P) {r : ℝ≥0} (hr : 0 < r) :
    Multiset.card (P.roots.filter fun τ => v τ = r) = gaussIndex v r P - gaussIndexMin v r P := by
  rw [← card_roots_filter_le hP hs hr, ← card_roots_filter_lt hP hs hr]
  have h := congrArg Multiset.card
    (Multiset.filter_add_not (fun τ => v τ < r) (P.roots.filter fun τ => v τ ≤ r))
  rw [Multiset.card_add, Multiset.filter_filter, Multiset.filter_filter] at h
  have h1 : (P.roots.filter fun τ => v τ < r ∧ v τ ≤ r) = P.roots.filter fun τ => v τ < r :=
    Multiset.filter_congr fun τ _ => ⟨fun h => h.1, fun h => ⟨h, h.le⟩⟩
  have h2 : (P.roots.filter fun τ => ¬ v τ < r ∧ v τ ≤ r) = P.roots.filter fun τ => v τ = r :=
    Multiset.filter_congr fun τ _ => ⟨fun h => le_antisymm h.2 (not_lt.1 h.1),
      fun h => ⟨h.not_lt, h.le⟩⟩
  rw [h1, h2] at h
  omega

/-- For `r = e^s` and `P_j ≠ 0`, the term `|P_j| r^j` is `e^{j s - w_j}`, where `w_j = -log |P_j|`. -/
private theorem coe_term (P : K[X]) (s : ℝ) {j : ℕ} (hj : P.coeff j ≠ 0) :
    ((v (P.coeff j) * (Real.exp s).toNNReal ^ j : ℝ≥0) : ℝ) =
      Real.exp (j * s - -Real.log (v (P.coeff j))) := by
  have hpos : 0 < (v (P.coeff j) : ℝ) := NNReal.coe_pos.2 (zero_lt_iff.2 ((map_ne_zero v).2 hj))
  rw [NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal _ (Real.exp_pos s).le, sub_neg_eq_add,
    Real.exp_add, Real.exp_log hpos, ← Real.exp_nat_mul, mul_comm]

/-- For `r = e^s`, comparing two terms `|P_j| r^j` and `|P_i| r^i` is comparing `(j, w_j)` with the line of slope `s` through `(i, w_i)`. -/
private theorem term_le_iff (P : K[X]) (s : ℝ) {i j : ℕ} (hi : P.coeff i ≠ 0)
    (hj : P.coeff j ≠ 0) :
    v (P.coeff j) * (Real.exp s).toNNReal ^ j ≤ v (P.coeff i) * (Real.exp s).toNNReal ^ i ↔
      -Real.log (v (P.coeff i)) + s * ((j : ℝ) - i) ≤ -Real.log (v (P.coeff j)) := by
  rw [← NNReal.coe_le_coe, coe_term P s hi, coe_term P s hj, Real.exp_le_exp]
  constructor <;> intro h <;> linarith

/-- For `r = e^s`, two terms `|P_j| r^j` and `|P_i| r^i` are equal exactly when `(j, w_j)` lies on the line of slope `s` through `(i, w_i)`. -/
private theorem term_eq_iff (P : K[X]) (s : ℝ) {i j : ℕ} (hi : P.coeff i ≠ 0)
    (hj : P.coeff j ≠ 0) :
    v (P.coeff j) * (Real.exp s).toNNReal ^ j = v (P.coeff i) * (Real.exp s).toNNReal ^ i ↔
      -Real.log (v (P.coeff j)) = -Real.log (v (P.coeff i)) + s * ((j : ℝ) - i) := by
  rw [← NNReal.coe_inj, coe_term P s hi, coe_term P s hj, Real.exp_eq_exp]
  constructor <;> intro h <;> linarith

/-- A term `|P_j| r^j` that reaches `‖P‖_r > 0` has `P_j ≠ 0`. -/
private theorem coeff_ne_zero_of_eq {P : K[X]} (hP : P ≠ 0) {r : ℝ≥0} (hr : 0 < r) {j : ℕ}
    (h : v (P.coeff j) * r ^ j = gaussNorm v r P) : P.coeff j ≠ 0 := by
  intro h0
  rw [h0, map_zero, zero_mul] at h
  exact (gaussNorm_pos hr hP).ne h

/-- The discussion after Definition 5.3.1: for `r = e^s`, the Newton polygon of a non-zero `P` has an edge of slope `s` from abscissa `i` to abscissa `i'` exactly when `i = i_r(P) < I_r(P) = i'`. -/
theorem isNewtonEdge_iff {P : K[X]} (hP : P ≠ 0) {s : ℝ} {i i' : ℕ} :
    IsNewtonEdge v P s i i' ↔ gaussIndexMin v (Real.exp s).toNNReal P = i ∧
      gaussIndex v (Real.exp s).toNNReal P = i' ∧ i < i' := by
  set r := (Real.exp s).toNNReal
  have hr : 0 < r := Real.toNNReal_pos.2 (Real.exp_pos s)
  constructor
  · rintro ⟨hii', hi, hi', hline, hall⟩
    have hle : ∀ j, v (P.coeff j) * r ^ j ≤ v (P.coeff i) * r ^ i := fun j => by
      by_cases hj : P.coeff j = 0
      · rw [hj, map_zero, zero_mul]
        exact zero_le
      · exact (term_le_iff P s hi hj).2 (hall j hj).1
    have hnorm : gaussNorm v r P = v (P.coeff i) * r ^ i := gaussNorm_eq_of hle rfl
    have hon : ∀ j, v (P.coeff j) * r ^ j = gaussNorm v r P → i ≤ j ∧ j ≤ i' := fun j hj =>
      (hall j (coeff_ne_zero_of_eq hP hr hj)).2
        ((term_eq_iff P s hi (coeff_ne_zero_of_eq hP hr hj)).1 (hj.trans hnorm))
    refine ⟨gaussIndexMin_eq_of hnorm.symm fun j hj => (le_gaussNorm P j).lt_of_ne fun h => ?_,
      gaussIndex_eq_of hr hP ?_ fun j hj => (le_gaussNorm P j).lt_of_ne fun h => ?_, hii'⟩
    · have := (hon j h).1
      omega
    · rw [hnorm]
      exact (term_eq_iff P s hi hi').2 hline
    · have := (hon j h).2
      omega
  · rintro ⟨rfl, rfl, hii'⟩
    have hmin := gaussIndexMin_spec (v := v) (r := r) P
    have hmax := gaussIndex_spec (v := v) hr hP
    have hi := coeff_ne_zero_of_eq hP hr hmin.1
    have hi' := coeff_ne_zero_of_eq hP hr hmax.1
    refine ⟨hii', hi, hi', (term_eq_iff P s hi hi').1 (hmax.1.trans hmin.1.symm),
      fun j hj => ⟨(term_le_iff P s hi hj).1 ((le_gaussNorm P j).trans hmin.1.ge), fun h => ?_⟩⟩
    have heq := ((term_eq_iff P s hi hj).2 h).trans hmin.1
    constructor
    · by_contra hlt
      exact (hmin.2 j (not_le.1 hlt)).ne heq
    · by_contra hlt
      exact (hmax.2 j (not_le.1 hlt)).ne heq

/-- **Theorem 5.3.3(c)**: if the Newton polygon of a polynomial `P` that splits over `K` has an edge of slope `s` from abscissa `i` to abscissa `i'`, then `P` has exactly `i' - i` roots of valuation `-s`, that is, of absolute value `e^s`, counted with multiplicity. -/
theorem IsNewtonEdge.card_roots {P : K[X]} {s : ℝ} {i i' : ℕ} (h : IsNewtonEdge v P s i i')
    (hs : Splits P) :
    Multiset.card (P.roots.filter fun τ => (v τ : ℝ) = Real.exp s) = i' - i := by
  have hP : P ≠ 0 := fun h0 => h.2.1 (by rw [h0, coeff_zero])
  obtain ⟨hmin, hmax, -⟩ := (isNewtonEdge_iff hP).1 h
  have hr : 0 < (Real.exp s).toNNReal := Real.toNNReal_pos.2 (Real.exp_pos s)
  rw [← hmin, ← hmax, ← card_roots_filter_eq hP hs hr]
  congr 1
  refine Multiset.filter_congr fun τ _ => ?_
  rw [← NNReal.coe_inj, Real.coe_toNNReal _ (Real.exp_pos s).le]

/-- **Theorem 5.3.3(c)**, every non-zero root is counted: if `τ ≠ 0` is a root of a polynomial `P` that splits over `K`, then the Newton polygon of `P` has an edge of slope `log |τ|`, so that `τ` has valuation minus the slope. -/
theorem exists_isNewtonEdge {P : K[X]} (hs : Splits P) {τ : K} (hτ : τ ∈ P.roots)
    (h0 : τ ≠ 0) : ∃ i i', IsNewtonEdge v P (Real.log (v τ)) i i' := by
  have hP : P ≠ 0 := ne_zero_of_mem_roots hτ
  have hpos : 0 < (v τ : ℝ) := NNReal.coe_pos.2 (zero_lt_iff.2 ((map_ne_zero v).2 h0))
  have hr : (Real.exp (Real.log (v τ))).toNNReal = v τ := by
    rw [Real.exp_log hpos, Real.toNNReal_coe]
  refine ⟨_, _, (isNewtonEdge_iff hP).2 ⟨rfl, rfl, ?_⟩⟩
  rw [hr]
  have hcard := card_roots_filter_eq (v := v) hP hs (zero_lt_iff.2 ((map_ne_zero v).2 h0))
  have hmem : τ ∈ P.roots.filter fun σ => v σ = v τ := Multiset.mem_filter.2 ⟨hτ, rfl⟩
  have := Multiset.card_pos_iff_exists_mem.2 ⟨τ, hmem⟩
  omega

end Singularity.Monomialization
