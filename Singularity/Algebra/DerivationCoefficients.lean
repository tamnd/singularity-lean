/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.DerivationGradings

/-!
# The coefficients of a linear combination of derivations

Let `k` be a commutative ring and let `K` be a field that is a `k`-algebra. Let `D_i`, `i ∈ ι`, be a finite family of `k`-derivations of `K`, and let `y_l, u_l ∈ K` with `D_i (y_l) = u_l` if `i = l`, `D_i (y_l) = 0` if `i ≠ l`, and `u_l ≠ 0`. So the matrix of the values `D_i (y_l)` is diagonal with entries that are not zero.

Such a family is a basis of its span over `K` in a strong sense. A linear combination `E = Σ_l c_l D_l` is known by its values on the elements `y_j`, because `c_j u_j = E (y_j)`. The map `E` can be any map `K → K` that has this form. It does not have to be a derivation.

In the log case `u = y` we have `D_i (y_l) = y_l` if `i = l` and `0` if not. If the span of the `D_l` contains `D_i ^ p` for one `p ≥ 1`, then `D_i ^ p = D_i`. If the span contains the bracket `D_i D_j - D_j D_i`, then `D_i` and `D_j` commute. In characteristic `p` the `p`-th power of a derivation is a derivation, and the derivations of a field of characteristic `p` that are `0` on one element `s` are closed under `p`-th powers and brackets. So if the `D_l` span this space, then they satisfy `D_i ^ p = D_i` and commute. The handbook (Volume 9, Chapter 6) uses this in the study of the step by a `p`-th root. The geometric use is not in Lean.

## Main results

* `Singularity.coeff_eq_of_sum`: if `E a = Σ_l c_l D_l a` for each `a`, then `c_j u_j = E (y_j)`.
* `Singularity.coeff_eq_div_of_sum`: if also `u_j ≠ 0`, then `c_j = E (y_j) / u_j`.
* `Singularity.eq_zero_of_sum_of_apply_eq_zero`: if `E a = Σ_l c_l D_l a` for each `a` and `E (y_j) = 0` for each `j`, then `E = 0`.
* `Singularity.eq_of_sum_of_apply_eq`: two linear combinations of the `D_l` that agree on each `y_j` are equal.
* `Singularity.iterate_apply_log`: in the log case, `D_i ^ n (y_l) = D_i (y_l)` for `n ≥ 1`.
* `Singularity.pow_eq_self_of_sum`: in the log case, if `D_i ^ p` is a linear combination of the `D_l` and `p ≥ 1`, then `D_i ^ p = D_i`.
* `Singularity.commute_of_sum`: in the log case, if `D_i D_j - D_j D_i` is a linear combination of the `D_l`, then `D_i D_j = D_j D_i`.
* `Singularity.pow_eq_zero_of_sum`: let `D_0` be one more derivation and `t ∈ K` with `D_0 t = 1`, `D_0 (y_l) = 0` and `D_i t = 0`. If `D_0 ^ p = c_0 D_0 + Σ_l c_l D_l` and `p ≥ 2`, then `D_0 ^ p = 0`.

## The proof

Apply `E = Σ_l c_l D_l` to `y_j`. All terms with `l ≠ j` are `0`, so `E (y_j) = c_j u_j`. If `E (y_j) = 0`, then `c_j = 0` because `u_j ≠ 0`, and so `E = 0`. Two linear combinations that agree on the `y_j` have the same coefficients, so they are equal.

In the log case, `D_i (y_l)` is `y_l` or `0`, and `D_i` maps both values to the same value again. So `D_i ^ n (y_l) = D_i (y_l)` for `n ≥ 1`, by induction on `n`. Thus `D_i ^ p` and `D_i = Σ_l δ_il D_l` agree on the `y_j`, and they are equal. For the bracket, `D_i (D_j (y_m))` is `y_m` if `i = j = m` and `0` if not. This value is symmetric in `i` and `j`, so the bracket is `0` on each `y_m`, and the bracket is `0`.

For the last statement, `D_0 ^ p (t) = D_0 ^ (p - 1) (1) = 0` because `p ≥ 2`, and `D_0 ^ p (y_l) = 0`. The value at `t` gives `c_0 = 0`. Then `D_0 ^ p` is a linear combination of the `D_l` that is `0` on each `y_j`, so it is `0`.

## The choices

The map `E` is any map `K → K`, so the statements apply to `D_i ^ p` and to the bracket without a proof that these maps are derivations. The `p`-th power is `(D i).toLinearMap ^ p`, as in `Singularity/Algebra/DerivationGradings.lean`. The statements on `D_i ^ p` hold for each natural number `p ≥ 1` and need no hypothesis on the characteristic. In the use, `p` is a prime and `K` has characteristic `p`, so that `D_i ^ p` is a derivation. The bracket is written as the map `a ↦ D_i (D_j a) - D_j (D_i a)`.

## What is not proved

* The file does not prove that the derivations that are `0` on one element `s` are closed under `p`-th powers and brackets in characteristic `p`. It does not prove that the `D_l` span this space. The hypotheses of the statements are these facts for the given maps.
* The step by a `p`-th root of the handbook and the geometric use are not in Lean.

## References

* Volume 9, Chapter 6 of the handbook (the step by a `p`-th root).
* `Singularity/Algebra/DerivationGradings.lean` (the iterates of a derivation as powers of a linear map).
-/

namespace Singularity

variable {k K ι : Type*} [CommRing k] [Field K] [Algebra k K] [Fintype ι] [DecidableEq ι]
variable (D : ι → Derivation k K K) {y u : ι → K}

/-- **The coefficients are known.** Let `D_i (y_l) = u_l` if `i = l` and `0` if not. If `E a = Σ_l c_l D_l a` for each `a`, then `c_j u_j = E (y_j)`. -/
theorem coeff_eq_of_sum (hy : ∀ i l, D i (y l) = if i = l then u l else 0) {E : K → K}
    {c : ι → K} (hE : ∀ a, E a = ∑ l, c l * D l a) (j : ι) : c j * u j = E (y j) := by
  rw [hE, Fintype.sum_eq_single j]
  · rw [hy, if_pos rfl]
  · intro l hl
    rw [hy, if_neg hl, mul_zero]

/-- **The coefficients as quotients.** Let `D_i (y_l) = u_l` if `i = l` and `0` if not, and let `u_l ≠ 0`. If `E a = Σ_l c_l D_l a` for each `a`, then `c_j = E (y_j) / u_j`. -/
theorem coeff_eq_div_of_sum (hy : ∀ i l, D i (y l) = if i = l then u l else 0)
    (hu : ∀ l, u l ≠ 0) {E : K → K} {c : ι → K} (hE : ∀ a, E a = ∑ l, c l * D l a) (j : ι) :
    c j = E (y j) / u j :=
  eq_div_of_mul_eq (hu j) (coeff_eq_of_sum D hy hE j)

/-- **A combination that is zero on the elements is zero.** Let `D_i (y_l) = u_l` if `i = l` and `0` if not, and let `u_l ≠ 0`. If `E a = Σ_l c_l D_l a` for each `a` and `E (y_j) = 0` for each `j`, then `E a = 0` for each `a`. -/
theorem eq_zero_of_sum_of_apply_eq_zero (hy : ∀ i l, D i (y l) = if i = l then u l else 0)
    (hu : ∀ l, u l ≠ 0) {E : K → K} {c : ι → K} (hE : ∀ a, E a = ∑ l, c l * D l a)
    (h0 : ∀ j, E (y j) = 0) (a : K) : E a = 0 := by
  have hc : ∀ l, c l = 0 := by
    intro l
    have h := coeff_eq_of_sum D hy hE l
    rw [h0 l] at h
    exact (mul_eq_zero.mp h).resolve_right (hu l)
  rw [hE]
  exact Finset.sum_eq_zero fun l _ => by rw [hc l, zero_mul]

/-- **Two combinations that agree on the elements are equal.** Let `D_i (y_l) = u_l` if `i = l` and `0` if not, and let `u_l ≠ 0`. If `E a = Σ_l c_l D_l a` and `E' a = Σ_l c'_l D_l a` for each `a`, and `E (y_j) = E' (y_j)` for each `j`, then `E a = E' a` for each `a`. -/
theorem eq_of_sum_of_apply_eq (hy : ∀ i l, D i (y l) = if i = l then u l else 0)
    (hu : ∀ l, u l ≠ 0) {E E' : K → K} {c c' : ι → K} (hE : ∀ a, E a = ∑ l, c l * D l a)
    (hE' : ∀ a, E' a = ∑ l, c' l * D l a) (h : ∀ j, E (y j) = E' (y j)) (a : K) :
    E a = E' a := by
  have hc : ∀ l, c l = c' l := by
    intro l
    refine mul_right_cancel₀ (hu l) ?_
    rw [coeff_eq_of_sum D hy hE l, coeff_eq_of_sum D hy hE' l, h l]
  rw [hE, hE']
  exact Finset.sum_congr rfl fun l _ => by rw [hc l]

/-- **The iterates of a log derivation on the elements.** Let `D_i (y_l) = y_l` if `i = l` and `0` if not. Then `D_i ^ n (y_l) = y_l` if `i = l` and `0` if not, for each `n ≥ 1`. -/
theorem iterate_apply_log (hy : ∀ i l, D i (y l) = if i = l then y l else 0) (i l : ι) {n : ℕ}
    (hn : 1 ≤ n) : ((D i).toLinearMap ^ n) (y l) = if i = l then y l else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m with
  | zero =>
    rw [zero_add, pow_one]
    exact hy i l
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    split_ifs with h
    · rw [← h]
      exact (hy i i).trans (if_pos rfl)
    · exact map_zero _

/-- **A power in the span is the derivation.** Let `D_i (y_l) = y_l` if `i = l` and `0` if not, with `y_l ≠ 0`. Let `p ≥ 1`. If `D_i ^ p a = Σ_l c_l D_l a` for each `a`, then `D_i ^ p a = D_i a` for each `a`. No hypothesis on the characteristic is needed. -/
theorem pow_eq_self_of_sum (hy : ∀ i l, D i (y l) = if i = l then y l else 0)
    (hy0 : ∀ l, y l ≠ 0) {p : ℕ} (hp : 1 ≤ p) (i : ι) {c : ι → K}
    (hc : ∀ a, ((D i).toLinearMap ^ p) a = ∑ l, c l * D l a) (a : K) :
    ((D i).toLinearMap ^ p) a = D i a := by
  have hD : ∀ a, D i a = ∑ l, (if i = l then (1 : K) else 0) * D l a := by
    intro a
    rw [Fintype.sum_eq_single i]
    · rw [if_pos rfl, one_mul]
    · intro l hl
      rw [if_neg (Ne.symm hl), zero_mul]
  have hag : ∀ j, ((D i).toLinearMap ^ p) (y j) = D i (y j) := by
    intro j
    rw [iterate_apply_log D hy i j hp, hy]
  exact eq_of_sum_of_apply_eq D hy hy0 (E := fun a => ((D i).toLinearMap ^ p) a)
    (E' := fun a => D i a) hc hD hag a

/-- **A bracket in the span is zero.** Let `D_i (y_l) = y_l` if `i = l` and `0` if not, with `y_l ≠ 0`. If `D_i (D_j a) - D_j (D_i a) = Σ_l c_l D_l a` for each `a`, then `D_i (D_j a) = D_j (D_i a)` for each `a`. -/
theorem commute_of_sum (hy : ∀ i l, D i (y l) = if i = l then y l else 0)
    (hy0 : ∀ l, y l ≠ 0) (i j : ι) {c : ι → K}
    (hc : ∀ a, D i (D j a) - D j (D i a) = ∑ l, c l * D l a) (a : K) :
    D i (D j a) = D j (D i a) := by
  have h0 : ∀ m, D i (D j (y m)) - D j (D i (y m)) = 0 := by
    intro m
    by_cases h1 : j = m <;> by_cases h2 : i = m <;> simp [hy, h1, h2]
  have h : D i (D j a) - D j (D i a) = 0 :=
    eq_zero_of_sum_of_apply_eq_zero D hy hy0 (E := fun a => D i (D j a) - D j (D i a)) hc h0 a
  exact sub_eq_zero.mp h

/-- **A power with one more derivation.** Let `D_i (y_l) = u_l` if `i = l` and `0` if not, with `u_l ≠ 0`. Let `D_0` be a derivation and `t ∈ K` with `D_0 t = 1`, `D_0 (y_l) = 0` and `D_i t = 0`. Let `p ≥ 2`. If `D_0 ^ p a = c_0 D_0 a + Σ_l c_l D_l a` for each `a`, then `D_0 ^ p a = 0` for each `a`. -/
theorem pow_eq_zero_of_sum (hy : ∀ i l, D i (y l) = if i = l then u l else 0)
    (hu : ∀ l, u l ≠ 0) (D₀ : Derivation k K K) {t : K} (ht : D₀ t = 1)
    (h0y : ∀ l, D₀ (y l) = 0) (hDt : ∀ i, D i t = 0) {p : ℕ} (hp : 2 ≤ p) {c₀ : K}
    {c : ι → K} (hc : ∀ a, (D₀.toLinearMap ^ p) a = c₀ * D₀ a + ∑ l, c l * D l a) (a : K) :
    (D₀.toLinearMap ^ p) a = 0 := by
  have hpt : (D₀.toLinearMap ^ p) t = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 + 1 := ⟨p - 2, by omega⟩
    have h1 : D₀.toLinearMap t = 1 := ht
    have h2 : D₀.toLinearMap (1 : K) = 0 := D₀.map_one_eq_zero
    rw [pow_succ, Module.End.mul_apply, h1, pow_succ, Module.End.mul_apply, h2, map_zero]
  have hpy : ∀ l, (D₀.toLinearMap ^ p) (y l) = 0 := by
    intro l
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    have h1 : D₀.toLinearMap (y l) = 0 := h0y l
    rw [pow_succ, Module.End.mul_apply, h1, map_zero]
  have hc0 : c₀ = 0 := by
    have h := (hc t).symm
    simpa only [hpt, ht, hDt, mul_zero, mul_one, Finset.sum_const_zero, add_zero] using h
  have hE : ∀ a, (D₀.toLinearMap ^ p) a = ∑ l, c l * D l a := by
    intro a
    rw [hc a, hc0, zero_mul, zero_add]
  exact eq_zero_of_sum_of_apply_eq_zero D hy hu (E := fun a => (D₀.toLinearMap ^ p) a) hE hpy a

end Singularity
