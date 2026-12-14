/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Additive
import Singularity.Flows.AdditiveSeries
import Singularity.Monomialization.Induction.GaussNorm
import Singularity.Valuation.HahnAlgClosed.Basic

/-!
# Additive polynomials on discs

Theorem 5.4.4 of Volume 10 of the handbook. Let `κ` be algebraically closed of characteristic `p`, let `Ω̂ = κ((t^ℝ))` with the absolute value `|f| = exp(-ord f)` (`Singularity.Charts.absVal`), and let `A = ∑_i a_i T^{p^i}` be a separable `p`-polynomial over `Ω̂`, so `a_0 ≠ 0` (`Singularity.IsPPolynomial.separable_iff`). Here `a_i` is the coefficient of `T^{p^i}`, and `ρ_A(r) = max_i |a_i| r^{p^i}` is the radius function of Definition 5.4.3 (`Singularity.AdditiveSeries.radius`). Let `r > 0`.

* (a) `A(D(0, r)) = D(0, ρ_A(r))`, and the same holds for the open discs.
* (b) If `p^N` is the largest `p^i` with `|a_i| r^{p^i} = ρ_A(r)`, then `ker A ∩ D(0, r)` has `p^N` elements, and for `|c| ≤ ρ_A(r)` the solutions of `A(z) = c` in `D(0, r)` form a coset of it.
* (c) If `|a_0| r > |a_i| r^{p^i}` for all `i ≥ 1`, then `|A(z) - A(w)| = |a_0| |z - w|` on `D(0, r)`, and `A` is a bijection from `D(0, r)` onto `D(0, |a_0| r)`.

## Main results

* `Singularity.AdditiveSeries.ConvergesOn.image_closedDisc_eq`, `Singularity.AdditiveSeries.ConvergesOn.image_openDisc_eq` and `Singularity.AdditiveSeries.setOf_eq_image_add`: the images of discs and the fibres of a map such as `A`, shared with the additive power series of Theorem 5.4.5 (`Singularity/Flows/AdditiveSeriesDiscs.lean`).
* `Singularity.IsPPolynomial.gaussNorm_eq_radius`: the radius function of `A` is its Gauss norm.
* `Singularity.IsPPolynomial.image_closedDisc` and `Singularity.IsPPolynomial.image_openDisc`: Theorem 5.4.4(a).
* `Singularity.IsPPolynomial.ncard_zeros` and `Singularity.IsPPolynomial.exists_eq_image_add`: Theorem 5.4.4(b).
* `Singularity.IsPPolynomial.absVal_eval_sub_eval` and `Singularity.IsPPolynomial.bijOn_closedDisc`: Theorem 5.4.4(c).

## The proof

The proof is the book's, through the Gauss norm `‖P‖_r = max_j |P_j| r^j` of Proposition 14.1.4 (H10) (`Singularity.Monomialization.gaussNorm`). For a `p`-polynomial `‖A‖_r = ρ_A(r)`. The field `Ω̂` is algebraically closed (`Singularity.T5HahnAlgClosed.instIsAlgClosedHahnSeries`), so `A - c = λ ∏_τ (T - τ)`, and by (H10) the index `ι_r(A - c)`, the largest `j` with `|(A - c)_j| r^j = ‖A - c‖_r`, is the number of roots `τ` in `D(0, r)` (`Singularity.Monomialization.gaussIndex_C_mul_prod`). If `|c| ≤ ρ_A(r)`, then `A - c` has the same Gauss norm and index as `A`, and this index is at least `1` since `A(0) = 0`. So `A(z) = c` has a solution in `D(0, r)`, and the ultrametric inequality gives the other inclusion of (a). The open discs follow from the closed ones, since `ρ_A` is continuous and strictly increasing. For (b) the index of `A` is `p^N`, and the roots of `A` are simple since `A` is separable. For (c) the term `a_0 z` dominates the other terms of `A(z)`.
-/

open Polynomial NNReal Singularity.Charts Singularity.Monomialization Singularity.AdditiveSeries

namespace Singularity

variable {κ : Type*} [Field κ] {p : ℕ} [hp : Fact p.Prime]

namespace AdditiveSeries

variable {a : ℕ → HahnSeries ℝ κ} {r : ℝ≥0} {f : HahnSeries ℝ κ → HahnSeries ℝ κ}

omit hp in
/-- The image of a closed disc from the two inclusions. Let `S` converge on `D(0, r)`. If `|f(z)| ≤ ρ_S(|z|)` on `D(0, r)` and every `c` with `|c| ≤ ρ_S(r)` is a value of `f` on `D(0, r)`, then `f(D(0, r)) = D(0, ρ_S(r))`. -/
theorem ConvergesOn.image_closedDisc_eq (h : ConvergesOn p a r)
    (hf : ∀ z, absVal z ≤ r → absVal (f z) ≤ radius p a (absVal z))
    (hsurj : ∀ c, absVal c ≤ radius p a r → ∃ z, absVal z ≤ r ∧ f z = c) :
    f '' {z | absVal z ≤ r} = {c | absVal c ≤ radius p a r} := by
  ext c
  refine ⟨?_, fun hc => hsurj c hc⟩
  rintro ⟨z, hz, rfl⟩
  exact (hf z hz).trans (h.radius_mono hz le_rfl)

/-- The image of an open disc from the closed ones. Let `S` converge on `D(0, r)` with `a_0 ≠ 0` and `r > 0`. If `|f(z)| ≤ ρ_S(|z|)` on `D(0, r)` and every `c` with `|c| ≤ ρ_S(s)` is a value of `f` on `D(0, s)` for `0 < s ≤ r`, then `f(D^-(0, r)) = D^-(0, ρ_S(r))`. Since `ρ_S` is continuous and strictly increasing, a value `|c| < ρ_S(r)` is at most `ρ_S(s)` for some `s < r`. -/
theorem ConvergesOn.image_openDisc_eq (h : ConvergesOn p a r) (ha : a 0 ≠ 0) (hr : 0 < r)
    (hf : ∀ z, absVal z ≤ r → absVal (f z) ≤ radius p a (absVal z))
    (hsurj : ∀ s, 0 < s → s ≤ r → ∀ c, absVal c ≤ radius p a s → ∃ z, absVal z ≤ s ∧ f z = c) :
    f '' {z | absVal z < r} = {c | absVal c < radius p a r} := by
  ext c
  refine ⟨?_, fun hc => ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact (hf z hz.le).trans_lt (h.radius_lt ha hz le_rfl)
  · obtain ⟨s, hs0, hsr, hcs⟩ := h.exists_lt_radius ha hr hc
    obtain ⟨z, hz, hzc⟩ := hsurj s hs0 hsr.le c hcs.le
    exact ⟨z, hz.trans_lt hsr, hzc⟩

omit hp in
/-- The fibres of an additive map on a disc are cosets. If `f` is additive on `D(0, r)` and `f(z₀) = c` with `z₀ ∈ D(0, r)`, then the solutions of `f(z) = c` in `D(0, r)` form the coset `z₀ + (ker f ∩ D(0, r))`. -/
theorem setOf_eq_image_add
    (hadd : ∀ z w, absVal z ≤ r → absVal w ≤ r → f (z + w) = f z + f w)
    {z₀ c : HahnSeries ℝ κ} (hz₀ : absVal z₀ ≤ r) (hc : f z₀ = c) :
    {z | f z = c ∧ absVal z ≤ r} = (z₀ + ·) '' {z | f z = 0 ∧ absVal z ≤ r} := by
  ext z
  refine ⟨fun ⟨hz, hzr⟩ => ?_, ?_⟩
  · have hw : absVal (z - z₀) ≤ r := (Valuation.map_sub _ _ _).trans (max_le hzr hz₀)
    have he := hadd z₀ (z - z₀) hz₀ hw
    rw [add_sub_cancel, hz, hc] at he
    exact ⟨z - z₀, ⟨by linear_combination -he, hw⟩, add_sub_cancel z₀ z⟩
  · rintro ⟨w, ⟨hw, hwr⟩, rfl⟩
    exact ⟨by rw [hadd z₀ w hz₀ hwr, hc, hw, add_zero],
      (Valuation.map_add _ _ _).trans (max_le hz₀ hwr)⟩

end AdditiveSeries

variable {A : (HahnSeries ℝ κ)[X]}

/-- For a `p`-polynomial `A = ∑_i a_i T^{p^i}` the radius function `ρ_A(r) = max_i |a_i| r^{p^i}` of Definition 5.4.3 is the Gauss norm `‖A‖_r = max_j |A_j| r^j`. -/
theorem IsPPolynomial.gaussNorm_eq_radius (hA : IsPPolynomial p A) (r : ℝ≥0) :
    gaussNorm absVal r A = radius p (fun i => A.coeff (p ^ i)) r :=
  le_antisymm (Finset.sup_le fun j hj => by
      obtain ⟨i, rfl⟩ := hA j (mem_support_iff.1 hj)
      exact (convergesOn_coeff_pow A r).le_radius i)
    (ciSup_le fun i => le_gaussNorm A (p ^ i))

/-- **Theorem 5.4.4(a)**, the main step. Let `A` be a nonzero `p`-polynomial, `r > 0` and `|c| ≤ ‖A‖_r`. Then `A(z) = c` for some `z ∈ D(0, r)`. The polynomial `A - c` has the same Gauss norm and the same index `ι_r` as `A`, which is at least `1` since `A(0) = 0`, and `ι_r(A - c)` counts the roots of `A - c` in `D(0, r)`. -/
theorem IsPPolynomial.exists_eval_eq [IsAlgClosed κ] (hA : IsPPolynomial p A) (hA0 : A ≠ 0)
    {r : ℝ≥0} (hr : 0 < r) {c : HahnSeries ℝ κ} (hc : absVal c ≤ gaussNorm absVal r A) :
    ∃ z, absVal z ≤ r ∧ A.eval z = c := by
  classical
  set B := A - C c with hB
  have hcoeff : ∀ j, j ≠ 0 → B.coeff j = A.coeff j := fun j hj => by
    simp [hB, coeff_C, hj]
  obtain ⟨h1, -⟩ := gaussIndex_spec hr hA0
  have hAa : A.coeff (gaussIndex absVal r A) ≠ 0 := fun h => by
    rw [h, map_zero, zero_mul] at h1
    exact (gaussNorm_pos hr hA0).ne h1
  have ha : gaussIndex absVal r A ≠ 0 := fun h0 => hAa (by rw [h0]; exact hA.coeff_zero p)
  have hB0 : B ≠ 0 := fun h => hAa (by rw [← hcoeff _ ha, h]; simp)
  have hBn : gaussNorm absVal r B = gaussNorm absVal r A := by
    refine gaussNorm_eq_of (fun j => ?_) (by rw [hcoeff _ ha]; exact h1)
    rcases eq_or_ne j 0 with rfl | hj
    · rw [hB, coeff_sub, coeff_C_zero, hA.coeff_zero p, zero_sub, Valuation.map_neg, pow_zero,
        mul_one]
      exact hc
    · rw [hcoeff j hj]
      exact le_gaussNorm A j
  have hle : gaussIndex absVal r A ≤ gaussIndex absVal r B := by
    obtain ⟨-, h2⟩ := gaussIndex_spec hr hB0
    by_contra hlt
    have h3 := h2 _ (not_le.1 hlt)
    rw [hcoeff _ ha, hBn, h1] at h3
    exact lt_irrefl _ h3
  have hidx := gaussIndex_C_mul_prod (v := absVal) hr (leadingCoeff_ne_zero.2 hB0) B.roots
  rw [C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree] at hidx
  have hpos : 0 < Multiset.card (B.roots.filter fun τ => absVal τ ≤ r) := by
    rw [← hidx]
    omega
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 hpos
  obtain ⟨hzB, hzr⟩ := Multiset.mem_filter.1 hz
  refine ⟨z, hzr, ?_⟩
  have h0 := (mem_roots hB0).1 hzB
  rw [IsRoot, hB, eval_sub, eval_C, sub_eq_zero] at h0
  exact h0

/-- **Theorem 5.4.4(a)**, closed discs. Let `κ` be algebraically closed of characteristic `p`, let `A = ∑_i a_i T^{p^i}` be a separable `p`-polynomial over `Ω̂ = κ((t^ℝ))` and let `r > 0`. Then `A(D(0, r)) = D(0, ρ_A(r))`. -/
theorem IsPPolynomial.image_closedDisc [IsAlgClosed κ] (hA : IsPPolynomial p A)
    (hsep : A.Separable) {r : ℝ≥0} (hr : 0 < r) :
    (fun z => A.eval z) '' {z | absVal z ≤ r} =
      {c | absVal c ≤ radius p (fun i => A.coeff (p ^ i)) r} :=
  (convergesOn_coeff_pow A r).image_closedDisc_eq
    (fun z _ => (valuation_eval_le_gaussNorm A le_rfl).trans_eq (hA.gaussNorm_eq_radius _))
    fun c hc => hA.exists_eval_eq hsep.ne_zero hr (by rwa [hA.gaussNorm_eq_radius])

/-- **Theorem 5.4.4(a)**, open discs. Let `κ` be algebraically closed of characteristic `p`, let `A = ∑_i a_i T^{p^i}` be a separable `p`-polynomial over `Ω̂ = κ((t^ℝ))` and let `r > 0`. Then `A(D^-(0, r)) = D^-(0, ρ_A(r))`. Since `a_0 ≠ 0`, the function `ρ_A` is strictly increasing and continuous, so a value `|c| < ρ_A(r)` is at most `ρ_A(s)` for some `s < r`. -/
theorem IsPPolynomial.image_openDisc [IsAlgClosed κ] [CharP κ p] (hA : IsPPolynomial p A)
    (hsep : A.Separable) {r : ℝ≥0} (hr : 0 < r) :
    (fun z => A.eval z) '' {z | absVal z < r} =
      {c | absVal c < radius p (fun i => A.coeff (p ^ i)) r} := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  have h1 : A.coeff (p ^ 0) ≠ 0 := by
    rw [pow_zero]
    exact (hA.separable_iff p).1 hsep
  exact (convergesOn_coeff_pow A r).image_openDisc_eq h1 hr
    (fun z _ => (valuation_eval_le_gaussNorm A le_rfl).trans_eq (hA.gaussNorm_eq_radius _))
    fun s hs _ c hc => hA.exists_eval_eq hsep.ne_zero hs (by rwa [hA.gaussNorm_eq_radius])

/-- **Theorem 5.4.4(b)**, the number of zeros. Let `κ` be algebraically closed of characteristic `p`, let `A = ∑_i a_i T^{p^i}` be a separable `p`-polynomial over `Ω̂ = κ((t^ℝ))`, let `r > 0`, and let `p^N` be the largest `p^i` with `|a_i| r^{p^i} = ρ_A(r)`. Then `ker A ∩ D(0, r)` has `p^N` elements. The index `ι_r(A)` is `p^N`, and it counts the roots of `A` in `D(0, r)`, which are simple. -/
theorem IsPPolynomial.ncard_zeros [IsAlgClosed κ] (hA : IsPPolynomial p A) (hsep : A.Separable)
    {r : ℝ≥0} (hr : 0 < r) {N : ℕ}
    (hN : absVal (A.coeff (p ^ N)) * r ^ p ^ N = radius p (fun i => A.coeff (p ^ i)) r)
    (hN' : ∀ i, N < i →
      absVal (A.coeff (p ^ i)) * r ^ p ^ i < radius p (fun i => A.coeff (p ^ i)) r) :
    {z | A.eval z = 0 ∧ absVal z ≤ r}.ncard = p ^ N := by
  classical
  have hA0 := hsep.ne_zero
  rw [← hA.gaussNorm_eq_radius] at hN hN'
  have hidx : gaussIndex absVal r A = p ^ N := gaussIndex_eq_of hr hA0 hN fun j hj => by
    by_cases hj0 : A.coeff j = 0
    · rw [hj0, map_zero, zero_mul]
      exact gaussNorm_pos hr hA0
    · obtain ⟨i, rfl⟩ := hA j hj0
      exact hN' i ((pow_lt_pow_iff_right₀ hp.out.one_lt).1 hj)
  have hcount := gaussIndex_C_mul_prod (v := absVal) hr (leadingCoeff_ne_zero.2 hA0) A.roots
  rw [C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree, hidx]
    at hcount
  have hset : {z | A.eval z = 0 ∧ absVal z ≤ r} =
      ↑(A.roots.filter fun τ => absVal τ ≤ r).toFinset := by
    ext z
    simp [mem_roots hA0]
  rw [hset, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup ((nodup_roots hsep).filter _),
    hcount]

/-- **Theorem 5.4.4(b)**, the cosets. Let `κ` be algebraically closed of characteristic `p`, let `A = ∑_i a_i T^{p^i}` be a separable `p`-polynomial over `Ω̂ = κ((t^ℝ))`, let `r > 0` and `|c| ≤ ρ_A(r)`. Then the solutions of `A(z) = c` in `D(0, r)` are a coset `z₀ + (ker A ∩ D(0, r))`. The solution `z₀` exists by (a), and `A` is additive. -/
theorem IsPPolynomial.exists_eq_image_add [IsAlgClosed κ] [CharP κ p] (hA : IsPPolynomial p A)
    (hsep : A.Separable) {r : ℝ≥0} (hr : 0 < r) {c : HahnSeries ℝ κ}
    (hc : absVal c ≤ radius p (fun i => A.coeff (p ^ i)) r) :
    ∃ z₀, absVal z₀ ≤ r ∧ {z | A.eval z = c ∧ absVal z ≤ r} =
      (z₀ + ·) '' {z | A.eval z = 0 ∧ absVal z ≤ r} := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  obtain ⟨z₀, hz₀, hc₀⟩ :=
    hA.exists_eval_eq hsep.ne_zero hr (c := c) (by rwa [hA.gaussNorm_eq_radius])
  exact ⟨z₀, hz₀, setOf_eq_image_add (fun z w _ _ => eval_add_of_coeff_ne_zero hA z w) hz₀ hc₀⟩

/-- If `x r^n < y r`, `n ≠ 0` and `0 < u ≤ r`, then `x u^n < y u`. -/
theorem mul_pow_lt_mul_of_le {x y r u : ℝ≥0} {n : ℕ} (hn : n ≠ 0) (h : x * r ^ n < y * r)
    (hu : 0 < u) (hur : u ≤ r) : x * u ^ n < y * u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ, ← mul_assoc] at h ⊢
  have h' : x * r ^ m < y := lt_of_mul_lt_mul_right h zero_le
  calc x * u ^ m * u ≤ x * r ^ m * u := by gcongr
    _ < y * u := mul_lt_mul_of_pos_right h' hu

/-- **Theorem 5.4.4(c)**, the main step. Let `A = ∑_i a_i T^{p^i}` be a `p`-polynomial with `|a_0| r > |a_i| r^{p^i}` for all `i ≥ 1`. Then `|A(z)| = |a_0| |z|` for `z ∈ D(0, r)`: the term `a_0 z` dominates the others. -/
theorem IsPPolynomial.absVal_eval_eq (hA : IsPPolynomial p A) {r : ℝ≥0}
    (hdom : ∀ i, i ≠ 0 → absVal (A.coeff (p ^ i)) * r ^ p ^ i < absVal (A.coeff 1) * r)
    {z : HahnSeries ℝ κ} (hz : absVal z ≤ r) :
    absVal (A.eval z) = absVal (A.coeff 1) * absVal z := by
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [← coeff_zero_eq_eval_zero, hA.coeff_zero p, map_zero, mul_zero]
  have hu : 0 < absVal z := (Valuation.pos_iff _).2 hz0
  have h1 : A.coeff 1 ≠ 0 := fun h => by
    have h2 := hdom 1 one_ne_zero
    rw [h, map_zero, zero_mul] at h2
    exact lt_irrefl _ (zero_le.trans_lt h2)
  rw [eval_eq_sum, Polynomial.sum_def, ← Finset.add_sum_erase _ _ (mem_support_iff.2 h1), pow_one,
    Valuation.map_add_eq_of_lt_left, map_mul]
  refine Valuation.map_sum_lt _ ((_root_.map_ne_zero _).2 (mul_ne_zero h1 hz0)) fun j hj => ?_
  obtain ⟨hj1, hj⟩ := Finset.mem_erase.1 hj
  obtain ⟨i, rfl⟩ := hA j (mem_support_iff.1 hj)
  have hi : i ≠ 0 := by
    rintro rfl
    exact hj1 (pow_zero p)
  simp only [map_mul, map_pow]
  exact mul_pow_lt_mul_of_le (pow_ne_zero _ hp.out.ne_zero) (hdom i hi) hu hz

/-- **Theorem 5.4.4(c)**. Let `κ` have characteristic `p` and let `A = ∑_i a_i T^{p^i}` be a `p`-polynomial over `Ω̂ = κ((t^ℝ))` with `|a_0| r > |a_i| r^{p^i}` for all `i ≥ 1`. Then `|A(z) - A(w)| = |a_0| |z - w|` for `z, w ∈ D(0, r)`, since `A(z) - A(w) = A(z - w)`. -/
theorem IsPPolynomial.absVal_eval_sub_eval [CharP κ p] (hA : IsPPolynomial p A) {r : ℝ≥0}
    (hdom : ∀ i, i ≠ 0 → absVal (A.coeff (p ^ i)) * r ^ p ^ i < absVal (A.coeff 1) * r)
    {z w : HahnSeries ℝ κ} (hz : absVal z ≤ r) (hw : absVal w ≤ r) :
    absVal (A.eval z - A.eval w) = absVal (A.coeff 1) * absVal (z - w) := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  rw [← eval_sub_of_additive (eval_add_of_coeff_ne_zero hA)]
  exact hA.absVal_eval_eq hdom ((Valuation.map_sub _ _ _).trans (max_le hz hw))

/-- **Theorem 5.4.4(c)**, the bijection. Let `κ` be algebraically closed of characteristic `p` and let `A = ∑_i a_i T^{p^i}` be a `p`-polynomial over `Ω̂ = κ((t^ℝ))` with `|a_0| r > |a_i| r^{p^i}` for all `i ≥ 1`. Then `A` is a bijection from `D(0, r)` onto `D(0, |a_0| r)`. It is injective by the isometry, and onto by (a), since `ρ_A(r) = |a_0| r`. -/
theorem IsPPolynomial.bijOn_closedDisc [IsAlgClosed κ] [CharP κ p] (hA : IsPPolynomial p A)
    {r : ℝ≥0}
    (hdom : ∀ i, i ≠ 0 → absVal (A.coeff (p ^ i)) * r ^ p ^ i < absVal (A.coeff 1) * r) :
    Set.BijOn (fun z => A.eval z) {z | absVal z ≤ r} {c | absVal c ≤ absVal (A.coeff 1) * r} := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  have hpos : 0 < absVal (A.coeff 1) * r := zero_le.trans_lt (hdom 1 one_ne_zero)
  have h1 : A.coeff 1 ≠ 0 := (_root_.map_ne_zero _).1 (left_ne_zero_of_mul hpos.ne')
  have hr : 0 < r := pos_of_ne_zero (right_ne_zero_of_mul hpos.ne')
  have hrad : radius p (fun i => A.coeff (p ^ i)) r = absVal (A.coeff 1) * r := by
    refine le_antisymm (ciSup_le fun i => ?_) ?_
    · rcases eq_or_ne i 0 with rfl | hi
      · simp
      · exact (hdom i hi).le
    · simpa using (convergesOn_coeff_pow A r).le_radius 0
  refine ⟨fun z hz => ?_, fun z hz w hw h => ?_, fun c hc => ?_⟩
  · show absVal (A.eval z) ≤ _
    rw [hA.absVal_eval_eq hdom hz]
    exact mul_le_mul' le_rfl hz
  · have h' : A.eval z = A.eval w := h
    have h2 := hA.absVal_eval_sub_eval hdom hz hw
    rw [h', sub_self, map_zero] at h2
    exact sub_eq_zero.1 ((map_eq_zero _).1
      ((mul_eq_zero.1 h2.symm).resolve_left ((_root_.map_ne_zero _).2 h1)))
  · rw [hA.image_closedDisc ((hA.separable_iff p).2 h1) hr, hrad]
    exact hc

end Singularity
