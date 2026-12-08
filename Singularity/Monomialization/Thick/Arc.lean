/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.HahnComplete
import Singularity.Monomialization.Thick.Completion
import Singularity.Monomialization.Thick.PPowerCriterion

/-!
# An arc valuation that is not thick

Example 16.4.4 of Volume 10 of the handbook. Let `f ∈ x 𝔽_p[[x]]` be transcendental over `k(x)` and let `L = k(x, y)` with the arc valuation `|g| = e^{-ord_x g(x, f(x))}`, so that `L` embeds isometrically into `k((x))` by `y ↦ f`. Then `L` is not thick, and the derivation `∂_y` dual to the `p`-basis `x, y` is unbounded.

Example 16.4.8 uses the same field: the second inequality `max_i |d_i(a)| ≤ C dist(a, L^p)` of Theorem 16.4.6 fails on `L` for every `C`.

## Main results

* `pMonomial_pi_single`: the `p`-monomial of the exponent `Pi.single b j` is `b^j`.
* `not_isThicknessConstant_of_approx`: if `b ∈ B` is the limit of sums `-∑_{α ≠ e_b} c_α^p x^α`, there is no thickness constant for `B`.
* `not_isThickValuation_of_coeff_natCast`: Example 16.4.4. A subfield `L ⊆ Ω` that contains `x = t` and a nonzero series `y` supported in `ℕ` with coefficients in the prime field is not thick for any finite set `B` containing `x` and `y`.
* `exists_absVal_sub_sum_pow_mul_lt`: the truncations of such `y` are sums `∑_{j < p} g_j^p x^j` and tend to `y`.
* `not_bounded_derivation_of_coeff_natCast`: if `B` is moreover a `p`-basis of `L`, the derivations dual to `B` are not bounded.
* `not_forall_le_pPowerDistance_of_coeff_natCast`: Example 16.4.8, the second inequality of Theorem 16.4.6 fails on `L`.

## Choices

The book places `L = k(x, y)` in `k((x))` by `y ↦ f`. Here `L` is a subfield of `Ω = HahnSeries ℝ κ` containing `x = t` and `y = f`, with the coefficients of `f` in the image of `ℕ`, that is in the prime field. The book needs `f` transcendental over `k(x)` so that `x, y` is a `p`-basis of `k(x, y)`. The non-thickness itself does not use it, so the main statement asks only that `B` contains `x` and `y`, and the statement on derivations asks that `B` is a `p`-basis. Such `f` exist by Remark 14.1.7.

## Proof

Let `a_n ∈ 𝔽_p` be the coefficients of `f` and `N = M p`. Since `a^p = a` on `𝔽_p`, the truncation `f_N = ∑_{n < N} a_n x^n` is `∑_{j < p} g_j^p x^j` with `g_j = ∑_{m < M} a_{mp + j} x^m ∈ L`. So `y - ∑_j g_j^p x^j = f - f_N` has absolute value at most `|x|^{N - 1}`, which tends to `0`, while the term `y` keeps its absolute value `|f|`. A thickness constant `C` would give `C |f| ≤ |f - f_N|` for all `N`. For Example 16.4.8, take `a = y - ∑_j g_j^p x^j`: then `∂_y(a) = 1`, since `∂_y` kills `p`-th powers and `x`, so `|y ∂_y(a)| = |f|`, while `dist(a, L^p) ≤ |a|` tends to `0`.
-/

universe u

namespace Singularity.Monomialization

open Charts HahnSeries Singularity.Algebra
open scoped NNReal

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {p : ℕ}

/-- The `p`-monomial of the exponent `Pi.single b j` is `b^j`. -/
theorem pMonomial_pi_single {K : Type*} [Field K] [NeZero p] (B : Finset K) [DecidableEq B] (b : B)
    (j : Fin p) : pMonomial B (Pi.single b j) = (b : K) ^ (j : ℕ) := by
  rw [pMonomial, Fintype.prod_eq_single b fun b' hb' => by
    rw [Pi.single_eq_of_ne hb', Fin.val_zero, pow_zero], Pi.single_eq_same]

variable {L : IntermediateField k (HahnSeries ℝ κ)}

open scoped Classical in
/-- If an element `b ≠ 0` of `B` is approximated arbitrarily well by sums `-∑_{α ≠ e_b} c_α^p x^α`, that is if the sums `∑_α c_α^p x^α` with `c_{e_b} = 1` become arbitrarily small, then `B` has no thickness constant. -/
theorem not_isThicknessConstant_of_approx [hp : Fact p.Prime] {B : Finset L} {b : B}
    (hb : ((b : L) : HahnSeries ℝ κ) ≠ 0)
    (h : ∀ ε : ℝ≥0, 0 < ε → ∃ c : (B → Fin p) → L, c (Pi.single b 1) = 1 ∧
      absVal ((∑ α, c α ^ p * pMonomial B α : L) : HahnSeries ℝ κ) < ε) (C : ℝ≥0) :
    ¬ IsThicknessConstant L p B C := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rintro ⟨hC0, hC⟩
  obtain ⟨c, hc1, hc⟩ := h _ (mul_pos hC0 ((Valuation.pos_iff _).2 hb))
  refine hc.not_ge (le_trans ?_ (hC c))
  gcongr
  refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun α =>
    absVal ((c α ^ p * pMonomial B α : L) : HahnSeries ℝ κ)) (Finset.mem_univ (Pi.single b 1)))
  rw [hc1, one_pow, one_mul, pMonomial_pi_single, Fin.val_one', Nat.mod_eq_of_lt hp.out.one_lt,
    pow_one]

/-- Example 16.4.4 of Volume 10, the approximation: let `L ⊆ Ω` contain `x = t` and a series `y` supported in `ℕ` whose coefficients are natural numbers, that is lie in the prime field. Then `y` is arbitrarily close to sums `∑_{j < p} g_j^p x^j` with `g_j ∈ L`, the truncations of `y`. -/
theorem exists_absVal_sub_sum_pow_mul_lt [hp : Fact p.Prime] [CharP k p] {x y : L}
    (hx : (x : HahnSeries ℝ κ) = single 1 1)
    (hsupp : ∀ γ : ℝ, (y : HahnSeries ℝ κ).coeff γ ≠ 0 → ∃ n : ℕ, γ = n)
    (hcoeff : ∀ n : ℕ, ∃ m : ℕ, (y : HahnSeries ℝ κ).coeff n = m) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ g : Fin p → L,
      absVal ((y - ∑ j : Fin p, g j ^ p * x ^ (j : ℕ) : L) : HahnSeries ℝ κ) < ε := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  choose a ha using hcoeff
  obtain ⟨δ, hδ⟩ := exists_absVal_single_lt (κ := κ) hε
  obtain ⟨M, hM⟩ := exists_nat_gt δ
  set N := (M + 1) * p
  set g : Fin p → L := fun j => ∑ m : Fin (M + 1), (a (j + p * m) : L) * x ^ (m : ℕ)
  refine ⟨g, ?_⟩
  -- the sum is the truncation `f_N = ∑_{n < N} a_n x^n`
  have hcoe : ((∑ j : Fin p, g j ^ p * x ^ (j : ℕ) : L) : HahnSeries ℝ κ) =
      ∑ n ∈ Finset.range N, single (n : ℝ) ((a n : ℕ) : κ) := by
    have hg : ∀ j : Fin p, g j ^ p * x ^ (j : ℕ) =
        ∑ m : Fin (M + 1), (a (j + p * m) : L) * x ^ ((j : ℕ) + p * m) := fun j => by
      simp only [g]
      rw [← frobenius_def, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, map_natCast, frobenius_def, ← pow_mul, mul_assoc, ← pow_add, add_comm,
        mul_comm (m : ℕ) p]
    simp only [hg]
    rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range (fun n => single (n : ℝ) ((a n : ℕ) : κ)),
      ← (finProdFinEquiv : Fin (M + 1) × Fin p ≃ Fin N).sum_comp, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hx, single_pow, ← single_zero_natCast, single_mul_single, zero_add, one_pow, mul_one,
      nsmul_eq_mul, mul_one]
    congr 1
  have hle : absVal ((y : HahnSeries ℝ κ) - ∑ n ∈ Finset.range N, single (n : ℝ) ((a n : ℕ) : κ)) ≤
      absVal (single ((N : ℝ) - 1) (1 : κ)) := by
    refine absVal_sub_le_of_coeff_eq fun γ hγ => ?_
    rw [coeff_sum]
    by_cases hn : ∃ n : ℕ, γ = n
    · obtain ⟨n, rfl⟩ := hn
      have hnN : n < N := by exact_mod_cast (show (n : ℝ) < N by linarith)
      rw [ha n,
        Finset.sum_eq_single n (fun i _ hi => coeff_single_of_ne (by exact_mod_cast hi.symm))
        (fun h => absurd (Finset.mem_range.2 hnN) h), coeff_single_same]
    · rw [Finset.sum_eq_zero fun i _ => coeff_single_of_ne fun h => hn ⟨i, h⟩]
      by_contra h0
      exact hn (hsupp γ h0)
  have hδN : absVal (single ((N : ℝ) - 1) (1 : κ)) ≤ absVal (single δ (1 : κ)) := by
    refine absVal_le_iff.2 ?_
    rw [orderTop_single one_ne_zero, orderTop_single one_ne_zero, WithTop.coe_le_coe]
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
    have : ((M : ℝ) + 1) * 2 ≤ ((M : ℝ) + 1) * p := by gcongr
    simp only [N]
    push_cast
    linarith
  show absVal ((y : HahnSeries ℝ κ) -
    ((∑ j : Fin p, g j ^ p * x ^ (j : ℕ) : L) : HahnSeries ℝ κ)) < ε
  rw [hcoe]
  exact (hle.trans hδN).trans_lt hδ

/-- **Example 16.4.4** of Volume 10 (an arc valuation that is not thick). Let `L ⊆ Ω` contain `x = t` and a nonzero series `y` supported in `ℕ` whose coefficients are natural numbers, that is lie in the prime field. Then no finite set `B` containing `x` and `y` has a thickness constant, so `L` is not thick for `B`. -/
theorem not_isThickValuation_of_coeff_natCast [hp : Fact p.Prime] [CharP k p] {B : Finset L}
    {x y : L} (hxB : x ∈ B) (hyB : y ∈ B) (hxy : x ≠ y)
    (hx : (x : HahnSeries ℝ κ) = single 1 1) (hy0 : (y : HahnSeries ℝ κ) ≠ 0)
    (hsupp : ∀ γ : ℝ, (y : HahnSeries ℝ κ).coeff γ ≠ 0 → ∃ n : ℕ, γ = n)
    (hcoeff : ∀ n : ℕ, ∃ m : ℕ, (y : HahnSeries ℝ κ).coeff n = m) :
    ¬ IsThickValuation L p B := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  rintro ⟨-, C, hC⟩
  set xb : B := ⟨x, hxB⟩
  set yb : B := ⟨y, hyB⟩
  have hxyb : xb ≠ yb := fun h => hxy (congrArg Subtype.val h)
  refine not_isThicknessConstant_of_approx (b := yb) hy0 (fun ε hε => ?_) C hC
  obtain ⟨g, hg⟩ := exists_absVal_sub_sum_pow_mul_lt hx hsupp hcoeff hε
  set c : (B → Fin p) → L := fun α =>
    if α = Pi.single yb 1 then 1 else if ∃ j, α = Pi.single xb j then -g (α xb) else 0
  refine ⟨c, ite_eq_left rfl, ?_⟩
  -- the exponents with a nonzero coefficient
  set S := insert (Pi.single yb 1) (Finset.univ.image fun j : Fin p => (Pi.single xb j : B → Fin p))
  have hne : ∀ j : Fin p, (Pi.single xb j : B → Fin p) ≠ Pi.single yb 1 := fun j h => by
    have h' := congrFun h yb
    rw [Pi.single_eq_of_ne hxyb.symm, Pi.single_eq_same] at h'
    have h1 := congrArg Fin.val h'
    rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt hp.out.one_lt] at h1
    exact zero_ne_one h1
  have hyS : Pi.single yb 1 ∉ Finset.univ.image fun j : Fin p => (Pi.single xb j : B → Fin p) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact hne
  have hsum : ∑ α, c α ^ p * pMonomial B α = y - ∑ j : Fin p, g j ^ p * x ^ (j : ℕ) := by
    rw [← Finset.sum_subset (Finset.subset_univ S) fun α _ hα => ?_, Finset.sum_insert hyS,
      Finset.sum_image fun i _ j _ h => Pi.single_injective xb h]
    · rw [show c (Pi.single yb 1) = 1 from ite_eq_left rfl, one_pow, one_mul, pMonomial_pi_single,
        Fin.val_one',
        Nat.mod_eq_of_lt hp.out.one_lt, pow_one, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
      simp only [c, ite_eq_right (hne j), Pi.single_eq_same, pMonomial_pi_single]
      rw [ite_eq_left ⟨j, rfl⟩, ← frobenius_def, map_neg, frobenius_def, neg_mul]
    · simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
        not_exists] at hα
      simp only [c, ite_eq_right hα.1, ite_eq_right (fun h : ∃ j, α = Pi.single xb j =>
        let ⟨j, hj⟩ := h; hα.2 j hj.symm)]
      rw [zero_pow hp.out.ne_zero, zero_mul]
  rw [hsum]
  exact hg

open Classical in
/-- Example 16.4.4 of Volume 10, the derivations: in the setting of `not_isThickValuation_of_coeff_natCast`, if `B` is a `p`-basis of `L` over a perfect field `k`, the derivations dual to `B` are not bounded. -/
theorem not_bounded_derivation_of_coeff_natCast [hp : Fact p.Prime] [CharP k p] [PerfectField k]
    {B : Finset L} (hB : IsPBasis k p B) {D : B → Derivation k L L}
    (hD : ∀ b b' : B, D b b' = if b = b' then 1 else 0) {x y : L} (hxB : x ∈ B) (hyB : y ∈ B)
    (hxy : x ≠ y) (hx : (x : HahnSeries ℝ κ) = single 1 1) (hy0 : (y : HahnSeries ℝ κ) ≠ 0)
    (hsupp : ∀ γ : ℝ, (y : HahnSeries ℝ κ).coeff γ ≠ 0 → ∃ n : ℕ, γ = n)
    (hcoeff : ∀ n : ℕ, ∃ m : ℕ, (y : HahnSeries ℝ κ).coeff n = m) :
    ¬ ∃ C : ℝ≥0, ∀ (b : B) (g : L),
      absVal ((D b g : L) : HahnSeries ℝ κ) ≤ C * absVal (g : HahnSeries ℝ κ) := fun h =>
  not_isThickValuation_of_coeff_natCast hxB hyB hxy hx hy0 hsupp hcoeff
    ((isThickValuation_iff_bounded_derivation hB hD).2 h)

open Classical in
/-- **Example 16.4.8** of Volume 10 (one-sidedness without thickness). Let `L ⊆ Ω` contain `x = t` and a nonzero series `y` supported in `ℕ` with coefficients in the prime field, and let `∂_b`, `b ∈ B`, be derivations dual to a finite set `B` containing `x` and `y`. Then no inequality `max_b |b ∂_b(a)| ≤ C' dist(a, L^p)` holds on `L`: for the differences `a = y - f_N` of `y` and its truncations, `|y ∂_y(a)| = |y|` while `dist(a, L^p) ≤ |a|` tends to `0`. So the second inequality of Theorem 16.4.6 fails without thickness. -/
theorem not_forall_le_pPowerDistance_of_coeff_natCast [hp : Fact p.Prime] [CharP k p]
    {B : Finset L} {D : B → Derivation k L L} (hD : ∀ b b' : B, D b b' = if b = b' then 1 else 0)
    {x y : L} (hxB : x ∈ B) (hyB : y ∈ B) (hxy : x ≠ y) (hx : (x : HahnSeries ℝ κ) = single 1 1)
    (hy0 : (y : HahnSeries ℝ κ) ≠ 0)
    (hsupp : ∀ γ : ℝ, (y : HahnSeries ℝ κ).coeff γ ≠ 0 → ∃ n : ℕ, γ = n)
    (hcoeff : ∀ n : ℕ, ∃ m : ℕ, (y : HahnSeries ℝ κ).coeff n = m) (C' : ℝ≥0) :
    ¬ ∀ a : L, Finset.univ.sup (fun b : B => absVal ((b * D b a : L) : HahnSeries ℝ κ)) ≤
      C' * pPowerDistance L p a := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  intro h
  set yb : B := ⟨y, hyB⟩
  set xb : B := ⟨x, hxB⟩
  have hxyb : xb ≠ yb := fun h => hxy (congrArg Subtype.val h)
  have hy : 0 < absVal (y : HahnSeries ℝ κ) := (Valuation.pos_iff _).2 hy0
  obtain ⟨g, hg⟩ := exists_absVal_sub_sum_pow_mul_lt (p := p) hx hsupp hcoeff
    (div_pos hy (show (0 : ℝ≥0) < C' + 1 from add_pos_of_nonneg_of_pos zero_le one_pos))
  set a : L := y - ∑ j : Fin p, g j ^ p * x ^ (j : ℕ)
  -- `∂_y` kills `x` and the `p`-th powers, so `∂_y(a) = 1`
  have hDx : D yb x = 0 := by rw [show x = (xb : L) from rfl, hD, ite_eq_right hxyb.symm]
  have hDa : D yb a = 1 := by
    simp only [a, map_sub, map_sum, Derivation.leibniz, Derivation.leibniz_pow, hDx]
    rw [show y = (yb : L) from rfl, hD, ite_eq_left rfl]
    simp [CharP.cast_eq_zero]
  have hdist : pPowerDistance L p a ≤ absVal (a : HahnSeries ℝ κ) := by
    unfold pPowerDistance
    refine (ciInf_le (OrderBot.bddBelow _) (0 : L)).trans_eq ?_
    rw [zero_pow hp.out.ne_zero, sub_zero]
  have h1 := (Finset.le_sup (f := fun b : B => absVal ((b * D b a : L) : HahnSeries ℝ κ))
    (Finset.mem_univ yb)).trans (h a)
  simp only [hDa, mul_one] at h1
  have h2 : C' * absVal (a : HahnSeries ℝ κ) < absVal (y : HahnSeries ℝ κ) := by
    calc C' * absVal (a : HahnSeries ℝ κ) ≤ (C' + 1) * absVal (a : HahnSeries ℝ κ) := by
          gcongr
          exact le_self_add
      _ < (C' + 1) * (absVal (y : HahnSeries ℝ κ) / (C' + 1)) := by gcongr
      _ = absVal (y : HahnSeries ℝ κ) := mul_div_cancel₀ _ (by positivity)
  exact h2.not_ge (h1.trans (by gcongr))

end Singularity.Monomialization
