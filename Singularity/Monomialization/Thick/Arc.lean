/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.HahnComplete
import Singularity.Monomialization.Thick.Completion
import Singularity.Monomialization.Thick.PPowerCriterion

/-!
# An arc valuation that is not thick

Example 16.4.4 of Volume 10 of the handbook. Let `f ∈ x 𝔽_p[[x]]` be transcendental over `k(x)` and let `L = k(x, y)` with the arc valuation `|g| = e^{-ord_x g(x, f(x))}`, so that `L` embeds isometrically into `k((x))` by `y ↦ f`. Then `L̂ = k((x))`, `[L̂ : L̂^p] = p < p^2`, `L` is not thick, and the derivation `∂_y` dual to the `p`-basis `x, y` is unbounded.

Example 16.4.8 uses the same field: the second inequality `max_i |d_i(a)| ≤ C dist(a, L^p)` of Theorem 16.4.6 fails on `L` for every `C`.

## Main results

* `pMonomial_pi_single`: the `p`-monomial of the exponent `Pi.single b j` is `b^j`.
* `not_isThicknessConstant_of_approx`: if `b ∈ B` is the limit of sums `-∑_{α ≠ e_b} c_α^p x^α`, there is no thickness constant for `B`.
* `not_isThickValuation_of_coeff_natCast`: Example 16.4.4. A subfield `L ⊆ Ω` that contains `x = t` and a nonzero series `y` supported in `ℕ` with coefficients in the prime field is not thick for any finite set `B` containing `x` and `y`.
* `exists_absVal_sub_sum_pow_mul_lt`: the truncations of such `y` are sums `∑_{j < p} g_j^p x^j` and tend to `y`.
* `not_bounded_derivation_of_coeff_natCast`: if `B` is moreover a `p`-basis of `L`, the derivations dual to `B` are not bounded.
* `not_bounded_derivation_of_map_eq_one`: `∂_y` itself, or any derivation `D` with `D x = 0` and `D y = 1`, is unbounded.
* `forall_exists_absVal_sub_lt_iff`: if `L ⊆ k((x))`, the limits in `Ω` of elements of `L` are the series of `k((x))`, so `L̂ = k((x))`.
* `finrank_completion_eq_of_coeff_natCast`: `[L̂ : L̂^p] = p` for a `p`-basis made of `x` and `y`.
* `not_forall_le_pPowerDistance_of_coeff_natCast`: Example 16.4.8, the second inequality of Theorem 16.4.6 fails on `L`.

## Choices

The book places `L = k(x, y)` in `k((x))` by `y ↦ f`. Here `L` is a subfield of `Ω = HahnSeries ℝ κ` containing `x = t` and `y = f`, with the coefficients of `f` in the image of `ℕ`, that is in the prime field. The book needs `f` transcendental over `k(x)` so that `x, y` is a `p`-basis of `k(x, y)`. The non-thickness itself does not use it, so the main statement asks only that `B` contains `x` and `y`, and the statement on derivations asks that `B` is a `p`-basis. Such `f` exist by Remark 14.1.7. For the completion, the inclusion `L = k(x, y) ⊆ k((x))` is a hypothesis: the elements of `L` have their support in `ℤ`, and their coefficients in `k`. The completion `L̂` is `UniformSpace.Completion L`, as in Theorem 16.4.2; the identification `L̂ = k((x))` is stated through the closure of `L` in the complete field `Ω`.

## Proof

Let `a_n ∈ 𝔽_p` be the coefficients of `f` and `N = M p`. Since `a^p = a` on `𝔽_p`, the truncation `f_N = ∑_{n < N} a_n x^n` is `∑_{j < p} g_j^p x^j` with `g_j = ∑_{m < M} a_{mp + j} x^m ∈ L`. So `y - ∑_j g_j^p x^j = f - f_N` has absolute value at most `|x|^{N - 1}`, which tends to `0`, while the term `y` keeps its absolute value `|f|`. A thickness constant `C` would give `C |f| ≤ |f - f_N|` for all `N`. For Example 16.4.8, take `a = y - ∑_j g_j^p x^j`: then `∂_y(a) = 1`, since `∂_y` kills `p`-th powers and `x`, so `|y ∂_y(a)| = |f|`, while `dist(a, L^p) ≤ |a|` tends to `0`. The same `a` shows that `∂_y` is unbounded.

For the completion, the truncations of a series of `k((x))` lie in `L`, and a limit of elements of `L` has the coefficients of `L` up to every bound. For the degree, `y` is a limit of the sums `∑_j g_j^p x^j`, so it lies in the subspace `L̂^p[x]`, which is spanned by `1, x, …, x^{p-1}` and is closed (`isClosed_submodule`); so `L̂ = L̂^p[x]` by `span_pMonomial_completion`. The values of `L̂^×` are those of `L^×`, which lie in `e^ℤ`, so the terms `c_j^p x^j` have distinct values and `1, x, …, x^{p-1}` are linearly independent over `L̂^p`.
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

/-- Example 16.4.4 of Volume 10, a step: a derivation `D` of `L` over `k` with `D x = 0` and `D y = 1`, such as `∂_y`, kills the `p`-th powers and `x`, so `D(y - ∑_j g_j^p x^j) = 1`. -/
theorem derivation_sub_sum_pow_mul_eq_one [Fact p.Prime] [CharP k p] (D : Derivation k L L)
    {x y : L} (hDx : D x = 0) (hDy : D y = 1) (g : Fin p → L) :
    D (y - ∑ j : Fin p, g j ^ p * x ^ (j : ℕ)) = 1 := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  simp only [map_sub, map_sum, Derivation.leibniz, Derivation.leibniz_pow, hDx, hDy]
  simp [CharP.cast_eq_zero]

/-- **Example 16.4.4** of Volume 10, `∂_y` is unbounded. Let `L ⊆ Ω` contain `x = t` and a series `y` supported in `ℕ` with coefficients in the prime field. A derivation `D` of `L` over `k` with `D x = 0` and `D y = 1`, such as the derivation `∂_y` dual to the `p`-basis `x, y`, is unbounded: `D(y - f_N) = 1` while `|y - f_N|` tends to `0`. -/
theorem not_bounded_derivation_of_map_eq_one [hp : Fact p.Prime] [CharP k p]
    {D : Derivation k L L} {x y : L} (hDx : D x = 0) (hDy : D y = 1)
    (hx : (x : HahnSeries ℝ κ) = single 1 1)
    (hsupp : ∀ γ : ℝ, (y : HahnSeries ℝ κ).coeff γ ≠ 0 → ∃ n : ℕ, γ = n)
    (hcoeff : ∀ n : ℕ, ∃ m : ℕ, (y : HahnSeries ℝ κ).coeff n = m) :
    ¬ ∃ C : ℝ≥0, ∀ g : L,
      absVal ((D g : L) : HahnSeries ℝ κ) ≤ C * absVal (g : HahnSeries ℝ κ) := by
  rintro ⟨C, hC⟩
  have hC1 : (0 : ℝ≥0) < C + 1 := add_pos_of_nonneg_of_pos zero_le one_pos
  obtain ⟨g, hg⟩ := exists_absVal_sub_sum_pow_mul_lt (p := p) hx hsupp hcoeff
    (div_pos one_pos hC1)
  have h := hC (y - ∑ j : Fin p, g j ^ p * x ^ (j : ℕ))
  rw [derivation_sub_sum_pow_mul_eq_one D hDx hDy, OneMemClass.coe_one, map_one] at h
  have h2 : C * absVal ((y - ∑ j : Fin p, g j ^ p * x ^ (j : ℕ) : L) : HahnSeries ℝ κ) < 1 := by
    calc C * absVal ((y - ∑ j : Fin p, g j ^ p * x ^ (j : ℕ) : L) : HahnSeries ℝ κ)
        ≤ (C + 1) * absVal ((y - ∑ j : Fin p, g j ^ p * x ^ (j : ℕ) : L) : HahnSeries ℝ κ) := by
          gcongr
          exact le_self_add
      _ < (C + 1) * (1 / (C + 1)) := by gcongr
      _ = 1 := mul_one_div_cancel hC1.ne'
  exact h2.not_ge h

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
  have hDa : D yb a = 1 :=
    derivation_sub_sum_pow_mul_eq_one _ hDx (by rw [show y = (yb : L) from rfl, hD, ite_eq_left rfl]) g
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

/-- The absolute values `|t^a| = e^{-a}` of the monomials of `Ω` determine `a`. -/
theorem absVal_single_one_injective :
    Function.Injective fun a : ℝ => absVal (single a (1 : κ)) := fun a b h => by
  have h1 := absVal_le_iff.1 h.le
  have h2 := absVal_le_iff.1 h.ge
  rw [orderTop_single one_ne_zero, orderTop_single one_ne_zero, WithTop.coe_le_coe] at h1 h2
  exact le_antisymm h2 h1

/-- The integer powers of `t` in `Ω`: `(t^1)^n = t^n` for `n ∈ ℤ`. -/
theorem single_one_zpow (n : ℤ) : single (1 : ℝ) (1 : κ) ^ n = single (n : ℝ) 1 := by
  have hpow : ∀ m : ℕ, single (1 : ℝ) (1 : κ) ^ m = single (m : ℝ) 1 := fun m => by
    rw [single_pow, one_pow, nsmul_eq_mul, mul_one]
  rcases n with m | m
  · rw [Int.ofNat_eq_natCast, zpow_natCast, hpow, Int.cast_natCast]
  · rw [zpow_negSucc, hpow, Int.cast_negSucc]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [single_mul_single, one_mul]
    push_cast
    rw [add_neg_cancel, single_zero_one]

/-- **Example 16.4.4** of Volume 10, the completion `L̂ = k((x))`. Let `L ⊆ Ω` contain `x = t`, and let every element of `L` have its support in `ℤ` and its coefficients in `k`, as for `L = k(x, y) ⊆ k((x))`. Then a series `z ∈ Ω` is a limit of elements of `L` exactly when its support lies in `ℤ` and its coefficients lie in `k`, that is when `z ∈ k((x))`. Since `Ω` is complete (Theorem 5.1.5(b), `exists_limit_absVal`), the closure of `L` in `Ω` is a completion of `L`, so `L̂ = k((x))`. -/
theorem forall_exists_absVal_sub_lt_iff {x : L} (hx : (x : HahnSeries ℝ κ) = single 1 1)
    (hL : ∀ (w : L) (γ : ℝ), (w : HahnSeries ℝ κ).coeff γ ≠ 0 →
      (∃ n : ℤ, γ = n) ∧ (w : HahnSeries ℝ κ).coeff γ ∈ Set.range (algebraMap k κ))
    (z : HahnSeries ℝ κ) :
    (∀ ε : ℝ≥0, 0 < ε → ∃ w : L, absVal (z - (w : HahnSeries ℝ κ)) < ε) ↔
      ∀ γ : ℝ, z.coeff γ ≠ 0 → (∃ n : ℤ, γ = n) ∧ z.coeff γ ∈ Set.range (algebraMap k κ) := by
  constructor
  · intro h γ hγ
    obtain ⟨w, hw⟩ := h _ (absVal_single_pos (κ := κ) γ)
    rw [coeff_eq_of_absVal_sub_lt hw le_rfl] at hγ ⊢
    exact hL w γ hγ
  · intro hz ε hε
    have ha : ∀ n : ℤ, ∃ c : k, algebraMap k κ c = z.coeff n := fun n => by
      by_cases h0 : z.coeff n = 0
      · exact ⟨0, by rw [map_zero, h0]⟩
      · exact (hz n h0).2
    choose a ha using ha
    obtain ⟨δ, hδ⟩ := exists_absVal_single_lt (κ := κ) hε
    set m := ⌊z.order⌋
    set N := ⌈δ⌉ + 1
    refine ⟨∑ n ∈ Finset.Ico m N, algebraMap k L (a n) * x ^ n, ?_⟩
    have hw : ((∑ n ∈ Finset.Ico m N, algebraMap k L (a n) * x ^ n : L) : HahnSeries ℝ κ) =
        ∑ n ∈ Finset.Ico m N, single (n : ℝ) (z.coeff n) := by
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [IntermediateField.coe_mul, show ((x ^ n : L) : HahnSeries ℝ κ) = (x : HahnSeries ℝ κ) ^ n
        from map_zpow₀ L.val x n, hx, single_one_zpow]
      show algebraMap k (HahnSeries ℝ κ) (a n) * _ = _
      rw [HahnSeries.algebraMap_apply, C_apply, single_mul_single, zero_add, mul_one, ha n]
    rw [hw]
    refine lt_of_le_of_lt (le_trans (absVal_sub_le_of_coeff_eq (δ := (N : ℝ) - 1) fun γ hγ => ?_)
      (absVal_le_iff.2 ?_)) hδ
    · rw [coeff_sum]
      by_cases hn : ∃ n ∈ Finset.Ico m N, γ = n
      · obtain ⟨n, hn, rfl⟩ := hn
        rw [Finset.sum_eq_single n (fun i _ hi => coeff_single_of_ne fun h => hi (by exact_mod_cast h.symm))
          (fun h => absurd hn h), coeff_single_same]
      · rw [Finset.sum_eq_zero fun i hi => coeff_single_of_ne fun h => hn ⟨i, hi, h⟩]
        by_contra h0
        obtain ⟨n, rfl⟩ := (hz γ h0).1
        refine hn ⟨n, Finset.mem_Ico.2 ⟨?_, ?_⟩, rfl⟩
        · exact (Int.floor_mono (order_le_of_coeff_ne_zero h0)).trans (Int.floor_intCast n).le
        · exact_mod_cast (show (n : ℝ) < N by linarith)
    · rw [orderTop_single one_ne_zero, orderTop_single one_ne_zero, WithTop.coe_le_coe]
      simp only [N]
      push_cast
      linarith [Int.le_ceil δ]

attribute [local instance] valuedAbsVal

set_option maxHeartbeats 800000 in
open Module UniformSpace Singularity.T3CompletionDegree in
/-- **Example 16.4.4** of Volume 10, `[L̂ : L̂^p] = p`. Let `k` be perfect of characteristic `p`, and let `L ⊆ Ω` have a `p`-basis `B` over `k` made of `x = t` and a series `y` supported in `ℕ` with coefficients in the prime field, as `x, y` for `L = k(x, y)`. Let the elements of `L` have their support in `ℤ`. Then the completion `L̂` has `[L̂ : L̂^p] = p`, less than `[L : L^p] = p^2` when `B = {x, y}`. The proof: `y` is a limit of sums `∑_j g_j^p x^j`, so it lies in the closed subspace `L̂^p[x]`, and `L̂ = L̂^p[x]`; the values of `L̂^×` lie in `e^ℤ`, so `1, x, …, x^{p-1}` are linearly independent over `L̂^p`. -/
theorem finrank_completion_eq_of_coeff_natCast [hp : Fact p.Prime] [CharP k p] [PerfectField k]
    {B : Finset L} (hB : IsPBasis k p B) {x y : L} (hBxy : ∀ b ∈ B, b = x ∨ b = y)
    (hx : (x : HahnSeries ℝ κ) = single 1 1)
    (hsupp : ∀ γ : ℝ, (y : HahnSeries ℝ κ).coeff γ ≠ 0 → ∃ n : ℕ, γ = n)
    (hcoeff : ∀ n : ℕ, ∃ m : ℕ, (y : HahnSeries ℝ κ).coeff n = m)
    (hL : ∀ (w : L) (γ : ℝ), (w : HahnSeries ℝ κ).coeff γ ≠ 0 → ∃ n : ℤ, γ = n) :
    finrank (pthPowers (Completion L) p) (Completion L) = p := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have hx0 : (x : HahnSeries ℝ κ) ≠ 0 := by
    rw [hx]
    exact single_ne_zero one_ne_zero
  have hx1 : absVal (x : HahnSeries ℝ κ) ≠ 1 := fun h => by
    have h' := absVal_single_one_injective (κ := κ)
      (show absVal (single (1 : ℝ) (1 : κ)) = absVal (single (0 : ℝ) (1 : κ)) by
        rw [← hx, h, single_zero_one, map_one])
    exact one_ne_zero h'
  have : (Valued.v : Valuation L ℝ≥0).IsNontrivial :=
    ⟨⟨x, (map_ne_zero absVal).2 hx0, hx1⟩⟩
  set K := Completion L
  set F := pthPowers K p
  set V : Submodule F K := Submodule.span F (Set.range fun i : Fin p => (x : K) ^ (i : ℕ))
  -- every power of `x` lies in `V`, since `x^p ∈ L̂^p`
  have hpow : ∀ n : ℕ, (x : K) ^ n ∈ V := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < p
      · exact Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩
      · have h : (⟨(x : K) ^ p, pow_mem_pthPowers p _⟩ : F) • (x : K) ^ (n - p) = (x : K) ^ n := by
          show (x : K) ^ p * (x : K) ^ (n - p) = _
          rw [← pow_add, Nat.add_sub_cancel' (not_lt.1 hn)]
        rw [← h]
        exact V.smul_mem _ (ih _ (Nat.sub_lt (hp.out.pos.trans_le (not_lt.1 hn)) hp.out.pos))
  set A : Subalgebra F K := Algebra.adjoin F {(x : K)}
  have hAV : Subalgebra.toSubmodule A = V := by
    refine le_antisymm (fun z hz => ?_) (Submodule.span_le.2 ?_)
    · have hz' : z ∈ Subalgebra.toSubmodule (Algebra.adjoin F {(x : K)}) := hz
      rw [Algebra.adjoin_eq_span] at hz'
      refine Submodule.span_le.2 ?_ hz'
      rintro _ hm
      obtain ⟨n, rfl⟩ := Submonoid.mem_closure_singleton.1 hm
      exact hpow n
    · rintro _ ⟨i, rfl⟩
      show (x : K) ^ (i : ℕ) ∈ A
      exact pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _
  have : FiniteDimensional F V := FiniteDimensional.span_of_finite F (Set.finite_range _)
  have hVc : IsClosed (V : Set K) := isClosed_submodule V
  -- `y` is a limit of the sums `∑_j g_j^p x^j ∈ V`
  have hyV : (y : K) ∈ V := by
    refine hVc.closure_subset ?_
    let := rankOne (Valued.v : Valuation K ℝ≥0)
    let := Valued.toNormedField K ℝ≥0
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨g, hg⟩ := exists_absVal_sub_sum_pow_mul_lt (p := p) hx hsupp hcoeff
      (Real.toNNReal_pos.2 hε)
    refine ⟨Completion.coeRingHom (∑ j : Fin p, g j ^ p * x ^ (j : ℕ)), ?_, ?_⟩
    · rw [map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_mul, map_pow, map_pow]
      exact V.smul_mem (⟨_, pow_mem_pthPowers p _⟩ : F) (Submodule.subset_span ⟨j, rfl⟩)
    · rw [dist_eq_norm, norm_eq]
      change ((Valued.v ((y : K) - ((∑ j : Fin p, g j ^ p * x ^ (j : ℕ) : L) : K)) : ℝ≥0) : ℝ) < ε
      rw [← Completion.coe_sub, valued_coe_completion]
      exact Real.lt_toNNReal_iff_coe_lt.1 hg
  -- so `L̂ = L̂^p[x]`
  have hVtop : V = ⊤ := by
    rw [eq_top_iff, ← span_pMonomial_completion hB, ← hAV, Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    show ((pMonomial B α : L) : K) ∈ A
    change Completion.coeRingHom (pMonomial B α) ∈ A
    rw [pMonomial, map_prod]
    refine prod_mem fun b _ => ?_
    rw [map_pow]
    refine pow_mem ?_ _
    change ((b : L) : K) ∈ A
    rcases hBxy b b.2 with hb | hb <;> rw [hb]
    · exact Algebra.subset_adjoin rfl
    · rw [← Subalgebra.mem_toSubmodule, hAV]
      exact hyV
  have : Module.Finite F K :=
    ⟨⟨Finset.univ.image fun i : Fin p => (x : K) ^ (i : ℕ), by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      exact hVtop⟩⟩
  -- the values of `L̂^×` are the values `|t^n|`, `n ∈ ℤ`
  have hval : ∀ z : K, z ≠ 0 → ∃ n : ℤ, Valued.v z = absVal (single (n : ℝ) (1 : κ)) := by
    intro z hz
    let := rankOne (Valued.v : Valuation K ℝ≥0)
    let := Valued.toNormedField K ℝ≥0
    have hz' : (0 : ℝ) < Valued.v z := by
      exact_mod_cast (Valuation.pos_iff _).2 hz
    obtain ⟨w, hw⟩ := Completion.denseRange_coe.exists_dist_lt z hz'
    rw [dist_eq_norm, norm_eq, NNReal.coe_lt_coe] at hw
    have hvw : Valued.v (w : K) = Valued.v z := Valuation.map_eq_of_sub_lt _ (by
      rw [← Valuation.map_neg, neg_sub]
      exact hw)
    have hw0 : (w : HahnSeries ℝ κ) ≠ 0 := fun h0 => by
      rw [valued_coe_completion, h0, map_zero] at hvw
      exact hz ((Valuation.zero_iff _).1 hvw.symm)
    obtain ⟨n, hn⟩ := hL w _ (mt coeff_order_eq_zero.1 hw0)
    refine ⟨n, ?_⟩
    rw [← hvw, valued_coe_completion, ← hn]
    refine le_antisymm (absVal_le_iff.2 ?_) (absVal_le_iff.2 ?_) <;>
      rw [orderTop_single one_ne_zero, order_eq_orderTop_of_ne_zero hw0]
  -- `1, x, …, x^{p-1}` are linearly independent over `L̂^p`
  have hli : LinearIndependent F fun i : Fin p => (x : K) ^ (i : ℕ) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    by_contra hi
    have hd : ∀ j, ∃ d : K, d ^ p = (c j : K) := fun j => by
      have h := (c j).2
      rw [← SetLike.mem_coe, coe_pthPowers_eq_range] at h
      exact h
    choose d hd using hd
    set T : Fin p → K := fun j => (c j : K) * (x : K) ^ (j : ℕ)
    have hxK : Valued.v (x : K) = absVal (single (1 : ℝ) (1 : κ)) := by
      rw [valued_coe_completion, hx]
    -- the value of a nonzero term is `|t^{pn + j}|`
    have hT : ∀ j, c j ≠ 0 → ∃ n : ℤ,
        Valued.v (T j) = absVal (single (((p : ℤ) * n + j : ℤ) : ℝ) (1 : κ)) := by
      intro j hj
      have hd0 : d j ≠ 0 := fun h0 => hj (Subtype.ext (by
        rw [← hd j, h0, zero_pow hp.out.ne_zero, ZeroMemClass.coe_zero]))
      obtain ⟨n, hn⟩ := hval _ hd0
      refine ⟨n, ?_⟩
      simp only [T]
      rw [← hd j, map_mul, map_pow, map_pow, hn, hxK, ← map_pow absVal, ← map_pow absVal,
        ← map_mul absVal, single_pow, single_pow, single_mul_single, one_pow, one_pow, mul_one]
      push_cast
      rw [nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have hTpos : ∀ j, c j ≠ 0 → Valued.v (T j) ≠ 0 := fun j hj => by
      obtain ⟨n, hn⟩ := hT j hj
      rw [hn]
      exact (map_ne_zero absVal).2 (single_ne_zero one_ne_zero)
    obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun j => c j ≠ 0)
      (fun j => Valued.v (T j)) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    have hj₀ : c j₀ ≠ 0 := (Finset.mem_filter.1 hj₀).2
    have hsum := Valuation.map_sum_eq_of_lt (v := Valued.v) (s := Finset.univ) (f := T)
      (Finset.mem_univ j₀) fun j hj => by
        have hj' : j ≠ j₀ := fun h => (Finset.mem_sdiff.1 hj).2 (Finset.mem_singleton.2 h)
        by_cases hcj : c j = 0
        · simp only [T, hcj, ZeroMemClass.coe_zero, zero_mul, map_zero]
          exact (Valuation.pos_iff _).2 fun h => hTpos j₀ hj₀ ((Valuation.zero_iff _).2 h)
        refine lt_of_le_of_ne (hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcj⟩)) fun h => ?_
        obtain ⟨n, hn⟩ := hT j hcj
        obtain ⟨n₀, hn₀⟩ := hT j₀ hj₀
        rw [hn, hn₀] at h
        have h' : (j : ℤ) + p * n = j₀ + p * n₀ := by
          have h1 := Int.cast_injective (α := ℝ) (absVal_single_one_injective (κ := κ) h)
          linarith
        have h'' := congrArg (· % (p : ℤ)) h'
        simp only [Int.add_mul_emod_self_left] at h''
        rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.2),
          Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j₀.2)] at h''
        exact hj' (Fin.ext (by exact_mod_cast h''))
    have h0 : ∑ j, T j = 0 := hc
    rw [h0, map_zero] at hsum
    exact hTpos j₀ hj₀ hsum.symm
  refine le_antisymm ?_ ?_
  · rw [← finrank_top F K, ← hVtop]
    exact (finrank_range_le_card _).trans_eq (Fintype.card_fin p)
  · exact (Fintype.card_fin p).symm.trans_le hli.fintype_card_le_finrank

end Singularity.Monomialization
