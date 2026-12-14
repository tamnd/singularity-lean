/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.CorankOneInvariants
import Singularity.Flows.Leading
import Singularity.Flows.Thick

/-!
# A valuation that is not thick

This file proves Example 18.4.6 of Volume 10. Let `k` be a field and `s = ∑_{j ≥ 1} x^{j!}`, with partial sums `s_N = ∑_{j ≤ N} x^{j!}`. Then `s` is transcendental over `k(x)`, so `y ↦ s` embeds `K = k(x, y)` in `k((x))`, and `v = ord_x` restricts to a valuation of `K`. The derivation `∂_y` is unbounded: `∂_y(y - s_N) = 1` while `|y - s_N| = |s - s_N| = e^{-(N+1)!}`. So `v` is not thick.

As in `Singularity/Flows/CorankOne.lean`, `K` is `RatFunc (RatFunc k)`, the series live in the Hahn field `Ω = k((x^ℝ))` with `|f| = e^{-ord f}`, `k(x)` embeds through Laurent series (`Singularity.CorankOne.embed`), and `s` is the series `Singularity.CorankOne.tail k hq 0` for the exponents `q_j = (j+1)!` (`Singularity.ArcPoint.factExpo`). The valuation of `K` is `|g| = |g(s)|` (`Singularity.ArcPoint.arcValuation`).

## Transcendence

The book refers to the proof in Section 8.3, which uses only the degrees of the polynomials `F(x, s_N)`. Here is that argument. Suppose `P(s) = 0` for a nonzero `P ∈ k(x)[Y]`. Clearing denominators gives a nonzero `Q ∈ k[x][Y]` with `Q(s) = 0`, of degree `d` in `Y` and with coefficients of degree at most `e`. Since `|s|, |s_N| ≤ 1` and the coefficients of `Q` have absolute value at most `1`, `|Q(s_N)| = |Q(s_N) - Q(s)| ≤ |s - s_N| = e^{-(N+1)!}` (`Singularity.ArcPoint.absVal_eval₂_sub_le`). But `Q(s_N)` is a polynomial in `x` of degree at most `e + d N!`, so if it is nonzero, `|Q(s_N)| ≥ e^{-(e + d N!)}` (`Singularity.ArcPoint.absVal_single_natDegree_le`). For `N > e + d` we have `e + d N! < (N+1)!`, so `Q(s_N) = 0`. The polynomials `s_N` are pairwise distinct, so `Q` has infinitely many roots in `k[x]`, and `Q = 0`, a contradiction.

## Main definitions

* `Singularity.RatFuncTranslation.derivY`: the derivation `∂_Y` of `F(Y)` over `F`, the coefficient `θ_1` of the translation `g(Y) ↦ g(Y + t)`.
* `Singularity.ArcPoint.factExpo`: the exponents `q_j = (j+1)!`.
* `Singularity.ArcPoint.arcValuation`: the valuation `|g| = |g(s)|` of `K = k(x)(y)`.

## Main results

* `Singularity.RatFuncTranslation.derivY_algebraMap` and `Singularity.RatFuncTranslation.derivY_X`: `∂_Y` kills `F` and sends `Y` to `1`.
* `Singularity.ArcPoint.eval₂_ne_zero`: Example 18.4.6, `s` is transcendental over `k(x)`.
* `Singularity.ArcPoint.arcValuation_arcDiff`: `|y - s_N| = e^{-(N+1)!}`.
* `Singularity.ArcPoint.derivY_arcDiff`: `∂_y(y - s_N) = 1`.
* `Singularity.ArcPoint.not_isThick`: Example 18.4.6, `∂_y` is unbounded, so `v` is not thick over `k(x)`.
* `Singularity.ArcPoint.not_isAbsolutelyThick`: Example 18.4.6, `v` is not thick.

The other claims of the example, that `v` is discrete of rank one with residue field `k`, that the completion of `K` is `k((x))` and that form (v) of Proposition 18.4.4 fails, are not formalized here. For a perfect field `k` they are Example 16.4.4 in `Singularity/Monomialization/Thick/Arc.lean`.
-/

open Polynomial HahnSeries Filter Topology NNReal

namespace Singularity

namespace RatFuncTranslation

variable {F : Type*} [Field F]

/-- The coefficient `θ_1` of the translation kills the constants `F`. -/
theorem translation_coeff_one_algebraMap (a : F) :
    translation.coeff 1 (algebraMap F (RatFunc F) a) = 0 := by
  rw [IsScalarTower.algebraMap_apply F F[X] (RatFunc F), Polynomial.algebraMap_eq,
    translation_coeff_algebraMap, hasseDeriv_C 1 a one_pos, map_zero]

/-- The coefficient `θ_1` of the translation sends `Y` to `1`. -/
theorem translation_coeff_one_X :
    translation.coeff 1 (algebraMap F[X] (RatFunc F) X) = 1 := by
  rw [translation_coeff_algebraMap, hasseDeriv_one', derivative_X, map_one]

theorem translation_coeff_one_ne_zero : (translation (F := F)).coeff 1 ≠ 0 := fun h => by
  have h1 := translation_coeff_one_X (F := F)
  rw [h, AddMonoidHom.zero_apply] at h1
  exact zero_ne_one h1

theorem translation_exists_coeff_ne_zero : ∃ m, 0 < m ∧ (translation (F := F)).coeff m ≠ 0 :=
  ⟨1, one_pos, translation_coeff_one_ne_zero⟩

/-- The leading index of the translation is `1`. -/
theorem translation_leadingIndex :
    (translation (F := F)).leadingIndex translation_exists_coeff_ne_zero = 1 := by
  have h1 : (translation (F := F)).leadingIndex translation_exists_coeff_ne_zero ≤ 1 :=
    Nat.sInf_le ⟨one_pos, translation_coeff_one_ne_zero⟩
  have h0 := (translation (F := F)).leadingIndex_pos translation_exists_coeff_ne_zero
  omega

/-- The derivation `∂_Y` of `F(Y)` over `F`: the coefficient `θ_1` of the translation `g(Y) ↦ g(Y + t)`, a derivation by Proposition 18.4.1(a). -/
noncomputable def derivY : Derivation F (RatFunc F) (RatFunc F) :=
  Derivation.mk'
    { toFun := translation.coeff 1
      map_add' := map_add _
      map_smul' := fun a g => by
        have h := (translation (F := F)).leadingCoeff_isDerivation
          translation_exists_coeff_ne_zero (algebraMap F (RatFunc F) a) g
        rw [translation_leadingIndex, translation_coeff_one_algebraMap, mul_zero,
          add_zero] at h
        simp only [Algebra.smul_def, RingHom.id_apply]
        exact h }
    fun g g' => by
      have h := (translation (F := F)).leadingCoeff_isDerivation
        translation_exists_coeff_ne_zero g g'
      rw [translation_leadingIndex] at h
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] using h

theorem derivY_apply (g : RatFunc F) : derivY g = translation.coeff 1 g :=
  rfl

/-- `∂_Y` kills the constants `F`. -/
theorem derivY_algebraMap (a : F) : derivY (algebraMap F (RatFunc F) a) = 0 :=
  translation_coeff_one_algebraMap a

/-- `∂_Y Y = 1`. -/
theorem derivY_X : derivY (algebraMap F[X] (RatFunc F) X) = 1 :=
  translation_coeff_one_X

end RatFuncTranslation

namespace ArcPoint

open CorankOne Charts RatFuncTranslation

/-- The exponents `q_j = (j+1)!` of `s = ∑_{j ≥ 1} x^{j!}`. -/
noncomputable def factExpo (j : ℕ) : ℝ := ((j + 1).factorial : ℝ)

theorem factExpo_strictMono : StrictMono factExpo := fun a b hab => by
  unfold factExpo
  exact_mod_cast (Nat.factorial_lt (Nat.succ_pos a)).2 (by omega)

theorem factExpo_nonneg (j : ℕ) : 0 ≤ factExpo j :=
  Nat.cast_nonneg _

variable (k : Type*) [Field k]

/-- The point `s = ∑_{j ≥ 1} x^{j!}` of `Ω = k((x^ℝ))`. -/
noncomputable def arcPoint : HahnSeries ℝ k :=
  tail k factExpo_strictMono 0

/-- The partial sum `s_N = ∑_{j ≤ N} x^{j!}` as a polynomial in `x`. -/
noncomputable def arcPoly (N : ℕ) : k[X] :=
  ∑ j ∈ Finset.range N, X ^ (j + 1).factorial

/-- The embedding `k[x] → Ω`. -/
noncomputable def polyEmbed : k[X] →+* HahnSeries ℝ k :=
  (embed (k := k) k).comp (algebraMap k[X] (RatFunc k))

variable {k}

theorem polyEmbed_C (a : k) : polyEmbed k (C a) = single 0 a := by
  rw [polyEmbed, RingHom.comp_apply, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
    embed_algebraMap, Algebra.algebraMap_self, RingHom.id_apply]

theorem polyEmbed_X_pow (n : ℕ) : polyEmbed k (X ^ n) = single (n : ℝ) 1 := by
  rw [map_pow, polyEmbed, RingHom.comp_apply, RatFunc.algebraMap_X, embed_X, single_pow,
    nsmul_eq_mul, mul_one, one_pow]

theorem polyEmbed_eq_sum (P : k[X]) :
    polyEmbed k P = ∑ i ∈ Finset.range (P.natDegree + 1), single (i : ℝ) (P.coeff i) := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  simp only [map_sum, map_mul, polyEmbed_C, polyEmbed_X_pow, single_mul_single, zero_add,
    mul_one]

/-- The coefficient of `x^n` in the image of `P ∈ k[x]` is the coefficient of `P`. -/
theorem coeff_polyEmbed (P : k[X]) (n : ℕ) : (polyEmbed k P).coeff (n : ℝ) = P.coeff n := by
  rw [polyEmbed_eq_sum, HahnSeries.coeff_sum]
  simp only [coeff_single, Nat.cast_inj]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using h)]

theorem polyEmbed_arcPoly (N : ℕ) : polyEmbed k (arcPoly k N) = partialSum k factExpo N := by
  simp only [arcPoly, partialSum, map_sum, polyEmbed_X_pow]
  rfl

theorem absVal_single_le_one {r : ℝ} (hr : 0 ≤ r) (a : k) : absVal (single r a) ≤ 1 := by
  by_cases ha : a = 0
  · rw [ha, single_eq_zero, map_zero]
    exact zero_le_one
  · rw [absVal_of_ne_zero (single_ne_zero ha), order_single ha]
    exact Real.toNNReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hr))

theorem absVal_polyEmbed_le_one (P : k[X]) : absVal (polyEmbed k P) ≤ 1 := by
  rw [polyEmbed_eq_sum]
  exact absVal.map_sum_le fun i _ => absVal_single_le_one (Nat.cast_nonneg i) _

theorem absVal_arcPoint_le_one : absVal (arcPoint k) ≤ 1 := by
  rw [arcPoint, absVal_of_ne_zero (tail_ne_zero _ 0), order_tail]
  exact Real.toNNReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (factExpo_nonneg 0)))

theorem absVal_partialSum_le_one (N : ℕ) : absVal (partialSum k factExpo N) ≤ 1 :=
  absVal.map_sum_le fun j _ => absVal_single_le_one (factExpo_nonneg j) _

/-- `|s - s_N| = e^{-(N+1)!}`. -/
theorem absVal_arcPoint_sub (N : ℕ) :
    absVal (arcPoint k - partialSum k factExpo N) = absVal (single (factExpo N) (1 : k)) := by
  rw [arcPoint, tail_zero_sub_partialSum, absVal_of_ne_zero (tail_ne_zero _ N), order_tail,
    absVal_of_ne_zero (single_ne_zero one_ne_zero), order_single one_ne_zero]

/-- If `|a|, |b| ≤ 1` and the coefficients of `Q` map to elements of absolute value at most `1`, then `|Q(a) - Q(b)| ≤ |a - b|`. -/
theorem absVal_eval₂_sub_le {R : Type*} [CommRing R] (σ : R →+* HahnSeries ℝ k)
    (hσ : ∀ r, absVal (σ r) ≤ 1) (Q : R[X]) {a b : HahnSeries ℝ k} (ha : absVal a ≤ 1)
    (hb : absVal b ≤ 1) : absVal (eval₂ σ a Q - eval₂ σ b Q) ≤ absVal (a - b) := by
  rw [eval₂_eq_sum_range, eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
  refine absVal.map_sum_le fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul, map_mul, map_mul]
  have hg : absVal (∑ j ∈ Finset.range i, a ^ j * b ^ (i - 1 - j)) ≤ 1 :=
    absVal.map_sum_le fun j _ => by
      rw [map_mul, map_pow, map_pow]
      exact mul_le_one' (pow_le_one₀ zero_le ha) (pow_le_one₀ zero_le hb)
  calc absVal (σ (Q.coeff i)) * (absVal (∑ j ∈ Finset.range i, a ^ j * b ^ (i - 1 - j)) *
        absVal (a - b))
      ≤ 1 * (1 * absVal (a - b)) := by gcongr; simp_all
    _ = absVal (a - b) := by rw [one_mul, one_mul]

/-- A nonzero `P ∈ k[x]` has `|P| ≥ |x|^{deg P}`. -/
theorem absVal_single_natDegree_le {P : k[X]} (hP : P ≠ 0) :
    absVal (single (P.natDegree : ℝ) (1 : k)) ≤ absVal (polyEmbed k P) := by
  refine absVal_le_iff.2 ?_
  rw [orderTop_single one_ne_zero]
  refine orderTop_le_of_coeff_ne_zero ?_
  rw [coeff_polyEmbed]
  exact leadingCoeff_ne_zero.2 hP

theorem natDegree_arcPoly_le (N : ℕ) : (arcPoly k N).natDegree ≤ N.factorial :=
  natDegree_sum_le_of_forall_le _ _ fun _ hj =>
    (natDegree_X_pow_le _).trans (Nat.factorial_le (Finset.mem_range.1 hj))

theorem natDegree_arcPoly_succ (m : ℕ) : (arcPoly k (m + 1)).natDegree = (m + 1).factorial := by
  induction m with
  | zero => simp [arcPoly]
  | succ m ih =>
    rw [arcPoly, Finset.sum_range_succ, ← arcPoly, natDegree_add_eq_right_of_natDegree_lt,
      natDegree_X_pow]
    rw [ih, natDegree_X_pow]
    exact (Nat.factorial_lt (Nat.succ_pos m)).2 (by omega)

/-- The degree of `Q(s_N) ∈ k[x]` is at most `e + d N!`. -/
theorem natDegree_eval_arcPoly_le (Q : k[X][X]) (N : ℕ) :
    (Q.eval (arcPoly k N)).natDegree ≤
      (Finset.range (Q.natDegree + 1)).sup (fun i => (Q.coeff i).natDegree) +
        Q.natDegree * N.factorial := by
  rw [eval_eq_sum_range]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  refine natDegree_mul_le.trans (add_le_add (Finset.le_sup (f := fun i => (Q.coeff i).natDegree) hi)
    (natDegree_pow_le.trans ?_))
  exact Nat.mul_le_mul (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) (natDegree_arcPoly_le N)

variable (k) in
/-- Example 18.4.6: `s = ∑_{j ≥ 1} x^{j!}` is transcendental over `k(x)`. -/
theorem eval₂_ne_zero (P : (RatFunc k)[X]) (hP : P ≠ 0) :
    eval₂ (embed (k := k) k) (arcPoint k) P ≠ 0 := by
  intro h0
  obtain ⟨b, -, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors k[X]) P
  set Q := IsLocalization.integerNormalization (nonZeroDivisors k[X]) P
  have hQ : Q ≠ 0 := mt IsFractionRing.integerNormalization_eq_zero_iff.1 hP
  have hQs : eval₂ (polyEmbed k) (arcPoint k) Q = 0 := by
    have h := congrArg (eval₂ (embed (k := k) k) (arcPoint k)) hb
    rw [eval₂_map, ← algebraMap_smul (RatFunc k) b P, eval₂_smul, h0, mul_zero] at h
    exact h
  obtain ⟨e, he⟩ : ∃ e, (Finset.range (Q.natDegree + 1)).sup (fun i => (Q.coeff i).natDegree) = e :=
    ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, Q.natDegree = d := ⟨_, rfl⟩
  have hroot : ∀ n : ℕ, IsRoot Q (arcPoly k (e + d + 2 + n)) := by
    intro n
    obtain ⟨N, hNdef⟩ : ∃ N, N = e + d + 2 + n := ⟨_, rfl⟩
    rw [← hNdef]
    by_contra hne
    have hne' : Q.eval (arcPoly k N) ≠ 0 := hne
    have hup : absVal (polyEmbed k (Q.eval (arcPoly k N))) ≤
        absVal (single (factExpo N) (1 : k)) := by
      rw [eval, hom_eval₂, RingHom.comp_id, polyEmbed_arcPoly, ← sub_zero (eval₂ _ _ _), ← hQs,
        ← absVal_arcPoint_sub, ← Valuation.map_neg, neg_sub]
      exact absVal_eval₂_sub_le _ absVal_polyEmbed_le_one Q absVal_arcPoint_le_one
        (absVal_partialSum_le_one N)
    have h := absVal_le_iff.1 ((absVal_single_natDegree_le hne').trans hup)
    rw [orderTop_single one_ne_zero, orderTop_single one_ne_zero, WithTop.coe_le_coe] at h
    have hdeg := natDegree_eval_arcPoly_le Q N
    rw [he, hd] at hdeg
    have hlt : e + d * N.factorial < (N + 1).factorial := by
      have h1 : e + 3 + n ≤ (e + 3 + n) * N.factorial :=
        Nat.le_mul_of_pos_right _ (Nat.factorial_pos N)
      have hN : N + 1 = d + (e + 3 + n) := by omega
      rw [Nat.factorial_succ, hN, add_mul]
      calc e + d * N.factorial < (e + 3 + n) + d * N.factorial :=
            Nat.add_lt_add_right (by omega) _
        _ ≤ (e + 3 + n) * N.factorial + d * N.factorial := Nat.add_le_add_right h1 _
        _ = d * N.factorial + (e + 3 + n) * N.factorial := Nat.add_comm _ _
    have h2 : ((Q.eval (arcPoly k N)).natDegree : ℝ) < factExpo N := by
      unfold factExpo
      exact_mod_cast hdeg.trans_lt hlt
    exact h.not_gt h2
  have hdeg : ∀ n : ℕ, (arcPoly k (e + d + 2 + n)).natDegree = (e + d + 2 + n).factorial := by
    intro n
    have h := natDegree_arcPoly_succ (k := k) (e + d + 1 + n)
    rwa [show e + d + 1 + n + 1 = e + d + 2 + n by omega] at h
  have hinj : Function.Injective fun n : ℕ => arcPoly k (e + d + 2 + n) := by
    intro a a' h
    have h' := congrArg natDegree h
    simp only [hdeg] at h'
    have := (Nat.factorial_inj (by omega : 1 < e + d + 2 + a)).1 h'
    omega
  exact hQ (eq_zero_of_infinite_isRoot Q (Set.infinite_of_injective_forall_mem hinj hroot))

variable (k) in
/-- The valuation `|g| = |g(s)|` of `K = k(x)(y)`, through the embedding `y ↦ s = ∑_{j ≥ 1} x^{j!}`. -/
noncomputable def arcValuation : Valuation (RatFunc (RatFunc k)) ℝ≥0 :=
  absVal.comap (ev (embed (k := k) k) (arcPoint k) (eval₂_ne_zero k))

/-- The element `y - s_N` of `K`. -/
noncomputable def arcDiff (N : ℕ) : RatFunc (RatFunc k) :=
  algebraMap (RatFunc k)[X] (RatFunc (RatFunc k)) X -
    algebraMap (RatFunc k) (RatFunc (RatFunc k)) (algebraMap k[X] (RatFunc k) (arcPoly k N))

/-- Example 18.4.6: `|y - s_N| = |s - s_N| = e^{-(N+1)!}`. -/
theorem arcValuation_arcDiff (N : ℕ) :
    arcValuation k (arcDiff N) = absVal (single (factExpo N) (1 : k)) := by
  rw [arcValuation, Valuation.comap_apply, arcDiff, map_sub, ev_algebraMap, eval₂_X,
    ev_algebraMap_self, ← RingHom.comp_apply, ← polyEmbed, polyEmbed_arcPoly, absVal_arcPoint_sub]

/-- Example 18.4.6: `∂_y(y - s_N) = 1`. -/
theorem derivY_arcDiff (N : ℕ) : derivY (arcDiff (k := k) N) = 1 := by
  rw [arcDiff, map_sub, derivY_X, derivY_algebraMap, sub_zero]

/-- Example 18.4.6: the derivation `∂_y` is unbounded for the valuation `|g| = |g(s)|`, so this valuation is not thick over `k(x)`. -/
theorem not_isThick : ¬ IsThick (RatFunc k) (arcValuation k) := by
  intro h
  obtain ⟨C, hC⟩ := h derivY
  obtain ⟨N, hN⟩ := exists_nat_gt (C : ℝ)
  have h1 := hC (arcDiff N)
  rw [derivY_arcDiff, map_one, arcValuation_arcDiff,
    absVal_of_ne_zero (single_ne_zero one_ne_zero), order_single one_ne_zero] at h1
  have h2 : (1 : ℝ) ≤ C * Real.exp (-factExpo N) := by
    have := NNReal.coe_le_coe.2 h1
    rwa [NNReal.coe_one, NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_pos _).le] at this
  have hqN : (N : ℝ) ≤ factExpo N := by
    unfold factExpo
    exact_mod_cast (Nat.le_succ N).trans (Nat.self_le_factorial _)
  have h3 : C * Real.exp (-factExpo N) < 1 := by
    calc C * Real.exp (-factExpo N) ≤ C * Real.exp (-(N : ℝ)) := by
          gcongr
      _ < Real.exp N * Real.exp (-(N : ℝ)) := by
          gcongr
          linarith [Real.add_one_le_exp (N : ℝ)]
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith

/-- Example 18.4.6: the valuation `|g| = |g(s)|` of `k(x, y)`, for `s = ∑_{j ≥ 1} x^{j!}`, is not thick: the additive derivation `∂_y` is unbounded. -/
theorem not_isAbsolutelyThick : ¬ IsAbsolutelyThick (arcValuation k) := fun h =>
  not_isThick (h.isThick (RatFunc k))

end ArcPoint

end Singularity
