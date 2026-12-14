/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.Topology.Algebra.Polynomial
import Singularity.Valuation.T3HRSmall

/-!
# Target T3: the completion of an algebraically closed field of rank one

This file is a part of the proof of Target T3 (issue #673, box B6e). It proves Proposition 7.3.18 of Volume 9 of the handbook: the completion of an algebraically closed valued field of rank one is algebraically closed. This is the last claim of fact (F6) of Section 7.2, which the handbook quotes from [Kuh-book]. The statement is the named hypothesis `Singularity.T3HRSmall.CompletionIsAlgClosed` of `Singularity/Valuation/T3HRSmall.lean`. With this file, the named statement `Singularity.T3Assembly.HRSmall p r` holds with no hypothesis.

The library proves the statement only in characteristic 0 (`IsAlgClosed.of_denseRange`), because its proof uses Krasner's lemma for separable polynomials. The proof here uses a Cauchy sequence of roots, and it works in each characteristic.

## Main results

* `Singularity.T3CompletionAlgClosed.norm_eval_le`: a bound for the value of a polynomial with small coefficients.
* `Singularity.T3CompletionAlgClosed.isAlgClosed_of_denseRange`: a complete nonarchimedean normed field with an algebraically closed dense subfield is algebraically closed.
* `Singularity.T3CompletionAlgClosed.completionIsAlgClosed_holds`: the named hypothesis `CompletionIsAlgClosed` holds.
* `Singularity.T3CompletionAlgClosed.hrSmall_holds`: the named statement `HRSmall p r` holds for each `p` and `r`.

## The proof

Let `C` be a complete normed field with an ultrametric norm, and let `K` be an algebraically closed field with a dense image in `C`. Let `f` be a monic polynomial over `C` of degree `n ≥ 1`. Put `q = 1/2` and `ε_j = q ^ (j n) / (n + 1)`.

1. **The polynomials `g_j`.** For each `j` choose a monic polynomial `g_j` over `K` of degree `n` with coefficients at a distance less than `ε_j / 2` from the coefficients of `f` (`Polynomial.exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt`). Then the coefficients of `g_{j+1}` and `g_j` have a distance less than `ε_j`.
2. **The roots `b_j`.** The polynomial `g_0` has a root `b_0` in `K`. The polynomial `g_{j+1}` splits in `C`, because `K` is algebraically closed. If `b_j` is a root of `g_j`, then the product of the distances from `b_j` to the roots of `g_{j+1}` is the norm of `g_{j+1}(b_j) - g_j(b_j)`, and this is small. So some root `b_{j+1}` of `g_{j+1}` has `‖b_j - b_{j+1}‖ < q ^ j max(‖b_j‖, 1)` (`Polynomial.exists_roots_norm_sub_lt_of_norm_coeff_sub_lt`).
3. **The roots are bounded.** The norm is ultrametric and `q ^ j ≤ 1`, so `max(‖b_{j+1}‖, 1) ≤ max(‖b_j‖, 1)`. Hence `max(‖b_j‖, 1) ≤ M = max(‖b_0‖, 1)` for each `j`.
4. **The limit.** The distance from `b_j` to `b_{j+1}` is at most `M q ^ j`, so `(b_j)` is a Cauchy sequence, with a limit `b` in `C`. The value `f(b_j) = (f - g_j)(b_j)` has a norm at most `(n + 1) (ε_j / 2) M ^ n`, which goes to 0. The map `x ↦ f(x)` is continuous, so `f(b) = 0`.

The completion of a valued field `L` with values in `ℝ≥0` is a normed field (`Valued.toNormedField`) with the same uniform structure. It is complete, its norm is ultrametric, and `L` is dense in it. This gives `CompletionIsAlgClosed`.

## References

* The handbook, Volume 9, Section 7.2: fact (F6).
* The handbook, Volume 9, Section 7.3: Proposition 7.3.18 and Theorem 7.3.22.
-/

open Filter Polynomial Topology

open scoped NNReal

namespace Singularity

namespace T3CompletionAlgClosed

universe u

section Normed

variable {C : Type*} [NormedField C]

/-- **A bound for the value of a polynomial.** If `p` has degree at most `n` and each coefficient of `p` has a norm at most `ε`, then `‖p(x)‖ ≤ (n + 1) ε max(‖x‖, 1) ^ n`. -/
theorem norm_eval_le {p : C[X]} {n : ℕ} (hp : p.natDegree ≤ n) {ε : ℝ}
    (hε : ∀ i, ‖p.coeff i‖ ≤ ε) (x : C) : ‖p.eval x‖ ≤ (n + 1) * ε * max ‖x‖ 1 ^ n := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε 0)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  refine (norm_sum_le _ _).trans ?_
  have hle : ∀ i ∈ Finset.range (n + 1), ‖p.coeff i * x ^ i‖ ≤ ε * max ‖x‖ 1 ^ n := by
    intro i hi
    rw [norm_mul, norm_pow]
    refine mul_le_mul (hε i) ((pow_le_pow_left₀ (norm_nonneg x) (le_max_left _ _) i).trans
      (pow_le_pow_right₀ (le_max_right _ _) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))))
      (by positivity) hε0
  refine (Finset.sum_le_sum hle).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

variable [CompleteSpace C] [IsUltrametricDist C]

/-- **A complete field with an algebraically closed dense subfield** (Volume 9, Proposition 7.3.18 of the handbook, in the form for normed fields). Let `C` be a complete normed field with an ultrametric norm, and let `K` be an algebraically closed field with a dense image in `C`. Then `C` is algebraically closed. There is no condition on the characteristic. The proof chooses roots `b_j` of approximations `g_j` of a monic polynomial `f`, such that `(b_j)` is a Cauchy sequence. Its limit is a root of `f`. -/
theorem isAlgClosed_of_denseRange {K : Type*} [Field K] [IsAlgClosed K] [Algebra K C]
    (hd : DenseRange (algebraMap K C)) : IsAlgClosed C := by
  refine IsAlgClosed.of_exists_root _ fun f hfm hirr => ?_
  set n := f.natDegree with hn_def
  have hn : n ≠ 0 := hirr.natDegree_pos.ne'
  -- The sizes `ε j = (1/2) ^ (j n) / (n + 1)`.
  set ε : ℕ → ℝ := fun j => ((1 / 2 : ℝ) ^ j) ^ n / (n + 1) with hε_def
  have hε0 : ∀ j, 0 < ε j := fun j => by positivity
  have hεle : ∀ j, ε (j + 1) ≤ ε j := fun j => by
    have h : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2) ^ j :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ j)
    simp only [hε_def]
    gcongr
  -- Step 1: the polynomials `g j`.
  choose g hgm hgdeg hgc using fun j =>
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hd hfm (half_pos (hε0 j))
  have hdeg : ∀ j, ((g j).map (algebraMap K C)).natDegree = n := fun j => by
    rw [natDegree_map, ← hgdeg j]
  have hcoeff : ∀ j i, ‖((g (j + 1)).map (algebraMap K C)).coeff i -
      ((g j).map (algebraMap K C)).coeff i‖ < ε j := by
    intro j i
    calc _ = ‖(((g (j + 1)).map (algebraMap K C)).coeff i - f.coeff i) -
          (((g j).map (algebraMap K C)).coeff i - f.coeff i)‖ := by
          rw [sub_sub_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
      _ < ε (j + 1) / 2 + ε j / 2 := add_lt_add (hgc _ i) (hgc j i)
      _ ≤ ε j := by linarith [hεle j]
  -- Step 2: the roots `b j`.
  let P : ℕ → C → Prop := fun j x => ((g j).map (algebraMap K C)).eval x = 0
  have hstep : ∀ j (x : {x // P j x}), ∃ y : {y // P (j + 1) y},
      ‖(x : C) - y‖ < (1 / 2 : ℝ) ^ j * max ‖(x : C)‖ 1 := by
    rintro j ⟨x, hx⟩
    obtain ⟨y, hy, hxy⟩ := exists_roots_norm_sub_lt_of_norm_coeff_sub_lt (hε0 j) hx
      ((hgm j).map _) ((hgm (j + 1)).map _) (by rw [hdeg, hdeg]) (hcoeff j)
      ((IsAlgClosed.splits (g (j + 1))).map (algebraMap K C))
    refine ⟨⟨y, (mem_roots'.1 hy).2⟩, ?_⟩
    have hpow : ((((g j).map (algebraMap K C)).natDegree + 1) * ε j) ^
        ((((g j).map (algebraMap K C)).natDegree : ℝ))⁻¹ = (1 / 2 : ℝ) ^ j := by
      rw [hdeg]
      simp only [hε_def]
      rw [mul_div_cancel₀ _ (by positivity)]
      exact Real.pow_rpow_inv_natCast (by positivity) hn
    rwa [hpow] at hxy
  choose step hstep using hstep
  obtain ⟨b₀, hb₀⟩ := IsAlgClosed.exists_root (g 0)
    (by rw [degree_eq_natDegree (hgm 0).ne_zero, ← hgdeg]; exact_mod_cast hn)
  have hP0 : P 0 (algebraMap K C b₀) := by
    simp only [P]
    rw [eval_map, eval₂_at_apply, hb₀.eq_zero, map_zero]
  let b : ∀ j, {x // P j x} := fun j => Nat.rec ⟨_, hP0⟩ (fun j x => step j x) j
  have hb : ∀ j, b (j + 1) = step j (b j) := fun j => rfl
  -- Step 3: the roots are bounded.
  set M := max ‖(b 0).1‖ 1 with hM_def
  have hM : ∀ j, max ‖(b j).1‖ 1 ≤ M := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [hb]
      have h1 := (hstep j (b j)).le
      have hq : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 : ‖(step j (b j)).1‖ ≤ max ‖(b j).1‖ 1 := by
        calc ‖(step j (b j)).1‖ = ‖(b j).1 +
              ((step j (b j)).1 - (b j).1)‖ := by rw [add_sub_cancel]
          _ ≤ max ‖(b j).1‖ ‖(step j (b j)).1 - (b j).1‖ :=
              IsUltrametricDist.norm_add_le_max _ _
          _ ≤ max ‖(b j).1‖ 1 :=
              max_le (le_max_left _ _) ((norm_sub_rev _ _).trans_le
                (h1.trans (mul_le_of_le_one_left (by positivity) hq)))
      exact (max_le h2 (le_max_right _ _)).trans ih
  -- Step 4: the limit.
  have hdist : ∀ j, dist (b j).1 (b (j + 1)).1 ≤ M * (1 / 2 : ℝ) ^ j := by
    intro j
    rw [dist_eq_norm, hb, mul_comm]
    exact (hstep j (b j)).le.trans (mul_le_mul_of_nonneg_left (hM j) (by positivity))
  obtain ⟨β, hβ⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2 : ℝ) M (by norm_num) hdist)
  refine ⟨β, tendsto_nhds_unique ((f.continuous.tendsto β).comp hβ) ?_⟩
  have hbound : ∀ j, ‖f.eval (b j).1‖ ≤ (n + 1) * (ε j / 2) * M ^ n := by
    intro j
    have hroot : f.eval (b j).1 =
        (f - (g j).map (algebraMap K C)).eval (b j).1 := by
      rw [eval_sub, (b j).2, sub_zero]
    rw [hroot]
    refine (norm_eval_le (n := n) ?_ (ε := ε j / 2) ?_ _).trans ?_
    · refine (natDegree_sub_le _ _).trans ?_
      rw [hdeg]
      exact max_le le_rfl le_rfl
    · intro i
      rw [coeff_sub, norm_sub_rev]
      exact (hgc j i).le
    · gcongr
      exact hM j
  refine squeeze_zero_norm hbound ?_
  have h0 : Tendsto (fun j : ℕ => ((1 / 2 : ℝ) ^ j) ^ n) atTop (𝓝 0) := by
    simpa [zero_pow hn] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).pow n
  simpa only [zero_div, mul_zero, zero_mul] using
    (((h0.div_const ((n : ℝ) + 1)).div_const 2).const_mul ((n : ℝ) + 1)).mul_const (M ^ n)

end Normed

/-- **The completion of an algebraically closed field of rank one is algebraically closed** (Volume 9, Proposition 7.3.18 of the handbook, the last claim of fact (F6) of Section 7.2, quoted from [Kuh-book]). This proves the named hypothesis `Singularity.T3HRSmall.CompletionIsAlgClosed`. The completion is a complete normed field with an ultrametric norm (`Valued.toNormedField`), and `L` is dense in it. So `isAlgClosed_of_denseRange` applies. -/
theorem completionIsAlgClosed_holds : T3HRSmall.CompletionIsAlgClosed.{u} := by
  intro L _ _ _ _
  let := T3CompletionDegree.rankOne (Valued.v : Valuation (UniformSpace.Completion L) ℝ≥0)
  let := Valued.toNormedField (UniformSpace.Completion L) ℝ≥0
  let := (UniformSpace.Completion.coeRingHom : L →+* UniformSpace.Completion L).toAlgebra
  exact isAlgClosed_of_denseRange (K := L) UniformSpace.Completion.denseRange_coe

/-- **The named statement `HRSmall` holds** (Volume 9, Theorem 7.3.22 of the handbook, which gives Theorem 7.3.12 in the setting of `HRSmall`, with Proposition 7.3.18). For each `p` and `r`, `Singularity.T3Assembly.HRSmall p r` holds with no hypothesis. The proof is `Singularity.T3HRSmall.hrSmall` with `completionIsAlgClosed_holds`. -/
theorem hrSmall_holds {p r : ℕ} : T3Assembly.HRSmall.{u} p r :=
  T3HRSmall.hrSmall completionIsAlgClosed_holds

end T3CompletionAlgClosed

end Singularity
