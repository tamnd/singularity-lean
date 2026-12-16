/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.IsometricDefs

/-!
# Approximation by the base field

This file is part a of step F26-11 of item F26 of the plan for Statement F (issue #1434), the step `Singularity.Model.TaylorDataHenselApproximation`. It proves the field `exists_approx` of `Singularity.Model.LevelTower.HenselApproximation`: at level `j`, every nonzero `h ∈ K` is approximated by a sum `∑_s b_s a_s^(p^N)` with `b_s` in the base field `k(t_0, ..., t_{j-1})`, each term of absolute value at most `|h|` and the error of absolute value less than `|h|`.

## Main results

* `Singularity.Model.IsGradedPBasis.exists_sum_mul_pow_pow`: the approximation for a graded `p`-basis `t_0, ..., t_{s-1}` of `(K, v)` with `s ≤ j`.
* `Singularity.Model.LevelTower.exists_approx`: the field `exists_approx` of a level tower over a level model.

## The proof

For `N = 0` take `h` itself. For `N + 1`, the graded `p`-basis gives `h ≈ ∑_I t^I c_I^p` with each term at most `|h|`, and induction gives `c_I ≈ ∑_s b_{I,s} a_{I,s}^(p^N)`. Since Frobenius is additive, `t^I c_I^p - t^I (∑_s b_{I,s} a_{I,s}^(p^N))^p = t^I (c_I - ∑_s b_{I,s} a_{I,s}^(p^N))^p`, which is smaller than `|t^I c_I^p| ≤ |h|` when `c_I ≠ 0` and is `0` otherwise. So the family `t^I b_{I,s}^p`, `a_{I,s}` works, and `t^I` lies in the base field since `s ≤ j`. A graded `p`-basis forces `p ≠ 0`: for `p = 0` all its combinations are one element, so every nonzero element would have its absolute value, and `v` would be trivial.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

noncomputable section

namespace Singularity

namespace Model

open Hull

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {p : ℕ} {v : Valuation K ℝ≥0} {n : ℕ}
  {t : Fin n → K} {s j : ℕ}

namespace IsGradedPBasis

/-- The monomials of a graded `p`-basis lie in the base field. -/
theorem prod_mem_baseField (hs : s ≤ j) (I : BaseIndex n s → Fin p) :
    (∏ m : BaseIndex n s, t m.1 ^ (I m : ℕ)) ∈ baseField k t j :=
  prod_mem fun m _ => pow_mem (IntermediateField.subset_adjoin k _
    (Set.mem_image_of_mem t (show (m.1 : ℕ) < j from lt_of_lt_of_le m.2 hs))) _

/-- A graded `p`-basis of a nontrivially valued field forces `p ≠ 0`. -/
theorem ne_zero_char (h : IsGradedPBasis p v t s) (hv : v.IsNontrivial) : p ≠ 0 := by
  rintro rfl
  obtain ⟨x, hx0, hx1⟩ := hv
  have key : ∀ g : K, g ≠ 0 → v g = v (∑ I : BaseIndex n s → Fin 0,
      (∏ m : BaseIndex n s, t m.1 ^ (I m : ℕ))) := by
    intro g hg
    obtain ⟨a, ha⟩ := h.exists_valuation_sub_lt hg
    simp only [pow_zero, mul_one] at ha
    rw [Valuation.map_sub_swap] at ha
    exact (Valuation.map_eq_of_sub_lt v ha).symm
  have hx : x ≠ 0 := fun h0 => hx0 (by rw [h0, map_zero])
  exact hx1 ((key x hx).trans ((key 1 one_ne_zero).symm.trans (map_one v)))

/-- **Approximation by the base field.** If `t_0, ..., t_{s-1}` is a graded `p`-basis of `(K, v)`
with `s ≤ j`, every `g ∈ K` is a sum `∑_i b_i a_i^(p^N)` with `b_i ∈ k(t_0, ..., t_{j-1})`, each
term at most `|g|`, up to an error less than `|g|` when `g ≠ 0`. -/
theorem exists_sum_mul_pow_pow [CharP K p] (h : IsGradedPBasis p v t s) (hv : v.IsNontrivial)
    (hs : s ≤ j) (N : ℕ) (g : K) :
    ∃ (r : ℕ) (b a : Fin r → K), (∀ i, b i ∈ baseField k t j) ∧
      (∀ i, v (b i * a i ^ p ^ N) ≤ v g) ∧
        (g ≠ 0 → v (g - ∑ i, b i * a i ^ p ^ N) < v g) := by
  have hp : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right (h.ne_zero_char hv)
  have := Fact.mk hp
  induction N generalizing g with
  | zero =>
    refine ⟨1, fun _ => 1, fun _ => g, fun _ => one_mem _, fun _ => by simp, fun hg => ?_⟩
    simpa using (Valuation.pos_iff v).2 hg
  | succ N ih =>
    rcases eq_or_ne g 0 with rfl | hg
    · exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun h0 => (h0 rfl).elim⟩
    obtain ⟨c, hc⟩ := h.exists_valuation_sub_lt hg
    set mon : (BaseIndex n s → Fin p) → K := fun I => ∏ m : BaseIndex n s, t m.1 ^ (I m : ℕ)
      with hmon
    have hsum : v (∑ I, mon I * c I ^ p) = v g := by
      rw [Valuation.map_sub_swap] at hc
      exact Valuation.map_eq_of_sub_lt v hc
    have hterm : ∀ I, v (mon I * c I ^ p) ≤ v g := fun I => hsum ▸ h.valuation_le c I
    choose r b a hb hle hlt using fun I => ih (c I)
    -- the approximation of `c I` and its error
    set S : (BaseIndex n s → Fin p) → K := fun I => ∑ i, b I i * a I i ^ p ^ N with hS
    have hSle : ∀ I, v (S I) ≤ v (c I) := fun I =>
      Valuation.map_sum_le v fun i _ => hle I i
    have herr : ∀ I, v (mon I * (c I - S I) ^ p) < v g := by
      intro I
      have hgpos : 0 < v g := (Valuation.pos_iff v).2 hg
      rcases eq_or_ne (c I) 0 with h0 | h0
      · have h1 := hSle I
        rw [h0, map_zero] at h1
        rw [(Valuation.zero_iff v).1 (le_zero_iff.1 h1), h0, sub_zero, zero_pow hp.ne_zero,
          mul_zero, map_zero]
        exact hgpos
      · have hmon0 : v (mon I) ≠ 0 := by
          rw [Ne, Valuation.zero_iff]
          exact Finset.prod_ne_zero_iff.2 fun m _ => pow_ne_zero _ (h.ne_zero m)
        calc v (mon I * (c I - S I) ^ p) = v (mon I) * v (c I - S I) ^ p := by
              rw [map_mul, map_pow]
          _ < v (mon I) * v (c I) ^ p := by
              refine mul_lt_mul_of_pos_left ?_ (pos_iff_ne_zero.2 hmon0)
              exact pow_lt_pow_left₀ (hlt I h0) (by positivity) hp.ne_zero
          _ = v (mon I * c I ^ p) := by rw [map_mul, map_pow]
          _ ≤ v g := hterm I
    -- the new family, indexed by the sigma type and then by `Fin`
    let σ := Σ I : BaseIndex n s → Fin p, Fin (r I)
    let e := Fintype.equivFin σ
    let b' : σ → K := fun q => mon q.1 * b q.1 q.2 ^ p
    let a' : σ → K := fun q => a q.1 q.2
    have hval : ∀ q : σ,
        b' q * a' q ^ p ^ (N + 1) = mon q.1 * (b q.1 q.2 * a q.1 q.2 ^ p ^ N) ^ p := by
      intro q
      simp only [b', a', pow_succ, pow_mul, mul_pow]
      ring
    have htot : ∑ q : σ, b' q * a' q ^ p ^ (N + 1) = ∑ I, mon I * S I ^ p := by
      simp_rw [hval, hS, sum_pow_char, Finset.mul_sum]
      exact Fintype.sum_sigma _
    refine ⟨Fintype.card σ, b' ∘ e.symm, a' ∘ e.symm, fun i => ?_, fun i => ?_, fun _ => ?_⟩
    · exact mul_mem (prod_mem_baseField hs _) (pow_mem (hb _ _) _)
    · simp only [Function.comp_apply]
      rw [hval, map_mul, map_pow]
      calc v (mon (e.symm i).1) * v (b (e.symm i).1 (e.symm i).2 *
              a (e.symm i).1 (e.symm i).2 ^ p ^ N) ^ p
            ≤ v (mon (e.symm i).1) * v (c (e.symm i).1) ^ p := by
              gcongr
              exact hle _ _
          _ = v (mon (e.symm i).1 * c (e.symm i).1 ^ p) := by rw [map_mul, map_pow]
          _ ≤ v g := hterm _
    · have hre : ∑ i, (b' ∘ e.symm) i * (a' ∘ e.symm) i ^ p ^ (N + 1) =
          ∑ q : σ, b' q * a' q ^ p ^ (N + 1) :=
        e.symm.sum_comp (fun q => b' q * a' q ^ p ^ (N + 1))
      rw [hre, htot]
      have hsplit : g - ∑ I, mon I * S I ^ p =
          (g - ∑ I, mon I * c I ^ p) + ∑ I, mon I * (c I - S I) ^ p := by
        simp_rw [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
        ring
      rw [hsplit]
      exact Valuation.map_add_lt v hc
        (Valuation.map_sum_lt v ((Valuation.pos_iff v).2 hg).ne' fun I _ => herr I)

end IsGradedPBasis

namespace LevelTower

variable {P : Type u} [Field P] [Algebra k P] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P}
  {hj : j ≤ n} {κ : QuotientKind} {S : PowerSeriesModel p w η t j}
  {W β : Fin j → MvPowerSeries (Fin j) P} {E : BigIsometricExtension k w} [ExpChar E.Q p]

/-- **The field `exists_approx`** of `HenselApproximation`, for a level tower over a level model:
every nonzero `h ∈ K` is approximated by a sum `∑_s b_s a_s^(p^N)` with `b_s` in the base field. -/
theorem exists_approx [CharP K p] (hS : IsLevelModel k p v w η t s j hj κ S W β)
    (L : LevelTower S hj W E) (h : K) (N : ℕ) (hh : h ≠ 0) :
    ∃ (r : ℕ) (b a : Fin r → K), (∀ s, b s ∈ baseField k t j) ∧
      (∀ s, E.val (L.η' (b s * a s ^ p ^ N)) ≤ E.val (L.η' h)) ∧
        E.val (L.η' (h - ∑ s, b s * a s ^ p ^ N)) < E.val (L.η' h) := by
  have hv : ∀ x, E.val (L.η' x) = v x := fun x => (L.valuation_η' x).trans (hS.valuation_η x)
  obtain ⟨r, b, a, hb, hle, hlt⟩ := hS.stateFrame.isGradedPBasis.exists_sum_mul_pow_pow (k := k)
    hS.stateFrame.isNontrivial hS.le N h
  exact ⟨r, b, a, hb, fun i => by rw [hv, hv]; exact hle i, by rw [hv, hv]; exact hlt hh⟩

end LevelTower

end Model

end Singularity
