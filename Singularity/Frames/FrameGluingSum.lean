/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.FrameGluing
import Singularity.Frames.StableIdeals

/-!
# Gluing in the patching system of a frame: the sum of the two models

This file proves the second step of the proof of P1 (gluing, Question 11.3.4 of Volume 10 of the handbook) for the patching system `G(A)` of a link frame `A`. After the first step (`LinkFrame.FrameSystem.exists_rat_level`) a PL function `ψ` on `L_S` satisfies `|a| = e^{d (ψ - c)} |b|` on `L_S` for stable ideals `a` and `b` of the cube frame `A_S`, a positive integer `d` and a level `c`. For two models `s` and `t` of `M_S` the candidate glued model is

  `r = s b^N + t a^N`.

It is a stable ideal of `A_S` (Proposition 11.1.5(3)), and `|r| = max(|s| |b|^N, |t| |a|^N)` on `L_S`, since norms are multiplicative and turn sums into maxima. The norms of `s` and `t` are positive and continuous on the compact space `L_S`, so they are at least `e^{-M}` for some `M`, and they are at most `1`. Since `|a|^N = e^{N d (ψ - c)} |b|^N`, the first term of the maximum wins on `ψ ≤ c - ε` and the second on `ψ ≥ c + ε` as soon as `N d ε ≥ M`.

## Main results

* `Singularity.BethPoint.idealNorm_sup_mul_pow`: `|s b^N + t a^N| = max(|s| |b|^N, |t| |a|^N)`.
* `Singularity.LinkFrame.FrameSystem.exists_exp_neg_le_idealNorm`: the norm of a model of `M_S` is bounded below by `e^{-M}` on `L_S`.
* `Singularity.LinkFrame.FrameSystem.exists_sum_model`: P.b2, the model `r = s b^N + t a^N` with `|r| = |s| |b|^N` on `ψ ≤ c - ε` and `|r| = |t| |a|^N` on `ψ ≥ c + ε` once `N d ε ≥ M`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

namespace BethPoint

variable {X : AlgebraicGeometry.Scheme.{u}}

/-- The norm of `s b^N + t a^N` is `max(|s| |b|^N, |t| |a|^N)`. -/
theorem idealNorm_sup_mul_pow (w : BethPoint X) (s t a b : X.IdealSheafData) (N : ℕ) :
    w.idealNorm (s * b ^ N ⊔ t * a ^ N) =
      max (w.idealNorm s * w.idealNorm b ^ N) (w.idealNorm t * w.idealNorm a ^ N) := by
  rw [idealNorm_sup, idealNorm_mul, idealNorm_mul, idealNorm_pow, idealNorm_pow]

end BethPoint

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

namespace FrameSystem

open Patching Patching.PatchingSystem

variable {p : ℕ} (G : A.FrameSystem p) {S : Finset Var}

/-- The norm of a model `s` of `M_S` is at least `e^{-M}` on `L_S` for some `M`: `log |s|` is a log function, so it is continuous on the compact space `L_S` and bounded below. -/
theorem exists_exp_neg_le_idealNorm (s : G.sys.M S) :
    ∃ M : ℝ, ∀ z, Real.exp (-M) ≤ (G.cubeLink S z).1.idealNorm (G.cubeIdeal s) := by
  obtain ⟨m, hm⟩ := (isCompact_range (G.sys.continuous_of_mem (G.sys.logFn_mem s))).bddBelow
  refine ⟨-m, fun z => ?_⟩
  have h : m ≤ G.sys.logFn s z := hm ⟨z, rfl⟩
  rw [G.logFn_eq_cube] at h
  rw [neg_neg]
  exact (Real.exp_le_exp.2 h).trans_eq
    (Real.exp_log (idealNorm_pos (G.isStable_cubeIdeal s) (G.cubeLink S z).1))

/-- **P.b2**, the sum of two models for P1 on `G(A)`. Let `a` and `b` be stable ideals of the cube frame `A_S` with `|a| = e^{d (ψ - c)} |b|` on `L_S` (as given by `exists_rat_level`), and let `s` and `t` be models of `M_S`. There is `M` such that for every `N` and `ε` with `M ≤ N d ε` the stable ideal `r = s b^N + t a^N` of `A_S` is a model with `|r| = max(|s| |b|^N, |t| |a|^N)` on `L_S`, `|r| = |s| |b|^N` where `ψ ≤ c - ε` and `|r| = |t| |a|^N` where `ψ ≥ c + ε`. -/
theorem exists_sum_model (ψ : G.sys.PLFun S) (c : ℝ) (d : ℕ)
    {a b : (G.cube S).frame.X.IdealSheafData} (ha : (G.cube S).frame.IsStable a)
    (hb : (G.cube S).frame.IsStable b)
    (h : ∀ z, (G.cubeLink S z).1.idealNorm a =
      Real.exp ((d : ℝ) * (ψ.eval z - c)) * (G.cubeLink S z).1.idealNorm b)
    (s t : G.sys.M S) :
    ∃ M : ℝ, ∀ (N : ℕ) (ε : ℝ), M ≤ N * d * ε → ∃ r : G.sys.M S,
      G.cubeIdeal r = G.cubeIdeal s * b ^ N ⊔ G.cubeIdeal t * a ^ N ∧
      (∀ z, (G.cubeLink S z).1.idealNorm (G.cubeIdeal r) =
        max ((G.cubeLink S z).1.idealNorm (G.cubeIdeal s) * (G.cubeLink S z).1.idealNorm b ^ N)
          ((G.cubeLink S z).1.idealNorm (G.cubeIdeal t) * (G.cubeLink S z).1.idealNorm a ^ N)) ∧
      (∀ z, ψ.eval z ≤ c - ε → (G.cubeLink S z).1.idealNorm (G.cubeIdeal r) =
        (G.cubeLink S z).1.idealNorm (G.cubeIdeal s) * (G.cubeLink S z).1.idealNorm b ^ N) ∧
      (∀ z, c + ε ≤ ψ.eval z → (G.cubeLink S z).1.idealNorm (G.cubeIdeal r) =
        (G.cubeLink S z).1.idealNorm (G.cubeIdeal t) * (G.cubeLink S z).1.idealNorm a ^ N) := by
  obtain ⟨M₁, h₁⟩ := G.exists_exp_neg_le_idealNorm s
  obtain ⟨M₂, h₂⟩ := G.exists_exp_neg_le_idealNorm t
  refine ⟨max M₁ M₂, fun N ε hN => ?_⟩
  obtain ⟨r, hr⟩ := G.exists_cubeIdeal _
    (((G.isStable_cubeIdeal s).mul (hb.pow N)).sup ((G.isStable_cubeIdeal t).mul (ha.pow N)))
  have hnorm : ∀ z, (G.cubeLink S z).1.idealNorm (G.cubeIdeal r) =
      max ((G.cubeLink S z).1.idealNorm (G.cubeIdeal s) * (G.cubeLink S z).1.idealNorm b ^ N)
        ((G.cubeLink S z).1.idealNorm (G.cubeIdeal t) * (G.cubeLink S z).1.idealNorm a ^ N) :=
    fun z => by rw [hr, BethPoint.idealNorm_sup_mul_pow]
  have hNd : (0 : ℝ) ≤ N * d := by positivity
  refine ⟨r, hr, hnorm, fun z hz => ?_, fun z hz => ?_⟩
  all_goals
    set w := (G.cubeLink S z).1
    have hpow : w.idealNorm a ^ N =
        Real.exp (N * d * (ψ.eval z - c)) * w.idealNorm b ^ N := by
      rw [h z, mul_pow, ← Real.exp_nat_mul]
      congr 2
      ring
    have hB : 0 ≤ w.idealNorm b ^ N := pow_nonneg (BethPoint.idealNorm_nonneg _ _) N
    have hs0 : 0 ≤ w.idealNorm (G.cubeIdeal s) := BethPoint.idealNorm_nonneg _ _
    have ht0 : 0 ≤ w.idealNorm (G.cubeIdeal t) := BethPoint.idealNorm_nonneg _ _
    have hs1 : w.idealNorm (G.cubeIdeal s) ≤ 1 := BethPoint.idealNorm_le_one _ _
    have ht1 : w.idealNorm (G.cubeIdeal t) ≤ 1 := BethPoint.idealNorm_le_one _ _
    have hsM : Real.exp (-max M₁ M₂) ≤ w.idealNorm (G.cubeIdeal s) :=
      (Real.exp_le_exp.2 (neg_le_neg (le_max_left _ _))).trans (h₁ z)
    have htM : Real.exp (-max M₁ M₂) ≤ w.idealNorm (G.cubeIdeal t) :=
      (Real.exp_le_exp.2 (neg_le_neg (le_max_right _ _))).trans (h₂ z)
    rw [hnorm z, hpow]
  · -- On `ψ ≤ c - ε` the term `|t| e^{N d (ψ - c)} |b|^N` is at most `e^{-M} |b|^N ≤ |s| |b|^N`.
    have hE : Real.exp (N * d * (ψ.eval z - c)) ≤ Real.exp (-max M₁ M₂) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (show ψ.eval z - c ≤ -ε by linarith) hNd
      linarith
    refine max_eq_left ?_
    calc w.idealNorm (G.cubeIdeal t) * (Real.exp (N * d * (ψ.eval z - c)) * w.idealNorm b ^ N)
        ≤ 1 * (Real.exp (N * d * (ψ.eval z - c)) * w.idealNorm b ^ N) :=
          mul_le_mul_of_nonneg_right ht1 (mul_nonneg (Real.exp_pos _).le hB)
      _ ≤ w.idealNorm (G.cubeIdeal s) * w.idealNorm b ^ N := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right (hE.trans hsM) hB
  · -- On `ψ ≥ c + ε` the factor `|t| e^{N d (ψ - c)}` is at least `e^{-M} e^{M} = 1 ≥ |s|`.
    have hE : Real.exp (max M₁ M₂) ≤ Real.exp (N * d * (ψ.eval z - c)) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (show ε ≤ ψ.eval z - c by linarith) hNd
      linarith
    have h1 : 1 ≤ w.idealNorm (G.cubeIdeal t) * Real.exp (N * d * (ψ.eval z - c)) := by
      calc (1 : ℝ) = Real.exp (-max M₁ M₂) * Real.exp (max M₁ M₂) := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ ≤ _ := mul_le_mul htM hE (Real.exp_pos _).le ht0
    refine max_eq_right ?_
    calc w.idealNorm (G.cubeIdeal s) * w.idealNorm b ^ N ≤ 1 * w.idealNorm b ^ N :=
          mul_le_mul_of_nonneg_right hs1 hB
      _ ≤ (w.idealNorm (G.cubeIdeal t) * Real.exp (N * d * (ψ.eval z - c))) *
          w.idealNorm b ^ N := mul_le_mul_of_nonneg_right h1 hB
      _ = _ := mul_assoc _ _ _

end FrameSystem

end LinkFrame

end Singularity
