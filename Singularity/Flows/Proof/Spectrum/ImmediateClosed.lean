/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Singularity.Flows.Proof.Action.AxSenTateLarge
import Singularity.Flows.Proof.Spectrum.RootApproximation

/-!
# Immediate spherically complete extensions are algebraically closed

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), input (f)
of step ET. Let `K ⊆ M` with `K` algebraically closed, let each nonzero `x ∈ M` have an element
of `K` at distance less than `|x|`, let `(M, w)` be spherically complete, and let `w` take every
value in `ℝ≥0`. Then `M` is algebraically closed.

Let `P` be an irreducible polynomial over `M` and `y` a root of `P` in an algebraically closed
field `S` into which `M` maps keeping the values. Since `M` is spherically complete, the balls
around the points `c` of `M` of radius `|y - c|` meet, and a common point `c₀` is a nearest
point of `M` to `y`. If `y ≠ c₀`, take `a ∈ M` with `|a| = |y - c₀|` and write `y = c₀ + a u`,
so that `|u| = 1` and `u` is a root of the nonzero polynomial `P(c₀ + a X)`. Some `r ∈ K` has
`|u - r| < 1` (`Singularity.Spectrum.exists_sub_lt_one_of_eval₂_eq_zero`), and then the point
`c₀ + a r` of `M` lies nearer to `y` than `c₀`. So `y = c₀` is a root of `P` in `M`.

The field `S` is the algebraic closure of `M` with the spectral norm. As `w` takes the value
`2`, it is not trivial, and a spherically complete field is complete
(`Singularity.Arc.completeSpace_of_isSphericallyComplete`). The spectral norm on an algebraic
extension of a complete nonarchimedean field is a nonarchimedean field norm extending the norm of
the field (`spectralNorm.normedField`, `isNonarchimedean_spectralNorm`, `spectralNorm_extends`),
so its valuation extends `w`.

## Main results

* `Singularity.Spectrum.exists_valuation_algebraicClosure`: the valuation of a spherically
  complete field extends to its algebraic closure.
* `Singularity.Spectrum.isAlgClosed_of_map`: the closedness for a map into an algebraically
  closed field keeping the values.
* `Singularity.Spectrum.isAlgClosed_of_isSphericallyComplete`: the closedness.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

namespace Singularity.Spectrum

variable {K M : Type*} [Field K] [Field M] [Algebra K M] [IsAlgClosed K] {w : Valuation M ℝ≥0}

/-- **The valuation on the algebraic closure.** Let `(M, w)` be spherically complete with `w` not
trivial. Then the valuation of the spectral norm of the algebraic closure of `M` extends `w`. -/
theorem exists_valuation_algebraicClosure (hsc : IsSphericallyComplete w)
    (hw : ∃ x, w x ≠ 0 ∧ w x ≠ 1) :
    ∃ v : Valuation (AlgebraicClosure M) ℝ≥0, ∀ x, v (algebraMap M _ x) = w x := by
  obtain ⟨x₀, hx₀, hx₁⟩ := hw
  let : Valued M ℝ≥0 := Valued.mk' w
  have : (Valued.v : Valuation M ℝ≥0).IsNontrivial := ⟨⟨x₀, hx₀, hx₁⟩⟩
  have : CompleteSpace M := Arc.completeSpace_of_isSphericallyComplete hsc
  let := T3CompletionDegree.rankOne (Valued.v : Valuation M ℝ≥0)
  let := Valued.toNormedField M ℝ≥0
  have hnorm : ∀ x : M, ‖x‖ = w x := fun x => T3CompletionDegree.norm_eq x
  have : IsUltrametricDist M := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (Valued.isNonarchimedean_norm (L := M) (Γ₀ := ℝ≥0))
  let : NontriviallyNormedField M := NontriviallyNormedField.ofNormNeOne
    ⟨x₀, (Valuation.ne_zero_iff w).1 hx₀, by rw [hnorm]; exact_mod_cast hx₁⟩
  let := spectralNorm.normedField M (AlgebraicClosure M)
  have : IsUltrametricDist (AlgebraicClosure M) :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm
  refine ⟨NormedField.valuation, fun x => NNReal.eq ?_⟩
  exact (spectralNorm_extends x).trans (hnorm x)

/-- **Closedness through a map keeping the values.** Let `M` be an immediate extension of the
algebraically closed field `K`, let `(M, w)` be spherically complete with `w` taking every value,
and let `f : M →+* S` keep the values, with `S` algebraically closed. Then `M` is algebraically
closed. -/
theorem isAlgClosed_of_map {S : Type*} [Field S] [IsAlgClosed S] {v : Valuation S ℝ≥0}
    (hsc : IsSphericallyComplete w) (hw : Function.Surjective w)
    (him : ∀ x : M, x ≠ 0 → ∃ c : K, w (x - algebraMap K M c) < w x) (f : M →+* S)
    (hf : ∀ x, v (f x) = w x) : IsAlgClosed M := by
  refine IsAlgClosed.of_exists_root M fun P _ hP => ?_
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_eval₂_eq_zero f P hP.degree_pos.ne'
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : M, ∀ c, w (c₀ - c) ≤ v (y - f c) :=
    hsc.exists_forall (fun c => c) (fun c => v (y - f c)) fun c c' => by
      change w (c - c') ≤ max (v (y - f c)) (v (y - f c'))
      rw [← hf, map_sub f, ← sub_sub_sub_cancel_left (f c') (f c) y, max_comm]
      exact v.map_sub _ _
  have hbest : ∀ c, v (y - f c₀) ≤ v (y - f c) := fun c => by
    have h := v.map_add (y - f c) (f (c - c₀))
    rw [hf, map_sub f, sub_add_sub_cancel] at h
    exact h.trans (max_le le_rfl ((w.map_sub_swap c c₀).trans_le (hc₀ c)))
  by_cases hyc : y = f c₀
  · refine ⟨c₀, f.injective ?_⟩
    rw [map_zero, ← hy, hyc, eval₂_at_apply]
  have hd : v (y - f c₀) ≠ 0 := (Valuation.ne_zero_iff v).2 (sub_ne_zero.2 hyc)
  obtain ⟨a, ha⟩ := hw (v (y - f c₀))
  have ha0 : a ≠ 0 := fun h => hd (by rw [← ha, h, map_zero])
  obtain ⟨u, hu⟩ : ∃ u, f a * u = y - f c₀ :=
    ⟨(y - f c₀) / f a, mul_div_cancel₀ _ ((map_ne_zero f).2 ha0)⟩
  have hu1 : v u = 1 := by
    have h := congrArg v hu
    rw [map_mul, hf, ha] at h
    exact (mul_eq_left₀ hd).1 h
  have hQ : (P.comp (C a * X + C c₀)).eval₂ f u = 0 := by
    rw [eval₂_comp, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_C, hu, sub_add_cancel, hy]
  have hQ0 : P.comp (C a * X + C c₀) ≠ 0 := fun h => by
    have hdeg := congrArg natDegree h
    rw [natDegree_comp, natDegree_add_C, natDegree_C_mul_X a ha0, mul_one,
      natDegree_zero] at hdeg
    exact hP.natDegree_pos.ne' hdeg
  obtain ⟨r, hr⟩ := exists_sub_lt_one_of_eval₂_eq_zero him f hf hu1.le hQ0 hQ
  have hkey : y - f (c₀ + a * algebraMap K M r) = f a * (u - f (algebraMap K M r)) := by
    rw [map_add, map_mul, mul_sub, hu]
    ring
  have hlt := hbest (c₀ + a * algebraMap K M r)
  rw [hkey, map_mul, hf, ha] at hlt
  exact absurd hlt (not_le.2 (mul_lt_of_lt_one_right (pos_iff_ne_zero.2 hd) hr))

/-- **Immediate spherically complete extensions are algebraically closed.** Let `M` be an
immediate extension of the algebraically closed field `K`: each nonzero `x ∈ M` has `c ∈ K` with
`|x - c| < |x|`. If `(M, w)` is spherically complete and `w` takes every value in `ℝ≥0`, then
`M` is algebraically closed. -/
theorem isAlgClosed_of_isSphericallyComplete (hsc : IsSphericallyComplete w)
    (hw : Function.Surjective w)
    (him : ∀ x : M, x ≠ 0 → ∃ c : K, w (x - algebraMap K M c) < w x) : IsAlgClosed M := by
  obtain ⟨x, hx⟩ := hw 2
  have hx₀ : w x ≠ 0 := by
    rw [hx]
    exact two_ne_zero
  have hx₁ : w x ≠ 1 := by
    rw [hx]
    norm_num
  obtain ⟨v, hv⟩ := exists_valuation_algebraicClosure hsc ⟨x, hx₀, hx₁⟩
  exact isAlgClosed_of_map hsc hw him (algebraMap M (AlgebraicClosure M)) hv

end Singularity.Spectrum
