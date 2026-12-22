/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Large.Close
import Singularity.Flows.Proof.Spectrum.RootCoefficients

/-!
# Roots of perturbed integral polynomials

This file is part of item F41 of the plan for the proof of Statement F (issue #1434), the residue
step of the branch-point argument for `ResiduePointsCountable`. Let `v` be a valuation with
values in `ℝ≥0` on an algebraically closed field `P`, and let `μ` be a monic polynomial over `P`
whose coefficients have value at most `1`. Move each coefficient of `μ` by less than `1`. Then
every root `y` of the new polynomial `μ'` with `v y ≤ 1` lies within less than `1` of a root of
`μ`. So these roots have only finitely many residues, those of the roots of `μ`.

Indeed `μ(y) = (μ - μ')(y)` is a sum of terms of value less than `1`, so `v (μ y) < 1`, and a
monic polynomial with integral coefficients that is small at `y` has a root close to `y`
(`Singularity.LargeField.exists_root_sub_lt_one`).

The coefficients of `μ` are integral when `μ` is the minimal polynomial of an element `x` with
`v x ≤ 1` over a complete field: the valuation of an algebraic extension of a complete field is
its spectral norm, the spectral norm of `x` is the spectral value of its minimal polynomial, and
a monic polynomial has spectral value at most `1` exactly when its coefficients have norm at most
`1` (`spectralValue_le_one_iff`).

## Main results

* `Singularity.Spectrum.exists_root_sub_lt_one_of_coeff_sub_lt`: a root of value at most `1` of
  a perturbed monic integral polynomial lies near a root of the polynomial.
* `Singularity.Spectrum.exists_root_sub_lt_one_of_map`: the same for the images of a monic
  polynomial under two ring maps that are close on its coefficients.
* `Singularity.Spectrum.valuation_coeff_minpoly_le_one`: the minimal polynomial over a complete
  field of an element of value at most `1` has coefficients of value at most `1`.
-/

open NNReal Polynomial

namespace Singularity.Spectrum

section Perturb

variable {P : Type*} [Field P] [IsAlgClosed P] {v : Valuation P ℝ≥0}

omit [IsAlgClosed P] in
/-- A monic polynomial evaluated in the form of `Singularity.LargeField.exists_root_sub_lt_one`. -/
private theorem eval_eq_of_monic {μ : P[X]} (hμ : μ.Monic) (y : P) :
    μ.eval y = y ^ μ.natDegree + ∑ i : Fin μ.natDegree, μ.coeff i * y ^ (i : ℕ) := by
  conv_lhs => rw [hμ.as_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => μ.coeff i * y ^ i)]
  simp [eval_finsetSum]

/-- **Roots of a perturbed polynomial.** Let `μ` be monic with coefficients of value at most `1`,
and let each coefficient of `μ'` differ from that of `μ` by less than `1`. Then every root `y`
of `μ'` with `v y ≤ 1` lies within less than `1` of a root of `μ`. -/
theorem exists_root_sub_lt_one_of_coeff_sub_lt {μ μ' : P[X]} (hμ : μ.Monic)
    (hb : ∀ i, v (μ.coeff i) ≤ 1) (hμ' : ∀ i, v (μ'.coeff i - μ.coeff i) < 1) {y : P}
    (hy : v y ≤ 1) (hy' : μ'.IsRoot y) : ∃ z ∈ μ.roots, v (z - y) < 1 := by
  have hlt : v (μ.eval y) < 1 := by
    have h : μ.eval y =
        ∑ i ∈ Finset.range ((μ - μ').natDegree + 1), (μ - μ').coeff i * y ^ i := by
      rw [← eval_eq_sum_range, eval_sub, hy'.eq_zero, sub_zero]
    rw [h]
    refine Valuation.map_sum_lt v one_ne_zero fun i _ => ?_
    rw [map_mul, map_pow, coeff_sub, Valuation.map_sub_swap]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hy)).trans_lt (hμ' i)
  rw [eval_eq_of_monic hμ] at hlt
  obtain ⟨z, hz, hzy⟩ := LargeField.exists_root_sub_lt_one
    (b := fun i : Fin μ.natDegree => μ.coeff i) (fun i => hb i) hy hlt
  refine ⟨z, (mem_roots hμ.ne_zero).2 ?_, hzy⟩
  rw [IsRoot, eval_eq_of_monic hμ]
  exact hz

/-- **Roots under two close maps.** Let `μ` be monic over `K`, and let `φ ψ : K →+* P` be ring
maps with `v (φ e) ≤ 1` and `v (ψ e - φ e) < 1` for every coefficient `e` of `μ`. Then every root
`y` of `ψ(μ)` with `v y ≤ 1` lies within less than `1` of a root of `φ(μ)`. -/
theorem exists_root_sub_lt_one_of_map {K : Type*} [Field K] (φ ψ : K →+* P) {μ : K[X]}
    (hμ : μ.Monic) (hb : ∀ i, v (φ (μ.coeff i)) ≤ 1)
    (hφψ : ∀ i, v (ψ (μ.coeff i) - φ (μ.coeff i)) < 1) {y : P} (hy : v y ≤ 1)
    (hy' : (μ.map ψ).IsRoot y) : ∃ z ∈ (μ.map φ).roots, v (z - y) < 1 :=
  exists_root_sub_lt_one_of_coeff_sub_lt (hμ.map φ) (fun i => by rw [coeff_map]; exact hb i)
    (fun i => by rw [coeff_map, coeff_map]; exact hφψ i) hy hy'

end Perturb

/-- **Integral minimal polynomials.** Let `K` be algebraic over `B`, with a valuation `wB` on `B`
that is not trivial and for which every Cauchy sequence converges, and let `w` be a valuation on
`K` that restricts to `wB`. If `w x ≤ 1`, the minimal polynomial of `x` over `B` has coefficients
of value at most `1`: `w` is the spectral norm, and the spectral norm of `x` is the spectral
value of its minimal polynomial. -/
theorem valuation_coeff_minpoly_le_one {B K : Type*} [Field B] [Field K] [Algebra B K]
    [Algebra.IsAlgebraic B K] {wB : Valuation B ℝ≥0} (hc : IsSequentiallyComplete wB)
    (hnt : ∃ b, wB b ≠ 0 ∧ wB b ≠ 1) {w : Valuation K ℝ≥0}
    (hw : w.comap (algebraMap B K) = wB) {x : K} (hx : w x ≤ 1) (n : ℕ) :
    wB ((minpoly B x).coeff n) ≤ 1 := by
  obtain ⟨b₀, hb₀, hb₁⟩ := hnt
  let : Valued B ℝ≥0 := Valued.mk' wB
  have : (Valued.v : Valuation B ℝ≥0).IsNontrivial := ⟨⟨b₀, hb₀, hb₁⟩⟩
  have : CompleteSpace B := T3DenseGenerator.completeSpace_of_isSequentiallyComplete hc
  let := T3CompletionDegree.rankOne (Valued.v : Valuation B ℝ≥0)
  let := Valued.toNormedField B ℝ≥0
  have hnorm : ∀ b : B, ‖b‖ = wB b := fun b => T3CompletionDegree.norm_eq b
  have : IsUltrametricDist B := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (Valued.isNonarchimedean_norm (L := B) (Γ₀ := ℝ≥0))
  let : NontriviallyNormedField B := NontriviallyNormedField.ofNormNeOne
    ⟨b₀, (Valuation.ne_zero_iff wB).1 hb₀, by rw [hnorm]; exact_mod_cast hb₁⟩
  let f : AbsoluteValue K ℝ :=
    { toFun := fun y => (w y : ℝ)
      map_mul' := fun a b => by simp
      nonneg' := fun _ => NNReal.coe_nonneg _
      eq_zero' := fun _ => by simp
      add_le' := fun a b => by
        exact_mod_cast (w.map_add a b).trans (max_le le_self_add le_add_self) }
  have hspec : (w x : ℝ) = spectralNorm B K x := by
    refine spectralNorm_unique_field_norm_ext (f := f) (fun b => ?_) x
    change (w (algebraMap B K b) : ℝ) = ‖b‖
    rw [hnorm, ← hw]
    rfl
  have hle : spectralValue (minpoly B x) ≤ 1 := by
    change spectralNorm B K x ≤ 1
    rw [← hspec]
    exact_mod_cast hx
  have hcoeff := (spectralValue_le_one_iff (minpoly.monic (Algebra.IsIntegral.isIntegral x))).1
    hle n
  rw [hnorm] at hcoeff
  exact_mod_cast hcoeff

end Singularity.Spectrum
