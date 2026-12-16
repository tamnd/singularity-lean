/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.CorankZeroValues
import Singularity.Monomialization.Wild.ResidueSection

/-!
# The residue section with the error in the ideal

Part 1 of item O3b of the plan for Statement M, the completion part of the first claim after
Statement 16.5.6 of Volume 10 of the handbook. Let `C = (R; x; y; W)` be a regular local chart of
`L`, `θ` its étale generator and `θ₁` the residue section of `exists_residueSection`, with `B`
the local ring of `k[y, W, θ₁]` and `T` the local ring of `k[z, θ, θ₁]`. Then for every `f ∈ R`
and every `N` there is a polynomial `c` over `B` with

  `f - c(x) = ∑_{|ν| = N} s_ν x^ν`, with every `s_ν ∈ T`.

So the error of the expansion lies in the ideal `(x_1, ..., x_r)^N` of `T`, and not only has
small absolute value. The ideal is `(x_1, ..., x_r)^N`; the ideal `(x_1 ⋯ x_r)^N` would be false
already for `f = 1 / (1 - x_1)`.

The proof is the induction of `exists_expansion` with the tail kept in the form
`∑_{|ν| = N} s_ν x^ν`: each `s_ν` is `d_ν + ∑_i x_i h_{ν,i}` with `d_ν ∈ B` and `h_{ν,i} ∈ T`
(`exists_expansion_one`), the terms `d_ν x^ν` go into `c`, and the terms `h_{ν,i} x^{ν + e_i}`
form the tail of order `N + 1`.

## Main results

* `exists_expansion_antidiagonal`: the expansion of an element of `T` with the error in
  `(x_1, ..., x_r)^N T`.
* `exists_residueSection_ideal`: the first claim after Statement 16.5.6 with the error in the
  ideal, for a regular local chart.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial NNReal Finset

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Expansion

variable (C : Chart k κ) {θ θ₁ : HahnSeries ℝ κ}

/-- The monomial `X^ν` of exponent `ν : Fin r → ℕ` evaluates at `x` to `∏ i, x_i ^ ν i`. -/
theorem eval_monomial_equivFunOnFinite (ν : Fin C.r → ℕ) (a : HahnSeries ℝ κ) :
    MvPolynomial.eval C.z (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν) a) =
      a * ∏ i, C.z i ^ ν i := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

/-- **The expansion with the error in the ideal.** If `θ - θ₁ = ∑ x_i h_i` with `h_i ∈ T`, then
every `g ∈ T` is `c(x) + ∑_{|ν| = N} s_ν x^ν` with `c` a polynomial over the residue section `B`
and every `s_ν ∈ T`. -/
theorem exists_expansion_antidiagonal (hz : ∀ i, absVal (C.z i) < 1)
    (hcoord : ∀ m, absVal (C.coord m) ≤ 1) (hθ : absVal θ ≤ 1) (hθ₁ : absVal θ₁ ≤ 1)
    (hθθ₁ : ∃ h : Fin C.r → HahnSeries ℝ κ, (∀ i, h i ∈ expansionRing C θ θ₁) ∧
      θ = θ₁ + ∑ i, C.z i * h i)
    {g : HahnSeries ℝ κ} (hg : g ∈ expansionRing C θ θ₁) (N : ℕ) :
    ∃ c : MvPolynomial (Fin C.r) (HahnSeries ℝ κ), (∀ α, c.coeff α ∈ sectionRing C θ₁) ∧
      ∃ s : (Fin C.r → ℕ) → HahnSeries ℝ κ, (∀ ν, s ν ∈ expansionRing C θ θ₁) ∧
        g = MvPolynomial.eval C.z c +
          ∑ ν ∈ Nat.antidiagonalTuple C.r N, s ν * ∏ i, C.z i ^ ν i := by
  classical
  set T := expansionRing C θ θ₁
  set B := sectionRing C θ₁
  induction N with
  | zero =>
    refine ⟨0, fun _ => by simp [B.zero_mem], fun _ => g, fun _ => hg, ?_⟩
    simp [Nat.antidiagonalTuple_zero_right]
  | succ N ih =>
    obtain ⟨c, hc, s, hs, hge⟩ := ih
    choose d hd h hh hdh using fun ν => exists_expansion_one C hz hcoord hθ hθ₁ hθθ₁ (hs ν)
    set A := Nat.antidiagonalTuple C.r N
    let φ : (Fin C.r → ℕ) × Fin C.r → Fin C.r → ℕ := fun x => x.1 + Pi.single x.2 1
    have hφ : ∀ x ∈ A ×ˢ (univ : Finset (Fin C.r)), φ x ∈ Nat.antidiagonalTuple C.r (N + 1) := by
      intro x hx
      have h1 := Nat.mem_antidiagonalTuple.1 (mem_product.1 hx).1
      rw [Nat.mem_antidiagonalTuple]
      simp [φ, sum_add_distrib, h1]
    refine ⟨c + ∑ ν ∈ A, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν) (d ν),
      fun β => ?_, fun ν => ∑ x ∈ (A ×ˢ univ).filter (fun x => φ x = ν), h x.1 x.2,
      fun ν => T.sum_mem fun x _ => hh _ _, ?_⟩
    · simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, MvPolynomial.coeff_sum]
      refine B.add_mem (hc β) (B.sum_mem fun ν _ => ?_)
      rw [MvPolynomial.coeff_monomial]
      split_ifs
      exacts [hd ν, B.zero_mem]
    have htail : ∑ ν ∈ Nat.antidiagonalTuple C.r (N + 1),
        (∑ x ∈ (A ×ˢ univ).filter (fun x => φ x = ν), h x.1 x.2) * ∏ i, C.z i ^ ν i =
        ∑ ν ∈ A, ∑ i, h ν i * ∏ j, C.z j ^ φ (ν, i) j := by
      calc _ = ∑ x ∈ A ×ˢ (univ : Finset (Fin C.r)), h x.1 x.2 * ∏ j, C.z j ^ φ x j := by
            rw [← sum_fiberwise_of_maps_to hφ]
            refine sum_congr rfl fun ν _ => ?_
            rw [sum_mul]
            refine sum_congr rfl fun x hx => ?_
            rw [(mem_filter.1 hx).2]
        _ = _ := sum_product _ _ _
    rw [htail, map_add, map_sum, add_assoc, hge]
    congr 1
    rw [← sum_add_distrib]
    refine sum_congr rfl fun ν _ => ?_
    rw [eval_monomial_equivFunOnFinite, hdh ν, add_mul, sum_mul]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [φ, prod_pow_add_single]
    ring

end Expansion

section Chart

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- **The residue section with the error in the ideal** (the first claim after Statement 16.5.6,
item O3b part 1). Let `C = (R; x; y; W)` be a regular local chart of `L`. There is a standard
étale presentation `(z, θ, G)` of `R`, and the specialization `G₀` of `G` along `x_1 ⋯ x_r = 0`
has a simple root `θ₁` with `|θ - θ₁| < 1`. For every `f ∈ R` and every `N` there is a polynomial
`c` over the local ring `B` of `k[y, W, θ₁]` with `f - c(x) = ∑_{|ν| = N} s_ν x^ν`, where every
`s_ν` lies in the local ring `T` of `k[z, θ, θ₁]`. -/
theorem exists_residueSection_ideal [IsAlgClosed (HahnSeries ℝ κ)]
    (hC : IsRegularLocalChart L C) :
    ∃ θ ∈ C.ring, ∃ (G G₀ : (HahnSeries ℝ κ)[X]) (θ₁ : HahnSeries ℝ κ),
      (∀ n, G.coeff n ∈ Algebra.adjoin k (Set.range C.coord)) ∧ G.Monic ∧ G.eval θ = 0 ∧
      absVal (G.derivative.eval θ) = 1 ∧
      C.ring = localRing (Algebra.adjoin k (insert θ (Set.range C.coord))) ∧
      (∀ n, G₀.coeff n ∈ Algebra.adjoin k (Set.range (Sum.elim C.y C.w))) ∧ G₀.Monic ∧
      (∀ n, ∃ h : Fin C.r → HahnSeries ℝ κ,
        (∀ i, h i ∈ Algebra.adjoin k (Set.range C.coord)) ∧
          G.coeff n - G₀.coeff n = ∑ i, C.z i * h i) ∧
      G₀.eval θ₁ = 0 ∧ absVal (G₀.derivative.eval θ₁) = 1 ∧ absVal (θ - θ₁) < 1 ∧
      C.ring ≤ expansionRing C θ θ₁ ∧
      ∀ f ∈ C.ring, ∀ N : ℕ,
        ∃ c : MvPolynomial (Fin C.r) (HahnSeries ℝ κ), (∀ α, c.coeff α ∈ sectionRing C θ₁) ∧
          ∃ s : (Fin C.r → ℕ) → HahnSeries ℝ κ, (∀ ν, s ν ∈ expansionRing C θ θ₁) ∧
            f = MvPolynomial.eval C.z c +
              ∑ ν ∈ Nat.antidiagonalTuple C.r N, s ν * ∏ i, C.z i ^ ν i := by
  obtain ⟨θ, hθR, hcoeff, hder, hR⟩ := IsRegularLocalChart.exists_minpoly_root hC
  set F := IntermediateField.adjoin k (Set.range C.coord)
  have hint : IsIntegral F θ := by
    by_contra h
    rw [minpoly.eq_zero h, derivative_zero, map_zero, map_zero] at hder
    exact zero_ne_one hder
  set G := (minpoly F θ).map (algebraMap F (HahnSeries ℝ κ))
  have hGS : ∀ n, G.coeff n ∈ Algebra.adjoin k (Set.range C.coord) := fun n => by
    rw [coeff_map]; exact hcoeff n
  have hGm : G.Monic := (minpoly.monic hint).map _
  have hGθ : G.eval θ = 0 := by rw [eval_map_algebraMap, minpoly.aeval]
  have hG' : absVal (G.derivative.eval θ) = 1 := by
    rw [derivative_map, eval_map_algebraMap]; exact hder
  have hz := hC.absVal_z_lt_one
  have hcoord : ∀ m, absVal (C.coord m) ≤ 1 := fun m =>
    absVal_le_one_of_mem_localRing hC.model.2.2.2 (IsRegularLocalChart.coord_mem hC m)
  have hθ : absVal θ ≤ 1 := absVal_le_one_of_mem_localRing hC.model.2.2.2 hθR
  obtain ⟨G₀, θ₁, hG₀S, hG₀m, hdiff, hG₀θ₁, hG₀', hθθ₁, hexp⟩ :=
    exists_specialization C hz hcoord hθ hGS hGm hGθ hG'
  have hθ₁ : absVal θ₁ ≤ 1 := by
    rw [show θ₁ = θ - (θ - θ₁) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le hθ hθθ₁.le)
  have hle : C.ring ≤ expansionRing C θ θ₁ := by
    rw [hR]
    exact localRing_mono (Algebra.adjoin_mono (Set.subset_insert _ _))
  exact ⟨θ, hθR, G, G₀, θ₁, hGS, hGm, hGθ, hG', hR, hG₀S, hG₀m, hdiff, hG₀θ₁, hG₀', hθθ₁, hle,
    fun f hf N => exists_expansion_antidiagonal C hz hcoord hθ hθ₁ hexp (hle hf) N⟩

end Chart

end Singularity.Monomialization
