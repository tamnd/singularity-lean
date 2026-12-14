/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1DistanceZero

/-!
# The dominant index theorem from the descent

This file is part of the Lean proof of Target T1 (milestone S10). It assembles the dominant index theorem (DI, `exists_dominantIndex_one`), kernel 13 of the Lean plan, from the negative distance descent (`Singularity.Valuation.T1DistanceNegative`) and the zero distance case (`Singularity.Valuation.T1DistanceZero`). The language of endpoint weights is in `Singularity.Valuation.T1DistanceFrobenius`.

## The setting

There are three fields.

* `K` has the valuation `v` and the graded `p`-basis `x`.
* `N` is immediate over `K`, with the valuation `wN`. The representatives of one Artin-Schreier defect step `℘(θ) = f(t)` are polynomials in `N[X]`, and `t ∈ N`.
* `M` is an extension of `N` with the valuation `wM` that extends `wN`. The field `M` has a value grading `V` (`Singularity.IsValueGrading`), and the image of `N` is in the degree `0`. In Target T1, `M` is a field of Hahn series.

The Frobenius reduced representative `F ∈ M[X]` has `M(F) = {1}`. A representative `f₀ ∈ N[X]` has the image `F + ∑_{a ∈ S} (C_a ^ p - C_a)` in `M[X]`, where the components `C_a` have the nonzero degrees `a ∈ S`. Let `m` be the weight of the index `1` of `F`.

* If `1 < m` (the distance `μ' < 0`), the negative distance descent gives `M(f₀) = {1}`.
* If `m = 1` (the distance `μ' = 0`), all the weights of `f₀` are at most `1`, and the zero distance case gives a representative `g` with `M(g) = {1}`.

## Main results

* `Singularity.endpointWeight_map`: the endpoint weights do not change under an extension of valued fields.
* `Singularity.exists_dominantIndex_one_of_descent`: DI from the descent (kernel 13).

## Hypotheses that the file does not prove

* `hm : 1 ≤ m`: in additive notation the distance of `F` is not positive. This comes from the distance formula (Level 1) and Hensel's lemma (Level 3).
* `hCw`: the bound on the weights of the components `C_a`. This comes from the exact Artin-Schreier distance and the distance formula (Level 1).
* `htie`: the tie theorem for the image of `f₀` (Level 2a).
* `hZ`: the hypotheses `Singularity.ZeroDistanceData` of the zero distance case (Levels 1 and 3).
* The existence of `F`, `S` and `C_a` with the stated properties. This is the Frobenius reduction (`Singularity.exists_frobeniusReduction_isLinearlyDominant`), with the distinct centre values from Level 1, together with the decomposition of the Hahn representative into degrees (Level 3).

Target T1 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Chapter 4, Section 4.4, Theorem 4.4.4.
-/

open Finset Polynomial

namespace Singularity

section Map

variable {N M Γ₀ : Type*} [Field N] [Field M] [Algebra N M] [LinearOrderedCommGroupWithZero Γ₀]
  {wN : Valuation N Γ₀} {wM : Valuation M Γ₀}

/-- **The weights under an extension.** If `wM` extends `wN`, then the endpoint weights of the image of `f` in `M[X]` at the image of `t` are the endpoint weights of `f` at `t`. -/
theorem endpointWeight_map (hNM : ∀ y : N, wM (algebraMap N M y) = wN y) (t : N) (ℓ : Γ₀)
    (f : N[X]) (j : ℕ) :
    endpointWeight wM (algebraMap N M t) ℓ (f.map (algebraMap N M)) j =
      endpointWeight wN t ℓ f j := by
  rw [endpointWeight, endpointWeight, hasseDeriv_map, eval_map, eval₂_hom, hNM]

/-- **Linear dominance under an extension.** If `wM` extends `wN`, then `M(f) = {1}` over `N` if and only if `M(f) = {1}` for the image of `f` over `M`. -/
theorem isLinearlyDominant_map_iff (hNM : ∀ y : N, wM (algebraMap N M y) = wN y) (t : N)
    (ℓ : Γ₀) (f : N[X]) :
    IsLinearlyDominant wM (algebraMap N M t) ℓ (f.map (algebraMap N M)) ↔
      IsLinearlyDominant wN t ℓ f := by
  simp only [IsLinearlyDominant, endpointWeight_map hNM]

end Map

section Assembly

variable {K N M Γ₀ G ι : Type*} [Field K] [Field N] [Field M] [Algebra K N] [Algebra N M]
  [LinearOrderedCommGroupWithZero Γ₀] [Zero G] [Fintype ι] {v : Valuation K Γ₀}
  {wN : Valuation N Γ₀} {wM : Valuation M Γ₀} {p : ℕ} [Fact p.Prime] [CharP N p] [CharP M p]
  {x : ι → K}

/-- **DI from the descent (kernel 13).** Let `x` be a graded `p`-basis of `K`, let `N` be immediate over `K`, and let `wM` on `M` extend `wN`. Let `V` be a value grading of `M` such that the image of `N` is in the degree `0`. Let `f₀ ∈ Rep` have the image `F + ∑_{a ∈ S} (C_a ^ p - C_a)` in `M[X]`, where `S` does not contain the degree `0` and `C_a` has its coefficients in the degree `a`. Let `M(F) = {1}` with the weight `m ≥ 1` of the index `1`. Then some representative `g ∈ Rep` has `M(g) = {1}`, and the weight of the index `1` of `g` is at least `1`. In additive notation, `1` is the only dominant index of `g`, and the distance of `g` is at most `0`.

The hypotheses are not proved in this file.

* `hm : 1 ≤ m` comes from the distance formula (Level 1) and Hensel's lemma (Level 3).
* `hCw` comes from the exact Artin-Schreier distance and the distance formula (Level 1).
* `htie` is the conclusion of the tie theorem for the image of `f₀` (Level 2a). It is used only if `1 < m`.
* `hZ` collects the hypotheses of the zero distance case (Levels 1 and 3). It is used only if `m = 1`. -/
theorem exists_dominantIndex_one_of_descent (hB : GradedPBasis v p x) (hL : ImmediateOver v wN)
    (hNM : ∀ y : N, wM (algebraMap N M y) = wN y) {V : G → AddSubmonoid M}
    (hV : IsValueGrading wM V) (hV0 : ∀ y : N, algebraMap N M y ∈ V 0) {t : N} {ℓ : Γ₀}
    (hℓ : ℓ ≠ 0) {Rep : Set N[X]} (hZ : ZeroDistanceData v wN p t ℓ Rep) {f₀ : N[X]}
    (hf₀Rep : f₀ ∈ Rep) {F : M[X]} {S : Finset G} (hS : (0 : G) ∉ S) {C : G → M[X]}
    (hC : ∀ a ∈ S, ∀ n, (C a).coeff n ∈ V a)
    (hf₀ : f₀.map (algebraMap N M) = F + ∑ a ∈ S, (C a ^ p - C a))
    (hF : IsLinearlyDominant wM (algebraMap N M t) ℓ F)
    (hm : 1 ≤ endpointWeight wM (algebraMap N M t) ℓ F 1)
    (hCw : ∀ a ∈ S, ∀ i, 1 ≤ i → endpointWeight wM (algebraMap N M t) ℓ (C a) i ^ p ≤
      endpointWeight wM (algebraMap N M t) ℓ F 1)
    (htie : ∀ J, 2 ≤ J →
      (∀ j, 1 ≤ j → endpointWeight wN t ℓ f₀ j ≤ endpointWeight wN t ℓ f₀ 1) →
      endpointWeight wN t ℓ f₀ J = endpointWeight wN t ℓ f₀ 1 →
      ∃ y ∈ V 0, wN ((hasseDeriv J f₀).eval t) = wM y ^ p) :
    ∃ g ∈ Rep, IsLinearlyDominant wN t ℓ g ∧ 1 ≤ endpointWeight wN t ℓ g 1 := by
  have hw : ∀ j, endpointWeight wM (algebraMap N M t) ℓ (f₀.map (algebraMap N M)) j =
      endpointWeight wN t ℓ f₀ j := endpointWeight_map hNM t ℓ f₀
  rcases eq_or_lt_of_le hm with hm1 | hm1
  · -- The distance `μ' = 0`: the zero distance case.
    refine (exists_isLinearlyDominant_of_zeroDistance hB hL hℓ hZ hf₀Rep fun j hj => ?_).imp
      fun g ⟨hg, hgd, hg1⟩ => ⟨hg, hgd, hg1.ge⟩
    rw [← hw, hf₀]
    exact (endpointWeight_le_of_descent wM hℓ hF hm hCw hj).trans hm1.ge
  · -- The distance `μ' < 0`: the negative distance descent.
    have htieM : ∀ J, 2 ≤ J →
        (∀ j, 1 ≤ j → endpointWeight wM (algebraMap N M t) ℓ (f₀.map (algebraMap N M)) j ≤
          endpointWeight wM (algebraMap N M t) ℓ (f₀.map (algebraMap N M)) 1) →
        endpointWeight wM (algebraMap N M t) ℓ (f₀.map (algebraMap N M)) J =
          endpointWeight wM (algebraMap N M t) ℓ (f₀.map (algebraMap N M)) 1 →
        ∃ y ∈ V 0,
          wM ((hasseDeriv J (f₀.map (algebraMap N M))).eval (algebraMap N M t)) = wM y ^ p := by
      intro J hJ hle heq
      simp only [hw] at hle heq
      obtain ⟨y, hy, hwy⟩ := htie J hJ hle heq
      refine ⟨y, hy, ?_⟩
      rw [hasseDeriv_map, eval_map, eval₂_hom, hNM, hwy]
    obtain ⟨hd, h1⟩ := isLinearlyDominant_of_negativeDescent wM hV (hV0 t) hℓ hS hC hf₀ hF hm1
      hCw htieM
    refine ⟨f₀, hf₀Rep, (isLinearlyDominant_map_iff hNM t ℓ f₀).1 hd, ?_⟩
    rw [← hw, h1]
    exact hm

end Assembly

end Singularity
