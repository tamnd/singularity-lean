/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Tate.NewtonLimit

/-!
# Changing the field and approximating a Newton system

For the proof of Statement F (issue #1434), two tools for the common zeros of a family of restricted
series `F = (F_1, ..., F_j)` in `j` variables.

First, let `φ : K →+* L` be a ring homomorphism of ultrametric normed fields with `‖φ x‖ = ‖x‖`.
Mapping a series along `φ` keeps the norms of its coefficients and commutes with partial
derivatives. When `K` is complete, the values and the Jacobian matrix of the mapped family at
`φ ∘ a` are the images of those of `F` at `a`, for `a` in the closed unit polydisc.

Second, let `G` be a second family whose coefficients are within `ε` of those of `F`. On the closed
unit polydisc the values and the Jacobian entries of `G` are within `ε` of those of `F`, and the
Jacobian determinants differ by at most `ε M^j` when all coefficients have norm at most `M ≥ 1`. So
if `ε M^j < c`, the Newton bounds for `F` with constants `M` and `c` hold for `G` as well.

## Main results

* `Singularity.Tate.eval_map_of_norm_map`: `F^φ(φ ∘ a) = φ(F(a))`.
* `Singularity.Tate.jacobianAt_map`: the Jacobian matrix of the mapped family.
* `Singularity.Tate.exists_coeff_bound`: a common bound `M ≥ 1` for the coefficients.
* `Singularity.Tate.norm_det_sub_det_le`: `‖det A - det B‖ ≤ ε M^j`.
* `Singularity.Tate.NewtonBounds.of_norm_coeff_sub_le`: the Newton bounds pass to a close family.

## Proof

The map `φ` is an isometry, hence continuous, so it carries the convergent sum defining `F(a)` to
the sum of the images of its terms, which are the terms defining `F^φ(φ ∘ a)`. The coefficient of
`∂F/∂X_k` at `u` is `(u_k + 1)` times a coefficient of `F`, and `φ` respects this formula. The value
at `a` of the difference `G_i - F_i`, and of its partial derivatives, is at most its sup norm, which
is at most `ε`. Expanding both determinants over permutations, each product difference is at most
`ε M^j` by the estimate for products, and the ultrametric inequality bounds the sum. Finally
`c ≤ ‖det J_F‖ ≤ max (‖det J_G‖, ‖det J_F - det J_G‖)` and the second term is below `c`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

noncomputable section

namespace Singularity.Tate

open Polydisc

variable {j : ℕ}

section Map

/-- Partial derivatives commute with mapping the coefficients along a ring homomorphism. -/
theorem pderiv_map {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S) (k : Fin j)
    (f : MvPowerSeries (Fin j) R) : pderiv k (map ψ f) = map ψ (pderiv k f) := by
  ext u
  simp [coeff_pderiv, coeff_map]

variable {K L : Type*} [NormedField K] [NormedField L] (φ : K →+* L) (hφ : ∀ x, ‖φ x‖ = ‖x‖)
include hφ

/-- Mapping along a norm preserving ring homomorphism keeps the norms of the coefficients. -/
theorem norm_coeff_map (f : MvPowerSeries (Fin j) K) (u : Fin j →₀ ℕ) :
    ‖coeff u (map φ f)‖ = ‖coeff u f‖ := by
  rw [coeff_map, hφ]

/-- Mapping along a norm preserving ring homomorphism keeps a series restricted. -/
theorem isRestrictedSeries_map {f : MvPowerSeries (Fin j) K} (hf : IsRestrictedSeries f) :
    IsRestrictedSeries (map φ f) := by
  rw [isRestrictedSeries_iff] at hf ⊢
  simpa only [norm_coeff_map φ hφ] using hf

variable [IsUltrametricDist K] [CompleteSpace K]

/-- **Change of field.** For a restricted series `f` over a complete field and a point `a` of the
closed unit polydisc, the mapped series takes the value `φ (f(a))` at `φ ∘ a`. -/
theorem eval_map_of_norm_map {f : MvPowerSeries (Fin j) K} (hf : IsRestrictedSeries f)
    {a : Fin j → K} (ha : ∀ i, ‖a i‖ ≤ 1) :
    eval (fun i => φ (a i)) (map φ f) = φ (eval a f) := by
  have hc : Continuous φ := (AddMonoidHomClass.isometry_of_norm φ hφ).continuous
  have hs := summable_evalTerm one_radius_pos hf (mem_polydisc.2 ha)
  rw [eval, eval, ← (hs.hasSum.map φ hc).tsum_eq]
  refine tsum_congr fun u => ?_
  simp only [Function.comp_apply, evalTerm, Polydisc.monomialValue, coeff_map, map_mul,
    map_finsuppProd, map_pow]

/-- The Jacobian matrix of the mapped family at `φ ∘ a` is the image of the Jacobian matrix. -/
theorem jacobianAt_map [IsUltrametricDist L] {F : Fin j → MvPowerSeries (Fin j) K}
    (hF : ∀ i, IsRestrictedSeries (F i)) {a : Fin j → K} (ha : ∀ i, ‖a i‖ ≤ 1) :
    jacobianAt (fun i => map φ (F i)) (fun k => φ (a k)) = (jacobianAt F a).map φ := by
  ext i k
  simp only [jacobianAt, Matrix.of_apply, Matrix.map_apply, pderiv_map]
  exact eval_map_of_norm_map φ hφ (isRestrictedSeries_pderiv (hF i) k) ha

end Map

section Approx

variable {K : Type*} [NormedField K]

/-- A finite family of restricted series has a common coefficient bound `M ≥ 1`. -/
theorem exists_coeff_bound {ι : Type*} [Fintype ι] {F : ι → MvPowerSeries (Fin j) K}
    (hF : ∀ i, IsRestrictedSeries (F i)) : ∃ M : ℝ, 1 ≤ M ∧ ∀ i u, ‖coeff u (F i)‖ ≤ M := by
  have h0 : 0 ≤ ∑ i, supNorm (F i) := Finset.sum_nonneg fun i _ => supNorm_nonneg (F i)
  refine ⟨1 + ∑ i, supNorm (F i), le_add_of_nonneg_right h0, fun i u => ?_⟩
  calc ‖coeff u (F i)‖ ≤ supNorm (F i) := norm_coeff_le_supNorm (hF i).isBoundedSeries u
    _ ≤ ∑ i, supNorm (F i) :=
      Finset.single_le_sum (fun i _ => supNorm_nonneg (F i)) (Finset.mem_univ i)
    _ ≤ 1 + ∑ i, supNorm (F i) := le_add_of_nonneg_left zero_le_one

variable [IsUltrametricDist K]

/-- **Determinant difference.** If the entries of `A` and `B` have norm at most `M ≥ 1` and differ
by at most `ε`, then `‖det A - det B‖ ≤ ε M^j`. -/
theorem norm_det_sub_det_le {A B : Matrix (Fin j) (Fin j) K} {M ε : ℝ} (hM1 : 1 ≤ M)
    (hA : ∀ i k, ‖A i k‖ ≤ M) (hB : ∀ i k, ‖B i k‖ ≤ M) (hAB : ∀ i k, ‖A i k - B i k‖ ≤ ε)
    (hε : 0 ≤ ε) : ‖A.det - B.det‖ ≤ ε * M ^ j := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg hε (pow_nonneg hM0.le j)) fun π _ => ?_
  have hp : ‖∏ i, A (π i) i - ∏ i, B (π i) i‖ ≤ ε * M ^ j := by
    have h := norm_prod_sub_prod_le Finset.univ (a := fun i => A (π i) i)
      (b := fun i => B (π i) i) (R := fun _ => M) (δ := ε / M) (fun i => hA _ _) (fun i => hB _ _)
      (fun i => by rw [div_mul_cancel₀ _ hM0.ne']; exact hAB _ _) (div_nonneg hε hM0.le)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    exact h.trans (mul_le_mul_of_nonneg_right (div_le_self hε hM1) (pow_nonneg hM0.le j))
  rw [← smul_sub]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, norm_neg]

variable [CompleteSpace K] {F G : Fin j → MvPowerSeries (Fin j) K} {a : Fin j → K} {ε : ℝ}

/-- If the coefficients of `G_i` are within `ε` of those of `F_i`, so are the values on the closed
unit polydisc. -/
theorem norm_valuesAt_sub_le_of_coeff (hF : ∀ i, IsRestrictedSeries (F i))
    (hG : ∀ i, IsRestrictedSeries (G i)) (hε : 0 ≤ ε) (hFG : ∀ i u, ‖coeff u (G i - F i)‖ ≤ ε)
    (ha : ∀ i, ‖a i‖ ≤ 1) (i : Fin j) : ‖valuesAt G a i - valuesAt F a i‖ ≤ ε := by
  show ‖eval a (G i) - eval a (F i)‖ ≤ ε
  rw [← eval_sub one_radius_pos (hG i) (hF i) (mem_polydisc.2 ha)]
  exact (norm_eval_le_supNorm ha ((hG i).isBoundedSeries.sub (hF i).isBoundedSeries)).trans
    (supNorm_le hε (hFG i))

/-- If the coefficients of `G_i` are within `ε` of those of `F_i`, so are the entries of the
Jacobian matrices on the closed unit polydisc. -/
theorem norm_jacobianAt_sub_le_of_coeff (hF : ∀ i, IsRestrictedSeries (F i))
    (hG : ∀ i, IsRestrictedSeries (G i)) (hε : 0 ≤ ε) (hFG : ∀ i u, ‖coeff u (G i - F i)‖ ≤ ε)
    (ha : ∀ i, ‖a i‖ ≤ 1) (i k : Fin j) : ‖jacobianAt G a i k - jacobianAt F a i k‖ ≤ ε := by
  have hB := (hG i).isBoundedSeries.sub (hF i).isBoundedSeries
  simp only [jacobianAt, Matrix.of_apply]
  rw [← eval_sub one_radius_pos (isRestrictedSeries_pderiv (hG i) k)
    (isRestrictedSeries_pderiv (hF i) k) (mem_polydisc.2 ha), ← map_sub]
  exact (norm_eval_le_supNorm ha (isBoundedSeries_pderiv hB k)).trans
    ((supNorm_pderiv_le hB k).trans (supNorm_le hε (hFG i)))

variable {M c : ℝ}

/-- **Newton bounds for a close family.** If `F` satisfies the Newton bounds with constants `M` and
`c`, the restricted family `G` has coefficients at most `M` that are within `ε` of those of `F`, and
`ε M^j < c`, then `G` satisfies the Newton bounds with the same constants. -/
theorem NewtonBounds.of_norm_coeff_sub_le (hN : NewtonBounds F M c)
    (hG : ∀ i, IsRestrictedSeries (G i)) (hGM : ∀ i u, ‖coeff u (G i)‖ ≤ M) (hε : 0 ≤ ε)
    (hFG : ∀ i u, ‖coeff u (G i - F i)‖ ≤ ε) (hεc : ε * M ^ j < c) : NewtonBounds G M c where
  restricted := hG
  coeff_le := hGM
  one_le := hN.one_le
  pos := hN.pos
  le_det a ha := by
    have hd := norm_det_sub_det_le hN.one_le (norm_jacobianAt_le hN.restricted hN.coeff_le ha)
      (norm_jacobianAt_le hG hGM ha) (fun i k => by
        rw [norm_sub_rev]
        exact norm_jacobianAt_sub_le_of_coeff hN.restricted hG hε hFG ha i k) hε
    have hmax : ‖(jacobianAt F a).det‖ ≤
        max ‖(jacobianAt G a).det‖ ‖(jacobianAt F a).det - (jacobianAt G a).det‖ := by
      simpa using IsUltrametricDist.norm_add_le_max (jacobianAt G a).det
        ((jacobianAt F a).det - (jacobianAt G a).det)
    rcases le_max_iff.1 ((hN.le_det a ha).trans hmax) with h | h
    · exact h
    · linarith

end Approx

end Singularity.Tate
