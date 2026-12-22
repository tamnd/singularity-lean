/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.RingTheory.Polynomial.Vieta
import Singularity.Valuation.T3DenseGenerator

/-!
# Values of the coefficients of a split polynomial

This file is part of item F33 of the plan for the proof of Statement F (issue #1434). Let `v`
be a valuation with values in `ℝ≥0` on a field `Ω` and `q = ∏ i, (X - s i)` with `n` roots. Up to
sign, the coefficient `q_k` of `X^k` is the sum of the products of `n - k` roots. So
`v (q_0) = ∏ i, v (s i)`; if every root has value at least `δ` then `v (q_k) δ^k ≤ v (q_0)`;
and if the `k > 0` roots in a set `S` have value below `δ`, the product over the other roots
dominates the sum for `q_k`, so `v (q_0) < v (q_k) δ^k`.

A valuation on an algebraic extension `K` of `B` is determined by its restriction to `B` when
that is not trivial and its Cauchy sequences converge: as a real absolute value it extends the
norm of `B`, so it is the spectral norm of `K` over `B`.

## Main results

* `Singularity.Spectrum.valuation_coeff_zero_prod_X_sub_C`: the constant coefficient.
* `Singularity.Spectrum.valuation_coeff_mul_pow_le_coeff_zero`: the bound for large roots.
* `Singularity.Spectrum.exists_valuation_coeff_zero_lt`: the strict bound when a root is small.
* `Singularity.Spectrum.eq_of_comap_eq_of_isAlgebraic`: uniqueness of the extension of a
  complete valuation to an algebraic extension.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

namespace Singularity.Spectrum

section Roots

variable {Ω ι : Type*} [Field Ω] [Fintype ι] (v : Valuation Ω ℝ≥0) (s : ι → Ω)

/-- The coefficients of `∏ i, (X - s i)` as sums of products of roots, up to sign. -/
private theorem coeff_prod_X_sub_C_eq_sum {k : ℕ} (hk : k ≤ Fintype.card ι) :
    (∏ i, (X - Polynomial.C (s i))).coeff k =
      ∑ t ∈ Finset.univ.powersetCard (Fintype.card ι - k), ∏ i ∈ t, -s i := by
  simp only [sub_eq_add_neg, ← map_neg Polynomial.C]
  exact Finset.prod_X_add_C_coeff _ _ hk

omit [Fintype ι] in
private theorem valuation_prod_neg (t : Finset ι) : v (∏ i ∈ t, -s i) = ∏ i ∈ t, v (s i) := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => Valuation.map_neg _ _

/-- **The constant coefficient.** Its value is the product of the values of the roots. -/
theorem valuation_coeff_zero_prod_X_sub_C :
    v ((∏ i, (X - Polynomial.C (s i))).coeff 0) = ∏ i, v (s i) := by
  rw [coeff_prod_X_sub_C_eq_sum s (Nat.zero_le _), Nat.sub_zero, ← Finset.card_univ,
    Finset.powersetCard_self, Finset.sum_singleton, valuation_prod_neg]

/-- **Large roots.** If every root has value at least `δ`, the coefficient of `X^k` times `δ^k`
has value at most the constant coefficient. -/
theorem valuation_coeff_mul_pow_le_coeff_zero {δ : ℝ≥0} (hs : ∀ i, δ ≤ v (s i)) {k : ℕ}
    (hk : k ≤ Fintype.card ι) :
    v ((∏ i, (X - Polynomial.C (s i))).coeff k) * δ ^ k ≤
      v ((∏ i, (X - Polynomial.C (s i))).coeff 0) := by
  classical
  rw [valuation_coeff_zero_prod_X_sub_C, coeff_prod_X_sub_C_eq_sum s hk]
  rcases eq_or_ne δ 0 with rfl | hδ
  · rcases k.eq_zero_or_pos with rfl | hk0
    · simp only [pow_zero, mul_one, Nat.sub_zero, ← Finset.card_univ, Finset.powersetCard_self,
        Finset.sum_singleton, valuation_prod_neg, le_rfl]
    · simp [zero_pow hk0.ne']
  rw [← le_div_iff₀ (pow_pos (pos_iff_ne_zero.2 hδ) k)]
  refine Valuation.map_sum_le _ fun t ht => ?_
  obtain ⟨-, htc⟩ := Finset.mem_powersetCard.1 ht
  rw [valuation_prod_neg, le_div_iff₀ (pow_pos (pos_iff_ne_zero.2 hδ) k),
    ← Finset.prod_mul_prod_compl t]
  refine mul_le_mul_right ?_ _
  have hc : (tᶜ).card = k := by rw [Finset.card_compl, htc]; omega
  exact hc ▸ Finset.pow_card_le_prod _ _ _ fun i _ => hs i

/-- A strict product bound in `ℝ≥0` over a nonempty finite set. -/
private theorem prod_lt_prod_nnreal {σ : Type*} {t : Finset σ} {f g : σ → ℝ≥0}
    (ht : t.Nonempty) (h : ∀ i ∈ t, f i < g i) : ∏ i ∈ t, f i < ∏ i ∈ t, g i := by
  classical
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact mul_lt_mul'' (h a (Finset.mem_cons_self a t))
      (ih fun i hi => h i (Finset.mem_cons_of_mem hi)) zero_le zero_le

/-- **A small root.** If some root has value below `δ > 0`, then for some `0 < k ≤ n` the
coefficient of `X^k` times `δ^k` has value above the constant coefficient. -/
theorem exists_valuation_coeff_zero_lt {δ : ℝ≥0} (hδ : 0 < δ) (h : ∃ i, v (s i) < δ) :
    ∃ k, 0 < k ∧ k ≤ Fintype.card ι ∧ v ((∏ i, (X - Polynomial.C (s i))).coeff 0) <
      v ((∏ i, (X - Polynomial.C (s i))).coeff k) * δ ^ k := by
  classical
  set S := Finset.univ.filter fun i => v (s i) < δ
  set T := Sᶜ
  have hS : S.Nonempty := let ⟨i, hi⟩ := h; ⟨i, by simpa [S] using hi⟩
  have hT : ∀ i ∈ T, δ ≤ v (s i) := fun i hi => by simpa [T, S] using hi
  have hk : S.card ≤ Fintype.card ι := Finset.card_le_univ S
  have hTc : T.card = Fintype.card ι - S.card := Finset.card_compl S
  have hA : 0 < ∏ i ∈ T, v (s i) :=
    Finset.prod_pos fun i hi => hδ.trans_le (hT i hi)
  have hcoeff : v ((∏ i, (X - Polynomial.C (s i))).coeff S.card) = ∏ i ∈ T, v (s i) := by
    rw [coeff_prod_X_sub_C_eq_sum s hk, ← valuation_prod_neg v s T]
    refine Valuation.map_sum_eq_of_lt _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hTc⟩)
      fun t ht => ?_
    obtain ⟨ht, hne⟩ := Finset.mem_sdiff.1 ht
    obtain ⟨-, htc⟩ := Finset.mem_powersetCard.1 ht
    have hne : t ≠ T := fun e => hne (Finset.mem_singleton.2 e)
    have h1 := Finset.card_sdiff_add_card_inter t T
    have h2 := Finset.card_sdiff_add_card_inter T t
    rw [Finset.inter_comm] at h2
    have hd : (t \ T).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset]
      exact fun hsub => hne (Finset.eq_of_subset_of_card_le hsub (by omega))
    have hlt : ∏ i ∈ t \ T, v (s i) < δ ^ (T \ t).card := by
      rw [show (T \ t).card = (t \ T).card by omega, ← Finset.prod_const]
      refine prod_lt_prod_nnreal hd fun i hi => ?_
      have : i ∈ S := by simpa [T] using (Finset.mem_sdiff.1 hi).2
      simpa [S] using this
    have hle : δ ^ (T \ t).card ≤ ∏ i ∈ T \ t, v (s i) :=
      Finset.pow_card_le_prod _ _ _ fun i hi => hT i (Finset.mem_sdiff.1 hi).1
    rw [valuation_prod_neg, valuation_prod_neg, ← Finset.prod_inter_mul_prod_sdiff t T,
      ← Finset.prod_inter_mul_prod_sdiff T t, Finset.inter_comm T t]
    refine mul_lt_mul_of_pos_left (hlt.trans_le hle) (Finset.prod_pos fun i hi => ?_)
    exact hδ.trans_le (hT i (Finset.mem_inter.1 hi).2)
  refine ⟨S.card, hS.card_pos, hk, ?_⟩
  rw [hcoeff, valuation_coeff_zero_prod_X_sub_C, ← Finset.prod_mul_prod_compl S, mul_comm]
  refine mul_lt_mul_of_pos_left ?_ hA
  rw [← Finset.prod_const]
  exact prod_lt_prod_nnreal hS fun i hi => by simpa [S] using hi

end Roots

/-- **Uniqueness of the extension.** Let `K` be algebraic over `B`, with a valuation `wB` on `B`
that is not trivial and for which every Cauchy sequence converges. Two valuations on `K` that
restrict to `wB` are equal. -/
theorem eq_of_comap_eq_of_isAlgebraic {B K : Type*} [Field B] [Field K] [Algebra B K]
    [Algebra.IsAlgebraic B K] {wB : Valuation B ℝ≥0} (hc : IsSequentiallyComplete wB)
    (hnt : ∃ b, wB b ≠ 0 ∧ wB b ≠ 1) {v₁ v₂ : Valuation K ℝ≥0}
    (h₁ : v₁.comap (algebraMap B K) = wB) (h₂ : v₂.comap (algebraMap B K) = wB) : v₁ = v₂ := by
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
  have key : ∀ w : Valuation K ℝ≥0, w.comap (algebraMap B K) = wB →
      ∀ y, (w y : ℝ) = spectralNorm B K y := by
    intro w hw y
    let f : AbsoluteValue K ℝ :=
      { toFun := fun y => (w y : ℝ)
        map_mul' := fun a b => by simp
        nonneg' := fun _ => NNReal.coe_nonneg _
        eq_zero' := fun _ => by simp
        add_le' := fun a b => by
          exact_mod_cast (w.map_add a b).trans (max_le le_self_add le_add_self) }
    refine spectralNorm_unique_field_norm_ext (f := f) (fun b => ?_) y
    change (w (algebraMap B K b) : ℝ) = ‖b‖
    rw [hnorm, ← hw]
    rfl
  exact Valuation.ext fun y => NNReal.coe_injective ((key v₁ h₁ y).trans (key v₂ h₂ y).symm)

end Singularity.Spectrum
