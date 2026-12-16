/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.NearLiftBound
import Singularity.Monomialization.OneVariable.UnitStart
import Mathlib.LinearAlgebra.Lagrange

/-!
# Elements over a simple unit root as quotients of unit-ball polynomials

Let `F` be a subfield of `Ω` and `Z` separable over `F`, and let `M` be the minimal polynomial of
`Z` over `F`, which splits in `Ω`, has coefficients of absolute value at most `1` and satisfies
`|M'(Z)| = 1`. Let `θ₀ ∈ F` with `|θ₀| ≤ 1` and `|Z - θ₀| < 1`. Then every `x ∈ F(Z)` with `|x| ≤ 1`
is `P₁(Z) / P₂(Z)` for two polynomials `P₁, P₂` over `F` with coefficients of absolute value at most
`1`, and `|P₂(Z)| = 1`.

## Main results

* `Singularity.Charts.Letter.CoeffsAbsLeOne`: a polynomial over `Ω` has coefficients of absolute
  value at most `1`.
* `Singularity.Charts.Letter.modByMonic_mul_derivative_eq_sum`: for a monic split polynomial `M`
  with distinct roots, `(R M') mod M` is the sum of the `R(w) M / (X - w)` over the roots `w`.
* `Singularity.Charts.Letter.exists_eq_eval_div_eval_of_minpoly`: the quotient form above.

## The proof

The roots of `M` have absolute value at most `1`, and `M'(Z)` is the product of the `Z - w` over the
other roots `w`, so `|Z - w| = 1` for each of them. Put `q = M / (X - θ₀)`. Then
`M = M(θ₀) + (X - θ₀) q`, so `M'(Z) = q(Z) + (Z - θ₀) q'(Z)` gives `|q(Z)| = 1`, and at another root
`w` we get `|q(w)| = |M(θ₀)| ≤ |θ₀ - Z| < 1`. Write `x = p(Z)` with `p` over `F` and choose `N` with
`|M(θ₀)|^N |p(w)| ≤ 1` for every root `w`. With `R = q^N p`, all the values `R(w)` have absolute
value at most `1`, so the interpolation formula bounds the coefficients of `P₁ = (R M') mod M`. Put
`P₂ = q^N M'`. Then `P₁(Z) = R(Z) M'(Z) = x P₂(Z)` and `|P₂(Z)| = 1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Charts.Letter

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- A polynomial over `Ω` has coefficients of absolute value at most `1`. -/
def CoeffsAbsLeOne (G : Polynomial (HahnSeries ℝ κ)) : Prop :=
  ∀ i, absVal (G.coeff i) ≤ 1

namespace CoeffsAbsLeOne

variable {G : Polynomial (HahnSeries ℝ κ)}

/-- The polynomials with coefficients of absolute value at most `1` are those lifting to the closed
unit ball of `Ω`. -/
theorem iff_mem_lifts :
    CoeffsAbsLeOne G ↔ G ∈ lifts (absVal (κ := κ)).integer.subtype := by
  rw [lifts_iff_coeff_lifts]
  refine forall_congr' fun i => ⟨fun h => ⟨⟨G.coeff i, h⟩, rfl⟩, ?_⟩
  rintro ⟨c, hc⟩
  rw [← hc]
  exact c.2

/-- The derivative of a polynomial with coefficients of absolute value at most `1` has the same
property. -/
theorem derivative (hG : CoeffsAbsLeOne G) : CoeffsAbsLeOne (Polynomial.derivative G) :=
  absVal_coeff_derivative_le hG

/-- Dividing a polynomial with coefficients of absolute value at most `1` by `X - a` with `|a| ≤ 1`
keeps this property. -/
theorem divByMonic_X_sub_C (hG : CoeffsAbsLeOne G) {a : HahnSeries ℝ κ} (ha : absVal a ≤ 1) :
    CoeffsAbsLeOne (G /ₘ (X - C a)) := by
  obtain ⟨G₀, rfl⟩ := (mem_lifts _).1 (iff_mem_lifts.1 hG)
  have hX : X - C a = (X - C (⟨a, ha⟩ : (absVal (κ := κ)).integer)).map
      (absVal (κ := κ)).integer.subtype := by
    simp
  rw [iff_mem_lifts, hX, ← map_divByMonic _ (monic_X_sub_C _)]
  exact (mem_lifts _).2 ⟨_, rfl⟩

end CoeffsAbsLeOne

/-- **Interpolation at the roots.** Let `M` be monic and split with distinct roots. For every
polynomial `R`, the remainder of `R M'` modulo `M` is the sum of the `R(w) M / (X - w)` over the
roots `w` of `M`. -/
theorem modByMonic_mul_derivative_eq_sum {L : Type*} [Field L] [DecidableEq L] {M : L[X]}
    (hm : M.Monic) (hs : M.Splits) (hn : M.roots.Nodup) (R : L[X]) :
    (R * derivative M) %ₘ M = ∑ w ∈ M.roots.toFinset, C (R.eval w) * (M /ₘ (X - C w)) := by
  have hM0 : M ≠ 0 := hm.ne_zero
  have hcard : M.roots.toFinset.card = M.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hn, hs.natDegree_eq_card_roots]
  have hroot : ∀ w ∈ M.roots, (X - C w) * (M /ₘ (X - C w)) = M := fun w hw =>
    mul_divByMonic_eq_iff_isRoot.2 (isRoot_of_mem_roots hw)
  refine eq_of_degree_sub_lt_of_eval_finset_eq M.roots.toFinset ?_ fun z hz => ?_
  · rw [hcard, ← mem_degreeLT]
    refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun w _ => ?_)
    · rw [mem_degreeLT, ← degree_eq_natDegree hM0]
      exact degree_modByMonic_lt _ hm
    · rw [← smul_eq_C_mul]
      refine Submodule.smul_mem _ _ ?_
      rw [mem_degreeLT, ← degree_eq_natDegree hM0]
      exact degree_divByMonic_lt _ _ hM0 (by rw [degree_X_sub_C]; exact zero_lt_one)
  have hz' := Multiset.mem_toFinset.1 hz
  have hzM : M.eval z = 0 := (isRoot_of_mem_roots hz').eq_zero
  rw [modByMonic_eq_sub_mul_div _ M, eval_finsetSum, Finset.sum_eq_single z]
  · simp only [eval_sub, eval_mul, hzM, zero_mul, sub_zero, eval_C]
    congr 1
    conv_lhs => rw [← hroot z hz']
    simp [derivative_mul]
  · intro w hw hwz
    have h := congrArg (eval z) (hroot w (Multiset.mem_toFinset.1 hw))
    rw [eval_mul, hzM, eval_sub, eval_X, eval_C] at h
    rw [eval_mul, eval_C, (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 (Ne.symm hwz)), mul_zero]
  · exact fun h => absurd hz h

/-- **Simple-root quotient.** Let `Z` be separable over a subfield `F` of `Ω`, with minimal
polynomial `M` split in `Ω`, of coefficients of absolute value at most `1` and with `|M'(Z)| = 1`.
Let `θ₀ ∈ F` with `|θ₀| ≤ 1` and `|Z - θ₀| < 1`. Then every `x ∈ F(Z)` with `|x| ≤ 1` is
`P₁(Z) / P₂(Z)` for polynomials `P₁, P₂` with coefficients in `F` of absolute value at most `1`, and
`|P₂(Z)| = 1`. -/
theorem exists_eq_eval_div_eval_of_minpoly {F : IntermediateField k (HahnSeries ℝ κ)}
    {Z x : HahnSeries ℝ κ} (hsep : IsSeparable F Z)
    (hspl : ((minpoly F Z).map (algebraMap F (HahnSeries ℝ κ))).Splits)
    (hM : CoeffsAbsLeOne ((minpoly F Z).map (algebraMap F (HahnSeries ℝ κ))))
    (hd : absVal (((minpoly F Z).map (algebraMap F (HahnSeries ℝ κ))).derivative.eval Z) = 1)
    {θ₀ : HahnSeries ℝ κ} (hθ₀ : θ₀ ∈ F) (hθ₀1 : absVal θ₀ ≤ 1) (hZθ₀ : absVal (Z - θ₀) < 1)
    (hx : x ∈ F ⊔ IntermediateField.adjoin k {Z}) (hx1 : absVal x ≤ 1) :
    ∃ P₁ P₂ : Polynomial (HahnSeries ℝ κ), (∀ i, P₁.coeff i ∈ F) ∧ CoeffsAbsLeOne P₁ ∧
      (∀ i, P₂.coeff i ∈ F) ∧ CoeffsAbsLeOne P₂ ∧ absVal (P₂.eval Z) = 1 ∧
      x = P₁.eval Z / P₂.eval Z := by
  classical
  have hZi : IsIntegral F Z := hsep.isIntegral
  have hm₀ : (minpoly F Z).Monic := minpoly.monic hZi
  set M := (minpoly F Z).map (algebraMap F (HahnSeries ℝ κ)) with hMdef
  have hm : M.Monic := hm₀.map _
  have hM0 : M ≠ 0 := hm.ne_zero
  have hMZ : M.eval Z = 0 := by rw [hMdef, eval_map, ← aeval_def, minpoly.aeval]
  have hn : M.roots.Nodup := nodup_roots (Polynomial.Separable.map hsep)
  have hZr : Z ∈ M.roots := (mem_roots hM0).2 hMZ
  have hw1 : ∀ w ∈ M.roots, absVal w ≤ 1 := fun w hw =>
    absVal_le_one_of_aeval_eq_zero hm₀ (fun i => by simpa [hMdef] using hM i)
      (by rw [aeval_def, ← eval_map]; exact (isRoot_of_mem_roots hw).eq_zero)
  have hZ1 : absVal Z ≤ 1 := hw1 Z hZr
  -- The other roots are at distance `1` from `Z`.
  have hdist : ∀ w ∈ M.roots, w ≠ Z → absVal (Z - w) = 1 := by
    intro w hw hwZ
    have hle : ∀ v ∈ M.roots.erase Z, absVal (Z - v) ≤ 1 := fun v hv =>
      (Valuation.map_sub _ _ _).trans (max_le hZ1 (hw1 v (Multiset.mem_of_mem_erase hv)))
    have hwe : w ∈ M.roots.erase Z := hn.mem_erase_iff.2 ⟨hwZ, hw⟩
    have h1 := hd
    rw [show M.derivative.eval Z = ((M.roots.erase Z).map fun v => Z - v).prod by
        conv_lhs => rw [hspl.eq_prod_roots_of_monic hm]
        exact eval_multiset_prod_X_sub_C_derivative hZr,
      ← Multiset.prod_map_erase hwe, map_mul] at h1
    have hr : absVal (((M.roots.erase Z).erase w).map fun v => Z - v).prod ≤ 1 :=
      (Valuation.mem_integer_iff _ _).1 <| Subring.multiset_prod_mem _ _ fun y hy => by
        obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.1 hy
        exact (Valuation.mem_integer_iff _ _).2 (hle v (Multiset.mem_of_mem_erase hv))
    exact le_antisymm (hle w hwe) (h1.symm.le.trans (mul_le_of_le_one_right zero_le hr))
  -- The quotient `q = M / (X - θ₀)`.
  set q₀ := minpoly F Z /ₘ (X - C (⟨θ₀, hθ₀⟩ : F)) with hq₀def
  set q := q₀.map (algebraMap F (HahnSeries ℝ κ)) with hqdef
  have hqM : q = M /ₘ (X - C θ₀) := by
    rw [hqdef, hq₀def, hMdef, map_divByMonic _ (monic_X_sub_C _)]
    simp
  have hq1 : CoeffsAbsLeOne q := by
    rw [hqM]
    exact hM.divByMonic_X_sub_C hθ₀1
  have hdec : C (M.eval θ₀) + (X - C θ₀) * q = M := by
    rw [hqM, ← modByMonic_X_sub_C_eq_C_eval, modByMonic_add_div]
  have hc : absVal (M.eval θ₀) < 1 := by
    have h := absVal_eval_sub_eval_le M (fun i => (Valuation.mem_integer_iff _ _).2 (hM i))
      hθ₀1 hZ1
    rw [hMZ, sub_zero, Valuation.map_sub_swap] at h
    exact h.trans_lt hZθ₀
  have hqZ : absVal (q.eval Z) = 1 := by
    have hder : M.derivative.eval Z = q.eval Z + (Z - θ₀) * (Polynomial.derivative q).eval Z := by
      conv_lhs => rw [← hdec]
      simp only [derivative_add, derivative_C, derivative_mul, derivative_sub, derivative_X,
        eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_zero, eval_one]
      ring
    have hs : absVal ((Z - θ₀) * (Polynomial.derivative q).eval Z) <
        absVal (M.derivative.eval Z) := by
      rw [map_mul, hd]
      exact mul_lt_one_of_lt_of_le hZθ₀
        (absVal_eval_le hq1.derivative hZ1)
    rw [show q.eval Z = M.derivative.eval Z - (Z - θ₀) * (Polynomial.derivative q).eval Z by
      rw [hder]; ring, Valuation.map_sub_eq_of_lt_left (v := absVal) hs, hd]
  have hqw : ∀ w ∈ M.roots, w ≠ Z → absVal (q.eval w) = absVal (M.eval θ₀) := by
    intro w hw hwZ
    have h := congrArg (eval w) hdec
    rw [eval_add, eval_C, eval_mul, eval_sub, eval_X, eval_C, (isRoot_of_mem_roots hw).eq_zero] at h
    have hwθ : absVal (w - θ₀) = 1 := by
      rw [show w - θ₀ = (Z - θ₀) - (Z - w) by ring,
        Valuation.map_sub_eq_of_lt_right (v := absVal) (by rw [hdist w hw hwZ]; exact hZθ₀),
        hdist w hw hwZ]
    rw [eq_neg_of_add_eq_zero_left h, Valuation.map_neg, map_mul, hwθ, one_mul]
  -- Write `x = p(Z)` with `p` over `F`.
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : F[X], aeval Z p₀ = x := by
    have hle : F ⊔ IntermediateField.adjoin k {Z} ≤
        (IntermediateField.adjoin F {Z}).restrictScalars k :=
      sup_le (fun f hf => (IntermediateField.adjoin F {Z}).algebraMap_mem ⟨f, hf⟩)
        (IntermediateField.adjoin_le_iff.2
          (Set.singleton_subset_iff.2 (IntermediateField.mem_adjoin_simple_self F Z)))
    have hxF : x ∈ (IntermediateField.adjoin F {Z}).toSubalgebra := hle hx
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hZi.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hxF
    exact (AlgHom.mem_range _).1 hxF
  set p := p₀.map (algebraMap F (HahnSeries ℝ κ)) with hpdef
  have hpx : p.eval Z = x := by rw [hpdef, eval_map, ← aeval_def, hp₀]
  -- The exponent `N`.
  set B : ℝ≥0 := M.roots.toFinset.sup fun w => absVal (p.eval w)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, absVal (M.eval θ₀) ^ N * B ≤ 1 := by
    rcases eq_or_ne B 0 with hB | hB
    · exact ⟨0, by simp [hB]⟩
    · obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one (inv_pos.2 (pos_iff_ne_zero.2 hB)) hc
      exact ⟨N, ((NNReal.lt_inv_iff_mul_lt hB).1 hN).le⟩
  have hR : ∀ w ∈ M.roots, absVal ((q ^ N * p).eval w) ≤ 1 := by
    intro w hw
    rw [eval_mul, eval_pow, map_mul, map_pow]
    rcases eq_or_ne w Z with rfl | hwZ
    · rw [hqZ, one_pow, one_mul, hpx]
      exact hx1
    · rw [hqw w hw hwZ]
      exact (mul_le_mul_of_nonneg_left (Finset.le_sup (f := fun w => absVal (p.eval w))
        (Multiset.mem_toFinset.2 hw)) zero_le).trans hN
  have hP₂Z : absVal ((q ^ N * M.derivative).eval Z) = 1 := by
    rw [eval_mul, eval_pow, map_mul, map_pow, hqZ, hd, one_pow, one_mul]
  have hF : ∀ (P₀ : F[X]) (i : ℕ), (P₀.map (algebraMap F (HahnSeries ℝ κ))).coeff i ∈ F :=
    fun P₀ i => by
      rw [coeff_map]
      exact (P₀.coeff i).2
  have e₁ : ((q₀ ^ N * p₀ * derivative (minpoly F Z)) %ₘ minpoly F Z).map
      (algebraMap F (HahnSeries ℝ κ)) = (q ^ N * p * derivative M) %ₘ M := by
    simp only [hqdef, hpdef, hMdef, map_modByMonic _ hm₀, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.derivative_map]
  have e₂ : (q₀ ^ N * derivative (minpoly F Z)).map (algebraMap F (HahnSeries ℝ κ)) =
      q ^ N * derivative M := by
    simp only [hqdef, hMdef, Polynomial.map_mul, Polynomial.map_pow, Polynomial.derivative_map]
  refine ⟨_, _, hF ((q₀ ^ N * p₀ * derivative (minpoly F Z)) %ₘ minpoly F Z), ?_,
    hF (q₀ ^ N * derivative (minpoly F Z)), ?_, ?_, ?_⟩ <;> simp only [e₁, e₂]
  · rw [modByMonic_mul_derivative_eq_sum hm hspl hn, CoeffsAbsLeOne.iff_mem_lifts]
    exact sum_mem fun w hw => mul_mem (C_mem_lifts _
      (⟨_, hR w (Multiset.mem_toFinset.1 hw)⟩ : (absVal (κ := κ)).integer))
      (CoeffsAbsLeOne.iff_mem_lifts.1
        (hM.divByMonic_X_sub_C (hw1 w (Multiset.mem_toFinset.1 hw))))
  · exact CoeffsAbsLeOne.iff_mem_lifts.2 (mul_mem (pow_mem (CoeffsAbsLeOne.iff_mem_lifts.1 hq1) N)
      (CoeffsAbsLeOne.iff_mem_lifts.1 hM.derivative))
  · exact hP₂Z
  · rw [eq_div_iff fun h => by simp [h] at hP₂Z, modByMonic_eq_sub_mul_div _ M]
    simp only [eval_sub, eval_mul, eval_pow, hMZ, zero_mul, sub_zero]
    rw [← hpx]
    ring

end Singularity.Charts.Letter
