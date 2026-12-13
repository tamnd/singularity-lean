/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.KeyChain
import Singularity.Charts.Proof.CorankZeroStable

/-!
# Removing the remainder of a dictionary step

Item LC4b of the proof of Statement C. The dictionary step writes `Q_{i+1}(x) / m'` as `h(ϖ) + ρ`, with `h` a residue minpoly lift and `ρ` a finite sum of small terms `e_t z^{α_t} y_{j₀}^t`. There are two ways to remove `ρ`. When every `z^{α_t}` lies in the ring, `ρ` is a small constant of the ring and `h + ρ` is again a residue minpoly lift. In general, after the level step each term is a monomial, a toric refinement makes the terms adapted, and then `ρ` is an admissible shift of the new level coordinate.

## Main results

* `Charts.IsResidueMinpoly.add_C`: adding a small constant of the ring to a residue minpoly lift.
* `Charts.eval_eq_eval_of_comparable`: absorbing the remainder into `h` when each `z^{α_t}` lies in the ring.
* `Charts.exists_eq_sum_mul_z_of_isAdapted`: an adapted monomial of absolute value `< 1` lies in the ideal `(z)`.
* `Charts.IsMonomialChart.exists_isShiftAdmissible`: a toric refinement makes a small sum of monomials an admissible shift.
* `Charts.IsLevelStepData.exists_isShiftAdmissible`: after the level step and a toric refinement, the remainder is an admissible shift of the level coordinate.
-/

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

/-- **Adding a small constant to a residue minpoly lift.** If `|b| ≤ 1` on the model, `ρ` lies in the ring and `|ρ| < 1`, then `h + ρ` is a residue minpoly lift of `ϖ` when `h` is. `h` has positive degree, since `|h(ϖ)| < 1`, so `h + ρ` is monic. A division `f = h g + q` gives `f = (h + ρ) g + (q - ρ g)`, and `|ρ g_i| < 1` because `|g_i| ≤ 1`. -/
theorem IsResidueMinpoly.add_C {C' : Chart k κ} {ϖ ρ : HahnSeries ℝ κ}
    {h : Polynomial (HahnSeries ℝ κ)} (hh : IsResidueMinpoly C' ϖ h)
    (hA : ∀ a ∈ C'.model, absVal a ≤ 1) (hρ : ρ ∈ C'.ring) (hρ1 : absVal ρ < 1) :
    IsResidueMinpoly C' ϖ (h + Polynomial.C ρ) where
  monic := by
    have hd : 0 < h.natDegree := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      have := hh.absVal_eval_lt_one
      rw [Polynomial.eq_one_of_monic_natDegree_zero hh.monic h0, Polynomial.eval_one,
        map_one] at this
      exact lt_irrefl _ this
    exact Polynomial.Monic.add_of_left hh.monic
      (Polynomial.degree_C_le.trans_lt (Polynomial.natDegree_pos_iff_degree_pos.1 hd))
  coeff_mem i := by
    rw [Polynomial.coeff_add, Polynomial.coeff_C]
    split_ifs
    · exact add_mem (hh.coeff_mem i) hρ
    · rw [add_zero]
      exact hh.coeff_mem i
  absVal_eval_lt_one := by
    rw [Polynomial.eval_add, Polynomial.eval_C]
    exact absVal.map_add_lt hh.absVal_eval_lt_one hρ1
  dvd_of_absVal_lt_one f hf hf1 := by
    obtain ⟨g, q, hg, hq, rfl⟩ := hh.dvd_of_absVal_lt_one f hf hf1
    refine ⟨g, q - Polynomial.C ρ * g, hg, fun i => ⟨?_, ?_⟩, by ring⟩
    · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      exact sub_mem (hq i).1 (mul_mem hρ (hg i))
    · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, sub_eq_add_neg]
      refine absVal.map_add_lt (hq i).2 ?_
      rw [Valuation.map_neg, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le
        (absVal_le_one_of_mem_localRing hA (hg i))) hρ1

/-- **Absorbing the remainder into `h` (comparability).** If each remainder term has its `z`-part in the ring, then `ρ = Σ e_t z^{α_t} y_{j₀}^t` lies in the ring with `|ρ| < 1`, and `h + ρ` is a residue minpoly lift with `v = (h + ρ)(ϖ)`. -/
theorem eval_eq_eval_of_comparable {C' : Chart k κ} (hC' : IsRegularLocalChart L C')
    {j₀ : Fin C'.c} {ϖ v : HahnSeries ℝ κ} {h : Polynomial (HahnSeries ℝ κ)}
    (hh : IsResidueMinpoly C' ϖ h) {T : Finset ℕ} {e : ℕ → HahnSeries ℝ κ}
    {α : ℕ → Fin C'.r → ℤ}
    (he : ∀ t ∈ T, IsUnitIn C'.ring (e t) ∧ absVal (e t * zMonomial C' (α t) * C'.y j₀ ^ t) < 1)
    (hcomp : ∀ t ∈ T, zMonomial C' (α t) ∈ C'.ring)
    (hv : v = h.eval ϖ + ∑ t ∈ T, e t * zMonomial C' (α t) * C'.y j₀ ^ t) :
    ∃ h' : Polynomial (HahnSeries ℝ κ), IsResidueMinpoly C' ϖ h' ∧ v = h'.eval ϖ := by
  refine ⟨h + Polynomial.C (∑ t ∈ T, e t * zMonomial C' (α t) * C'.y j₀ ^ t),
    hh.add_C hC'.model.2.2.2 (sum_mem fun t ht => mul_mem (mul_mem (he t ht).1.1 (hcomp t ht))
      (pow_mem (hC'.y_mem j₀) t)) (absVal.map_sum_lt one_ne_zero fun t ht => (he t ht).2), ?_⟩
  rw [Polynomial.eval_add, Polynomial.eval_C, hv]

/-- An adapted monomial `ψ` with `|ψ| < 1` lies in the ideal `(z)`: `ψ = (ψ / ∏ z) ∏ z` with `ψ / ∏ z` in the ring. If there are no monomial coordinates, a monomial is a unit and `|ψ| < 1` is impossible. -/
theorem exists_eq_sum_mul_z_of_isAdapted {D : Chart k κ} (hD : IsRegularLocalChart L D)
    {ψ : HahnSeries ℝ κ} (hψ : IsAdapted D ψ) (hψ1 : absVal ψ < 1) :
    ∃ g : Fin D.r → HahnSeries ℝ κ, (∀ i, g i ∈ D.ring) ∧ ψ = ∑ i, g i * D.z i := by
  classical
  have hq := hψ.2.2 hψ1
  by_cases hr : Nonempty (Fin D.r)
  · obtain ⟨i₀⟩ := hr
    refine ⟨fun i => if i = i₀ then ψ / (∏ i, D.z i) * ∏ i ∈ Finset.univ.erase i₀, D.z i else 0,
      fun i => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact mul_mem hq (prod_mem fun i _ => hD.z_mem i)
      · exact zero_mem _
    · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ i₀),
        div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun i _ => hD.z_ne_zero i)]
  · have : IsEmpty (Fin D.r) := not_nonempty_iff.1 hr
    obtain ⟨e, he, m, rfl⟩ := hψ.1
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hψ1
    have h1 : absVal (e * e⁻¹) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le
        (absVal_le_one_of_mem_localRing hD.model.2.2.2 he.2.2)) hψ1
    rw [mul_inv_cancel₀ he.2.1, map_one] at h1
    exact absurd h1 (lt_irrefl 1)

/-- **Removing a small sum of monomials.** If each `ψ_t` is a monomial of a monomial chart `S` with `|ψ_t| < 1`, a toric refinement makes them adapted, which puts each in `(z'')`. So `Σ_t ψ_t` is an admissible shift of any level coordinate of the refined chart, with no `y` part. -/
theorem IsMonomialChart.exists_isShiftAdmissible {L' : IntermediateField k (HahnSeries ℝ κ)}
    {S : Chart k κ} (hS : IsMonomialChart L' S) (j₀ : Fin S.c) {T : Finset ℕ}
    {ψ : ℕ → HahnSeries ℝ κ} (hψ : ∀ t ∈ T, IsMonomial S (ψ t) ∧ absVal (ψ t) < 1) :
    ∃ (z'' : Fin S.r → HahnSeries ℝ κ) (w'' : Fin S.s → HahnSeries ℝ κ)
      (M : Matrix (Fin S.r) (Fin S.r) ℕ), IsToricRefinement L' S z'' w'' M ∧
      IsShiftAdmissible (S.refine z'' w'') j₀ (∑ t ∈ T, ψ t) := by
  classical
  obtain ⟨b, hT, -, hx, hα, -, -, had, -⟩ := exists_toricRefinement hS (T.image ψ)
    fun φ hφ => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hφ
      exact (hψ t ht).1
  refine ⟨_, _, _, isToricRefinement_toricChart b hT hx hα, ?_⟩
  have hterm : ∀ t ∈ T, ∃ g : Fin S.r → HahnSeries ℝ κ,
      (∀ i, g i ∈ (toricChart S b).ring) ∧ ψ t = ∑ i, g i * (toricChart S b).z i := fun t ht =>
    exists_eq_sum_mul_z_of_isAdapted hT.toIsRegularLocalChart
      (had _ (Finset.mem_image_of_mem _ ht)) (hψ t ht).2
  choose! G hG hGeq using hterm
  refine ⟨fun i => ∑ t ∈ T, G t i, 0, fun i => sum_mem fun t ht => hG t ht i,
    fun _ => zero_mem _, lt_of_eq_of_lt (map_zero absVal) zero_lt_one, ?_⟩
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t ht => hGeq t ht

/-- **Removing the remainder after the step.** In the level step `C''` of `C` the old `y_{j₀}` is a monomial, so each remainder term `e_t z^{α_t} y_{j₀}^t` is a monomial of `C''` with absolute value `< 1`, and `IsMonomialChart.exists_isShiftAdmissible` applies. So after a toric refinement the remainder is an admissible shift of the new level coordinate, with no `y` part. -/
theorem IsLevelStepData.exists_isShiftAdmissible {C : Chart k κ} {j₀ : Fin C.c} {N : ℕ}
    {ν : Fin C.r → ℤ} {h : Polynomial (HahnSeries ℝ κ)} {ζ : Fin C.r → HahnSeries ℝ κ}
    {w' : Fin C.s → HahnSeries ℝ κ} {x : HahnSeries ℝ κ}
    (hC : IsMonomialChart (adjoinTuple L ![x]) C) (hX : IsLevelStepData C j₀ N ν h ζ w')
    {T : Finset ℕ} {e : ℕ → HahnSeries ℝ κ} {α : ℕ → Fin C.r → ℤ}
    (he : ∀ t ∈ T, IsUnitIn C.ring (e t) ∧ absVal (e t * zMonomial C (α t) * C.y j₀ ^ t) < 1) :
    ∃ (z'' : Fin C.r → HahnSeries ℝ κ) (w'' : Fin C.s → HahnSeries ℝ κ)
      (M : Matrix (Fin C.r) (Fin C.r) ℕ),
      IsToricRefinement (adjoinTuple L ![x]) (levelChartStep C j₀ N ν h ζ w') z'' w'' M ∧
      IsShiftAdmissible ((levelChartStep C j₀ N ν h ζ w').refine z'' w'') j₀
        (∑ t ∈ T, e t * zMonomial C (α t) * C.y j₀ ^ t) := by
  have hS := hX.isMonomialChart hC
  exact hS.exists_isShiftAdmissible j₀ fun t ht =>
    ⟨isMonomial_mul hS.z_ne_zero (hX.isMonomial_of_isMonomial ⟨e t, (he t ht).1, α t,
      by rw [zMonomial]⟩) (isMonomial_pow hS.z_ne_zero hX.isMonomial_y t), (he t ht).2⟩

end Singularity.Charts
