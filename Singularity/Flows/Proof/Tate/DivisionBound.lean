/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Topology.Algebra.Valued.NormedValued
import Singularity.Flows.Proof.Action.TateDivisionModule
import Singularity.Flows.Proof.Polydisc.NormSeries

/-!
# Division with sup-norm bounds over restricted series

Let `E` be a complete ultrametric normed field and `R = E⟨T_1, …, T_r⟩` the ring of restricted
series (`Singularity.Polydisc.restrictedSeries`). A submodule `M` of `R^s` has finitely many
members `g_1, …, g_t` such that every `x ∈ M` is a combination `x = ∑ c_l g_l` with
`|c_l| |g_{l,i}| ≤ max_i |x_i|` for the sup norm `|·|`. This is one of the four results of the
power-series layer of Statement F (issue #1434).

## Main results

* `Singularity.Tate.isSequentiallyComplete_valuation`: over a complete field the norm valuation is
  sequentially complete in the sense of `Singularity.IsSequentiallyComplete`.
* `Singularity.Tate.exists_generators_supNorm_le`: division with bounds.

## Proof

This is the case `K' = E` of the division in restricted submodules of
`Singularity.Arc.IsRestrictedSubmodule.exists_sum_eq`, stated for a valuation. For the norm
valuation the underlying tuples of power series of `M` form a restricted submodule over the top
subfield: restricted series have only finitely many coefficients of norm at least `δ`, and a
monomial is a polynomial, so multiplying by it is a scalar multiplication in `M`. The division
gives generators with coefficients of norm at most `1` and, for `x ∈ M`, coefficients `c_l` whose
coefficients have norm at most `N = max_i |x_i|`. Numbering the finite index set of generators by
`Fin t` gives the statement.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

namespace Singularity.Tate

open Polydisc

variable {E : Type*} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]

/-- Over a complete ultrametric field the norm valuation is sequentially complete: a sequence that
is Cauchy for the norm valuation converges for it. -/
theorem isSequentiallyComplete_valuation :
    IsSequentiallyComplete (NormedField.valuation (K := E)) := by
  intro a ha
  have hc : CauchySeq a := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := ha (NNReal.mk ε hε.le) (show (0 : ℝ≥0) < NNReal.mk ε hε.le from hε)
    refine ⟨N, fun i hi j hj => ?_⟩
    have h := hN i j hi hj
    rw [NormedField.valuation_apply, ← NNReal.coe_lt_coe, coe_nnnorm] at h
    rw [dist_eq_norm]; exact h
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hx ε (NNReal.coe_pos.2 hε)
  refine ⟨N, fun i hi => ?_⟩
  have h := hN i hi
  rw [dist_eq_norm] at h
  rw [NormedField.valuation_apply, ← NNReal.coe_lt_coe, coe_nnnorm]; exact h

/-- Over a complete ultrametric field the norm valuation, pulled back to the top subfield, is
sequentially complete. -/
theorem isSequentiallyComplete_comap_top :
    IsSequentiallyComplete ((NormedField.valuation (K := E)).comap (⊤ : Subfield E).subtype) := by
  intro a ha
  obtain ⟨x, hx⟩ := isSequentiallyComplete_valuation (E := E) (fun i => (a i : E))
    fun ε hε => by
      obtain ⟨N, hN⟩ := ha ε hε
      exact ⟨N, fun i j hi hj => by simpa using hN i j hi hj⟩
  refine ⟨⟨x, Subfield.mem_top x⟩, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hx ε hε
  exact ⟨N, fun i hi => by simpa using hN i hi⟩

/-- **Division with bounds.** Over a complete ultrametric field `E`, a submodule `M` of `s`-tuples
of restricted series in `r` variables has finitely many members `g_l` such that every `x ∈ M` is a
combination `∑ c_l g_l` of them with restricted coefficients satisfying
`|c_l| |g_{l,i}| ≤ max_i |x_i|` for the sup norm. -/
theorem exists_generators_supNorm_le {r s : ℕ}
    (M : Submodule (restrictedSeries E (Fin r)) (Fin s → restrictedSeries E (Fin r))) :
    ∃ (t : ℕ) (g : Fin t → Fin s → restrictedSeries E (Fin r)), (∀ l, g l ∈ M) ∧
      ∀ x ∈ M, ∃ c : Fin t → restrictedSeries E (Fin r), x = ∑ l, c l • g l ∧
        ∀ l i, supNorm (c l : MvPowerSeries (Fin r) E) *
            supNorm (g l i : MvPowerSeries (Fin r) E) ≤
          ⨆ i', supNorm (x i' : MvPowerSeries (Fin r) E) := by
  classical
  let R := restrictedSeries E (Fin r)
  let toSeries : (Fin s → R) → Fin s → MvPowerSeries (Fin r) E :=
    fun x i => (x i : MvPowerSeries (Fin r) E)
  have hM : Arc.IsRestrictedSubmodule (NormedField.valuation (K := E)) ⊤ s (toSeries '' M) := by
    refine ⟨fun _ _ _ _ => Subfield.mem_top _, ?_, ?_, ?_⟩
    · rintro _ ⟨y, -, rfl⟩ i δ hδ
      refine (isRestrictedSeries_iff.1 (y i).2 δ (NNReal.coe_pos.2 hδ)).subset fun μ hμ => ?_
      simp only [Set.mem_ofPred_eq, NormedField.valuation_apply, ← NNReal.coe_le_coe,
        coe_nnnorm] at hμ
      exact hμ
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
      exact ⟨y - y', M.sub_mem hy hy', funext fun i => by simp [toSeries]⟩
    · rintro ν c - _ ⟨y, hy, rfl⟩
      have hm : (monomial ν c : MvPowerSeries (Fin r) E) ∈ R := by
        rw [← MvPolynomial.coe_monomial]
        exact coe_mem_gaussRestricted (hv := isNonarchimedean_normSeminorm) (hr := one_radius_pos) _
      exact ⟨(⟨_, hm⟩ : R) • y, M.smul_mem _ hy, funext fun i => rfl⟩
  obtain ⟨B, g, hg, hdiv⟩ := hM.exists_sum_eq MonomialOrder.lex isSequentiallyComplete_comap_top
  choose! Y hYM hYeq using fun β (hβ : β ∈ B) => (hg β hβ).1
  let e := B.equivFin
  refine ⟨B.card, fun l => Y (e.symm l), fun l => hYM _ (e.symm l).2, fun x hx => ?_⟩
  set N : ℝ := ⨆ i', supNorm (x i' : MvPowerSeries (Fin r) E) with hNdef
  have hN0 : 0 ≤ N := Real.iSup_nonneg fun i' => supNorm_nonneg _
  have hxN : ∀ i μ, NormedField.valuation (K := E) (coeff μ (toSeries x i)) ≤ NNReal.mk N hN0 := by
    intro i μ
    rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_mk]
    exact (norm_coeff_le_supNorm (IsRestrictedSeries.isBoundedSeries (x i).2) μ).trans
      (le_ciSup (f := fun i' => supNorm (x i' : MvPowerSeries (Fin r) E))
        (Set.finite_range _).bddAbove i)
  obtain ⟨c, hc, hxc⟩ := hdiv (toSeries x) ⟨x, hx, rfl⟩ (NNReal.mk N hN0) hxN
  have hcR : ∀ β, c β ∈ R := fun β => isRestrictedSeries_iff.2 fun ε hε => by
    refine ((hc β).1 (NNReal.mk ε hε.le) (show (0 : ℝ≥0) < NNReal.mk ε hε.le from hε)).subset
      fun μ hμ => ?_
    simp only [Set.mem_ofPred_eq, NormedField.valuation_apply, ← NNReal.coe_le_coe,
      coe_nnnorm]
    exact hμ
  refine ⟨fun l => ⟨c (e.symm l), hcR _⟩, ?_, fun l i => ?_⟩
  · funext i; apply Subtype.ext
    rw [show ((x i : R) : MvPowerSeries (Fin r) E) = ∑ β ∈ B, c β * g β i from hxc i,
      Finset.sum_apply, AddSubmonoidClass.coe_finsetSum, ← Finset.sum_coe_sort B,
      ← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hYeq _ (e.symm l).2]; rfl
  · have hcl : supNorm (c (e.symm l)) ≤ N := supNorm_le hN0 fun μ => by
      simpa [NormedField.valuation_apply] using NNReal.coe_le_coe.2 ((hc _).2 μ).2
    have hgl : supNorm ((Y (e.symm l) i : R) : MvPowerSeries (Fin r) E) ≤ 1 :=
      supNorm_le zero_le_one fun μ => by
        have h := (hg _ (e.symm l).2).2 i μ
        rw [← hYeq _ (e.symm l).2, NormedField.valuation_apply, ← NNReal.coe_le_coe,
          coe_nnnorm, NNReal.coe_one] at h
        exact h
    calc supNorm (c (e.symm l)) * supNorm ((Y (e.symm l) i : R) : MvPowerSeries (Fin r) E)
        ≤ N * 1 := mul_le_mul hcl hgl (supNorm_nonneg _) hN0
      _ = N := mul_one N

end Singularity.Tate
