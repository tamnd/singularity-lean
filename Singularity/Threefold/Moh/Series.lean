/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Threefold.InseparableStep.PointClean

/-!
# Moh's bound for power series

The file `Singularity.Threefold.Moh.Bound` proves Moh's bound for a polynomial `F`. Proposition
1.4.6 of Volume 10 of the handbook states it for a power series `g`, with the residual order of
Definition 1.4.4. This file defines the residual order of a power series along a divisor and
proves the bound for power series by truncation.

Let `g` be clean for `q = p^e` with `ord g = m ≥ q`, and let the `x_j`-chart with translations
`t` send `g` to `x_j^q g'`. The residual order of `g` is the order of the series `G` in
`g = x^r G`, and `G` has a term of least degree. A truncation `F` of `g` at a high total degree
keeps this term and the order `m`, and its support lies in the support of `g`. So the exponents
`r` of `F` are at least those of `g`, and the residual order of `F` is at most that of `g`. On
the other side, the chart sends `F` to `x_j^q F'`, and `F'` agrees with `g'` at all exponents of
total degree below a bound that grows with the truncation degree
(`Singularity.coeff_seriesPointChart_congr`). The clean part of `g'` is not zero
(`Singularity.order_seriesCleanPart_seriesPointTransform_le`), so it has a term of least degree
and, for each `i` in the new divisor, a term with the least exponent of `x_i`. Once these
finitely many terms lie below the bound, the residual order of `g'` is at most that of `F'`. The
polynomial bound for `F` and `F'` then gives the bound for `g` and `g'`.

## Main definitions

* `Singularity.seriesDivisorExponent Δ g`: the least exponents `r_i`, `i ∈ Δ`, of the variables
  `x_i` in the terms of `g`.
* `Singularity.seriesResidualFactor Δ g`: the series `G` with `g = x^r G`.
* `Singularity.seriesResidualOrderAlong Δ q g`: the residual order of `z^q + g` along the divisor
  `V(∏_{i ∈ Δ} x_i)`, the order of the residual factor of the clean part of `g`.

## Main results

* `Singularity.seriesResidualOrderAlong_coe`: for a polynomial the two residual orders agree.
* `Singularity.seriesResidualOrderAlong_pointChart_map_le`: Moh's bound for power series at the
  point with translations in an extension field `L` of `k`, after base change to `L`.
* `Singularity.seriesResidualOrderAlong_pointChart_le`: the same at a point with translations
  in `k`.
* `Singularity.seriesResidualOrderAlong_pointChart_map_le_of_not_dvd`,
  `Singularity.seriesResidualOrderAlong_pointChart_le_of_not_dvd`: no increase if `q ∤ ord g`.

## What is not proved

The bound is in the coordinates of the point after base change to its residue field, as in
`Singularity.residualOrderAlong_pointChart_map_le`. The identification of the completed local
ring of the blowup at a closed point over the origin with a power series ring over its residue
field is not in Lean.

## References

* [Moh87] T. T. Moh, *On a stability theorem for local uniformization in characteristic p*,
  Publ. RIMS 23 (1987).
* [HP19a] H. Hauser, S. Perlega, *Cycles of singularities appearing in the resolution problem in
  positive characteristic*, J. Algebraic Geom. 28 (2019), §2.
-/

open MvPowerSeries (coeff)

namespace Singularity

/-! ### The residual order of a power series -/

section Definitions

variable {σ k : Type*} [CommRing k]

/-- The exponents `r_i`, `i ∈ Δ`, of the factorization `g = ∏_{i ∈ Δ} x_i^{r_i} · G` of a power
series: `r_i` is the least exponent of `x_i` in a term of `g`. -/
noncomputable def seriesDivisorExponent (Δ : Finset σ) (g : MvPowerSeries σ k) : σ →₀ ℕ :=
  ∑ i ∈ Δ, Finsupp.single i (sInf ((fun d : σ →₀ ℕ => d i) '' {d | coeff d g ≠ 0}))

/-- The residual factor `G` of `g = ∏_{i ∈ Δ} x_i^{r_i} · G`. -/
noncomputable def seriesResidualFactor (Δ : Finset σ) (g : MvPowerSeries σ k) :
    MvPowerSeries σ k :=
  fun d => coeff (d + seriesDivisorExponent Δ g) g

/-- The residual order of `z^q + g` along the divisor `E = V(∏_{i ∈ Δ} x_i)`, for a power
series `g`: the order of `G` in `C_q(g) = x^r G`, with `C_q(g)` the clean part of `g` and `r_i`
the least exponent of `x_i` in `C_q(g)` for `i ∈ Δ`. It is `∞` when `C_q(g) = 0`. This is
Definition 1.4.4 of Volume 10 of the handbook (map node SG00000013). -/
noncomputable def seriesResidualOrderAlong (Δ : Finset σ) (q : ℕ) (g : MvPowerSeries σ k) : ℕ∞ :=
  (seriesResidualFactor Δ (seriesCleanPart q g)).order

theorem coeff_seriesResidualFactor (Δ : Finset σ) (g : MvPowerSeries σ k) (d : σ →₀ ℕ) :
    coeff d (seriesResidualFactor Δ g) = coeff (d + seriesDivisorExponent Δ g) g :=
  rfl

theorem seriesDivisorExponent_apply [DecidableEq σ] (Δ : Finset σ) (g : MvPowerSeries σ k)
    (i : σ) : seriesDivisorExponent Δ g i =
      if i ∈ Δ then sInf ((fun d : σ →₀ ℕ => d i) '' {d | coeff d g ≠ 0}) else 0 := by
  rw [seriesDivisorExponent, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']

theorem seriesDivisorExponent_le {Δ : Finset σ} {g : MvPowerSeries σ k} {β : σ →₀ ℕ}
    (hβ : coeff β g ≠ 0) : seriesDivisorExponent Δ g ≤ β := fun i => by
  classical
  rw [seriesDivisorExponent_apply]
  split_ifs
  · exact Nat.sInf_le ⟨β, hβ, rfl⟩
  · exact Nat.zero_le _

theorem seriesDivisorExponent_coe (Δ : Finset σ) (F : MvPolynomial σ k) :
    seriesDivisorExponent Δ (F : MvPowerSeries σ k) = divisorExponent Δ F := by
  have h : {d | coeff d (F : MvPowerSeries σ k) ≠ 0} = (F.support : Set (σ →₀ ℕ)) := by
    ext d
    rw [Set.mem_ofPred_eq, MvPolynomial.coeff_coe, Finset.mem_coe, MvPolynomial.mem_support_iff]
  rw [seriesDivisorExponent, divisorExponent, h]

theorem seriesResidualFactor_coe (Δ : Finset σ) (F : MvPolynomial σ k) :
    seriesResidualFactor Δ (F : MvPowerSeries σ k) = (residualFactor Δ F : MvPowerSeries σ k) := by
  ext d
  rw [coeff_seriesResidualFactor, seriesDivisorExponent_coe, MvPolynomial.coeff_coe,
    MvPolynomial.coeff_coe, residualFactor, MvPolynomial.coeff_divMonomial, add_comm]

/-- For a polynomial, the residual order as a power series is the residual order of
Definition 24.2.1 (`Singularity.residualOrderAlong`). -/
theorem seriesResidualOrderAlong_coe (Δ : Finset σ) (q : ℕ) (F : MvPolynomial σ k) :
    seriesResidualOrderAlong Δ q (F : MvPowerSeries σ k) = residualOrderAlong Δ q F := by
  rw [seriesResidualOrderAlong, seriesCleanPart_coe, seriesResidualFactor_coe, residualOrderAlong,
    ord_def]

theorem seriesResidualOrderAlong_zero (Δ : Finset σ) (q : ℕ) :
    seriesResidualOrderAlong Δ q (0 : MvPowerSeries σ k) = ⊤ := by
  rw [seriesResidualOrderAlong, MvPowerSeries.order_eq_top_iff]
  ext d
  rw [coeff_seriesResidualFactor, coeff_seriesCleanPart]
  simp only [map_zero]
  split_ifs <;> rfl

end Definitions

/-! ### Comparison with truncations -/

section Truncation

variable {σ k : Type*} [Field k]

/-- A truncation of `g` with `ord g = m` above total degree `M + m` has order `m`, agrees with
`g` below total degree `M`, and its support lies in the support of `g`. -/
theorem exists_truncation [Finite σ] {g : MvPowerSeries σ k} {m : ℕ} (hg : g.order = m) (M : ℕ) :
    ∃ F : MvPolynomial σ k, ord F = m ∧ (∀ d : σ →₀ ℕ, d.degree < M → F.coeff d = coeff d g) ∧
      ∀ d : σ →₀ ℕ, F.coeff d ≠ 0 → coeff d g ≠ 0 := by
  have hc : ∀ d : σ →₀ ℕ, d.degree < M + m + 1 →
      (MvPowerSeries.truncTotal (M + m + 1) g).coeff d = coeff d g :=
    fun d hd => MvPowerSeries.coeff_truncTotal g hd
  refine ⟨MvPowerSeries.truncTotal (M + m + 1) g, ?_, fun d hd => hc d (by omega), fun d hd => ?_⟩
  · obtain ⟨⟨d, hd, hdeg⟩, hlow⟩ := MvPowerSeries.order_eq_nat.mp hg
    rw [ord_def, MvPowerSeries.order_eq_nat]
    refine ⟨⟨d, ?_, hdeg⟩, fun e he => ?_⟩
    · rw [MvPolynomial.coeff_coe, hc d (by omega)]
      exact hd
    · rw [MvPolynomial.coeff_coe, hc e (by omega)]
      exact hlow e he
  · rw [MvPowerSeries.coeff_truncTotal_eq_ite] at hd
    split_ifs at hd
    · exact hd
    · exact absurd rfl hd

/-- The source side of the reduction. Let `g ≠ 0` be clean. Then every polynomial `F` that
agrees with `g` below a large total degree and whose support lies in the support of `g` has
residual order at most that of `g`. -/
theorem exists_residualOrderAlong_le (Δ : Finset σ) {q : ℕ} {g : MvPowerSeries σ k}
    (hg0 : g ≠ 0) (hg : IsSeriesClean q g) : ∃ M : ℕ, ∀ F : MvPolynomial σ k,
      (∀ d : σ →₀ ℕ, d.degree < M → F.coeff d = coeff d g) →
        (∀ d : σ →₀ ℕ, F.coeff d ≠ 0 → coeff d g ≠ 0) →
          residualOrderAlong Δ q F ≤ seriesResidualOrderAlong Δ q g := by
  classical
  set r := seriesDivisorExponent Δ g
  have hR0 : seriesResidualFactor Δ g ≠ 0 := by
    obtain ⟨β, hβ⟩ : ∃ β, coeff β g ≠ 0 := by
      by_contra h
      push Not at h
      exact hg0 (MvPowerSeries.ext h)
    intro h0
    have h1 := congrArg (coeff (β - r)) h0
    rw [coeff_seriesResidualFactor, tsub_add_cancel_of_le (seriesDivisorExponent_le hβ),
      map_zero] at h1
    exact hβ h1
  obtain ⟨δ, hδ, hδm⟩ := MvPowerSeries.exists_coeff_ne_zero_and_order
    (MvPowerSeries.ne_zero_iff_order_finite.mp hR0)
  refine ⟨(δ + r).degree + 1, fun F hF hsupp => ?_⟩
  have hβF : F.coeff (δ + r) ≠ 0 := by
    rw [hF _ (by omega)]
    exact hδ
  have hFc : IsClean q F := fun d hd hdiv =>
    hsupp d (MvPolynomial.mem_support_iff.mp hd) (hg d hdiv)
  rw [residualOrderAlong, cleanPart_eq_self hFc, seriesResidualOrderAlong,
    seriesCleanPart_eq_self hg, ← hδm]
  have hF0 : F ≠ 0 := fun h => hβF (by simp [h])
  have hle : r ≤ divisorExponent Δ F :=
    le_divisorExponent hF0 (fun i hi => by rw [seriesDivisorExponent_apply, ite_eq_right hi])
      fun β hβ => seriesDivisorExponent_le (hsupp β (MvPolynomial.mem_support_iff.mp hβ))
  have hrF : divisorExponent Δ F ≤ δ + r :=
    divisorExponent_le (MvPolynomial.mem_support_iff.mpr hβF)
  have hc : (residualFactor Δ F).coeff (δ + r - divisorExponent Δ F) ≠ 0 := by
    rw [residualFactor, MvPolynomial.coeff_divMonomial, add_tsub_cancel_of_le hrF]
    exact hβF
  have hδ' : δ + r - divisorExponent Δ F ≤ δ := tsub_le_iff_right.mpr (add_le_add le_rfl hle)
  exact (ord_le hc).trans (by exact_mod_cast degree_mono hδ')

/-- The target side of the reduction. Let the clean part of `g` be nonzero. Then every
polynomial `F` that agrees with `g` below a large total degree has residual order at least that
of `g`. -/
theorem exists_seriesResidualOrderAlong_le (Δ : Finset σ) (q : ℕ) {g : MvPowerSeries σ k}
    (hg : seriesCleanPart q g ≠ 0) : ∃ M : ℕ, ∀ F : MvPolynomial σ k,
      (∀ d : σ →₀ ℕ, d.degree < M → F.coeff d = coeff d g) →
        seriesResidualOrderAlong Δ q g ≤ residualOrderAlong Δ q F := by
  classical
  set C := seriesCleanPart q g
  set r := seriesDivisorExponent Δ C
  obtain ⟨β, hβ, hβm⟩ := MvPowerSeries.exists_coeff_ne_zero_and_order
    (MvPowerSeries.ne_zero_iff_order_finite.mp hg)
  have hwit : ∀ i ∈ Δ, ∃ γ : σ →₀ ℕ, coeff γ C ≠ 0 ∧ γ i = r i := by
    intro i hi
    obtain ⟨γ, hγ, hγi⟩ := Nat.sInf_mem (s := (fun d : σ →₀ ℕ => d i) '' {d | coeff d C ≠ 0})
      ⟨β i, β, hβ, rfl⟩
    refine ⟨γ, hγ, ?_⟩
    rw [seriesDivisorExponent_apply, ite_eq_left hi]
    exact hγi
  choose! γ hγ using hwit
  refine ⟨β.degree + 1 + ∑ i ∈ Δ, (γ i).degree, fun F hF => ?_⟩
  set P := cleanPart q F
  have hPC : ∀ d : σ →₀ ℕ, d.degree < β.degree + 1 + ∑ i ∈ Δ, (γ i).degree →
      P.coeff d = coeff d C := fun d hd => by
    rw [coeff_cleanPart, coeff_seriesCleanPart, hF d hd]
  have hrP : divisorExponent Δ P ≤ r := fun i => by
    rw [divisorExponent_apply]
    split_ifs with hi
    · rw [← (hγ i hi).2]
      refine Nat.sInf_le ⟨γ i, ?_, rfl⟩
      have hle := Finset.single_le_sum (f := fun i => (γ i).degree) (fun _ _ => Nat.zero_le _) hi
      rw [Finset.mem_coe, MvPolynomial.mem_support_iff, hPC _ (by omega)]
      exact (hγ i hi).1
    · exact Nat.zero_le _
  have hPo : ((β.degree : ℕ) : ℕ∞) ≤ ord P := le_ord_iff.mpr fun d hd => by
    rw [hPC d (by omega)]
    exact MvPowerSeries.coeff_of_lt_order (by rw [← hβm]; exact_mod_cast hd)
  have hres : coeff (β - r) (seriesResidualFactor Δ C) ≠ 0 := by
    rw [coeff_seriesResidualFactor, tsub_add_cancel_of_le (seriesDivisorExponent_le hβ)]
    exact hβ
  have hdeg : (β - r).degree + r.degree = β.degree := by
    rw [← map_add, tsub_add_cancel_of_le (seriesDivisorExponent_le hβ)]
  have h1 : seriesResidualOrderAlong Δ q g + r.degree ≤ β.degree :=
    calc seriesResidualOrderAlong Δ q g + r.degree
        ≤ ((β - r).degree : ℕ∞) + r.degree := add_le_add (MvPowerSeries.order_le hres) le_rfl
      _ = β.degree := by exact_mod_cast hdeg
  have h2 : residualOrderAlong Δ q F + (divisorExponent Δ P).degree = ord P :=
    ord_divMonomial_add fun β hβ => divisorExponent_le hβ
  have h3 : ((divisorExponent Δ P).degree : ℕ∞) ≤ r.degree := by exact_mod_cast degree_mono hrP
  refine (ENat.add_le_add_iff_right (ENat.natCast_ne_top r.degree)).mp (h1.trans (hPo.trans ?_))
  rw [← h2]
  exact add_le_add le_rfl h3

end Truncation

/-! ### Moh's bound -/

section Bound

variable {σ k L : Type*} [Fintype σ] [DecidableEq σ] [Field k] [Field L] [Algebra k L]
  [DecidableEq L] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The reduction to polynomials. Let `g` be clean with `ord g = m ≥ q`, and let the chart send
the image of `g` in `L[[x]]` to `x_j^q g'`. If the residual order goes up by at most `n` for
every clean polynomial `F` of order `m` and its transform `F'`, then it goes up by at most `n`
for `g` and `g'`. -/
theorem seriesResidualOrderAlong_le_of_truncation (Δ : Finset σ) (j : σ) (t : σ → L) {e m : ℕ}
    (n : ℕ∞) {g : MvPowerSeries σ k} {g' : MvPowerSeries σ L} (hg : IsSeriesClean (p ^ e) g)
    (hm : g.order = m) (hqm : p ^ e ≤ m)
    (hπ : seriesPointChart j t (MvPowerSeries.map (algebraMap k L) g) =
      MvPowerSeries.X j ^ p ^ e * g')
    (hpoly : ∀ (F : MvPolynomial σ k) (F' : MvPolynomial σ L), IsClean (p ^ e) F → ord F = m →
      pointChart j t (MvPolynomial.map (algebraMap k L) F) = MvPolynomial.X j ^ p ^ e * F' →
        residualOrderAlong (blowupDivisor Δ j t) (p ^ e) F' ≤ residualOrderAlong Δ (p ^ e) F + n) :
    seriesResidualOrderAlong (blowupDivisor Δ j t) (p ^ e) g' ≤
      seriesResidualOrderAlong Δ (p ^ e) g + n := by
  have hφ := (algebraMap k L).injective
  have : CharP L p := charP_of_injective_algebraMap hφ p
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [MvPowerSeries.order_zero] at hm
    exact ENat.top_ne_natCast m hm
  obtain ⟨⟨d₀, hd₀, hdeg₀⟩, hlow⟩ := MvPowerSeries.order_eq_nat.mp hm
  have hGm : (MvPowerSeries.map (algebraMap k L) g).order = m := by
    refine MvPowerSeries.order_eq_nat.mpr ⟨⟨d₀, ?_, hdeg₀⟩, fun d hd => ?_⟩
    · rw [MvPowerSeries.coeff_map]
      exact (map_ne_zero_iff _ hφ).mpr hd₀
    · rw [MvPowerSeries.coeff_map, hlow d hd, map_zero]
  have hGc : IsSeriesClean (p ^ e) (MvPowerSeries.map (algebraMap k L) g) := fun d hd => by
    rw [MvPowerSeries.coeff_map, hg d hd, map_zero]
  have hg' : g' = seriesPointTransform (p ^ e) j t (MvPowerSeries.map (algebraMap k L) g) :=
    eq_of_X_pow_mul_eq j (hπ.symm.trans (seriesPointChart_eq_X_pow_mul (p ^ e) j t
      (by rw [hGm]; exact_mod_cast hqm)))
  have hC : seriesCleanPart (p ^ e) g' ≠ 0 := by
    intro h0
    have h := order_seriesCleanPart_seriesPointTransform_le p e j t hGc hGm hqm
    rw [← hg', h0, MvPowerSeries.order_zero] at h
    exact ENat.natCast_ne_top _ (top_le_iff.mp h)
  obtain ⟨MA, hA⟩ := exists_seriesResidualOrderAlong_le (blowupDivisor Δ j t) (p ^ e) hC
  obtain ⟨MB, hB⟩ := exists_residualOrderAlong_le Δ hg0 hg
  obtain ⟨F, hFm, hFg, hFs⟩ := exists_truncation hm (MA + MB + p ^ e)
  have hFc : IsClean (p ^ e) F := fun d hd hdiv =>
    hFs d (MvPolynomial.mem_support_iff.mp hd) (hg d hdiv)
  have hGq : ((p ^ e : ℕ) : ℕ∞) ≤ ord (MvPolynomial.map (algebraMap k L) F) := by
    rw [ord_map hφ, hFm]
    exact_mod_cast hqm
  refine (hA _ fun d hd => ?_).trans ((hpoly F _ hFc hFm
    (pointChart_eq_X_pow_mul_chartTransform j t hGq)).trans
      (add_le_add (hB F (fun d hd => hFg d (by omega)) hFs) le_rfl))
  rw [← MvPolynomial.coeff_coe, ← seriesPointTransform_coe (p ^ e) j t hGq, hg',
    coeff_seriesPointTransform, coeff_seriesPointTransform]
  refine coeff_seriesPointChart_congr j t fun d' hd' => ?_
  have hdj := OriginRuns.apply_le_degree d j
  rw [Finsupp.add_apply, Finsupp.single_eq_same] at hd'
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map, MvPowerSeries.coeff_map, hFg d' (by omega)]

/-- **Moh's bound for power series** at a point with translations in an extension field. Let
`g` over `k` be clean with `ord g ≥ q`, `q = p^e`, and let `L` be an extension field of `k`,
for instance the residue field of a closed point over the origin. Let the `x_j`-chart with
translations `t : σ → L` send the image of `g` in `L[[x]]` to `x_j^q g'`. Then the residual
order of `g'` along the transformed divisor is at most the residual order of `g` plus
`p^(e-1) = q/p`. This is Proposition 1.4.6 of Volume 10 of the handbook (map node SG0V10010R)
in the coordinates of the point after base change to its residue field. -/
theorem seriesResidualOrderAlong_pointChart_map_le (Δ : Finset σ) (j : σ) (t : σ → L) {e : ℕ}
    {g : MvPowerSeries σ k} {g' : MvPowerSeries σ L} (hg : IsSeriesClean (p ^ e) g)
    (hord : ((p ^ e : ℕ) : ℕ∞) ≤ g.order)
    (hπ : seriesPointChart j t (MvPowerSeries.map (algebraMap k L) g) =
      MvPowerSeries.X j ^ p ^ e * g') :
    seriesResidualOrderAlong (blowupDivisor Δ j t) (p ^ e) g' ≤
      seriesResidualOrderAlong Δ (p ^ e) g + ((p ^ (e - 1) : ℕ) : ℕ∞) := by
  by_cases hg0 : g = 0
  · rw [hg0, seriesResidualOrderAlong_zero, top_add]
    exact le_top
  obtain ⟨m, hm⟩ : ∃ m : ℕ, g.order = m :=
    ⟨_, (MvPowerSeries.ne_zero_iff_order_finite.mp hg0).symm⟩
  have hqm : p ^ e ≤ m := by
    rw [hm] at hord
    exact_mod_cast hord
  exact seriesResidualOrderAlong_le_of_truncation p Δ j t _ hg hm hqm hπ
    fun F F' hF hFm hπF => residualOrderAlong_pointChart_map_le p Δ j t hF
      (by rw [hFm]; exact_mod_cast hqm) hπF

/-- If `q` does not divide `ord g`, then the residual order of a power series does not go up at
a point with translations in an extension field `L` of `k`. This is the second part of Theorem
24.2.2 of Volume 10 of the handbook, for power series, at a point whose residue field is `L`. -/
theorem seriesResidualOrderAlong_pointChart_map_le_of_not_dvd (Δ : Finset σ) (j : σ)
    (t : σ → L) {e m : ℕ} {g : MvPowerSeries σ k} {g' : MvPowerSeries σ L}
    (hg : IsSeriesClean (p ^ e) g) (hord : ((p ^ e : ℕ) : ℕ∞) ≤ g.order) (hm : g.order = m)
    (hdvd : ¬ p ^ e ∣ m)
    (hπ : seriesPointChart j t (MvPowerSeries.map (algebraMap k L) g) =
      MvPowerSeries.X j ^ p ^ e * g') :
    seriesResidualOrderAlong (blowupDivisor Δ j t) (p ^ e) g' ≤
      seriesResidualOrderAlong Δ (p ^ e) g := by
  have hqm : p ^ e ≤ m := by
    rw [hm] at hord
    exact_mod_cast hord
  have h := seriesResidualOrderAlong_le_of_truncation p Δ j t 0 hg hm hqm hπ
    fun F F' hF hFm hπF => (residualOrderAlong_pointChart_map_le_of_not_dvd p Δ j t hF
      (by rw [hFm]; exact_mod_cast hqm) hFm hdvd hπF).trans_eq (add_zero _).symm
  rwa [add_zero] at h

end Bound

section Rational

variable {σ k : Type*} [Fintype σ] [DecidableEq σ] [Field k] [DecidableEq k] (p : ℕ)
  [Fact p.Prime] [CharP k p]

/-- **Moh's bound for power series** at a point with translations in `k`. Let `g` be clean with
`ord g ≥ q`, `q = p^e`, and let the `x_j`-chart with translations `t` send `g` to `x_j^q g'`.
Then the residual order along the transformed divisor goes up by at most `p^(e-1)`. This is
Proposition 1.4.6 of Volume 10 of the handbook (map node SG0V10010R) at a `k`-rational point. -/
theorem seriesResidualOrderAlong_pointChart_le (Δ : Finset σ) (j : σ) (t : σ → k) {e : ℕ}
    {g g' : MvPowerSeries σ k} (hg : IsSeriesClean (p ^ e) g)
    (hord : ((p ^ e : ℕ) : ℕ∞) ≤ g.order)
    (hπ : seriesPointChart j t g = MvPowerSeries.X j ^ p ^ e * g') :
    seriesResidualOrderAlong (blowupDivisor Δ j t) (p ^ e) g' ≤
      seriesResidualOrderAlong Δ (p ^ e) g + ((p ^ (e - 1) : ℕ) : ℕ∞) :=
  seriesResidualOrderAlong_pointChart_map_le p Δ j t hg hord
    (by rwa [Algebra.algebraMap_self, MvPowerSeries.map_id, RingHom.id_apply])

/-- If `q` does not divide `ord g`, then the residual order of a power series does not go up at
a point with translations in `k`. This is the second part of Theorem 24.2.2 of Volume 10 of the
handbook, for power series. -/
theorem seriesResidualOrderAlong_pointChart_le_of_not_dvd (Δ : Finset σ) (j : σ) (t : σ → k)
    {e m : ℕ} {g g' : MvPowerSeries σ k} (hg : IsSeriesClean (p ^ e) g)
    (hord : ((p ^ e : ℕ) : ℕ∞) ≤ g.order) (hm : g.order = m) (hdvd : ¬ p ^ e ∣ m)
    (hπ : seriesPointChart j t g = MvPowerSeries.X j ^ p ^ e * g') :
    seriesResidualOrderAlong (blowupDivisor Δ j t) (p ^ e) g' ≤
      seriesResidualOrderAlong Δ (p ^ e) g :=
  seriesResidualOrderAlong_pointChart_map_le_of_not_dvd p Δ j t hg hord hm hdvd
    (by rwa [Algebra.algebraMap_self, MvPowerSeries.map_id, RingHom.id_apply])

end Rational

end Singularity
