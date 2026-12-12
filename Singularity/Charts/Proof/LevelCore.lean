/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ChartExchangeChart

/-!
# Core exchange data without a field

Item LC1a of the proof of Statement C, the first step towards the level charts of a key polynomial chain. A level step applies Lemma V to a coordinate `u` that is already algebraic over the field `L` of the chart, so the transcendence and rank clauses of `IsExchangeData` do not hold. The construction of the exchanged chart needs only the core data `IsExchangeCore`, which this file produces without them, together with the two facts the level step needs on top of those for `IsExchangeData`.

* The lattice part of Lemma V (`exists_exchangeBasis`) gives `ζ`, and the residue coordinates are those of `C`; `u ≠ 0` because `|ϖ| = 1` for `ϖ = u^N / z^ν` with `N ≥ 1`.
* An element `ϖ^n ζ^β` of absolute value less than `1` has some `β_j ≥ 1`, so it lies in the ideal `(ζ)` of the exchanged chart. For `u` itself this says that the old level coordinate may be dropped from the non-monomial coordinates.
* The criterion `Monomialization.isMonomialChart_refine_of` of Proposition 13.2.2(b) asks that each `z_i` lie in the ideal `(z', y)` of the refined chart, only to move an element of `(z, y)` there. Asking (C1) for the model of `C` directly in the refined chart gives a criterion that applies when the base chart has dropped a coordinate that lies in `(z')` only after refining.

## Main results

* `IsMonomialChart.exists_isExchangeCore`: core exchange data for a monomial chart, with the exponents of `u` in `ζ` at least `1`.
* `exists_eq_sum_mul_of_eq_mul_prod`: `ϖ^n ζ^β` of absolute value less than `1` is a combination of the `ζ_j` with coefficients in the ring.
* `IsExchangeCore.isInCoordIdeal_of_eq_mul_prod` and `IsExchangeCore.isInCoordIdeal_u`: such an element, and in particular `u`, lies in the ideal `(ζ)` of the exchanged chart.
* `isMonomialChart_refine_of_isInCoordIdeal`: the refinement criterion with (C1) for the model of `C` stated in the refined chart.
-/

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

variable {C : Chart k κ} {u : HahnSeries ℝ κ} {N : ℕ} {ν : Fin C.r → ℤ}
  {h : Polynomial (HahnSeries ℝ κ)} {ζ : Fin C.r → HahnSeries ℝ κ} {w' : Fin C.s → HahnSeries ℝ κ}

/-- **Core exchange data** (Lemma V without the transcendence and rank clauses). For a monomial chart `C` of `L`, `|u| < 1`, `N ≥ 1`, `gcd(N, ν) = 1`, `|ϖ| = 1` for `ϖ = u^N / z^ν`, a residue polynomial `h` of `ϖ` and the residue of `ϖ` separable over `k(res w)`, there is `ζ` with core exchange data and residue coordinates `w`, and the exponents of `u` in `ζ` are at least `1`. -/
theorem IsMonomialChart.exists_isExchangeCore {L : IntermediateField k (HahnSeries ℝ κ)}
    (hC : IsMonomialChart L C) (hu1 : absVal u < 1) (hN : 0 < N)
    (hgcd : ∀ d : ℤ, d ∣ (N : ℤ) → (∀ i, d ∣ ν i) → IsUnit d)
    (h1 : absVal (exchangeUnit C u N ν) = 1) (hh : IsResidueMinpoly C (exchangeUnit C u N ν) h)
    (hsep : IsSeparable (IntermediateField.adjoin k (Set.range fun l => residue (C.w l)))
      (residue (exchangeUnit C u N ν))) :
    ∃ ζ : Fin C.r → HahnSeries ℝ κ, IsExchangeCore C u N ν h ζ C.w ∧
      ∃ (γ : Fin C.r → ℕ) (n : ℤ), (∀ j, 1 ≤ γ j) ∧
        u = exchangeUnit C u N ν ^ n * ∏ j, ζ j ^ γ j := by
  obtain ⟨ζ, hζ0, hζ1, hζind, hζeq, hzeq, hprod, γ, n, hγ, hueq⟩ :=
    exists_exchangeBasis hC.z_ne_zero hC.absVal_z_lt_one hC.order_linearIndependent hu1 hN hgcd h1
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [exchangeUnit, zero_pow hN.ne', zero_div, map_zero] at h1
    exact zero_ne_one h1
  exact ⟨ζ, ⟨hu0, h1, hh, hζ0, hζ1, hζind, hζeq, hzeq, hprod, ⟨γ, n, hueq⟩,
    fun l => Or.inl ⟨l, rfl⟩, hC.residue_algebraicIndependent, hC.residue_isSeparable, hsep⟩,
    γ, n, hγ, hueq⟩

/-- An element `x = ϖ^n ζ^β` of absolute value less than `1`, with `ϖ` a unit of absolute value `1` and the `ζ_j` in the local ring `R` of `A`, is `Σ_j g_j ζ_j` with `g_j ∈ R`: some `β_j` is at least `1`. The combination does not refer to non-monomial coordinates, so it gives (C1) membership in every chart with ring `R` and monomial coordinates `ζ`. -/
theorem exists_eq_sum_mul_of_eq_mul_prod {A : Subalgebra k (HahnSeries ℝ κ)}
    {ϖ : HahnSeries ℝ κ} {r : ℕ} {ζ : Fin r → HahnSeries ℝ κ} (hϖ : IsUnitIn (localRing A) ϖ)
    (hϖ1 : absVal ϖ = 1) (hζ : ∀ j, ζ j ∈ localRing A) {x : HahnSeries ℝ κ} (hx1 : absVal x < 1)
    {β : Fin r → ℕ} {n : ℤ} (hx : x = ϖ ^ n * ∏ j, ζ j ^ β j) :
    ∃ g : Fin r → HahnSeries ℝ κ, (∀ j, g j ∈ localRing A) ∧ x = ∑ j, g j * ζ j := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, β j ≠ 0 := by
    by_contra hne
    push Not at hne
    have h1 : absVal x = 1 := by
      rw [hx]
      simp [hne, hϖ1]
    exact hx1.ne h1
  set c := ϖ ^ n * (ζ j ^ (β j - 1) * ∏ l ∈ Finset.univ.erase j, ζ l ^ β l) with hc
  have hcR : c ∈ localRing A :=
    mul_mem (isUnitIn_zpow hϖ n).1 (mul_mem (pow_mem (hζ j) _)
      (prod_mem fun l _ => pow_mem (hζ l) _))
  refine ⟨Pi.single j c, fun l => ?_, ?_⟩
  · by_cases hl : l = j
    · rw [hl, Pi.single_eq_same]
      exact hcR
    · rw [Pi.single_eq_of_ne hl]
      exact zero_mem _
  · have hprod : ∏ l, ζ l ^ β l =
        ζ j * (ζ j ^ (β j - 1) * ∏ l ∈ Finset.univ.erase j, ζ l ^ β l) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun l => ζ l ^ β l) (Finset.mem_univ j),
        ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hj)]
    rw [Fintype.sum_eq_single j fun l hl => by rw [Pi.single_eq_of_ne hl, zero_mul],
      Pi.single_eq_same, hx, hprod, hc]
    exact (show ∀ a b c : HahnSeries ℝ κ, a * (b * c) = (a * c) * b by intros; ring) _ _ _

namespace IsExchangeCore

/-- An element `x = ϖ^n ζ^β` with `|x| < 1` lies in the ideal `(ζ)` of the exchanged chart (`exists_eq_sum_mul_of_eq_mul_prod`). -/
theorem isInCoordIdeal_of_eq_mul_prod (hX : IsExchangeCore C u N ν h ζ w')
    {x : HahnSeries ℝ κ} (hx1 : absVal x < 1) {β : Fin C.r → ℕ} {n : ℤ}
    (hx : x = exchangeUnit C u N ν ^ n * ∏ j, ζ j ^ β j) :
    IsInCoordIdeal ((C.exchangeBase (exchangeUnit C u N ν)
      (h.eval (exchangeUnit C u N ν))).refine ζ w') x := by
  have hE : exchangeChart C u N ν h ζ w' =
      (C.exchangeBase (exchangeUnit C u N ν) (h.eval (exchangeUnit C u N ν))).refine ζ w' :=
    C.exchange_eq_refine _ _ _ _
  have hunit : IsUnitIn ((C.exchangeBase (exchangeUnit C u N ν)
      (h.eval (exchangeUnit C u N ν))).refine ζ w').ring (exchangeUnit C u N ν) := by
    rw [← hE]
    exact hX.isUnitIn_exchangeUnit
  have hζR : ∀ j, ζ j ∈ ((C.exchangeBase (exchangeUnit C u N ν)
      (h.eval (exchangeUnit C u N ν))).refine ζ w').ring := fun j =>
    mem_localRing_of_mem (z_mem_refine_model (C := C.exchangeBase (exchangeUnit C u N ν)
      (h.eval (exchangeUnit C u N ν))) (z' := ζ) (w' := w') j)
  obtain ⟨g, hg, rfl⟩ :=
    exists_eq_sum_mul_of_eq_mul_prod hunit hX.absVal_exchangeUnit hζR hx1 hx
  refine ⟨g, 0, hg, fun _ => zero_mem _, ?_⟩
  show _ = ∑ j, g j * ζ j + _
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]

/-- With `|u| < 1`, `u = ϖ^n ζ^γ` lies in the ideal `(ζ)` of the exchanged chart. So in a level step the old level coordinate `u` may be dropped from the non-monomial coordinates. -/
theorem isInCoordIdeal_u (hX : IsExchangeCore C u N ν h ζ w') (hu1 : absVal u < 1) :
    IsInCoordIdeal ((C.exchangeBase (exchangeUnit C u N ν)
      (h.eval (exchangeUnit C u N ν))).refine ζ w') u := by
  obtain ⟨γ, n, hu⟩ := hX.u_eq
  exact hX.isInCoordIdeal_of_eq_mul_prod hu1 hu

end IsExchangeCore

/-- **The refinement criterion with (C1) in the refined chart.** A variant of `Monomialization.isMonomialChart_refine_of` (Proposition 13.2.2(b)): the elements of absolute value less than `1` of the model of `C` are asked to lie in the ideal `(z', y)` of the refined chart `C' = C.refine z' w'`, and the `y_j` to lie in its ring, in place of the ideal `(z, y)` of `C`, the ring of `C` and `z_i ∈ (z', y)`. An element of `R'` of absolute value less than `1` is `a₀` plus an element of `(z', y)` with `a₀` in the model of `C` (`exists_sub_isInCoordIdeal_refine`), and `|a₀| < 1`. -/
theorem isMonomialChart_refine_of_isInCoordIdeal {L : IntermediateField k (HahnSeries ℝ κ)}
    {z' : Fin C.r → HahnSeries ℝ κ} (hmodel : IsAffineModelIn L (C.refine z' w').model)
    (hy : ∀ j, C.y j ∈ (C.refine z' w').ring) (hy1 : ∀ j, absVal (C.y j) < 1)
    (hmax : ∀ a ∈ C.model, absVal a < 1 → IsInCoordIdeal (C.refine z' w') a)
    (hcard : ((C.r + C.c + C.s : ℕ) : Cardinal) = Algebra.trdeg k L)
    (hr : (C.r : Cardinal) = ratRank L) (hs : (C.s : Cardinal) = residueTrdeg L)
    (hz'1 : ∀ j, absVal (z' j) < 1) (hz'0 : ∀ j, z' j ≠ 0)
    (hord : LinearIndependent ℤ fun j => (z' j).order) (hw : ∀ l, w' l ∈ (C.refine z' w').ring)
    (hwi : AlgebraicIndependent k fun l => residue (w' l))
    (hws : ∀ f ∈ (C.refine z' w').ring,
      IsSeparable (IntermediateField.adjoin k (Set.range fun l => residue (w' l))) (residue f)) :
    IsMonomialChart L (C.refine z' w') := by
  have habs : ∀ a ∈ (C.refine z' w').model, absVal a ≤ 1 := hmodel.2.2.2
  exact
  { model := hmodel
    z_mem := fun j => mem_localRing_of_mem (z_mem_refine_model (C := C) (w' := w') j)
    y_mem := hy
    w_mem := hw
    z_ne_zero := hz'0
    absVal_z_lt_one := hz'1
    absVal_y_lt_one := hy1
    maximalIdeal := by
      intro f hf
      refine ⟨fun hf1 => ?_, fun h => IsInCoordIdeal.absVal_lt_one (C := C.refine z' w') habs hz'1
        hy1 h⟩
      obtain ⟨a, ha, s, hs, hs1, rfl⟩ := hf
      have ha1 : absVal a < 1 := by rwa [map_div₀, hs1, div_one] at hf1
      obtain ⟨a₀, ha₀, had⟩ := exists_sub_isInCoordIdeal_refine ha
      have hadl : absVal (a - a₀) < 1 :=
        IsInCoordIdeal.absVal_lt_one (C := C.refine z' w') habs hz'1 hy1 had
      have ha₀1 : absVal a₀ < 1 := by
        rw [show a₀ = a + -(a - a₀) by ring]
        exact absVal.map_add_lt ha1 (by rwa [Valuation.map_neg])
      rw [show a / s = s⁻¹ * (a₀ + (a - a₀)) by ring]
      exact ((hmax a₀ ha₀ ha₀1).add had).mul_left (inv_mem_localRing (mem_localRing_of_mem hs) hs1)
    residue_algebraicIndependent := hwi
    residue_isSeparable := hws
    card_eq_trdeg := hcard
    order_linearIndependent := hord
    r_eq := hr
    s_eq := hs }

end Singularity.Charts
