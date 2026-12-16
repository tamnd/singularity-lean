/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.HenselRoots
import Singularity.Charts.Ascent
import Singularity.Charts.CorankZeroValues
import Singularity.Monomialization.Chart.Refinement

/-!
# Stable toric refinements of a chart of corank zero

Statement C of Volume 10 asks for a monomial chart at which a generic flow is stable (Definition 20.3.1). This file proves the case of a monomial chart `C = (R; z; ; w)` of `L` with no non-monomial coordinates (`c = 0`): for a Gauss tuple `a` of radius `1` over `L` and finitely many isometric automorphisms `g_t` of `Ω` that fix `k` and each `a_i` and map the henselization of `L(a)` onto itself, some toric refinement of `C` is a chart at which every `g_t` is stable.

The proof has three steps.

1. Every `g ∈ L` with `|g| ≤ 1` lies in the ring of every chart `C'` with `R ⊆ R'` that contains finitely many monomials `z^m` with `|z^m| ≤ 1`, which depend only on `g`. Write `g = p / q` with `p, q` in the model of `C`. The `m`-adic expansion of `p` (`Charts.IsRegularLocalChart.exists_expansion`) has a unique largest term `u z^μ` by (C2), and `p / z^μ` is a combination with coefficients in `R` of the monomials `z^(ν - μ)`, all of absolute value at most `1`. The same holds for `q`, and `q / z^μ'` has absolute value `1`, so it is a unit of `R'`.
2. Every `f ∈ L(a)` with `|f| ≤ 1` lies in `H(C', a)` for such `C'`. Write `f = P(a) / Q(a)`. Since `a` is a Gauss tuple of radius `1`, `|Q(a)|` is the largest absolute value of a coefficient of `Q`; dividing `P` and `Q` by that coefficient makes all coefficients of absolute value at most `1` and `|Q(a)| = 1`, and step 1 applies to the coefficients.
3. For each automorphism `h = g_t` or `h = g_t⁻¹`, the images under `h` of the generators of the model of `C` and the quotients `h(z_i) / z_i` lie in the henselization of `L(a)` and have absolute value at most `1`. Each lies in every Hensel closed ring that contains a certain finite subset of `L(a)` (`Charts.exists_finset_of_mem_henselization`). By step 2 these finitely many elements of `L(a)` lie in `H(C', a)` once finitely many monomials `z^m` with `|z^m| ≤ 1` lie in `R'`. A toric refinement makes all of them adapted monomials (`Monomialization.exists_toricRefinement`), and Lemma 20.3.3(c) (`Charts.IsToricRefinement.isStableAt`) gives the stability.

## Main results

* `Charts.IsMonomialChart.exists_mem_ring_of_mem`: step 1.
* `Charts.exists_finset_forall_mem_of_mem_adjoinTuple`: the chart-free part of step 2, for any subring in which the elements of absolute value `1` are units (a Hensel closed subring, or the local ring of an affine model).
* `Charts.IsMonomialChart.exists_mem_chartHensel`: step 2.
* `Charts.isToricRefinement_toricChart`: the chart of `Monomialization.exists_toricRefinement` is a toric refinement in the sense of Definition 20.3.2.
* `Charts.IsMonomialChart.exists_isToricRefinement_isStableAt`: a toric refinement of a monomial chart of corank zero at which finitely many automorphisms are stable.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Finset

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- `z^(a - b) = z^a / z^b`. -/
theorem zMonomial_sub (hz : ∀ i, C.z i ≠ 0) (a b : Fin C.r → ℤ) :
    zMonomial C (a - b) = zMonomial C a / zMonomial C b := by
  rw [eq_div_iff (zMonomial_ne_zero hz _), ← zMonomial_add hz, sub_add_cancel]

/-- A nonzero sum `∑_{μ ∈ S} a_μ z^μ` whose coefficients are zero or units of `R` has the absolute value of its largest monomial `z^μ₀`, and `|z^μ| ≤ |z^μ₀|` for every `μ ∈ S` with `a_μ ≠ 0`. -/
theorem IsMonomialChart.exists_absVal_sum_eq (hC : IsMonomialChart L C)
    {S : Finset (Fin C.r → ℕ)} {a : (Fin C.r → ℕ) → HahnSeries ℝ κ}
    (ha : ∀ μ, a μ = 0 ∨ IsUnitIn C.ring (a μ)) (hP : ∑ μ ∈ S, a μ * ∏ i, C.z i ^ μ i ≠ 0) :
    ∃ μ₀ : Fin C.r → ℕ, absVal (∑ μ ∈ S, a μ * ∏ i, C.z i ^ μ i) = absVal (∏ i, C.z i ^ μ₀ i) ∧
      ∀ μ ∈ S, a μ ≠ 0 → absVal (∏ i, C.z i ^ μ i) ≤ absVal (∏ i, C.z i ^ μ₀ i) := by
  classical
  have hA := hC.model.2.2.2
  have hne : (S.filter fun μ => a μ ≠ 0).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    exact hP (sum_eq_zero fun μ hμ => by rw [not_not.1 (h hμ), zero_mul])
  obtain ⟨μ₀, hμ₀, hmax⟩ := exists_max_image _ (fun μ => absVal (∏ i, C.z i ^ μ i)) hne
  have hμ₀S := (mem_filter.1 hμ₀).1
  have hu := (ha μ₀).resolve_left (mem_filter.1 hμ₀).2
  have habs : ∀ μ, IsUnitIn C.ring (a μ) →
      absVal (a μ * ∏ i, C.z i ^ μ i) = absVal (∏ i, C.z i ^ μ i) := fun μ h => by
    rw [map_mul, ((isUnitIn_localRing_iff hA).1 h).2, one_mul]
  have hz0 : ∏ i, C.z i ^ μ₀ i ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hC.z_ne_zero i)
  have hlt : absVal (∑ μ ∈ S.erase μ₀, a μ * ∏ i, C.z i ^ μ i) <
      absVal (a μ₀ * ∏ i, C.z i ^ μ₀ i) := by
    rw [habs μ₀ hu]
    refine Valuation.map_sum_lt _ ((map_ne_zero absVal).2 hz0) fun μ hμ => ?_
    obtain ⟨hμμ₀, hμS⟩ := mem_erase.1 hμ
    rcases ha μ with h0 | h
    · rw [h0, zero_mul, map_zero]
      exact pos_iff_ne_zero.2 ((map_ne_zero absVal).2 hz0)
    · rw [habs μ h]
      exact lt_of_le_of_ne (hmax μ (mem_filter.2 ⟨hμS, h.2.1⟩))
        fun he => hμμ₀ (hC.absVal_prod_pow_injective he)
  refine ⟨μ₀, ?_, fun μ hμ hμ0 => hmax μ (mem_filter.2 ⟨hμ, hμ0⟩)⟩
  rw [← add_sum_erase _ _ hμ₀S, Valuation.map_add_eq_of_lt_left _ hlt, habs μ₀ hu]

/-- Step 1 for an element of the ring. If `C` is a monomial chart with `c = 0` and `f ∈ R` is nonzero, there are `μ₀ ∈ ℤ^r` with `|f| = |z^μ₀|` and finitely many `m ∈ ℤ^r` with `|z^m| ≤ 1` such that `f / z^μ₀` lies in every subalgebra that contains `R` and these `z^m`. Expand `f` to an order `N` with `max_i |z_i|^N < |f|`: then `f / z^μ₀` is a combination with coefficients in `R` of the `z^(μ - μ₀)`, for the exponents `μ` of the expansion. -/
theorem IsMonomialChart.exists_div_mem_of_mem_ring (hC : IsMonomialChart L C) (hc : C.c = 0)
    {f : HahnSeries ℝ κ} (hf : f ∈ C.ring) (hf0 : f ≠ 0) :
    ∃ μ₀ : Fin C.r → ℤ, absVal f = absVal (zMonomial C μ₀) ∧
      ∃ Λ : Finset (Fin C.r → ℤ), (∀ m ∈ Λ, absVal (zMonomial C m) ≤ 1) ∧
        ∀ R : Subalgebra k (HahnSeries ℝ κ), C.ring ≤ R → (∀ m ∈ Λ, zMonomial C m ∈ R) →
          f / zMonomial C μ₀ ∈ R := by
  classical
  have hA := hC.model.2.2.2
  have hz := hC.z_ne_zero
  let e : (Fin C.r → ℕ) → Fin C.r → ℤ := fun μ i => μ i
  have he : ∀ μ, ∏ i, C.z i ^ μ i = zMonomial C (e μ) := fun μ => by
    simp [e, zMonomial, zpow_natCast]
  set ε : ℝ≥0 := univ.sup fun i => absVal (C.z i)
  have hε : ε < 1 := (Finset.sup_lt_iff (by simp)).2 fun i _ => hC.absVal_z_lt_one i
  have hfpos : 0 < absVal f := pos_iff_ne_zero.2 ((map_ne_zero absVal).2 hf0)
  obtain ⟨N, hN⟩ := _root_.exists_pow_lt_of_lt_one hfpos hε
  obtain ⟨a, d, ha, hd, hfe⟩ := hC.exists_expansion hc hf N
  set B := (range N).biUnion (Nat.antidiagonalTuple C.r)
  set T := Nat.antidiagonalTuple C.r N
  have hzN : ∀ ν ∈ T, absVal (∏ i, C.z i ^ ν i) ≤ ε ^ N := fun ν hν => by
    rw [← Nat.mem_antidiagonalTuple.1 hν, ← prod_pow_eq_pow_sum, map_prod]
    refine prod_le_prod fun i _ => ?_
    rw [map_pow]
    exact pow_le_pow_left' (le_sup (f := fun i => absVal (C.z i)) (mem_univ i)) _
  have hQ : absVal (∑ ν ∈ T, d ν * ∏ i, C.z i ^ ν i) < absVal f := by
    refine lt_of_le_of_lt (Valuation.map_sum_le _ fun ν hν => ?_) hN
    rw [map_mul, ← one_mul (ε ^ N)]
    exact mul_le_mul' (absVal_le_one_of_mem_localRing hA (hd ν)) (hzN ν hν)
  have hPf : absVal (∑ μ ∈ B, a μ * ∏ i, C.z i ^ μ i) = absVal f := by
    refine Valuation.map_eq_of_sub_lt _ ?_
    have h : (∑ μ ∈ B, a μ * ∏ i, C.z i ^ μ i) - f = -∑ ν ∈ T, d ν * ∏ i, C.z i ^ ν i := by
      rw [hfe]
      ring
    rw [h, Valuation.map_neg]
    exact hQ
  have hP0 : ∑ μ ∈ B, a μ * ∏ i, C.z i ^ μ i ≠ 0 := fun h =>
    hf0 ((map_eq_zero absVal).1 (by rw [← hPf, h, map_zero]))
  obtain ⟨μ₀, hμ₀, hmax⟩ := hC.exists_absVal_sum_eq ha hP0
  have hfμ : absVal f = absVal (zMonomial C (e μ₀)) := by
    rw [← hPf, hμ₀, he]
  have hμpos : 0 < absVal (zMonomial C (e μ₀)) := hfμ ▸ hfpos
  have hsub : ∀ μ, zMonomial C (e μ - e μ₀) = (∏ i, C.z i ^ μ i) / zMonomial C (e μ₀) := fun μ => by
    rw [zMonomial_sub hz, he]
  refine ⟨e μ₀, hfμ, (B.filter fun μ => a μ ≠ 0).image (fun μ => e μ - e μ₀) ∪
    T.image (fun ν => e ν - e μ₀), fun m hm => ?_, fun R hR hΛ => ?_⟩
  · rcases mem_union.1 hm with hm | hm
    · obtain ⟨μ, hμ, rfl⟩ := mem_image.1 hm
      obtain ⟨hμB, hμ0⟩ := mem_filter.1 hμ
      rw [hsub, map_div₀, div_le_one hμpos, ← he]
      exact hmax μ hμB hμ0
    · obtain ⟨ν, hν, rfl⟩ := mem_image.1 hm
      rw [hsub, map_div₀, div_le_one hμpos, ← hfμ]
      exact (hzN ν hν).trans hN.le
  rw [hfe, add_div, sum_div, sum_div]
  refine add_mem (sum_mem fun μ hμ => ?_) (sum_mem fun ν hν => ?_)
  · rw [mul_div_assoc, ← hsub]
    by_cases h0 : a μ = 0
    · rw [h0, zero_mul]
      exact zero_mem _
    · exact mul_mem (hR ((ha μ).resolve_left h0).1)
        (hΛ _ (mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨hμ, h0⟩))))
  · rw [mul_div_assoc, ← hsub]
    exact mul_mem (hR (hd ν)) (hΛ _ (mem_union_right _ (mem_image_of_mem _ hν)))

/-- Step 1. If `C` is a monomial chart of `L` with `c = 0`, every `g ∈ L` with `|g| ≤ 1` lies in the ring of every chart `C'` with `R ⊆ R'` whose ring contains finitely many monomials `z^m` with `|z^m| ≤ 1`. Write `g = p / q` with `p, q` in the model of `C` and apply `Charts.IsMonomialChart.exists_div_mem_of_mem_ring` to `p` and `q`: `g = (p / z^μ) z^(μ - μ') (q / z^μ')⁻¹`, and `q / z^μ'` has absolute value `1`. -/
theorem IsMonomialChart.exists_mem_ring_of_mem (hC : IsMonomialChart L C) (hc : C.c = 0)
    {g : HahnSeries ℝ κ} (hg : g ∈ L) (hg1 : absVal g ≤ 1) :
    ∃ Λ : Finset (Fin C.r → ℤ), (∀ m ∈ Λ, absVal (zMonomial C m) ≤ 1) ∧
      ∀ C' : Chart k κ, C.ring ≤ C'.ring → (∀ m ∈ Λ, zMonomial C m ∈ C'.ring) → g ∈ C'.ring := by
  classical
  have hz := hC.z_ne_zero
  obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hC.model.2.2.1 g hg
  by_cases hp0 : p = 0
  · exact ⟨∅, by simp, fun C' _ _ => by rw [hp0, zero_div]; exact zero_mem _⟩
  obtain ⟨μp, hμp, Λp, hΛp, hp'⟩ :=
    hC.exists_div_mem_of_mem_ring hc (mem_localRing_of_mem hp) hp0
  obtain ⟨μq, hμq, Λq, hΛq, hq'⟩ :=
    hC.exists_div_mem_of_mem_ring hc (mem_localRing_of_mem hq) hq0
  have hm : absVal (zMonomial C (μp - μq)) ≤ 1 := by
    rw [zMonomial_sub hz, map_div₀, ← hμp, ← hμq, ← map_div₀]
    exact hg1
  refine ⟨insert (μp - μq) (Λp ∪ Λq), fun m hm' => ?_, fun C' hR hΛ => ?_⟩
  · rcases mem_insert.1 hm' with rfl | hm'
    · exact hm
    · rcases mem_union.1 hm' with h | h
      · exact hΛp m h
      · exact hΛq m h
  have hp1 := hp' C'.ring hR fun m hm' => hΛ m (mem_insert_of_mem (mem_union_left _ hm'))
  have hq1 := hq' C'.ring hR fun m hm' => hΛ m (mem_insert_of_mem (mem_union_right _ hm'))
  have hqa : absVal (q / zMonomial C μq) = 1 := by
    rw [map_div₀, hμq, div_self ((map_ne_zero absVal).2 (zMonomial_ne_zero hz μq))]
  have hzp := zMonomial_ne_zero hz μp
  have hzq := zMonomial_ne_zero hz μq
  have heq : p / q = p / zMonomial C μp * zMonomial C (μp - μq) * (q / zMonomial C μq)⁻¹ := by
    rw [zMonomial_sub hz]
    field_simp
  rw [heq]
  exact mul_mem (mul_mem hp1 (hΛ _ (mem_insert_self _ _))) (inv_mem_localRing hq1 hqa)

/-- Step 1 for a finite set of elements of `L` of absolute value at most `1`. -/
theorem IsMonomialChart.exists_finset_mem_ring (hC : IsMonomialChart L C) (hc : C.c = 0)
    (X : Finset (HahnSeries ℝ κ)) (hX : ∀ x ∈ X, x ∈ L ∧ absVal x ≤ 1) :
    ∃ Λ : Finset (Fin C.r → ℤ), (∀ m ∈ Λ, absVal (zMonomial C m) ≤ 1) ∧
      ∀ C' : Chart k κ, C.ring ≤ C'.ring → (∀ m ∈ Λ, zMonomial C m ∈ C'.ring) →
        ∀ x ∈ X, x ∈ C'.ring := by
  classical
  have h := fun x (hx : x ∈ X) => hC.exists_mem_ring_of_mem hc (hX x hx).1 (hX x hx).2
  choose! Λ hΛ hmem using h
  refine ⟨X.biUnion Λ, fun m hm => ?_, fun C' hR hm x hx =>
    hmem x hx C' hR fun m h => hm m (mem_biUnion.2 ⟨x, hx, h⟩)⟩
  obtain ⟨x, hx, h⟩ := mem_biUnion.1 hm
  exact hΛ x hx m h

/-- `c P(a)` lies in a subring `S` that contains the `a_i` and the products `c P_d` of `c` with the coefficients of `P`. -/
theorem mul_aeval_mem {F : IntermediateField k (HahnSeries ℝ κ)} {ι : Type*}
    {a : ι → HahnSeries ℝ κ} (P : MvPolynomial ι F) (c : HahnSeries ℝ κ)
    (S : Subring (HahnSeries ℝ κ)) (hP : ∀ d ∈ P.support, c * (P.coeff d : HahnSeries ℝ κ) ∈ S)
    (ha : ∀ i, a i ∈ S) : c * MvPolynomial.aeval a P ∈ S := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine sum_mem fun d hd => ?_
  rw [← mul_assoc]
  exact mul_mem (hP d hd) (prod_mem fun i _ => pow_mem (ha i) _)

/-- The chart-free part of step 2. Let `a` be a Gauss tuple of radius `1` over `L`. Every `f ∈ L(a)` with `|f| ≤ 1` lies in each subring of `Ω` that contains the inverses of its elements of absolute value `1`, the `a_i` and a finite set `X ⊆ L` of elements of absolute value at most `1`, which depends only on `f`. Write `f = P(a) / Q(a)` and divide `P` and `Q` by a coefficient `c` of `Q` of largest absolute value: then `|Q(a)| = |c|` and `|P(a)| ≤ |c|`, so the quotients of the coefficients of `P` and `Q` by `c` have absolute value at most `1`; they form `X`, and `Q(a) / c` has absolute value `1`, so it is a unit of the ring. -/
theorem exists_finset_forall_mem_of_mem_adjoinTuple {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
    (ha : IsGaussTuple L a fun _ => 1) {f : HahnSeries ℝ κ} (hf : f ∈ adjoinTuple L a)
    (hf1 : absVal f ≤ 1) :
    ∃ X : Finset (HahnSeries ℝ κ), (∀ x ∈ X, x ∈ L ∧ absVal x ≤ 1) ∧
      ∀ S : Subring (HahnSeries ℝ κ), (∀ s ∈ S, absVal s = 1 → s⁻¹ ∈ S) → (∀ i, a i ∈ S) →
        (∀ x ∈ X, x ∈ S) → f ∈ S := by
  classical
  obtain ⟨P, Q, hQ0, rfl⟩ := exists_eq_div_of_mem_adjoinTuple hf
  have hG : ∀ R : MvPolynomial (Fin N) L, absVal (MvPolynomial.aeval a R) =
      R.support.sup fun d => absVal (R.coeff d : HahnSeries ℝ κ) := fun R => by
    rw [ha R]
    exact sup_congr rfl fun d _ => by simp [Finsupp.prod]
  have hQne : Q.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
    rintro rfl
    exact hQ0 (map_zero _)
  obtain ⟨d₀, hd₀, hmax⟩ :=
    exists_max_image Q.support (fun d => absVal (Q.coeff d : HahnSeries ℝ κ)) hQne
  set c : HahnSeries ℝ κ := (Q.coeff d₀ : HahnSeries ℝ κ) with hcdef
  have hcL : c ∈ L := (Q.coeff d₀).2
  have hc0 : c ≠ 0 := by
    rw [hcdef]
    exact_mod_cast MvPolynomial.mem_support_iff.1 hd₀
  have hcpos : 0 < absVal c := pos_iff_ne_zero.2 ((map_ne_zero absVal).2 hc0)
  have hQabs : absVal (MvPolynomial.aeval a Q) = absVal c := by
    rw [hG]
    exact le_antisymm (Finset.sup_le fun d hd => hmax d hd)
      (Finset.le_sup (f := fun d => absVal (Q.coeff d : HahnSeries ℝ κ)) hd₀)
  have hPabs : absVal (MvPolynomial.aeval a P) ≤ absVal c := by
    have h : MvPolynomial.aeval a P =
        MvPolynomial.aeval a P / MvPolynomial.aeval a Q * MvPolynomial.aeval a Q :=
      (div_mul_cancel₀ _ hQ0).symm
    rw [h, map_mul, hQabs]
    exact mul_le_of_le_one_left zero_le hf1
  have hcoeff : ∀ R : MvPolynomial (Fin N) L, absVal (MvPolynomial.aeval a R) ≤ absVal c →
      ∀ d ∈ R.support, c⁻¹ * (R.coeff d : HahnSeries ℝ κ) ∈ L ∧
        absVal (c⁻¹ * (R.coeff d : HahnSeries ℝ κ)) ≤ 1 := fun R hR d hd => by
    refine ⟨mul_mem (inv_mem hcL) (R.coeff d).2, ?_⟩
    rw [map_mul, map_inv₀, inv_mul_le_one₀ hcpos]
    refine le_trans ?_ hR
    rw [hG]
    exact Finset.le_sup (f := fun d => absVal (R.coeff d : HahnSeries ℝ κ)) hd
  set X : Finset (HahnSeries ℝ κ) :=
    P.support.image (fun d => c⁻¹ * (P.coeff d : HahnSeries ℝ κ)) ∪
      Q.support.image (fun d => c⁻¹ * (Q.coeff d : HahnSeries ℝ κ))
  refine ⟨X, fun x hx => ?_, fun S hS haS hXS => ?_⟩
  · rcases mem_union.1 hx with hx | hx
    · obtain ⟨d, hd, rfl⟩ := mem_image.1 hx
      exact hcoeff P hPabs d hd
    · obtain ⟨d, hd, rfl⟩ := mem_image.1 hx
      exact hcoeff Q hQabs.le d hd
  have hPS : c⁻¹ * MvPolynomial.aeval a P ∈ S :=
    mul_aeval_mem P c⁻¹ S (fun d hd => hXS _ (mem_union_left _
      (mem_image_of_mem (fun d => c⁻¹ * (P.coeff d : HahnSeries ℝ κ)) hd))) haS
  have hQS : c⁻¹ * MvPolynomial.aeval a Q ∈ S :=
    mul_aeval_mem Q c⁻¹ S (fun d hd => hXS _ (mem_union_right _
      (mem_image_of_mem (fun d => c⁻¹ * (Q.coeff d : HahnSeries ℝ κ)) hd))) haS
  have hQ1 : absVal (c⁻¹ * MvPolynomial.aeval a Q) = 1 := by
    rw [map_mul, hQabs, map_inv₀, inv_mul_cancel₀ hcpos.ne']
  have heq : MvPolynomial.aeval a P / MvPolynomial.aeval a Q =
      c⁻¹ * MvPolynomial.aeval a P * (c⁻¹ * MvPolynomial.aeval a Q)⁻¹ := by
    field_simp
  rw [heq]
  exact mul_mem hPS (hS _ hQS hQ1)

/-- Step 2. Let `C` be a monomial chart of `L` with `c = 0` and `a` a Gauss tuple of radius `1` over `L`. Every `f ∈ L(a)` with `|f| ≤ 1` lies in `H(C', a)` for every chart `C'` with `R ⊆ R'` whose ring contains finitely many monomials `z^m` with `|z^m| ≤ 1`. The finite set of `exists_finset_forall_mem_of_mem_adjoinTuple` lies in `R'` once finitely many such monomials do, by step 1, and `H(C', a)` is Hensel closed and contains `R'` and the `a_i`. -/
theorem IsMonomialChart.exists_mem_chartHensel (hC : IsMonomialChart L C) (hc : C.c = 0)
    {N : ℕ} {a : Fin N → HahnSeries ℝ κ} (ha : IsGaussTuple L a fun _ => 1)
    {f : HahnSeries ℝ κ} (hf : f ∈ adjoinTuple L a) (hf1 : absVal f ≤ 1) :
    ∃ Λ : Finset (Fin C.r → ℤ), (∀ m ∈ Λ, absVal (zMonomial C m) ≤ 1) ∧
      ∀ C' : Chart k κ, C.ring ≤ C'.ring → (∀ m ∈ Λ, zMonomial C m ∈ C'.ring) →
        f ∈ chartHensel C' a := by
  obtain ⟨X, hX, hS⟩ := exists_finset_forall_mem_of_mem_adjoinTuple ha hf hf1
  obtain ⟨Λ, hΛ, hmem⟩ := hC.exists_finset_mem_ring hc X hX
  refine ⟨Λ, hΛ, fun C' hR hm => ?_⟩
  set D := Subring.closure ((C'.ring : Set (HahnSeries ℝ κ)) ∪ Set.range a)
  have hDH : ∀ x ∈ (C'.ring : Set (HahnSeries ℝ κ)) ∪ Set.range a, x ∈ hensClosure D :=
    fun x hx => le_hensClosure D (Subring.subset_closure hx)
  exact hS _ (isHenselClosed_hensClosure D).1 (fun i => hDH _ (Or.inr ⟨i, rfl⟩))
    fun x hx => hDH _ (Or.inl (hmem C' hR hm x hx))

/-- Step 2 for a finite set of elements of `L(a)` of absolute value at most `1`. -/
theorem IsMonomialChart.exists_finset_mem_chartHensel (hC : IsMonomialChart L C) (hc : C.c = 0)
    {N : ℕ} {a : Fin N → HahnSeries ℝ κ} (ha : IsGaussTuple L a fun _ => 1)
    (X : Finset (HahnSeries ℝ κ)) (hX : ∀ x ∈ X, x ∈ adjoinTuple L a ∧ absVal x ≤ 1) :
    ∃ Λ : Finset (Fin C.r → ℤ), (∀ m ∈ Λ, absVal (zMonomial C m) ≤ 1) ∧
      ∀ C' : Chart k κ, C.ring ≤ C'.ring → (∀ m ∈ Λ, zMonomial C m ∈ C'.ring) →
        ∀ x ∈ X, x ∈ chartHensel C' a := by
  classical
  have h := fun x (hx : x ∈ X) => hC.exists_mem_chartHensel hc ha (hX x hx).1 (hX x hx).2
  choose! Λ hΛ hmem using h
  refine ⟨X.biUnion Λ, fun m hm => ?_, fun C' hR hm x hx =>
    hmem x hx C' hR fun m h => hm m (mem_biUnion.2 ⟨x, hx, h⟩)⟩
  obtain ⟨x, hx, h⟩ := mem_biUnion.1 hm
  exact hΛ x hx m h

/-- The chart `toricChart C b` of `Monomialization.exists_toricRefinement` is a toric refinement of `C` (Definition 20.3.2) with exponent matrix `M_ij = α_ij`, where `z_i = ∏_j (z^(b_j))^(α_ij)` and all `α_ij ≥ 1`. The matrix `α` is the transpose of the change of basis matrix from the standard basis of `ℤ^r` to `b`, so its determinant is `±1`. -/
theorem isToricRefinement_toricChart (b : Module.Basis (Fin C.r) ℤ (Fin C.r → ℤ))
    (hT : IsMonomialChart L (toricChart C b))
    (hx : ∀ i, C.z i = ∏ j, zMonomial C (b j) ^ b.repr (Pi.single i 1) j)
    (hα : ∀ i j, 1 ≤ b.repr (Pi.single i 1) j) :
    IsToricRefinement L C (fun j => zMonomial C (b j)) C.w
      (Matrix.of fun i j => (b.repr (Pi.single i 1) j).toNat) where
  mem j := hT.model.localRing_subset (hT.z_mem j)
  absVal_lt_one j := hT.absVal_z_lt_one j
  isUnit_det := by
    classical
    have hM : (Matrix.of fun i j => (b.repr (Pi.single i 1) j).toNat :
        Matrix (Fin C.r) (Fin C.r) ℕ).map (Nat.cast : ℕ → ℤ) =
        Matrix.transpose (b.toMatrix (Pi.basisFun ℤ (Fin C.r))) := by
      ext i j
      simp only [Matrix.map_apply, Matrix.of_apply, Matrix.transpose_apply,
        Module.Basis.toMatrix_apply, Pi.basisFun_apply]
      exact Int.toNat_of_nonneg (by linarith [hα i j])
    rw [hM, Matrix.det_transpose]
    exact Matrix.isUnit_det_of_right_inverse (b.toMatrix_mul_toMatrix_flip _)
  z_eq i := by
    rw [hx i]
    refine prod_congr rfl fun j _ => ?_
    rw [Matrix.of_apply, ← zpow_natCast, Int.toNat_of_nonneg (by linarith [hα i j])]
  w_mem := hT.w_mem
  residue_algebraicIndependent := hT.residue_algebraicIndependent
  residue_isSeparable := hT.residue_isSeparable

/-- Step 3 for one automorphism. Let `C` be a monomial chart of `L` and `h` an isometric automorphism of `Ω` that fixes `k` and maps the henselization of `L(a)` onto itself. There is a finite set `T ⊆ L(a)` of elements of absolute value at most `1` such that every Hensel closed ring `S ⊇ R ∪ T` has `h(R) ⊆ S` and `h(z_i) / z_i ∈ S` for all `i`. The set `T` comes from `Charts.exists_finset_of_mem_henselization`, applied to the images of the generators of the model of `C` and to the quotients `h(z_i) / z_i`. -/
theorem IsMonomialChart.exists_finset_map_mem (hC : IsMonomialChart L C) {N : ℕ}
    {a : Fin N → HahnSeries ℝ κ} {h : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hh : IsIsometric h)
    (hk : FixesGround k h)
    (hH : h '' henselization (adjoinTuple L a) = henselization (adjoinTuple L a)) :
    ∃ T : Finset (HahnSeries ℝ κ), (∀ t ∈ T, t ∈ adjoinTuple L a ∧ absVal t ≤ 1) ∧
      ∀ S : Subring (HahnSeries ℝ κ), IsHenselClosed S →
        (C.ring : Set (HahnSeries ℝ κ)) ⊆ S → (∀ t ∈ T, t ∈ S) →
          (∀ f ∈ C.ring, h f ∈ S) ∧ ∀ i, h (C.z i) / C.z i ∈ S := by
  classical
  obtain ⟨s, hs⟩ := hC.model.1
  set F := adjoinTuple L a
  have hLF : ∀ x ∈ L, x ∈ henselizationField F := fun x hx =>
    le_henselizationField F (le_adjoinTuple L a hx)
  have hmap : ∀ x ∈ L, h x ∈ henselizationField F := fun x hx => by
    have h1 : h x ∈ h '' henselization F := ⟨x, by rw [← coe_henselizationField]; exact hLF x hx, rfl⟩
    rw [hH, ← coe_henselizationField] at h1
    exact h1
  let E : Finset (HahnSeries ℝ κ) := s.image h ∪ univ.image fun i => h (C.z i) / C.z i
  have hE : ∀ e ∈ E, e ∈ henselization F ∧ absVal e ≤ 1 := by
    intro e he
    rw [← coe_henselizationField]
    rcases mem_union.1 he with he | he
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 he
      have hxA : x ∈ C.model := by
        rw [← hs]
        exact Algebra.subset_adjoin hx
      exact ⟨hmap x (hC.model.2.1 hxA), by rw [hh]; exact hC.model.2.2.2 x hxA⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.1 he
      have hzL : C.z i ∈ L := hC.model.localRing_subset (hC.z_mem i)
      exact ⟨div_mem (hmap _ hzL) (hLF _ hzL),
        by rw [map_div₀, hh, div_self ((map_ne_zero absVal).2 (hC.z_ne_zero i))]⟩
  have hT := fun e (he : e ∈ E) => exists_finset_of_mem_henselization (hE e he).1 (hE e he).2
  choose! T hT1 hT2 using hT
  refine ⟨E.biUnion T, fun t ht => ?_, fun S hS hRS hTS => ?_⟩
  · obtain ⟨e, he, ht⟩ := mem_biUnion.1 ht
    exact hT1 e he t ht
  have hES : ∀ e ∈ E, e ∈ S := fun e he =>
    hT2 e he S hS fun t ht => hTS t (mem_biUnion.2 ⟨e, he, ht⟩)
  have hmodel : ∀ x ∈ C.model, h x ∈ S := by
    intro x hx
    rw [← hs] at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hES _ (mem_union_left _ (mem_image_of_mem _ hx))
    | algebraMap c =>
      rw [hk c]
      exact hRS (C.ring.algebraMap_mem c)
    | add x y _ _ hx hy =>
      rw [map_add]
      exact S.add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact S.mul_mem hx hy
  exact ⟨fun f hf => map_mem_of_mem_localRing hh hS hmodel hf,
    fun i => hES _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))⟩

/-- **Stable toric refinements in corank zero.** Let `C` be a monomial chart of `L` with no non-monomial coordinates, `a` a Gauss tuple of radius `1` over `L`, and `g_t` finitely many isometric automorphisms of `Ω` that fix `k` and each `a_i` and map the henselization of `L(a)` onto itself. Then some toric refinement `C.refine z' w'` of `C` (Definition 20.3.2) has every `g_t` stable at it (Definition 20.3.1).

For `h = g_t` and `h = g_t⁻¹`, `Charts.IsMonomialChart.exists_finset_map_mem` gives finitely many elements of `L(a)` of absolute value at most `1` that force `h(R) ⊆ H` and `h(z_i) / z_i ∈ H` for a Hensel closed ring `H ⊇ R`. By step 2 they lie in `H(C', a)` once finitely many monomials `z^m` with `|z^m| ≤ 1` lie in `R'`, and the toric refinement `C'` of `Monomialization.exists_toricRefinement` for these monomials makes them adapted, so they lie in `R'`. Lemma 20.3.3(c) gives the stability. -/
theorem IsMonomialChart.exists_isToricRefinement_isStableAt (hC : IsMonomialChart L C)
    (hc : C.c = 0) {N : ℕ} {a : Fin N → HahnSeries ℝ κ} (ha : IsGaussTuple L a fun _ => 1)
    {ι : Type*} [Finite ι] (g : ι → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)
    (hg : ∀ t, IsIsometric (g t)) (hk : ∀ t, FixesGround k (g t))
    (hfix : ∀ t i, g t (a i) = a i)
    (hH : ∀ t, g t '' henselization (adjoinTuple L a) = henselization (adjoinTuple L a)) :
    ∃ (z' : Fin C.r → HahnSeries ℝ κ) (w' : Fin C.s → HahnSeries ℝ κ)
      (M : Matrix (Fin C.r) (Fin C.r) ℕ),
      IsToricRefinement L C z' w' M ∧ ∀ t, IsStableAt (C.refine z' w') a (g t) := by
  classical
  have := Fintype.ofFinite ι
  have hz := hC.z_ne_zero
  let h : ι × Bool → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ := fun p => cond p.2 (g p.1) (g p.1).symm
  have hh : ∀ p, IsIsometric (h p) := by
    rintro ⟨t, _ | _⟩
    · exact (hg t).symm
    · exact hg t
  have hhk : ∀ p, FixesGround k (h p) := by
    rintro ⟨t, _ | _⟩
    · exact (hk t).symm
    · exact hk t
  have hhH : ∀ p, h p '' henselization (adjoinTuple L a) = henselization (adjoinTuple L a) := by
    rintro ⟨t, _ | _⟩
    · exact image_symm_eq_of_image_eq (hH t)
    · exact hH t
  have hT := fun p => hC.exists_finset_map_mem (hh p) (hhk p) (hhH p)
  choose T hT1 hT2 using hT
  obtain ⟨Λ, hΛ1, hΛ2⟩ := hC.exists_finset_mem_chartHensel hc ha (univ.biUnion T) fun x hx => by
    obtain ⟨p, -, hx⟩ := mem_biUnion.1 hx
    exact hT1 p x hx
  obtain ⟨b, hT', hR, hx, hα, -, -, hadapt, -⟩ := exists_toricRefinement hC (Λ.image (zMonomial C))
    fun ψ hψ => by
      obtain ⟨m, -, rfl⟩ := mem_image.1 hψ
      exact ⟨1, isUnitIn_one, m, by rw [one_mul]; rfl⟩
  have hTR := isToricRefinement_toricChart b hT' hx hα
  refine ⟨_, _, _, hTR, fun t => ?_⟩
  set C' : Chart k κ := C.refine (fun j => zMonomial C (b j)) C.w
  have hΛC' : ∀ m ∈ Λ, zMonomial C m ∈ C'.ring := fun m hm =>
    (hadapt _ (mem_image_of_mem _ hm)).2.1 (hΛ1 m hm)
  have hXH := hΛ2 C' hR hΛC'
  have hHC : IsHenselClosed (hensClosure (Subring.closure
      ((C'.ring : Set (HahnSeries ℝ κ)) ∪ Set.range a))) := isHenselClosed_hensClosure _
  have hRH : (C.ring : Set (HahnSeries ℝ κ)) ⊆ chartHensel C' a := fun f hf =>
    le_hensClosure _ (Subring.subset_closure (Or.inl (hR hf)))
  have hdata : ∀ p, (∀ f ∈ C.ring, h p f ∈ chartHensel C' a) ∧
      ∀ i, h p (C.z i) / C.z i ∈ chartHensel C' a := fun p =>
    hT2 p _ hHC hRH fun x hx => hXH x (mem_biUnion.2 ⟨p, mem_univ _, hx⟩)
  have haH : ∀ i, a i ∈ chartHensel C' a := fun i =>
    le_hensClosure _ (Subring.subset_closure (Or.inr ⟨i, rfl⟩))
  have hfixs : ∀ i, (g t).symm (a i) = a i := fun i =>
    (RingEquiv.symm_apply_eq _).2 (hfix t i).symm
  refine hTR.isStableAt hz (hg t) (fun f hf => ?_) (fun f hf => ?_) (hdata (t, true)).2
    (hdata (t, false)).2
  · rcases hf with hf | ⟨i, rfl⟩
    · exact (hdata (t, true)).1 f hf
    · rw [hfix]
      exact haH i
  · rcases hf with hf | ⟨i, rfl⟩
    · exact (hdata (t, false)).1 f hf
    · rw [hfixs]
      exact haH i

end Singularity.Charts
