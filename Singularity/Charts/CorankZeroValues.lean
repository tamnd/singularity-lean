/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.MonomialExponents

/-!
# A chart of corank zero determines the value group and the residue field

Step 1 of the proof of Proposition 20.4.7(b) of Volume 10 of the handbook. Let `C = (R; z; ; w)` be a monomial chart of `L` with no non-monomial coordinates (`c = 0`). Every nonzero `f ∈ L` has a leading monomial: there are a unit `u` of `R` and `m ∈ ℤ^r` with `|f - u z^m| < |f|`. Hence `|f| = |z^m|`, so the values `|z_i|` generate `|L^×|`, and an element of `L` of absolute value at most `1` is congruent to an element of `R` modulo the elements of absolute value less than `1`, so the residue field of `L` is that of `R`.

The book embeds `L` in the henselization of `κ_0(z)` for a trivially valued field `κ_0` of representatives of the residue field of `R`. The Lean proof is the `m`-adic expansion instead. When `c = 0`, (C1) says that the maximal ideal of `R` is `(z)`. Splitting each coefficient into a unit or a combination of the `z_i` writes every `f ∈ R` as `∑ a_μ z^μ + ∑ d_ν z^ν`, where the first sum runs over `|μ| < N` with each `a_μ` zero or a unit, and the second runs over `|ν| = N` with `d_ν ∈ R`. The tail has absolute value at most `max_i |z_i|^N`. By (C2), distinct exponents `μ` give distinct values `|z^μ|`, so the first sum has a unique largest term once `N` is large. A quotient `f = a / b` of elements of the model then has the quotient of the leading monomials of `a` and `b` as its leading monomial.

## Main results

* `Charts.IsRegularLocalChart.exists_expansion`: the expansion of `f ∈ R` to order `N` in the `z_i`.
* `Charts.IsMonomialChart.exists_absVal_sub_lt`: every nonzero `f ∈ L` has a leading monomial `u z^m`.
* `Charts.IsMonomialChart.exists_absVal_eq_zpow`: `|f| = |z^m|` for some `m ∈ ℤ^r`, the values `|z_i|` generate `|L^×|`.
* `Charts.IsMonomialChart.exists_absVal_sub_lt_one`: every `f ∈ L` with `|f| ≤ 1` is congruent to some `g ∈ R` modulo the elements of absolute value less than `1`, so `κ(R) = κ_L`.
-/

open NNReal Finset

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- Multiplying a monomial `z^ν` by `z_i` adds `1` to the exponent of `z_i`. -/
theorem prod_pow_add_single (ν : Fin C.r → ℕ) (i : Fin C.r) :
    ∏ j, C.z j ^ (ν + Pi.single i 1 : Fin C.r → ℕ) j = C.z i * ∏ j, C.z j ^ ν j := by
  classical
  simp only [Pi.add_apply, pow_add, prod_mul_distrib]
  rw [mul_comm]
  congr 1
  rw [prod_eq_single i (fun j _ hj => by simp [hj]) (fun h => absurd (mem_univ i) h)]
  simp

/-- **Proposition 20.4.7(b)**, Step 1, the `m`-adic expansion. If `C` is a regular local chart with `c = 0`, every `f ∈ R` is `∑_{|μ| < N} a_μ z^μ + ∑_{|ν| = N} d_ν z^ν` with each `a_μ` zero or a unit of `R` and each `d_ν ∈ R`. Induction on `N`: a coefficient `d_ν` of the tail is a unit, or it lies in the maximal ideal, which is `(z)` by (C1). -/
theorem IsRegularLocalChart.exists_expansion (hC : IsRegularLocalChart L C) (hc : C.c = 0)
    {f : HahnSeries ℝ κ} (hf : f ∈ C.ring) (N : ℕ) :
    ∃ a d : (Fin C.r → ℕ) → HahnSeries ℝ κ, (∀ μ, a μ = 0 ∨ IsUnitIn C.ring (a μ)) ∧
      (∀ ν, d ν ∈ C.ring) ∧
      f = ∑ μ ∈ (range N).biUnion (Nat.antidiagonalTuple C.r), a μ * ∏ i, C.z i ^ μ i +
        ∑ ν ∈ Nat.antidiagonalTuple C.r N, d ν * ∏ i, C.z i ^ ν i := by
  classical
  induction N with
  | zero =>
    refine ⟨0, fun _ => f, fun _ => Or.inl rfl, fun _ => hf, ?_⟩
    simp [Nat.antidiagonalTuple_zero_right]
  | succ N ih =>
    obtain ⟨a, d, ha, hd, hfe⟩ := ih
    have hsplit : ∀ ν, ∃ g : Fin C.r → HahnSeries ℝ κ, (∀ i, g i ∈ C.ring) ∧
        d ν = (if IsUnitIn C.ring (d ν) then d ν else 0) + ∑ i, g i * C.z i := by
      intro ν
      by_cases hu : IsUnitIn C.ring (d ν)
      · exact ⟨0, fun _ => zero_mem _, by simp [hu]⟩
      · have hlt := (not_isUnitIn_localRing_iff hC.model.2.2.2 (hd ν)).1 hu
        obtain ⟨g, h, hg, -, hgh⟩ := (hC.maximalIdeal _ (hd ν)).1 hlt
        have hy : ∑ j, h j * C.y j = 0 :=
          sum_eq_zero fun j _ => absurd j.isLt (by omega)
        refine ⟨g, hg, ?_⟩
        simp only [hu, ↓reduceIte, zero_add]
        rw [hgh, hy, add_zero]
    choose g hg hgd using hsplit
    set B := (range N).biUnion (Nat.antidiagonalTuple C.r)
    set T := Nat.antidiagonalTuple C.r N
    let φ : (Fin C.r → ℕ) × Fin C.r → Fin C.r → ℕ := fun x => x.1 + Pi.single x.2 1
    have hφ : ∀ x ∈ T ×ˢ (univ : Finset (Fin C.r)), φ x ∈ Nat.antidiagonalTuple C.r (N + 1) := by
      intro x hx
      have h1 := Nat.mem_antidiagonalTuple.1 (mem_product.1 hx).1
      rw [Nat.mem_antidiagonalTuple]
      simp [φ, sum_add_distrib, h1]
    refine ⟨fun μ => if μ ∈ T then (if IsUnitIn C.ring (d μ) then d μ else 0) else a μ,
      fun ν => ∑ x ∈ (T ×ˢ univ).filter (fun x => φ x = ν), g x.1 x.2, fun μ => ?_,
      fun ν => sum_mem fun x _ => hg _ _, ?_⟩
    · by_cases hμ : μ ∈ T
      · by_cases hu : IsUnitIn C.ring (d μ) <;> simp [hμ, hu]
      · simpa [hμ] using ha μ
    have hdisj : Disjoint B T := by
      refine disjoint_left.2 fun μ hμB hμT => ?_
      obtain ⟨j, hj, hμj⟩ := mem_biUnion.1 hμB
      have h1 := Nat.mem_antidiagonalTuple.1 hμj
      have h2 := Nat.mem_antidiagonalTuple.1 hμT
      have := mem_range.1 hj
      omega
    have hB : (range (N + 1)).biUnion (Nat.antidiagonalTuple C.r) = T ∪ B := by
      rw [range_add_one, biUnion_insert]
    rw [hB, sum_union hdisj.symm]
    have hBa : ∑ μ ∈ B, (if μ ∈ T then (if IsUnitIn C.ring (d μ) then d μ else 0) else a μ) *
        ∏ i, C.z i ^ μ i = ∑ μ ∈ B, a μ * ∏ i, C.z i ^ μ i :=
      sum_congr rfl fun μ hμ => by simp [disjoint_left.1 hdisj hμ]
    have hTa : ∑ μ ∈ T, (if μ ∈ T then (if IsUnitIn C.ring (d μ) then d μ else 0) else a μ) *
        ∏ i, C.z i ^ μ i =
        ∑ μ ∈ T, (if IsUnitIn C.ring (d μ) then d μ else 0) * ∏ i, C.z i ^ μ i :=
      sum_congr rfl fun μ hμ => by simp [hμ]
    have htail : ∑ ν ∈ Nat.antidiagonalTuple C.r (N + 1),
        (∑ x ∈ (T ×ˢ univ).filter (fun x => φ x = ν), g x.1 x.2) * ∏ i, C.z i ^ ν i =
        ∑ ν ∈ T, ∑ i, g ν i * ∏ j, C.z j ^ φ (ν, i) j := by
      calc _ = ∑ x ∈ T ×ˢ (univ : Finset (Fin C.r)), g x.1 x.2 * ∏ j, C.z j ^ φ x j := by
            rw [← sum_fiberwise_of_maps_to hφ]
            refine sum_congr rfl fun ν _ => ?_
            rw [sum_mul]
            refine sum_congr rfl fun x hx => ?_
            rw [(mem_filter.1 hx).2]
        _ = _ := sum_product _ _ _
    have hTd : ∑ ν ∈ T, d ν * ∏ i, C.z i ^ ν i =
        ∑ μ ∈ T, (if IsUnitIn C.ring (d μ) then d μ else 0) * ∏ i, C.z i ^ μ i +
          ∑ ν ∈ T, ∑ i, g ν i * ∏ j, C.z j ^ φ (ν, i) j := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun ν _ => ?_
      conv_lhs => rw [hgd ν]
      rw [add_mul, sum_mul]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      simp only [φ, prod_pow_add_single]
      ring
    beta_reduce
    rw [hBa, hTa, htail, hfe, hTd]
    ring

/-- By (C2), distinct exponents `μ ∈ ℕ^r` give distinct values `|z^μ|`. -/
theorem IsMonomialChart.absVal_prod_pow_injective (hC : IsMonomialChart L C) :
    Function.Injective fun μ : Fin C.r → ℕ => absVal (∏ i, C.z i ^ μ i) := by
  intro μ ν h
  have hcast : ∀ μ : Fin C.r → ℕ, ∏ i, C.z i ^ μ i = zMonomial C fun i => (μ i : ℤ) := fun μ => by
    simp [zMonomial, zpow_natCast]
  simp only [hcast, absVal_of_ne_zero (zMonomial_ne_zero hC.z_ne_zero _)] at h
  rw [Real.toNNReal_eq_toNNReal_iff (Real.exp_pos _).le (Real.exp_pos _).le, Real.exp_eq_exp,
    neg_inj, order_zMonomial hC.z_ne_zero, order_zMonomial hC.z_ne_zero] at h
  funext i
  exact_mod_cast congrFun (zOrder_injective hC.order_linearIndependent h) i

/-- A nonzero sum `∑_{μ ∈ S} a_μ z^μ` whose coefficients are zero or units of `R` has a unique largest term, by (C2), so some unit `a_μ` has `|∑ - a_μ z^μ| < |a_μ z^μ|`. -/
theorem IsMonomialChart.exists_absVal_sum_sub_lt (hC : IsMonomialChart L C)
    {S : Finset (Fin C.r → ℕ)} {a : (Fin C.r → ℕ) → HahnSeries ℝ κ}
    (ha : ∀ μ, a μ = 0 ∨ IsUnitIn C.ring (a μ)) (hP : ∑ μ ∈ S, a μ * ∏ i, C.z i ^ μ i ≠ 0) :
    ∃ μ, IsUnitIn C.ring (a μ) ∧ absVal (∑ ν ∈ S, a ν * ∏ i, C.z i ^ ν i -
      a μ * ∏ i, C.z i ^ μ i) < absVal (a μ * ∏ i, C.z i ^ μ i) := by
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
  refine ⟨μ₀, hu, ?_⟩
  rw [← sum_erase_eq_sub hμ₀S, habs μ₀ hu]
  refine Valuation.map_sum_lt _ ((map_ne_zero absVal).2 hz0) fun μ hμ => ?_
  obtain ⟨hμμ₀, hμS⟩ := mem_erase.1 hμ
  rcases ha μ with h0 | h
  · rw [h0, zero_mul, map_zero]
    exact pos_iff_ne_zero.2 ((map_ne_zero absVal).2 hz0)
  · rw [habs μ h]
    exact lt_of_le_of_ne (hmax μ (mem_filter.2 ⟨hμS, h.2.1⟩))
      fun he => hμμ₀ (hC.absVal_prod_pow_injective he)

/-- **Proposition 20.4.7(b)**, Step 1, for the ring. If `C` is a monomial chart with `c = 0`, every nonzero `f ∈ R` has a leading monomial: `|f - u z^μ| < |f|` for a unit `u` of `R` and `μ ∈ ℕ^r`. Expand `f` to an order `N` with `max_i |z_i|^N < |f|` and take the largest term. -/
theorem IsMonomialChart.exists_absVal_sub_lt_of_mem_ring (hC : IsMonomialChart L C)
    (hc : C.c = 0) {f : HahnSeries ℝ κ} (hf : f ∈ C.ring) (hf0 : f ≠ 0) :
    ∃ u, IsUnitIn C.ring u ∧ ∃ μ : Fin C.r → ℕ, absVal (f - u * ∏ i, C.z i ^ μ i) < absVal f := by
  have hA := hC.model.2.2.2
  set ε : ℝ≥0 := univ.sup fun i => absVal (C.z i)
  have hε : ε < 1 := (Finset.sup_lt_iff (by simp)).2 fun i _ => hC.absVal_z_lt_one i
  have hfpos : 0 < absVal f := pos_iff_ne_zero.2 ((map_ne_zero absVal).2 hf0)
  obtain ⟨N, hN⟩ := _root_.exists_pow_lt_of_lt_one hfpos hε
  obtain ⟨a, d, ha, hd, hfe⟩ := hC.exists_expansion hc hf N
  set P := ∑ μ ∈ (range N).biUnion (Nat.antidiagonalTuple C.r), a μ * ∏ i, C.z i ^ μ i
  set T := ∑ ν ∈ Nat.antidiagonalTuple C.r N, d ν * ∏ i, C.z i ^ ν i
  have hT : absVal T < absVal f := by
    refine lt_of_le_of_lt (Valuation.map_sum_le _ fun ν hν => ?_) hN
    rw [map_mul, ← one_mul (ε ^ N), ← Nat.mem_antidiagonalTuple.1 hν, ← prod_pow_eq_pow_sum,
      map_prod]
    refine mul_le_mul' (absVal_le_one_of_mem_localRing hA (hd ν)) (prod_le_prod fun i _ => ?_)
    rw [map_pow]
    exact pow_le_pow_left' (le_sup (f := fun i => absVal (C.z i)) (mem_univ i)) _
  have hPf : absVal P = absVal f :=
    Valuation.map_eq_of_sub_lt _ (by
      rw [show P - f = -T by rw [hfe]; ring, Valuation.map_neg]
      exact hT)
  have hP0 : P ≠ 0 := fun h => hf0 ((map_eq_zero absVal).1 (by rw [← hPf, h, map_zero]))
  obtain ⟨μ, hu, hlt⟩ := hC.exists_absVal_sum_sub_lt ha hP0
  have hlead : absVal (a μ * ∏ i, C.z i ^ μ i) = absVal f := by
    rw [← hPf]
    exact (Valuation.map_eq_of_sub_lt _ hlt).symm
  refine ⟨a μ, hu, μ, ?_⟩
  have hsplit : f - a μ * ∏ i, C.z i ^ μ i = (P - a μ * ∏ i, C.z i ^ μ i) + T := by
    rw [hfe]
    ring
  rw [hsplit]
  exact Valuation.map_add_lt _ (hlead ▸ hlt) hT

/-- **Proposition 20.4.7(b)**, Step 1. If `C` is a monomial chart of `L` with `c = 0`, every nonzero `f ∈ L` has a leading monomial: `|f - u z^m| < |f|` for a unit `u` of `R` and `m ∈ ℤ^r`. Write `f = a / b` with `a, b` in the model and divide the leading monomials of `a` and `b`. -/
theorem IsMonomialChart.exists_absVal_sub_lt (hC : IsMonomialChart L C) (hc : C.c = 0)
    {f : HahnSeries ℝ κ} (hf : f ∈ L) (hf0 : f ≠ 0) :
    ∃ u, IsUnitIn C.ring u ∧ ∃ m : Fin C.r → ℤ, absVal (f - u * ∏ i, C.z i ^ m i) < absVal f := by
  have hA := hC.model.2.2.2
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hC.model.2.2.1 f hf
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hf0 (zero_div b)
  obtain ⟨ua, hua, μ, hμ⟩ :=
    hC.exists_absVal_sub_lt_of_mem_ring hc (mem_localRing_of_mem ha) ha0
  obtain ⟨ub, hub, ν, hν⟩ :=
    hC.exists_absVal_sub_lt_of_mem_ring hc (mem_localRing_of_mem hb) hb0
  set X := ua * ∏ i, C.z i ^ μ i with hXd
  set Y := ub * ∏ i, C.z i ^ ν i with hYd
  have hX : absVal X = absVal a :=
    Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
  have hY : absVal Y = absVal b :=
    Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
  have hapos : 0 < absVal a := pos_iff_ne_zero.2 ((map_ne_zero absVal).2 ha0)
  have hbpos : 0 < absVal b := pos_iff_ne_zero.2 ((map_ne_zero absVal).2 hb0)
  have hY0 : Y ≠ 0 := fun h => by rw [h, map_zero] at hY; exact hbpos.ne' hY.symm
  refine ⟨ua * ub⁻¹, isUnitIn_mul hua (isUnitIn_inv hub), fun i => (μ i : ℤ) - ν i, ?_⟩
  have key : ua * ub⁻¹ * ∏ i, C.z i ^ ((μ i : ℤ) - ν i) = X / Y := by
    rw [hXd, hYd, mul_div_mul_comm, div_eq_mul_inv ua ub, ← prod_div_distrib]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [zpow_sub₀ (hC.z_ne_zero i), zpow_natCast, zpow_natCast]
  rw [key, div_sub_div _ _ hb0 hY0, map_div₀, map_div₀, map_mul, hY]
  have hnum : a * Y - b * X = (a - X) * Y + X * (Y - b) := by ring
  calc absVal (a * Y - b * X) / (absVal b * absVal b)
      < absVal a * absVal b / (absVal b * absVal b) := by
        refine div_lt_div_of_pos_right ?_ (mul_pos hbpos hbpos)
        rw [hnum]
        refine Valuation.map_add_lt _ ?_ ?_
        · rw [map_mul, hY]
          exact mul_lt_mul_of_pos_right hμ hbpos
        · rw [map_mul, hX, Valuation.map_sub_swap]
          exact mul_lt_mul_of_pos_left hν hapos
    _ = absVal a / absVal b := mul_div_mul_right _ _ hbpos.ne'

/-- **Proposition 20.4.7(b)**, Step 1, the value group. If `C` is a monomial chart of `L` with `c = 0`, every nonzero `f ∈ L` has `|f| = |z^m|` for some `m ∈ ℤ^r`, so the values `|z_i|` generate `|L^×|`. -/
theorem IsMonomialChart.exists_absVal_eq_zpow (hC : IsMonomialChart L C) (hc : C.c = 0)
    {f : HahnSeries ℝ κ} (hf : f ∈ L) (hf0 : f ≠ 0) :
    ∃ m : Fin C.r → ℤ, absVal f = absVal (∏ i, C.z i ^ m i) := by
  obtain ⟨u, hu, m, hm⟩ := hC.exists_absVal_sub_lt hc hf hf0
  refine ⟨m, ?_⟩
  have h := (Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap] :
    absVal (u * ∏ i, C.z i ^ m i - f) < absVal f))
  rw [map_mul, ((isUnitIn_localRing_iff hC.model.2.2.2).1 hu).2, one_mul] at h
  exact h.symm

/-- **Proposition 20.4.7(b)**, Step 1, the residue field. If `C` is a monomial chart of `L` with `c = 0`, every `f ∈ L` with `|f| ≤ 1` has `|f - g| < 1` for some `g ∈ R`, so `κ(R) = κ_L`. When `|f| = 1` the leading monomial `u z^m` has `|u z^m| = 1`, so `m = 0` by (C2) and `g = u`. -/
theorem IsMonomialChart.exists_absVal_sub_lt_one (hC : IsMonomialChart L C) (hc : C.c = 0)
    {f : HahnSeries ℝ κ} (hf : f ∈ L) (hf1 : absVal f ≤ 1) :
    ∃ g ∈ C.ring, absVal (f - g) < 1 := by
  rcases hf1.lt_or_eq with hlt | heq
  · exact ⟨0, zero_mem _, by rwa [sub_zero]⟩
  have hf0 : f ≠ 0 := fun h => by simp [h] at heq
  obtain ⟨u, hu, m, hm⟩ := hC.exists_absVal_sub_lt hc hf hf0
  have h := (Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap] :
    absVal (u * ∏ i, C.z i ^ m i - f) < absVal f))
  rw [heq] at h hm
  obtain rfl := (Monomialization.IsMonomialChart.absVal_mul_prod_zpow_eq_one_iff hC hu m).1 h
  exact ⟨u, hu.1, by simpa using hm⟩

end Singularity.Charts
