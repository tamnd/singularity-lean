/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.RadiusPos
import Singularity.Charts.Tower.Maps
import Singularity.Monomialization.Chart.ProductChartExt

/-!
# Restriction of centred points along monomial denominators, and close points

Let `C₂` be a regular local chart with monomial denominators over the ring of a chart `C₁`. A centred point of the product chart of `C₂` and a tuple `a` is fixed by its restriction to the product chart of `C₁` and `a`. Two points of a product chart that keep the closed unit ball and are close on generators of the model are close everywhere.

## Main results

* `Tower.restrictChartPt_injective_of_hasMonomialDenominators`: two points of the product chart of `C₂` and `a`, the first centred, with the same restriction to the product chart of `C₁` and `a`, are equal.
* `Tower.absVal_sub_lt_one_of_adjoin`: two points of the product chart of `C` and `a` that keep the closed unit ball and satisfy `|π₁ x - π₂ x| < 1` on a generating set of the model of `C` of absolute value at most `1` and on `a` satisfy `|π₁ f - π₂ f| < 1` for every `f`.

Closeness on the coordinates of `C` alone does not suffice: the two points induce embeddings of the residue field of the chart ring into `κ`, and closeness on the coordinates fixes them only on the residues of `w` and `a`, over which the residue field is in general separable algebraic and not trivial.

## The proof

For `f` in the ring of `C₂` take a monomial `b = e z^m` of `C₂` in the ring of `C₁` with `f b` in the ring of `C₁`. Clearing the negative exponents, `b ∏_{m_i < 0} z_i^{-m_i} = e ∏_{m_i > 0} z_i^{m_i}` in the ring of `C₂`. The centred point keeps `|z_i| > 0` and sends the unit `e` to a unit, so it does not vanish at `b`. Both points agree at `b` and at `f b`, hence at `f`. They agree at `a` too, and a point of the product chart is fixed by its values on the model of `C₂` and on `a` (`Monomialization.productChart_algHom_ext`).

For close points, the elements `x` of the ring with `|π_i x| ≤ 1` and `|π₁ x - π₂ x| < 1` form a subalgebra, since `π₁(x y) - π₂(x y) = (π₁ x - π₂ x) π₁ y + π₂ x (π₁ y - π₂ y)`. It contains the generators, hence the model of the product chart. An element `f = x / s` with `|s| = 1` has `π₁ f - π₂ f = π₁(s⁻¹) π₂(s⁻¹) ((π₁ x - π₂ x) π₂ s + π₂ x (π₂ s - π₁ s))`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Charts.Tower

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- A centred point of the product chart of a regular local chart `C` and `a` does not vanish at a monomial of `C` that lies in the ring of `C`. -/
theorem ChartPt.ne_zero_of_isMonomial {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    (hC : IsRegularLocalChart L C) {N : ℕ} {a : Fin N → HahnSeries ℝ κ} {π : ChartPt C a}
    (hπ : IsCentredPt (ptTuple hC a) π) {b : HahnSeries ℝ κ} (hb : b ∈ C.ring)
    (hm : IsMonomial C b) :
    π ⟨b, Monomialization.ring_le_productChart hb⟩ ≠ 0 := by
  obtain ⟨e, ⟨he, he0, hei⟩, m, hbm⟩ := hm
  let R := (Monomialization.productChart C a).ring
  let E : R := ⟨e, Monomialization.ring_le_productChart he⟩
  let E' : R := ⟨e⁻¹, Monomialization.ring_le_productChart hei⟩
  have hE : π E ≠ 0 := by
    intro h0
    have h1 : E * E' = 1 := Subtype.ext (mul_inv_cancel₀ he0)
    have h2 := congrArg π h1
    rw [map_mul, h0, zero_mul, map_one] at h2
    exact zero_ne_one h2
  have hz : ∀ i, π (ptTuple hC a (Sum.inl i)) ≠ 0 := by
    intro i h0
    have h1 := hπ.2.2 (Sum.inl i)
    rw [h0, map_zero] at h1
    exact hC.z_ne_zero i ((Valuation.zero_iff _).1 h1.symm)
  have hkey : (⟨b, Monomialization.ring_le_productChart hb⟩ : R) *
      ∏ i, ptTuple hC a (Sum.inl i) ^ (-m i).toNat =
        E * ∏ i, ptTuple hC a (Sum.inl i) ^ (m i).toNat := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow,
      coe_ptTuple_inl, E]
    rw [hbm, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hC.z_ne_zero i)]
    congr 1
    omega
  intro h0
  have h1 := congrArg π hkey
  simp only [map_mul, map_prod, map_pow, h0, zero_mul] at h1
  exact mul_ne_zero hE (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hz i)) h1.symm

/-- **Restriction along monomial denominators is injective on centred points.** Let `C₂` be a regular local chart with monomial denominators over the ring of `C₁`. Two points of the product chart of `C₂` and `a`, the first centred, with the same restriction to the product chart of `C₁` and `a`, are equal. -/
theorem restrictChartPt_injective_of_hasMonomialDenominators
    {L : IntermediateField k (HahnSeries ℝ κ)} {C₁ C₂ : Chart k κ}
    (hC₂ : IsRegularLocalChart L C₂) (h : C₁.ring ≤ C₂.ring)
    (hden : HasMonomialDenominators C₂ (C₁.ring : Set (HahnSeries ℝ κ))) {N : ℕ}
    (a : Fin N → HahnSeries ℝ κ) {π₁ π₂ : ChartPt C₂ a} (hπ₁ : IsCentredPt (ptTuple hC₂ a) π₁)
    (he : restrictChartPt π₁ h = restrictChartPt π₂ h) : π₁ = π₂ := by
  have hag : ∀ x : (Monomialization.productChart C₂ a).ring,
      (x : HahnSeries ℝ κ) ∈ (Monomialization.productChart C₁ a).ring → π₁ x = π₂ x :=
    fun x hx => DFunLike.congr_fun he ⟨x, hx⟩
  refine Monomialization.productChart_algHom_ext (fun x hx => ?_) fun i x hx => hag x ?_
  · obtain ⟨b, hb, hbm, hfb⟩ := hden.2 x (Monomialization.mem_localRing_of_mem hx)
    let B : (Monomialization.productChart C₂ a).ring :=
      ⟨b, Monomialization.ring_le_productChart (h hb)⟩
    have hB : π₁ B = π₂ B := hag B (Monomialization.ring_le_productChart hb)
    have hxB : π₁ (x * B) = π₂ (x * B) := hag _ (Monomialization.ring_le_productChart hfb)
    rw [map_mul, map_mul, hB] at hxB
    refine mul_right_cancel₀ ?_ hxB
    rw [← hB]
    exact ChartPt.ne_zero_of_isMonomial hC₂ hπ₁ (h hb) hbm
  · rw [hx]
    exact Monomialization.mem_localRing_of_mem (Monomialization.mem_productChart_model i)

/-- **Points close on generators are close.** Let `t` generate the model of `C`, with `|x| ≤ 1` on `t` and `|a_j| ≤ 1`. Two points of the product chart of `C` and `a` that keep the closed unit ball and satisfy `|π₁ x - π₂ x| < 1` on `t` and on `a` satisfy `|π₁ f - π₂ f| < 1` for every `f`. -/
theorem absVal_sub_lt_one_of_adjoin {C : Chart k κ} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
    {t : Set (HahnSeries ℝ κ)} (ht : Algebra.adjoin k t = C.model)
    (ht1 : ∀ x ∈ t, absVal x ≤ 1) (ha1 : ∀ j, absVal (a j) ≤ 1) {π₁ π₂ : ChartPt C a}
    (h₁ : ∀ f : (Monomialization.productChart C a).ring, absVal (f : HahnSeries ℝ κ) ≤ 1 →
      absVal (π₁ f) ≤ 1)
    (h₂ : ∀ f : (Monomialization.productChart C a).ring, absVal (f : HahnSeries ℝ κ) ≤ 1 →
      absVal (π₂ f) ≤ 1)
    (hτ : ∀ x : (Monomialization.productChart C a).ring, (x : HahnSeries ℝ κ) ∈ t →
      absVal (π₁ x - π₂ x) < 1)
    (ha : ∀ j, absVal (π₁ (aPt C a j) - π₂ (aPt C a j)) < 1)
    (f : (Monomialization.productChart C a).ring) : absVal (π₁ f - π₂ f) < 1 := by
  let R := (Monomialization.productChart C a).ring
  have hlt : ∀ {u v w : HahnSeries ℝ κ}, absVal u < 1 → absVal v ≤ 1 → absVal w ≤ 1 →
      absVal (u * v) < 1 ∧ absVal (w * u) < 1 := fun hu hv hw => by
    rw [map_mul, map_mul]
    exact ⟨mul_lt_one_of_lt_of_le hu hv, by rw [mul_comm]; exact mul_lt_one_of_lt_of_le hu hw⟩
  let S : Subalgebra k (HahnSeries ℝ κ) :=
    { carrier := {x | ∃ hx : x ∈ R, absVal (π₁ ⟨x, hx⟩) ≤ 1 ∧ absVal (π₂ ⟨x, hx⟩) ≤ 1 ∧
        absVal (π₁ ⟨x, hx⟩ - π₂ ⟨x, hx⟩) < 1}
      mul_mem' := by
        rintro x y ⟨hx, hx₁, hx₂, hxd⟩ ⟨hy, hy₁, hy₂, hyd⟩
        refine ⟨R.mul_mem hx hy, ?_⟩
        rw [show (⟨x * y, R.mul_mem hx hy⟩ : R) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul, map_mul,
          map_mul, map_mul]
        refine ⟨mul_le_one' hx₁ hy₁, mul_le_one' hx₂ hy₂, ?_⟩
        rw [show π₁ ⟨x, hx⟩ * π₁ ⟨y, hy⟩ - π₂ ⟨x, hx⟩ * π₂ ⟨y, hy⟩ =
          (π₁ ⟨x, hx⟩ - π₂ ⟨x, hx⟩) * π₁ ⟨y, hy⟩ + π₂ ⟨x, hx⟩ * (π₁ ⟨y, hy⟩ - π₂ ⟨y, hy⟩) by ring]
        exact Valuation.map_add_lt _ (hlt hxd hy₁ hx₂).1 (hlt hyd hy₁ hx₂).2
      add_mem' := by
        rintro x y ⟨hx, hx₁, hx₂, hxd⟩ ⟨hy, hy₁, hy₂, hyd⟩
        refine ⟨R.add_mem hx hy, ?_⟩
        rw [show (⟨x + y, R.add_mem hx hy⟩ : R) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add π₁,
          map_add π₂, add_sub_add_comm]
        exact ⟨Valuation.map_add_le _ hx₁ hy₁, Valuation.map_add_le _ hx₂ hy₂,
          Valuation.map_add_lt _ hxd hyd⟩
      algebraMap_mem' := fun c => by
        refine ⟨R.algebraMap_mem c, ?_⟩
        rw [show (⟨_, R.algebraMap_mem c⟩ : R) = algebraMap k R c from rfl, AlgHom.commutes,
          AlgHom.commutes, sub_self, map_zero]
        have hc : absVal (algebraMap k (HahnSeries ℝ κ) c) ≤ 1 :=
          absVal_C_le_one (algebraMap k κ c)
        exact ⟨hc, hc, zero_lt_one⟩ }
  have hgen : ∀ x : R, absVal (x : HahnSeries ℝ κ) ≤ 1 → absVal (π₁ x - π₂ x) < 1 →
      (x : HahnSeries ℝ κ) ∈ S := fun x hx hd => ⟨x.2, h₁ x hx, h₂ x hx, hd⟩
  have hB : Algebra.adjoin k ((C.model : Set (HahnSeries ℝ κ)) ∪ Set.range a) ≤ S := by
    refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · rw [← ht]
      refine Algebra.adjoin_le fun x hx => ?_
      have hxR : x ∈ R := Monomialization.mem_localRing_of_mem
        (Monomialization.model_le_productChart (ht ▸ Algebra.subset_adjoin hx))
      exact hgen ⟨x, hxR⟩ (ht1 x hx) (hτ _ hx)
    · rintro _ ⟨j, rfl⟩
      exact hgen (aPt C a j) (ha1 j) (ha j)
  obtain ⟨x, hx, s, hs, hs1, hf⟩ := f.2
  obtain ⟨_, hx₁, hx₂, hxd⟩ := hB hx
  obtain ⟨_, hs₁, hs₂, hsd⟩ := hB hs
  have hs0 : s ≠ 0 := fun h0 => by simp [h0] at hs1
  let X : R := ⟨x, Monomialization.mem_localRing_of_mem hx⟩
  let Sx : R := ⟨s, Monomialization.mem_localRing_of_mem hs⟩
  let T : R := ⟨s⁻¹, Monomialization.inv_mem_localRing (Monomialization.mem_localRing_of_mem hs) hs1⟩
  have hT : absVal (T : HahnSeries ℝ κ) ≤ 1 := by simp [T, map_inv₀, hs1]
  have hST : Sx * T = 1 := Subtype.ext (mul_inv_cancel₀ hs0)
  have e₁ : π₁ Sx * π₁ T = 1 := by rw [← map_mul, hST, map_one]
  have e₂ : π₂ Sx * π₂ T = 1 := by rw [← map_mul, hST, map_one]
  rw [show f = X * T from Subtype.ext (hf.trans (div_eq_mul_inv x s)), map_mul, map_mul,
    show π₁ X * π₁ T - π₂ X * π₂ T = π₁ T * π₂ T * ((π₁ X - π₂ X) * π₂ Sx +
      π₂ X * (π₂ Sx - π₁ Sx)) by linear_combination (π₂ T * π₂ X) * e₁ - (π₁ T * π₁ X) * e₂,
    map_mul, map_mul]
  rw [mul_comm]
  refine mul_lt_one_of_lt_of_le ?_ (mul_le_one' (h₁ T hT) (h₂ T hT))
  have hsd' : absVal (π₂ Sx - π₁ Sx) < 1 := by rw [Valuation.map_sub_swap]; exact hsd
  exact Valuation.map_add_lt _ (hlt hxd hs₂ hx₂).1 (hlt hsd' hs₂ hx₂).2

end Singularity.Charts.Tower
