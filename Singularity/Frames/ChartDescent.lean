/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CotangentHeight
import Singularity.Algebra.GenericTranslateOrbit
import Singularity.Charts.ValuedFieldRegular
import Singularity.Scheme.SncLogRegular

/-!
# Chart descent: flows that keep a chart, and the canonical ideal

Let `C = (R; z; y; w)` be a regular local chart of a field `L` with an absolute value, and `θ : L → L⟦X⟧` a flow (a ring map whose constant coefficient is the identity) whose coefficients keep `R`. This file proves Steps 1 and 2 of the chart descent of Statement P (item PC.7g).

* `R` is a regular local ring, since `z, y` generate its maximal ideal and `r + c` is its dimension.
* If `θ` maps an element `p ≠ 0` with `p / (z_1 ⋯ z_r) ∈ R` to a multiple `p U` with `U` over `R`, then `θ` maps each `z_i` to `z_i V_i` with `V_i` over `R` and `V_i(0) = 1`. The ideal `(p)` of `R` is invariant, and `(z_i)` is a minimal prime over it: it is a prime of height one containing `p`, and a smaller prime has height zero, so it is `0`. Minimal primes of invariant ideals are invariant. So `θ` maps every monomial `b = e z^m` to `b u` with `u` over `R` and `u(0) = 1`, since such `u` are units of `R⟦X⟧`.
* Step 1: a subring `R0 ⊆ R` over which `C` has monomial denominators has a monomial `b ∈ R0` with `g b ∈ R0` for every generator `g` of the model of `C`. The canonical ideal `I = {f ∈ R0 : f / b ∈ R}` contains `b` and a power of `p`.
* Step 2: every flow that keeps `R0` and `R` keeps `I`, since `θ f = b u θ(f / b)`.

## Main definitions

* `IsRegularLocalChart.chartIdeal`: the canonical ideal `I = {f ∈ R0 : f / b ∈ R}`.

## Main results

* `IsRegularLocalChart.span_eq_and_dim`: the coordinates `z, y` generate the maximal ideal of `R`, whose dimension is `r + c`.
* `IsRegularLocalChart.isRegularLocalRing_centerRing`: the ring of a regular local chart is a regular local ring.
* `IsRegularLocalChart.exists_flow_z_eq`, `IsRegularLocalChart.exists_flow_eq_mul_of_isMonomial`: the flow maps coordinates and monomials to unit multiples.
* `IsRegularLocalChart.exists_commonDenominator`: Step 1, the common monomial denominator `b`.
* `IsRegularLocalChart.coeff_mem_chartIdeal`: Step 2, the flow keeps the canonical ideal.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open IsLocalRing PowerSeries

universe u

namespace Singularity.Charts.ValuedField

variable {k L : Type u} [Field k] [Field L] [Algebra k L] {v : AbsValue k L} {C : Chart k L}

section Restrict

variable (θ : L →+* PowerSeries L) {S : Type*} [SetLike S L] [SubringClass S L] (R : S)
  (hθ : ∀ f ∈ R, ∀ n, coeff n (θ f) ∈ R)

/-- The series `θ f` read over a subring `R` that contains its coefficients. -/
private noncomputable def restrictSeries (f : R) : PowerSeries R :=
  mk fun n => ⟨coeff n (θ f), hθ f f.2 n⟩

private theorem map_restrictSeries (f : R) :
    map (SubringClass.subtype R) (restrictSeries θ R hθ f) = θ f := by
  ext n
  rw [coeff_map, restrictSeries, coeff_mk]
  rfl

/-- The flow `θ` read as a ring map `R → R⟦X⟧`. -/
private noncomputable def restrictFlow : R →+* PowerSeries R where
  toFun := restrictSeries θ R hθ
  map_one' := PowerSeries.map_injective (SubringClass.subtype R) Subtype.val_injective (by
    rw [map_restrictSeries, map_one, OneMemClass.coe_one, map_one])
  map_mul' f g := PowerSeries.map_injective (SubringClass.subtype R) Subtype.val_injective (by
    rw [map_restrictSeries, map_mul, map_restrictSeries, map_restrictSeries, MulMemClass.coe_mul,
      map_mul])
  map_zero' := PowerSeries.map_injective (SubringClass.subtype R) Subtype.val_injective (by
    rw [map_restrictSeries, map_zero, ZeroMemClass.coe_zero, map_zero])
  map_add' f g := PowerSeries.map_injective (SubringClass.subtype R) Subtype.val_injective (by
    rw [map_restrictSeries, map_add, map_restrictSeries, map_restrictSeries, AddMemClass.coe_add,
      map_add])

private theorem coe_coeff_restrictFlow (f : R) (n : ℕ) :
    ((coeff n (restrictFlow θ R hθ f) : R) : L) = coeff n (θ f) := by
  rw [show restrictFlow θ R hθ f = restrictSeries θ R hθ f from rfl, restrictSeries, coeff_mk]

end Restrict

section UnitMul

variable {θ : L →+* PowerSeries L} {R : Subring L}

/-- `θ f = f u` with `u` a series over `R` with constant term `1`. -/
private def IsUnitMul (θ : L →+* PowerSeries L) (R : Subring L) (f : L) : Prop :=
  ∃ u : PowerSeries L, (∀ n, coeff n u ∈ R) ∧ constantCoeff u = 1 ∧ θ f = PowerSeries.C f * u

private theorem isUnitMul_one : IsUnitMul θ R 1 :=
  ⟨1, fun n => by rw [coeff_one]; split_ifs; exacts [R.one_mem, R.zero_mem], map_one _,
    by rw [map_one, map_one, one_mul]⟩

private theorem IsUnitMul.mul {f g : L} (hf : IsUnitMul θ R f) (hg : IsUnitMul θ R g) :
    IsUnitMul θ R (f * g) := by
  obtain ⟨u, hu, hu0, hfu⟩ := hf
  obtain ⟨u', hu', hu0', hgu⟩ := hg
  refine ⟨u * u', fun n => ?_, by rw [map_mul, hu0, hu0', one_mul], ?_⟩
  · rw [coeff_mul]
    exact R.sum_mem fun x _ => R.mul_mem (hu _) (hu' _)
  · rw [map_mul, hfu, hgu, map_mul]
    ring

private theorem IsUnitMul.inv {f : L} (hf : IsUnitMul θ R f) (hf0 : f ≠ 0) :
    IsUnitMul θ R f⁻¹ := by
  obtain ⟨u, hu, hu0, hfu⟩ := hf
  let u' : PowerSeries R := mk fun n => ⟨coeff n u, hu n⟩
  have hmap : map R.subtype u' = u := by
    ext n
    rw [coeff_map, coeff_mk]
    rfl
  have hu0' : constantCoeff u' = ((1 : Rˣ) : R) := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, Units.val_one]
    exact Subtype.ext ((coeff_zero_eq_constantCoeff_apply u).trans hu0)
  set W := map R.subtype (invOfUnit u' 1)
  have h3 : u * W = 1 := by rw [← hmap, ← map_mul, mul_invOfUnit u' 1 hu0', map_one]
  have h1 : θ f * θ f⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hf0, map_one]
  have h2 : PowerSeries.C f * PowerSeries.C f⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hf0, map_one]
  refine ⟨W, fun n => by rw [coeff_map]; exact (coeff n (invOfUnit u' 1)).2, ?_, ?_⟩
  · have := congrArg constantCoeff h3
    rwa [map_mul, hu0, one_mul, map_one] at this
  · linear_combination (-(θ f⁻¹) * u * W) * h2 + (-(θ f⁻¹)) * h3 +
      (PowerSeries.C f⁻¹ * W) * h1 - (PowerSeries.C f⁻¹ * W * θ f⁻¹) * hfu

private theorem IsUnitMul.zpow {f : L} (hf : IsUnitMul θ R f) (hf0 : f ≠ 0) (m : ℤ) :
    IsUnitMul θ R (f ^ m) := by
  have hpow : ∀ n : ℕ, IsUnitMul θ R (f ^ n) := fun n => by
    induction n with
    | zero => rw [pow_zero]; exact isUnitMul_one
    | succ n ih => rw [pow_succ]; exact ih.mul hf
  cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hpow n
  | negSucc n => rw [zpow_negSucc]; exact (hpow (n + 1)).inv (pow_ne_zero _ hf0)

private theorem isUnitMul_of_unit (hθ : ∀ f ∈ R, ∀ n, coeff n (θ f) ∈ R)
    (hθ0 : ∀ f, constantCoeff (θ f) = f) {e : L} (he : e ∈ R) (he0 : e ≠ 0) (hei : e⁻¹ ∈ R) :
    IsUnitMul θ R e := by
  refine ⟨PowerSeries.C e⁻¹ * θ e, fun n => ?_, ?_, ?_⟩
  · rw [coeff_C_mul]
    exact R.mul_mem hei (hθ e he n)
  · rw [map_mul, constantCoeff_C, hθ0, inv_mul_cancel₀ he0]
  · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ he0, map_one, one_mul]

end UnitMul

namespace IsRegularLocalChart

variable (hC : IsRegularLocalChart v C)
include hC

/-- The coordinates `z, y` generate the maximal ideal of `R`, whose dimension is `r + c`. -/
theorem span_eq_and_dim [IsFractionRing C.model L] :
    Ideal.span (Set.range (Sum.elim
      (fun i => (⟨C.z i, hC.mem_centerRing_iff.2 (hC.z_mem i)⟩ : centerRing v.ring hC.model.2))
      (fun j => (⟨C.y j, hC.mem_centerRing_iff.2 (hC.y_mem j)⟩ : centerRing v.ring hC.model.2)))) =
      IsLocalRing.maximalIdeal (centerRing v.ring hC.model.2) ∧
    ringKrullDim (centerRing v.ring hC.model.2) = Fintype.card (Fin C.r ⊕ Fin C.c) := by
  refine ⟨?_, ?_⟩
  · rw [Set.Sum.elim_range, Ideal.span_union]
    exact (hC.maximalIdeal_eq _ (coe_centerRing v.ring hC.model.2) fun f =>
      (mem_maximalIdeal_centerRing_iff f).trans AbsValue.valuation_ring_lt_one_iff).symm
  · rw [hC.ringKrullDim_eq _ (coe_centerRing v.ring hC.model.2), Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]

/-- **The ring of a regular local chart is regular.** Its maximal ideal is generated by the
`r + c` coordinates `z, y`, and `r + c` is its dimension. -/
theorem isRegularLocalRing_centerRing [IsFractionRing C.model L] :
    IsRegularLocalRing (centerRing v.ring hC.model.2) := by
  have : Algebra.FiniteType k C.model := (Subalgebra.fg_iff_finiteType _).1 hC.model.1.1
  have : IsNoetherianRing (centerRing v.ring hC.model.2) :=
    Algebra.EssFiniteType.isNoetherianRing k _
  exact isRegularLocalRing_of_span_eq_maximalIdeal hC.span_eq_and_dim.1 hC.span_eq_and_dim.2

variable {θ : L →+* PowerSeries L} (hθ0 : ∀ f, constantCoeff (θ f) = f)
  (hθC : ∀ f ∈ chartRing v C, ∀ n, coeff n (θ f) ∈ chartRing v C) {p : L} (hp0 : p ≠ 0)
  (hθp : ∃ U : PowerSeries L, (∀ n, coeff n U ∈ chartRing v C) ∧ θ p = PowerSeries.C p * U)
  (hpx : p / ∏ i, C.z i ∈ chartRing v C)
include hθ0 hθC hp0 hθp hpx

/-- **The flow maps each `z_i` to a unit multiple.** If a flow `θ` keeps the ring `R` of a regular
local chart and maps `p ≠ 0` with `p / (z_1 ⋯ z_r) ∈ R` to a multiple `p U` with `U` over `R`, then
`θ z_i = z_i V` with `V` over `R` and `V(0) = 1`: the prime `(z_i)` is a minimal prime over the
invariant ideal `(p)` of `R`, so it is invariant. -/
theorem exists_flow_z_eq (i : Fin C.r) :
    ∃ V : PowerSeries L, (∀ n, coeff n V ∈ chartRing v C) ∧ constantCoeff V = 1 ∧
      θ (C.z i) = PowerSeries.C (C.z i) * V := by
  classical
  have := hC.model.1.2
  have := hC.isRegularLocalRing_centerRing
  set B := centerRing v.ring hC.model.2
  have hB : ∀ f, f ∈ B ↔ f ∈ chartRing v C := fun f => hC.mem_centerRing_iff
  have hθB : ∀ f ∈ B, ∀ n, coeff n (θ f) ∈ B := fun f hf n => (hB _).2 (hθC f ((hB f).1 hf) n)
  set Θ := restrictFlow θ B hθB
  have hΘ : ∀ (f : B) n, ((coeff n (Θ f) : B) : L) = coeff n (θ f) :=
    coe_coeff_restrictFlow θ B hθB
  have hΘ0 : ∀ a, constantCoeff (Θ a) = a := fun a => Subtype.ext (by
    rw [← coeff_zero_eq_constantCoeff_apply, hΘ, coeff_zero_eq_constantCoeff_apply, hθ0])
  obtain ⟨hzy, hcard⟩ := hC.span_eq_and_dim
  set z' : Fin C.r → B := fun j => ⟨C.z j, hC.mem_centerRing_iff.2 (hC.z_mem j)⟩
  have hz0 : ∏ j, C.z j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hC.z_ne_zero j
  set p' : B := ⟨p / ∏ j, C.z j, (hB _).2 hpx⟩ * ∏ j, z' j
  have hp' : (p' : L) = p := by
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd]
    exact div_mul_cancel₀ p hz0
  -- the ideal `(p)` of `R` is invariant
  obtain ⟨U, hU, hθpU⟩ := hθp
  have hcp : ∀ n, coeff n (Θ p') ∈ Ideal.span {p'} := fun n => by
    refine Ideal.mem_span_singleton'.2 ⟨⟨coeff n U, (hB _).2 (hU n)⟩, Subtype.ext ?_⟩
    rw [MulMemClass.coe_mul, hΘ, hp', hθpU, coeff_C_mul, mul_comm]
  have hI : Algebra.IsFlowInvariant Θ (Ideal.span {p'}) := by
    intro f hf n
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 hf
    rw [map_mul, coeff_mul]
    exact Ideal.sum_mem _ fun x _ => Ideal.mul_mem_left _ _ (hcp x.2)
  -- `(z_i)` is a minimal prime over `(p)`
  have hq := Algebra.isPrime_and_height_span_image _ hzy hcard {Sum.inl i}
  rw [Set.image_singleton, Sum.elim_inl] at hq
  obtain ⟨hprime, hht⟩ := hq
  have hmin : Ideal.span {z' i} ∈ (Ideal.span {p'}).minimalPrimes := by
    refine ⟨⟨hprime, ?_⟩, fun Q ⟨hQ, hpQ⟩ hQz => ?_⟩
    · rw [Ideal.span_singleton_le_span_singleton]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
    · by_contra hne
      have : (Ideal.span {z' i}).FiniteHeight :=
        (Ideal.finiteHeight_iff _).2 (Or.inr (by rw [hht]; exact ENat.natCast_ne_top _))
      have h1 := Ideal.height_strict_mono_of_isPrime_of_isPrime
        (lt_of_le_of_ne hQz fun h => hne (h ▸ le_rfl))
      rw [hht, Nat.card_unique, Nat.cast_one, Order.lt_one_iff,
        Ideal.height_eq_zero_iff_eq_bot] at h1
      have hpQ' : p' ∈ Q := hpQ (Ideal.mem_span_singleton_self p')
      rw [h1, Ideal.mem_bot] at hpQ'
      exact hp0 (hp'.symm.trans (congrArg Subtype.val hpQ'))
  -- so `(z_i)` is invariant
  have hinv := hI.of_mem_minimalPrimes hΘ0 hmin
  choose g hg using fun n =>
    Ideal.mem_span_singleton'.1 (hinv (z' i) (Ideal.mem_span_singleton_self _) n)
  have hgL : ∀ n, (g n : L) * C.z i = coeff n (θ (C.z i)) := fun n => by
    have := congrArg Subtype.val (hg n)
    rwa [MulMemClass.coe_mul, hΘ] at this
  refine ⟨PowerSeries.mk fun n => (g n : L), fun n => by rw [coeff_mk]; exact (hB _).1 (g n).2, ?_, ?_⟩
  · have := hgL 0
    rw [coeff_zero_eq_constantCoeff_apply, hθ0] at this
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    exact mul_right_cancel₀ (hC.z_ne_zero i) (this.trans (one_mul _).symm)
  · ext n
    rw [coeff_C_mul, coeff_mk, ← hgL, mul_comm]

/-- **The flow maps each monomial to a unit multiple.** Under the hypotheses of
`exists_flow_z_eq`, a monomial `b = e z^m` of `C` has `θ b = b u` with `u` over `R` and
`u(0) = 1`. -/
theorem exists_flow_eq_mul_of_isMonomial {b : L} (hb : IsMonomial v C b) :
    ∃ u : PowerSeries L, (∀ n, coeff n u ∈ chartRing v C) ∧ constantCoeff u = 1 ∧
      θ b = PowerSeries.C b * u := by
  obtain ⟨R, hR⟩ := hC.exists_subring
  have hθR : ∀ f ∈ R, ∀ n, coeff n (θ f) ∈ R := fun f hf n => by
    rw [← SetLike.mem_coe, hR] at hf ⊢
    exact hθC f hf n
  have hz : ∀ i, IsUnitMul θ R (C.z i) := fun i => by
    obtain ⟨V, hV, hV0, hθV⟩ := hC.exists_flow_z_eq hθ0 hθC hp0 hθp hpx i
    exact ⟨V, fun n => by rw [← SetLike.mem_coe, hR]; exact hV n, hV0, hθV⟩
  obtain ⟨e, ⟨he, he0, hei⟩, m, rfl⟩ := hb
  rw [← hR] at he hei
  obtain ⟨u, hu, hu0, hθu⟩ := (isUnitMul_of_unit hθR hθ0 he he0 hei).mul
    (Finset.prod_induction _ (IsUnitMul θ R) (fun _ _ => IsUnitMul.mul) isUnitMul_one
      fun i _ => (hz i).zpow (hC.z_ne_zero i) (m i))
  exact ⟨u, fun n => by rw [← hR]; exact hu n, hu0, hθu⟩

omit hθ0 hθC hp0 hθp hpx

/-- **Step 1 of the chart descent: a common monomial denominator.** If `C` has monomial
denominators over a subring `R0`, there is a monomial `b ∈ R0` of `C` and a finite set `G` of
generators of the model of `C` with `g b ∈ R0` for every `g ∈ G`. -/
theorem exists_commonDenominator {R0 : Subring L}
    (hden : HasMonomialDenominators v C (R0 : Set L)) :
    ∃ b ∈ R0, IsMonomial v C b ∧ ∃ G : Finset L, Algebra.adjoin k (G : Set L) = C.model ∧
      ∀ g ∈ G, g * b ∈ R0 := by
  classical
  obtain ⟨G, hG⟩ := hC.model.1.1
  have hGC : ∀ g ∈ G, g ∈ chartRing v C := fun g hg =>
    mem_chartRing_of_mem_model (by rw [← hG]; exact Algebra.subset_adjoin (Finset.mem_coe.2 hg))
  choose! b hbR hbm hgb using fun g (hg : g ∈ G) => hden.2 g (hGC g hg)
  refine ⟨∏ g ∈ G, b g, R0.prod_mem fun g hg => hbR g hg, hC.isMonomial_prod G hbm, G, hG,
    fun g hg => ?_⟩
  rw [← Finset.mul_prod_erase G b hg, ← mul_assoc]
  exact R0.mul_mem (hgb g hg) (R0.prod_mem fun g' hg' => hbR g' (Finset.mem_of_mem_erase hg'))

/-- **The canonical ideal of a chart** (Step 1 of the chart descent): for a subring `R0 ⊆ R` and
`b ∈ L`, the ideal `I = {f ∈ R0 : f / b ∈ R}` of `R0`. -/
def chartIdeal {R0 : Subring L} (hR0 : (R0 : Set L) ⊆ chartRing v C) (b : L) : Ideal R0 where
  carrier := {f | (f : L) / b ∈ chartRing v C}
  add_mem' {f g} hf hg := by
    obtain ⟨R, hR⟩ := hC.exists_subring
    rw [Set.mem_ofPred_eq, ← hR] at hf hg ⊢
    rw [AddMemClass.coe_add, add_div]
    exact R.add_mem hf hg
  zero_mem' := by
    obtain ⟨R, hR⟩ := hC.exists_subring
    rw [Set.mem_ofPred_eq, ← hR, ZeroMemClass.coe_zero, zero_div]
    exact R.zero_mem
  smul_mem' c f hf := by
    obtain ⟨R, hR⟩ := hC.exists_subring
    have hc : (c : L) ∈ R := by rw [← SetLike.mem_coe, hR]; exact hR0 c.2
    rw [Set.mem_ofPred_eq, ← hR] at hf ⊢
    rw [smul_eq_mul, MulMemClass.coe_mul, mul_div_assoc]
    exact R.mul_mem hc hf

variable {R0 : Subring L} {hR0 : (R0 : Set L) ⊆ chartRing v C} {b : L}

theorem mem_chartIdeal {f : R0} : f ∈ hC.chartIdeal hR0 b ↔ (f : L) / b ∈ chartRing v C :=
  Iff.rfl

/-- The canonical ideal contains its denominator `b ≠ 0`. -/
theorem self_mem_chartIdeal (hb : b ∈ R0) (hb0 : b ≠ 0) : ⟨b, hb⟩ ∈ hC.chartIdeal hR0 b := by
  obtain ⟨R, hR⟩ := hC.exists_subring
  rw [mem_chartIdeal, div_self hb0, ← hR]
  exact R.one_mem

/-- The canonical ideal contains a power of `p` when `b` is a monomial and
`p / (z_1 ⋯ z_r) ∈ R`. -/
theorem exists_pow_mem_chartIdeal (hbm : IsMonomial v C b) {p : L} (hp : p ∈ R0)
    (hpx : p / ∏ i, C.z i ∈ chartRing v C) :
    ∃ N : ℕ, ⟨p ^ N, R0.pow_mem hp N⟩ ∈ hC.chartIdeal hR0 b :=
  hC.exists_pow_div_mem hbm hpx

include hθ0 hθC hp0 hθp hpx

/-- **Step 2 of the chart descent: the flows keep the canonical ideal.** A flow `θ` as in
`exists_flow_z_eq` that also keeps `R0` maps the canonical ideal of a monomial `b` into itself:
`θ f = b u θ(f / b)` with `u` and `θ(f / b)` over `R`. -/
theorem coeff_mem_chartIdeal (hθR : ∀ f ∈ R0, ∀ n, coeff n (θ f) ∈ R0) (hbm : IsMonomial v C b)
    {f : R0} (hf : f ∈ hC.chartIdeal hR0 b) (n : ℕ) :
    ∃ g ∈ hC.chartIdeal hR0 b, (g : L) = coeff n (θ f) := by
  obtain ⟨R, hR⟩ := hC.exists_subring
  obtain ⟨u, hu, -, hθb⟩ := hC.exists_flow_eq_mul_of_isMonomial hθ0 hθC hp0 hθp hpx hbm
  have hb0 : b ≠ 0 := by
    obtain ⟨e, ⟨-, he0, -⟩, m, rfl⟩ := hbm
    exact mul_ne_zero he0 (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hC.z_ne_zero i))
  refine ⟨⟨coeff n (θ f), hθR f f.2 n⟩, ?_, rfl⟩
  change coeff n (θ (f : L)) / b ∈ chartRing v C
  have hf' : θ f = PowerSeries.C b * (u * θ ((f : L) / b)) := by
    rw [← mul_assoc, ← hθb, ← map_mul, mul_div_cancel₀ _ hb0]
  rw [hf', coeff_C_mul, mul_div_cancel_left₀ _ hb0, ← hR, coeff_mul]
  exact R.sum_mem fun x _ => R.mul_mem (by rw [← SetLike.mem_coe, hR]; exact hu _)
    (by rw [← SetLike.mem_coe, hR]; exact hθC _ hf _)

end IsRegularLocalChart

end Singularity.Charts.ValuedField
