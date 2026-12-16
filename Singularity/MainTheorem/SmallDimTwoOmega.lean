/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.MainTheorem.SmallDimTwoLM
import Singularity.Monomialization.Chart.LocalMonomialization
import Singularity.Monomialization.Chart.OneModel
import Singularity.Monomialization.Chart.Regular
import Singularity.Monomialization.Induction.Main
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic
import Singularity.Monomialization.Thick.Discrete

/-!
# Local monomialization in transcendence degree two

Proposition 22.3.4 of Volume 10 of the handbook, `LM_2(Ω)`: over a perfect field `k`, every function field `L` in `Ω = κ((t^ℝ))` of transcendence degree two over `k` has local monomialization. The proof uses local uniformization in transcendence degree two for the hard rest of the valuations (`LocalUniformizationTrdegTwoHard`, a hypothesis that the resolution of surfaces [Lip78] gives by `localUniformizationTrdegTwoHard_of_lipmanSurfaceResolution`), embedded resolution of curves [CJS20, Theorem 0.3] (`embeddedResolutionOfCurves`), and Theorem 13.4.5 for the fields of corank zero (`lm_of_corank_eq_zero`), which uses Theorem 13.3.7 (`henselizationInvariance`) and the proved case of Theorem 13.4.3 [Kuh10, Theorem 1.1] (`mem_henselizationIn_gaussTower`).

## Main definitions

* `valuationSubringIn L`: the valuation ring `{x ∈ L : |x| ≤ 1}` of the absolute value of `Ω` on `L`.
* `twoChart B z y`: the chart `(R_B; z; y)` with one monomial coordinate `z`, one non-monomial coordinate `y` and no residue coordinates.

## Main results

* `exists_absVal_pow_eq_of_ratRank_le_one`: if `rr(L) ≤ 1`, any two values `|x|, |y|` in `(0, 1)` have a common power.
* `mem_centerRing_iff`: the local ring of an affine model `B ⊆ V` of `L` at the center of `V` is the ring `R_B` of `Ω`.
* `trdeg_residueField_centerRing_eq_zero`: if `s(L) = 0`, this local ring has a residue field algebraic over `k`.
* `isMonomialChart_twoChart`: Step 7 of the proof, the chart `(R_B; z; y)` is a monomial chart of `L`.
* `hasMonomialDenominators_twoChart`: Step 8 of the proof, its monomial denominators.
* `lmInDim_two`: Proposition 22.3.4.

## The proof

Step 1 (the reduction to `cork(L) = 1`): if `cork(L) = 0`, Theorem 13.4.5 applies. Otherwise, since the absolute value of `L` is nontrivial, `rr(L) ≥ 1`, and Abhyankar's inequality gives `rr(L) = 1` and `s(L) = 0`. Let `V` be the valuation ring of `L`, of rational rank one, and `A₀ ⊆ V` an affine model with `Spec A₀` regular (Step 2, `exists_isRegularScheme_affineModel_of_localUniformizationTrdegTwo`, from local uniformization: the regular locus of an affine model with a regular local ring at the center of `V` is open). For each finite `Ψ ⊆ L^×`, Steps 3 to 6 (`exists_unitsMulZPowers_of_isRegularScheme`) give an affine model `B ⊇ A₀` in `V` and a regular system of parameters `s ∋ z` of the local ring `R` of `B` at the center of `V`, such that each `ψ ∈ Ψ` is a unit of `R` times a power of `z`, and each element of `B` has such a denominator in `A₀`. Since `s(L) = 0`, the residue field of `R` is algebraic over `k`, and the dimension formula gives `dim R = 2`; so `s = {z, y}`. Then `(R; z; y)` is a monomial chart of `L` (Step 7), with monomial denominators over `A₀` (Step 8), in which each `ψ ∈ Ψ` is a monomial. One model suffices (Lemma 13.2.5, `hasLM_of_oneModel`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal IsLocalRing

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

/-- A non-zero series of absolute value less than `1` has positive order. -/
theorem order_pos_of_absVal_lt_one {f : HahnSeries ℝ κ} (hf0 : f ≠ 0) (hf : absVal f < 1) :
    0 < f.order := by
  rw [absVal_of_ne_zero hf0, Real.toNNReal_lt_one, Real.exp_lt_one_iff] at hf
  linarith

/-- A function field in `Ω` has a non-zero element of absolute value less than `1`, since its absolute value is not trivial. -/
theorem IsFunctionFieldIn.exists_absVal_lt_one (hL : IsFunctionFieldIn L) :
    ∃ π ∈ L, π ≠ 0 ∧ absVal π < 1 := by
  obtain ⟨f, hf, hf0, hf1⟩ := hL.2
  have hf0' : f ≠ 0 := fun h => hf0 (by rw [h, map_zero])
  rcases hf1.lt_or_gt with h | h
  · exact ⟨f, hf, hf0', h⟩
  · exact ⟨f⁻¹, inv_mem hf, inv_ne_zero hf0', by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h⟩

/-- If `rr(L) ≤ 1`, then any two `x, y ∈ L` with `0 < |x|, |y| < 1` satisfy `|x|^b = |y|^a` for some positive integers `a` and `b`: their orders are positive rational multiples of each other. -/
theorem exists_absVal_pow_eq_of_ratRank_le_one (hr : ratRank L ≤ 1) {x y : HahnSeries ℝ κ}
    (hx : x ∈ L) (hy : y ∈ L) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : absVal x < 1)
    (hy1 : absVal y < 1) : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ absVal x ^ b = absVal y ^ a := by
  have hα := order_pos_of_absVal_lt_one hx0 hx1
  have hβ := order_pos_of_absVal_lt_one hy0 hy1
  obtain ⟨v, -, hv⟩ := (rank_submodule_le_one_iff _).1 hr
  obtain ⟨p, hp⟩ := Submodule.mem_span_singleton.1 (hv (Submodule.subset_span ⟨x, hx, hx0, rfl⟩))
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 (hv (Submodule.subset_span ⟨y, hy, hy0, rfl⟩))
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [smul_zero] at hq
    exact hβ.ne hq
  -- The ratio `ord x / ord y` is a positive rational number.
  obtain ⟨r, hr⟩ : ∃ r : ℚ, (r : ℝ) = x.order / y.order :=
    ⟨p / q, by rw [← hp, ← hq, Rat.smul_def, Rat.smul_def, Rat.cast_div, mul_div_mul_right _ _ hv0]⟩
  have hr0 : 0 < r := Rat.cast_pos.1 (hr ▸ div_pos hα hβ)
  have hnum : 0 < r.num := Rat.num_pos.2 hr0
  refine ⟨r.num.toNat, r.den, by omega, r.den_pos, ?_⟩
  have hord : (r.den : ℝ) * x.order = (r.num.toNat : ℝ) * y.order := by
    have hnum' : ((r.num.toNat : ℕ) : ℝ) = r.num := by exact_mod_cast Int.toNat_of_nonneg hnum.le
    rw [Rat.cast_def, div_eq_div_iff (by positivity) hβ.ne'] at hr
    rw [hnum']
    linarith
  rw [← map_pow, ← map_pow, absVal_of_ne_zero (pow_ne_zero _ hx0),
    absVal_of_ne_zero (pow_ne_zero _ hy0), HahnSeries.order_pow, HahnSeries.order_pow, nsmul_eq_mul,
    nsmul_eq_mul, hord]

section Valuation

variable (L) in
/-- The valuation ring `{x ∈ L : |x| ≤ 1}` of the absolute value of `Ω` on `L`. -/
noncomputable def valuationSubringIn : ValuationSubring L :=
  (absVal.comap (algebraMap L (HahnSeries ℝ κ))).valuationSubring

theorem isEquiv_valuationSubringIn :
    (absVal.comap (algebraMap L (HahnSeries ℝ κ))).IsEquiv (valuationSubringIn L).valuation :=
  Valuation.isEquiv_valuation_valuationSubring _

theorem mem_valuationSubringIn {x : L} :
    x ∈ valuationSubringIn L ↔ absVal (x : HahnSeries ℝ κ) ≤ 1 :=
  Iff.rfl

theorem valuation_valuationSubringIn_lt_one {x : L} :
    (valuationSubringIn L).valuation x < 1 ↔ absVal (x : HahnSeries ℝ κ) < 1 :=
  (Valuation.isEquiv_iff_val_lt_one.1 isEquiv_valuationSubringIn).symm

theorem valuation_valuationSubringIn_eq_one {x : L} :
    (valuationSubringIn L).valuation x = 1 ↔ absVal (x : HahnSeries ℝ κ) = 1 :=
  (Valuation.isEquiv_iff_val_eq_one.1 isEquiv_valuationSubringIn).symm

/-- An affine model `B ⊆ V` of `L` is an affine model of `L` in `Ω`. -/
theorem isAffineModelIn_map {B : Subalgebra k L} (hB : IsAffineModel B)
    (hBV : ∀ b ∈ B, b ∈ valuationSubringIn L) : IsAffineModelIn L (B.map L.val) := by
  refine ⟨hB.1.map L.val, ?_, fun f hf => ?_, ?_⟩
  · rintro _ ⟨b, -, rfl⟩
    exact b.2
  · have := hB.2
    obtain ⟨a, s, hs, h⟩ := IsFractionRing.div_surjective (A := B) (⟨f, hf⟩ : L)
    have hs0 : ((s : B) : L) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
    exact ⟨_, ⟨(a : L), a.2, rfl⟩, _, ⟨(s : L), s.2, rfl⟩, (map_ne_zero L.val).2 hs0,
      (congrArg Subtype.val h).symm.trans (IntermediateField.coe_div L _ _)⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact mem_valuationSubringIn.1 (hBV b hb)

/-- An affine model `A` of `L` in `Ω` is the image of an affine model of `L` in `V`. -/
theorem IsAffineModelIn.exists_comap {A : Subalgebra k (HahnSeries ℝ κ)}
    (hA : IsAffineModelIn L A) :
    ∃ A' : Subalgebra k L, IsAffineModel A' ∧ ∀ a ∈ A', a ∈ valuationSubringIn L := by
  have hmap : (A.comap L.val).map L.val = A := by
    ext f
    refine ⟨?_, fun hf => ⟨⟨f, hA.2.1 hf⟩, hf, rfl⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact hx
  have : FaithfulSMul (A.comap L.val) L :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  refine ⟨A.comap L.val, ⟨Subalgebra.fg_of_fg_map _ L.val Subtype.val_injective (by rw [hmap]; exact hA.1),
    IsFractionRing.of_field _ _ fun z => ?_⟩, fun a ha => hA.2.2.2 _ ha⟩
  obtain ⟨a, ha, b, hb, -, hz⟩ := hA.2.2.1 z z.2
  refine ⟨⟨⟨a, hA.2.1 ha⟩, ha⟩, ⟨⟨b, hA.2.1 hb⟩, hb⟩, Subtype.ext ?_⟩
  rw [IntermediateField.coe_div]
  exact hz

end Valuation

/-- If `s(L) = 0`, the residue of each `f ∈ L` with `|f| ≤ 1` is algebraic over `k`. -/
theorem isAlgebraic_residue_of_residueTrdeg_eq_zero (hres : Charts.residueTrdeg L = 0)
    {f : HahnSeries ℝ κ} (hf : f ∈ L) (h1 : absVal f ≤ 1) : IsAlgebraic k (residue f) := by
  have := trdeg_eq_zero_iff.1
    (show Algebra.trdeg k (IntermediateField.adjoin k (residueSet L)) = 0 from hres)
  exact IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic
    (⟨residue f, IntermediateField.subset_adjoin k _ ⟨f, ⟨hf, h1⟩, rfl⟩⟩ :
      IntermediateField.adjoin k (residueSet L)))

section CenterRing

variable {B : Subalgebra k L} [IsFractionRing B L]
  (hBV : ∀ b : B, (b : L) ∈ valuationSubringIn L)

include hBV in
/-- Each element of the ring `R_B` of `Ω` comes from the local ring of `B` at the center of `V`. -/
theorem exists_mem_centerRing_of_mem_localRing {f : HahnSeries ℝ κ}
    (hf : f ∈ localRing (B.map L.val)) :
    ∃ x ∈ centerRing (valuationSubringIn L) hBV, (x : HahnSeries ℝ κ) = f := by
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨s, hs, rfl⟩, hs1, rfl⟩ := hf
  exact ⟨a / s, mem_centerRing.2 ⟨⟨a, ha⟩, ⟨s, hs⟩, valuation_valuationSubringIn_eq_one.2 hs1, rfl⟩,
    IntermediateField.coe_div L a s⟩

/-- The local ring of `B` at the center of `V` is the ring `R_B` of `Ω`. -/
theorem mem_centerRing_iff {x : L} :
    x ∈ centerRing (valuationSubringIn L) hBV ↔
      (x : HahnSeries ℝ κ) ∈ localRing (B.map L.val) := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨a, s, hs, rfl⟩ := mem_centerRing.1 hx
    exact ⟨_, ⟨(a : L), a.2, rfl⟩, _, ⟨(s : L), s.2, rfl⟩,
      valuation_valuationSubringIn_eq_one.1 hs, IntermediateField.coe_div L _ _⟩
  · obtain ⟨y, hy, hyx⟩ := exists_mem_centerRing_of_mem_localRing hBV hx
    rwa [← Subtype.ext hyx]

/-- An element of the local ring of `B` at the center of `V` lies in its maximal ideal if and only if its absolute value is less than `1`. -/
theorem mem_maximalIdeal_centerRing_iff_absVal (x : centerRing (valuationSubringIn L) hBV) :
    x ∈ maximalIdeal (centerRing (valuationSubringIn L) hBV) ↔
      absVal ((x : L) : HahnSeries ℝ κ) < 1 :=
  (mem_maximalIdeal_centerRing_iff x).trans valuation_valuationSubringIn_lt_one

set_option synthInstance.maxHeartbeats 100000 in
/-- If `s(L) = 0`, the residue field of the local ring of `B` at the center of `V` is algebraic over `k`: the residue map embeds it into the residue field of `L`. -/
theorem trdeg_residueField_centerRing_eq_zero (hres : Charts.residueTrdeg L = 0) :
    Algebra.trdeg k (ResidueField (centerRing (valuationSubringIn L) hBV)) = 0 := by
  have hA : ∀ a ∈ B.map L.val, absVal a ≤ 1 := by
    rintro _ ⟨b, hb, rfl⟩
    exact mem_valuationSubringIn.1 (hBV ⟨b, hb⟩)
  let ι : centerRing (valuationSubringIn L) hBV →ₐ[k] localRing (B.map L.val) :=
    { toFun := fun x => ⟨((x : L) : HahnSeries ℝ κ), (mem_centerRing_iff hBV).1 x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let φ : centerRing (valuationSubringIn L) hBV →ₐ[k] κ := (residueHom hA).comp ι
  have hker : ∀ x ∈ maximalIdeal (centerRing (valuationSubringIn L) hBV), φ x = 0 := fun x hx =>
    (residueHom_eq_zero_iff hA).2 ((mem_maximalIdeal_centerRing_iff_absVal hBV x).1 hx)
  let ψ : ResidueField (centerRing (valuationSubringIn L) hBV) →ₐ[k] κ :=
    Ideal.Quotient.liftₐ _ φ hker
  have hψ : Function.Injective ψ := ψ.toRingHom.injective
  refine trdeg_eq_zero_iff.2 ⟨fun y => ?_⟩
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  exact (isAlgebraic_algHom_iff ψ hψ).1 (isAlgebraic_residue_of_residueTrdeg_eq_zero hres
    (x : L).2 (absVal_le_one_of_mem_localRing hA (ι x).2))

end CenterRing

section TwoChart

variable (B : Subalgebra k L) in
/-- The chart `(R_B; z; y)` of `Ω` with one monomial coordinate `z`, one non-monomial coordinate `y` and no residue coordinates. -/
noncomputable def twoChart (z y : L) : Chart k κ :=
  ⟨B.map L.val, 1, 1, 0, ![(z : HahnSeries ℝ κ)], ![(y : HahnSeries ℝ κ)], ![]⟩

variable {B : Subalgebra k L} [IsFractionRing B L]
  {hBV : ∀ b : B, (b : L) ∈ valuationSubringIn L}

/-- An element of `unitsMulZPowers`, a unit of the local ring at the center times a power of `z`, is a monomial of the chart `(R_B; z; y)`. -/
theorem isMonomial_twoChart {z : L} (hz : z ≠ 0) (y : L) {x : L} (hx : x ∈ unitsMulZPowers hBV hz) :
    Charts.IsMonomial (twoChart B z y) (x : HahnSeries ℝ κ) := by
  obtain ⟨u, c, rfl⟩ := hx
  have hu : (((u : centerRing (valuationSubringIn L) hBV) : L) : HahnSeries ℝ κ) ∈
      localRing (B.map L.val) := (mem_centerRing_iff hBV).1 (u : centerRing _ hBV).2
  have hu1 : absVal (((u : centerRing (valuationSubringIn L) hBV) : L) : HahnSeries ℝ κ) = 1 :=
    valuation_valuationSubringIn_eq_one.1 ((isUnit_centerRing_iff _).1 u.isUnit)
  refine ⟨_, ⟨hu, fun h0 => by simp [h0] at hu1, inv_mem_localRing hu hu1⟩, fun _ => c, ?_⟩
  show L.val (_ * z ^ c) = _ * ∏ i : Fin 1, ![(z : HahnSeries ℝ κ)] i ^ c
  rw [Fin.prod_univ_one, Matrix.cons_val_zero, map_mul, map_zpow₀]
  rfl

/-- **Step 8 of the proof of Proposition 22.3.4.** If `A₀ ⊆ B` and each element of `B` has a denominator in `A₀` that is a unit of the local ring at the center times a power of `z`, then the chart `(R_B; z; y)` has monomial denominators over `A₀`: an element `a / s` of `R_B` with denominators `m₁` of `a` and `m₂` of `s` has the denominator `m₁ m₂ s`. -/
theorem hasMonomialDenominators_twoChart {z : L} (hz : z ≠ 0) (y : L) {A₀ : Subalgebra k L} (hA₀B : A₀ ≤ B)
    (hden : HasDenominatorsIn (unitsMulZPowers hBV hz) A₀ B) :
    HasMonomialDenominators (twoChart B z y) (A₀.map L.val) := by
  refine ⟨?_, fun f hf => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact mem_localRing_of_mem ⟨a, hA₀B ha, rfl⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨s, hs, rfl⟩, hs1, rfl⟩ := hf
  obtain ⟨m₁, hm₁, hm₁P, ha'⟩ := hden a ha
  obtain ⟨m₂, hm₂, hm₂P, hs'⟩ := hden s hs
  have hsP : s ∈ unitsMulZPowers hBV hz := mem_unitsMulZPowers_of_valuation_eq_one
    (mem_centerRing_of_mem hs) (valuation_valuationSubringIn_eq_one.2 hs1)
  have hs0 : L.val s ≠ 0 := fun h => by simp [h] at hs1
  refine ⟨_, ⟨m₁ * (m₂ * s), mul_mem hm₁ hs', rfl⟩,
    isMonomial_twoChart hz y (mul_mem hm₁P (mul_mem hm₂P hsP)), m₁ * a * m₂, mul_mem ha' hm₂, ?_⟩
  have hsL : s ≠ 0 := fun h => hs0 (by rw [h, map_zero])
  have key : m₁ * a * m₂ = a / s * (m₁ * (m₂ * s)) := by
    rw [div_mul_eq_mul_div, eq_div_iff hsL]
    ring
  refine (congrArg L.val key).trans ?_
  rw [map_mul, map_div₀]
  rfl

/-- **Step 7 of the proof of Proposition 22.3.4.** Let `trdeg_k L = 2`, `rr(L) = 1` and `s(L) = 0` over a perfect field `k`, and let `B ⊆ V` be an affine model of `L` whose local ring `R` at the center of `V` has maximal ideal generated by `z ≠ 0` and `y`. Then `(R_B; z; y)` is a monomial chart of `L`. -/
theorem isMonomialChart_twoChart [PerfectField k] (htr : Algebra.trdeg k L = (2 : ℕ))
    (hrr : ratRank L = 1) (hres : Charts.residueTrdeg L = 0) (hB : IsAffineModel B)
    {z y : centerRing (valuationSubringIn L) hBV} (hz : (z : L) ≠ 0)
    (hzy : Ideal.span {z, y} = maximalIdeal (centerRing (valuationSubringIn L) hBV)) :
    IsMonomialChart L (twoChart B (z : L) (y : L)) := by
  have hmodel := isAffineModelIn_map hB fun b hb => hBV ⟨b, hb⟩
  have hmem : ∀ x : centerRing (valuationSubringIn L) hBV,
      ((x : L) : HahnSeries ℝ κ) ∈ (twoChart B (z : L) (y : L)).ring :=
    fun x => (mem_centerRing_iff hBV).1 x.2
  have hlt : ∀ x ∈ ({z, y} : Set (centerRing (valuationSubringIn L) hBV)),
      absVal ((x : L) : HahnSeries ℝ κ) < 1 := fun x hx =>
    (mem_maximalIdeal_centerRing_iff_absVal hBV x).1 (hzy ▸ Ideal.subset_span hx)
  have hz1 := hlt z (Set.mem_insert z _)
  have hz0 : ((z : L) : HahnSeries ℝ κ) ≠ 0 := (map_ne_zero L.val).2 hz
  refine
    { model := hmodel
      z_mem := Fin.forall_fin_one.2 (hmem z)
      y_mem := Fin.forall_fin_one.2 (hmem y)
      w_mem := fun l => l.elim0
      z_ne_zero := Fin.forall_fin_one.2 hz0
      absVal_z_lt_one := Fin.forall_fin_one.2 hz1
      absVal_y_lt_one := Fin.forall_fin_one.2 (hlt y (Set.mem_insert_of_mem z rfl))
      maximalIdeal := fun f hf => ?_
      residue_algebraicIndependent := by
        have : IsEmpty (Fin (twoChart B (z : L) (y : L)).s) := Fin.isEmpty'
        exact algebraicIndependent_empty_type
      residue_isSeparable := fun f hf => ?_
      card_eq_trdeg := htr.symm
      order_linearIndependent := by
        change LinearIndependent ℤ fun i : Fin 1 => (![((z : L) : HahnSeries ℝ κ)] i).order
        refine linearIndependent_unique_iff.2 ?_
        rw [Matrix.cons_val_fin_one]
        exact (order_pos_of_absVal_lt_one hz0 hz1).ne'
      r_eq := by rw [hrr]; exact Nat.cast_one
      s_eq := by rw [hres]; exact Nat.cast_zero }
  · -- (C1): the maximal ideal of `R` is generated by `z` and `y`.
    obtain ⟨x, hx, rfl⟩ := exists_mem_centerRing_of_mem_localRing hBV hf
    refine (mem_maximalIdeal_centerRing_iff_absVal hBV ⟨x, hx⟩).symm.trans ?_
    rw [← hzy, Ideal.mem_span_pair]
    constructor
    · rintro ⟨a, b, hab⟩
      refine ⟨![((a : L) : HahnSeries ℝ κ)], ![((b : L) : HahnSeries ℝ κ)],
        Fin.forall_fin_one.2 (hmem a), Fin.forall_fin_one.2 (hmem b), ?_⟩
      change _ = ∑ i : Fin 1, _ + ∑ j : Fin 1, _
      rw [Fin.sum_univ_one, Fin.sum_univ_one]
      exact (congrArg (fun r : centerRing (valuationSubringIn L) hBV =>
        ((r : L) : HahnSeries ℝ κ)) hab).symm
    · rintro ⟨g, h, hg, hh, hf⟩
      obtain ⟨a, ha, hga⟩ := exists_mem_centerRing_of_mem_localRing hBV (hg (0 : Fin 1))
      obtain ⟨b, hb, hhb⟩ := exists_mem_centerRing_of_mem_localRing hBV (hh (0 : Fin 1))
      change _ = ∑ i : Fin 1, _ + ∑ j : Fin 1, _ at hf
      rw [Fin.sum_univ_one, Fin.sum_univ_one, ← hga, ← hhb] at hf
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext (Subtype.ext hf.symm)⟩
  · -- (C3): the residues are algebraic, hence separable, over the perfect field `k`.
    have hint := (isAlgebraic_residue_of_residueTrdeg_eq_zero hres (hmodel.localRing_subset hf)
      (hmodel.absVal_le_one hf)).isIntegral
    exact IsSeparable.tower_top _
      (PerfectField.separable_of_irreducible (minpoly.irreducible hint))

end TwoChart

/-- **Proposition 22.3.4, `LM_2(Ω)`.** Over a perfect field `k`, every function field in `Ω` of transcendence degree two over `k` has local monomialization. The proof uses local uniformization in transcendence degree two for the hard rest of the valuations (`LocalUniformizationTrdegTwoHard`, a hypothesis that the resolution of surfaces [Lip78] gives by `localUniformizationTrdegTwoHard_of_lipmanSurfaceResolution`), embedded resolution of curves [CJS20, Theorem 0.3] (`embeddedResolutionOfCurves`) and Theorem 13.4.5 (`lm_of_corank_eq_zero`), which uses Theorem 13.3.7 (`henselizationInvariance`) and the proved case of Theorem 13.4.3 [Kuh10, Theorem 1.1] (`mem_henselizationIn_gaussTower`). -/
theorem lmInDim_two [PerfectField k] [IsAlgClosed (HahnSeries ℝ κ)]
    (htwo : LocalUniformizationTrdegTwoHard.{u}) :
    LMInDim k κ 2 := by
  intro L hLff htr
  by_cases hc : corank L = 0
  · exact lm_of_corank_eq_zero hLff hc
  -- Step 1: `rr(L) = 1` and `s(L) = 0`.
  obtain ⟨π, hπL, hπ0, hπ1⟩ := hLff.exists_absVal_lt_one
  obtain ⟨hrr, hst, hle⟩ := ratRank_add_residueTrdeg_le hLff.1
  have h1 := one_le_toNat_ratRank (π := ⟨π, hπL⟩) (pos_iff_ne_zero.2 ((map_ne_zero _).2 hπ0)) hπ1
    hrr
  have htr2 : (Algebra.trdeg k L).toNat = 2 := by rw [htr, Cardinal.toNat_natCast]
  rw [corank, htr2] at hc
  rw [htr2] at hle
  have hrr1 : ratRank L = 1 := by
    rw [← Cardinal.cast_toNat_of_lt_aleph0 hrr, show (ratRank L).toNat = 1 by omega, Nat.cast_one]
  have hres : Charts.residueTrdeg L = 0 := by
    rw [← Cardinal.cast_toNat_of_lt_aleph0 hst, show (Charts.residueTrdeg L).toNat = 0 by omega,
      Nat.cast_zero]
  have htr' : Algebra.trdeg k L = 2 := by exact_mod_cast htr
  -- The valuation ring `V` of `L`, of rational rank one.
  have hV : valuationSubringIn L ≠ ⊤ := fun h => by
    have hmem : (⟨π, hπL⟩ : L)⁻¹ ∈ valuationSubringIn L := by
      rw [h]
      exact ValuationSubring.mem_top _
    rw [mem_valuationSubringIn, IntermediateField.coe_inv, map_inv₀] at hmem
    exact absurd hmem (not_le.2 ((one_lt_inv₀ (pos_iff_ne_zero.2 ((map_ne_zero _).2 hπ0))).2 hπ1))
  have hpow : ∀ x y : L, (valuationSubringIn L).valuation x ≠ 0 →
      (valuationSubringIn L).valuation x < 1 → (valuationSubringIn L).valuation y ≠ 0 →
      (valuationSubringIn L).valuation y < 1 → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
        (valuationSubringIn L).valuation x ^ b = (valuationSubringIn L).valuation y ^ a := by
    intro x y hx0 hx1 hy0 hy1
    obtain ⟨a, b, ha, hb, hab⟩ := exists_absVal_pow_eq_of_ratRank_le_one hrr1.le x.2 y.2
      ((map_ne_zero L.val).2 ((Valuation.ne_zero_iff _).1 hx0))
      ((map_ne_zero L.val).2 ((Valuation.ne_zero_iff _).1 hy0))
      (valuation_valuationSubringIn_lt_one.1 hx1) (valuation_valuationSubringIn_lt_one.1 hy1)
    refine ⟨a, b, ha, hb, ?_⟩
    rw [← map_pow, ← map_pow]
    refine (Valuation.IsEquiv.eq_iff isEquiv_valuationSubringIn).1 ?_
    change absVal ((x ^ b : L) : HahnSeries ℝ κ) = absVal ((y ^ a : L) : HahnSeries ℝ κ)
    rw [SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, map_pow, map_pow, hab]
  -- Step 2: an affine model `A₀ ⊆ V` with `Spec A₀` regular; one model suffices.
  obtain ⟨AΩ, hAΩ⟩ := exists_isAffineModelIn hLff.1
  obtain ⟨A, hA, hAV⟩ := IsAffineModelIn.exists_comap hAΩ
  obtain ⟨A₀, -, hA₀, hA₀V, hreg⟩ :=
    exists_isRegularScheme_affineModel_of_localUniformizationTrdegTwo
      (localUniformizationTrdegTwo_of_hard htwo) htr' hA hAV
  refine hasLM_of_oneModel (isAffineModelIn_map hA₀ hA₀V) fun Ψ hΨ => ?_
  classical
  -- Steps 3 to 6.
  obtain ⟨B, _, hBV, hA₀B, hB, s, z, hz, hs, hzs, hΨB, hden⟩ :=
    exists_unitsMulZPowers_of_isRegularScheme htr' hV hpow hA₀ hA₀V hreg (Ψ.subtype (· ∈ L))
      fun ψ hψ h0 => (hΨ ψ (Finset.mem_subtype.1 hψ)).2 (by simp [h0])
  -- The local ring `R` at the center has dimension two, so `s = {z, y}`.
  have : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).1 hB.1
  obtain ⟨d, t, hd, ht, hK⟩ := Singularity.Algebra.exists_ringKrullDim_eq_and_trdeg_eq_add k L
    (R := centerRing (valuationSubringIn L) hBV)
  have ht0 : t = 0 := by
    have h := trdeg_residueField_centerRing_eq_zero hBV hres
    rw [ht] at h
    exact_mod_cast h
  have hd2 : d = 2 := by
    have h : d + t = 2 := by exact_mod_cast hK.symm.trans htr
    omega
  have hcard : s.card = 2 := by
    have h : s.card = d := by exact_mod_cast hs.2.trans hd
    rw [h, hd2]
  obtain ⟨y, hy⟩ := Finset.card_eq_one.1
    (by rw [Finset.card_erase_of_mem hzs, hcard] : (s.erase z).card = 1)
  have hszy : s = {z, y} := by rw [← Finset.insert_erase hzs, hy]
  refine ⟨twoChart B (z : L) (y : L),
    isMonomialChart_twoChart htr hrr1 hres hB hz (by rw [← hs.1, hszy, Finset.coe_pair]),
    hasMonomialDenominators_twoChart hz _ hA₀B hden, fun ψ hψ => ?_⟩
  exact isMonomial_twoChart hz _ (hΨB ⟨ψ, (hΨ ψ hψ).1⟩ (Finset.mem_subtype.2 hψ))

end Singularity.Monomialization
