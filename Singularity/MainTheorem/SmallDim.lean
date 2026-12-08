/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Singularity.Algebra.NormalizationCharP
import Singularity.Scheme.AffineDimension
import Singularity.Statements.Flow
import Singularity.Statements.Monomialization

/-!
# Small dimensions

This file proves Proposition 22.3.1 of Volume 10: Statements `M_1(k)` and `F_1(k)` hold. In Statement `M_1(k)` one can take for `B` the integral closure of `A` in `K`, and then the local ring of `B` at the center of `V` is `V`.

## Main results

* `isAffineModel_integralClosureModel`, `integralClosureModel_le`: the integral closure `B` of an affine model `A ⊆ V` is an affine model with `B ⊆ V`.
* `isDedekindDomain_of_trdeg_le_one`: in transcendence degree at most one, `B` is a Dedekind domain.
* `centerLocalRing_eq_and_isDiscreteValuationRing`: for such `B` and `V ≠ K`, the local ring of `B` at the center of `V` is `V`, and `V` is a discrete valuation ring.
* `rankOneMonomializationOver_one`: Statement `M_1(k)`.
* `approximateAdditiveFlowOver_one`: Statement `F_1(k)`.
* `statementM_one_and_statementF_one`: Proposition 22.3.1.
* `rankOneMonomializationFFiniteInDim_one`, `approximateAdditiveFlowFFiniteInDim_one`: the fields `monomialization` and `flows` of `PatchedKernelsInDim p 1`, Statements `M_1(k)` and `F_1(k)` over every F-finite field of characteristic `p`.

## The choices

The book assumes that `k` is F-finite of characteristic `p > 0`, and remarks that the proof uses neither assumption. The results here hold for every field `k`.

The book treats transcendence degree zero separately (Step 2). The proof here does not: there `B` is a field, so the center of `V` on `B` is zero, which `valuationCenter_ne_bot` rules out for a valuation ring of rank one.

For Statement `F_1(k)` the book cites Proposition 19.2.1, that a valuation in transcendence degree at most one has corank zero. The Lean statement of `F_n(k)` has the hypothesis `rr(v) + s(v) < trdeg_k K`, and a non-trivial valuation has `rr(v) ≥ 1`, so in transcendence degree at most one no valuation satisfies it. This is the content of Proposition 19.2.1 that Statement `F_1(k)` uses.

## Related files

Proposition 22.3.2, Statement `M_2(k)`, is in `Singularity.MainTheorem.SmallDimTwo` (Steps 1 to 3, the weak form of Section 8.3) and `Singularity.MainTheorem.SmallDimTwoRatRank` (Steps 4 to 6, the form with `rr(V)` parameters), from the cited theorems [Lip78] and [CJS20, Theorem 0.3].
-/

open IsLocalRing
open scoped TensorProduct

universe u

namespace Singularity

section MOne

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- A subalgebra of `K` that contains a subalgebra with fraction field `K` has fraction field `K`. -/
theorem isFractionRing_of_le {A B : Subalgebra k K} (hAB : A ≤ B) [IsFractionRing A K] :
    IsFractionRing B K where
  map_units b := isUnit_iff_ne_zero.2 fun h =>
    nonZeroDivisors.coe_ne_zero b (Subtype.val_injective (by simp at h))
  surj z := by
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (nonZeroDivisors A) z
    refine ⟨⟨⟨a, hAB a.2⟩, ⟨⟨s, hAB s.1.2⟩, mem_nonZeroDivisors_of_ne_zero fun h0 =>
      nonZeroDivisors.coe_ne_zero s (Subtype.val_injective (by simpa using congrArg Subtype.val h0))⟩⟩, ?_⟩
    simpa using h
  exists_of_eq h := ⟨1, by simpa using Subtype.val_injective h⟩

/-- The integral closure of the `k`-subalgebra `A` in `K`, as a `k`-subalgebra of `K`. -/
abbrev integralClosureModel (A : Subalgebra k K) : Subalgebra k K :=
  (integralClosure A K).restrictScalars k

/-- The integral closure of `A` contains `A`. -/
theorem le_integralClosureModel (A : Subalgebra k K) : A ≤ integralClosureModel A :=
  fun a ha => (integralClosure A K).algebraMap_mem (⟨a, ha⟩ : A)

/-- Step 3 of the proof of Proposition 22.3.1: the integral closure of an affine model is an affine model. Its finiteness over `A` is the theorem of E. Noether (Theorem 6.2.4). -/
theorem isAffineModel_integralClosureModel {A : Subalgebra k K} (hA : IsAffineModel A) :
    IsAffineModel (integralClosureModel A) := by
  have := hA.2
  have : Algebra.FiniteType k A := Subalgebra.fg_iff_finiteType A |>.1 hA.1
  have := Algebra.finite_integralClosure k A
  have : Module.Finite A (integralClosure A K) := Module.Finite.equiv
    (FractionRing.algEquiv A K).mapIntegralClosure.toLinearEquiv
  have : Algebra.FiniteType k (integralClosure A K) :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  exact ⟨Subalgebra.fg_iff_finiteType _ |>.2 this, isFractionRing_of_le (le_integralClosureModel A)⟩

/-- Step 3 of the proof of Proposition 22.3.1: the integral closure of `A ⊆ V` lies in `V`, since a valuation ring is integrally closed. -/
theorem integralClosureModel_le (V : ValuationSubring K) {A : Subalgebra k K} (hAV : ∀ a ∈ A, a ∈ V) :
    ∀ b ∈ integralClosureModel A, b ∈ V := by
  intro b hb
  let : Algebra A V := (RingHom.codRestrict (algebraMap A K) V.toSubring fun a => hAV a a.2).toAlgebra
  have : IsScalarTower A V K := .of_algebraMap_eq fun _ => rfl
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.tower_top (A := V) hb)
  exact y.2

/-- An element of `B ⊆ V` outside the center of `V` is a unit of `V`. -/
theorem valuation_eq_one_of_notMem {V : ValuationSubring K} {B : Subalgebra k K}
    (hBV : ∀ b : B, (b : K) ∈ V) {s : B} (hs : s ∉ valuationCenter V B hBV) : V.valuation s = 1 :=
  (V.valuation_le_one_iff _ |>.2 (hBV s)).antisymm (not_lt.1 fun hlt =>
    hs ((V.valuation_lt_one_iff ⟨s, hBV s⟩).2 hlt))

/-- An affine model inside a non-trivial valuation ring has a non-zero center. -/
theorem valuationCenter_ne_bot {V : ValuationSubring K} (hV : V ≠ ⊤) {B : Subalgebra k K}
    [IsFractionRing B K] (hBV : ∀ b : B, (b : K) ∈ V) : valuationCenter V B hBV ≠ ⊥ := by
  intro h
  refine hV (eq_top_iff.2 fun z _ => ?_)
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := B) z
  have hs0 : (s : K) ≠ 0 := fun h0 => nonZeroDivisors.coe_ne_zero ⟨s, hs⟩ (Subtype.val_injective h0)
  have hunit := valuation_eq_one_of_notMem hBV (s := s) (by
    rw [h, Ideal.mem_bot]; exact fun h0 => hs0 (by simp [h0]))
  change (a : K) / s ∈ V
  rw [← V.valuation_le_one_iff, map_div₀, hunit, div_one, V.valuation_le_one_iff]
  exact hBV a

/-- A valuation ring of rank one is not the whole field. -/
theorem ne_top_of_rankOne {V : ValuationSubring K} (hV : Nonempty V.valuation.RankOne) :
    V ≠ ⊤ := by
  obtain ⟨h⟩ := hV
  obtain ⟨x, hx0, hx1⟩ := h.exists_val_nontrivial
  intro hV
  have h1 : V.valuation x ≤ 1 := (V.valuation_le_one_iff x).2 (hV ▸ trivial)
  have h2 : V.valuation x⁻¹ ≤ 1 := (V.valuation_le_one_iff _).2 (hV ▸ trivial)
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 hx0)] at h2
  exact hx1 (h1.antisymm h2)

/-- Step 4 of the proof of Proposition 22.3.1: an integrally closed affine model of a function field of transcendence degree at most one is a Dedekind domain, since its dimension is its transcendence degree. -/
theorem isDedekindDomain_of_trdeg_le_one {B : Subalgebra k K} (hB : IsAffineModel B)
    [IsIntegrallyClosed B] (htr : Algebra.trdeg k K ≤ 1) : IsDedekindDomain B := by
  have := hB.2
  have : Algebra.FiniteType k B := Subalgebra.fg_iff_finiteType B |>.1 hB.1
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have hdim : ringKrullDim B ≤ (1 : ℕ) := by
    rw [ringKrullDim_eq_toENat_trdeg k B]
    exact_mod_cast Cardinal.toENat_le_one.2
      ((trdeg_le_of_injective B.val Subtype.val_injective).trans htr)
  have : Ring.KrullDimLE 1 B := Ring.krullDimLE_iff.2 hdim
  have : Ring.DimensionLEOne B := ⟨fun hp _ => Ideal.IsPrime.isMaximal_of_ne_bot ‹_› hp⟩
  exact (isDedekindDomain_iff B K).2 ⟨inferInstance, inferInstance, inferInstance,
    fun hx => IsIntegrallyClosed.isIntegral_iff.1 hx⟩

/-- Step 4 of the proof of Proposition 22.3.1. Let `B ⊆ V` be an affine model that is a Dedekind domain, and `V` a valuation ring of `K` other than `K`. Then the local ring of `B` at the center of `V` is `V`, and `V` is a discrete valuation ring.

The local ring `B_p` at the center `p = m_V ∩ B` is a discrete valuation ring dominated by `V`. If `c ∈ V` is not in `B_p`, then `c⁻¹` lies in the maximal ideal of `B_p`, hence in `m_V`, which is absurd. -/
theorem centerLocalRing_eq_and_isDiscreteValuationRing {V : ValuationSubring K} (hV : V ≠ ⊤)
    {B : Subalgebra k K} [IsFractionRing B K] [IsDedekindDomain B] (hBV : ∀ b : B, (b : K) ∈ V) :
    centerLocalRing V B = V ∧ IsDiscreteValuationRing V := by
  set p := valuationCenter V B hBV
  have hp := valuationCenter_ne_bot hV hBV
  let S := Localization.AtPrime p
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hp S
  have hg : ∀ y : p.primeCompl, IsUnit (algebraMap B K y) := fun y =>
    isUnit_iff_ne_zero.2 fun h => y.2 (by
      rw [(map_eq_zero_iff _ (IsFractionRing.injective B K)).1 h]; exact p.zero_mem)
  let f : S →+* K := IsLocalization.lift hg
  have hf : ∀ (x : B) (s : p.primeCompl), f (IsLocalization.mk' S x s) = x / s := fun x s =>
    (IsLocalization.lift_mk'_spec _ _ _ _).2 (by
      have : ((s : B) : K) ≠ 0 := (hg s).ne_zero
      change (x : K) = (s : B) * ((x : K) / (s : B))
      rw [mul_div_cancel₀ _ this])
  have hcenter : ∀ y : S, f y ∈ centerLocalRing V B := by
    intro y
    obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl y
    refine ⟨x, x.2, s, s.1.2, (hg s).ne_zero, ?_, hf x s⟩
    rw [← V.valuation_le_one_iff, map_inv₀]
    change (V.valuation ((s : B) : K))⁻¹ ≤ 1
    rw [valuation_eq_one_of_notMem hBV s.2, inv_one]
  have hmax : ∀ y ∈ maximalIdeal S, V.valuation (f y) < 1 := by
    intro y hy
    obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl y
    rw [IsLocalization.AtPrime.mk'_mem_maximal_iff S p] at hy
    rw [hf, map_div₀]
    change V.valuation ((x : B) : K) / V.valuation ((s : B) : K) < 1
    rw [valuation_eq_one_of_notMem hBV s.2, div_one]
    exact (V.valuation_lt_one_iff ⟨x, hBV x⟩).1 hy
  have hsub : centerLocalRing V B ⊆ V := by
    rintro _ ⟨a, ha, s, -, -, hs, rfl⟩
    exact div_eq_mul_inv a s ▸ mul_mem (hBV ⟨a, ha⟩) hs
  have hsurj : ∀ c ∈ V, ∃ y : S, f y = c := by
    intro c hc
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B) c
    have hb0 : algebraMap B K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    have hfa : f (algebraMap B S a) = algebraMap B K a := IsLocalization.lift_eq hg a
    have hfb : f (algebraMap B S b) = algebraMap B K b := IsLocalization.lift_eq hg b
    obtain ⟨t, ht⟩ | ⟨t, ht⟩ := ValuationRing.dvd_total (algebraMap B S b) (algebraMap B S a)
    · exact ⟨t, by rw [← hfa, ht, map_mul, hfb, mul_div_cancel_left₀ _ hb0]⟩
    by_cases ha0 : algebraMap B K a = 0
    · exact ⟨0, by rw [map_zero, ha0, zero_div]⟩
    have hft : algebraMap B K b = algebraMap B K a * f t := by rw [← hfa, ← hfb, ht, map_mul]
    by_cases hut : IsUnit t
    · refine ⟨(hut.unit⁻¹ : Sˣ), ?_⟩
      rw [map_units_inv, IsUnit.unit_spec, hft, div_mul_cancel_left₀ ha0]
    have hlt := hmax t ((mem_maximalIdeal t).2 hut)
    have hne : algebraMap B K a / algebraMap B K b ≠ 0 := div_ne_zero ha0 hb0
    rw [show f t = (algebraMap B K a / algebraMap B K b)⁻¹ by rw [hft, inv_div, mul_div_cancel_left₀ _ ha0],
      map_inv₀, inv_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hne))] at hlt
    exact absurd ((V.valuation_le_one_iff _).2 hc) (not_le.2 hlt)
  have hfinj : Function.Injective f := IsLocalization.lift_injective_iff hg |>.2 fun x y => by
    rw [(IsLocalization.injective S p.primeCompl_le_nonZeroDivisors).eq_iff,
      (IsFractionRing.injective B K).eq_iff]
  let e : S ≃+* V.toSubring := RingEquiv.ofBijective (f.codRestrict V.toSubring fun y => hsub (hcenter y))
    ⟨fun x y h => hfinj (congrArg Subtype.val h), fun c =>
      let ⟨y, hy⟩ := hsurj c c.2; ⟨y, Subtype.ext hy⟩⟩
  have : IsNoetherianRing V := isNoetherianRing_of_ringEquiv S e
  have hnf : ¬IsField V := fun h => IsDiscreteValuationRing.not_isField S (MulEquiv.isField h e.toMulEquiv)
  have hval : ValuationRing V := inferInstance
  exact ⟨(Set.Subset.antisymm hsub fun c hc => let ⟨y, hy⟩ := hsurj c hc; hy ▸ hcenter y),
    ((IsDiscreteValuationRing.TFAE V hnf).out 1 2).2 hval⟩

/-- Step 5 of the proof of Proposition 22.3.1: a valuation ring `V` of `K` that is a discrete valuation ring is a regular local ring with the regular system of parameters `{x}` for a uniformizer `x`, and every non-zero element of `K` is a unit of `V` times an integer power of `x`. -/
theorem exists_monomial_of_isDiscreteValuationRing (V : ValuationSubring K) [IsDiscreteValuationRing V]
    (Ψ : Finset K) (hΨ : ∀ ψ ∈ Ψ, ψ ≠ 0) :
    ∃ (_ : IsRegularLocalRing V.toSubring) (s : Finset V.toSubring), IsRegularSystemOfParameters s ∧
      ∀ ψ ∈ Ψ, ∃ (w : V.toSubringˣ) (e : V.toSubring → ℤ),
        ψ = ((w : V.toSubring) : K) * ∏ x ∈ s, (x : K) ^ e x := by
  let R := V.toSubring
  have : IsDiscreteValuationRing R := inferInstanceAs (IsDiscreteValuationRing V)
  obtain ⟨x, hx⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hs : IsRegularSystemOfParameters ({x} : Finset R) :=
    ⟨by simp [hx.maximalIdeal_eq], by simp [IsDiscreteValuationRing.ringKrullDim_eq_one]⟩
  refine ⟨isRegularLocalRing_of_isRegularSystemOfParameters hs, {x}, hs, fun ψ hψ => ?_⟩
  have hψ0 := hΨ ψ hψ
  rcases V.mem_or_inv_mem ψ with h | h
  · obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (x := (⟨ψ, h⟩ : R)) (fun h0 => hψ0 (congrArg Subtype.val h0)) hx
    refine ⟨u, fun _ => n, ?_⟩
    simpa using congrArg Subtype.val hu
  · obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (x := (⟨ψ⁻¹, h⟩ : R)) (fun h0 => inv_ne_zero hψ0 (congrArg Subtype.val h0)) hx
    refine ⟨u⁻¹, fun _ => -n, ?_⟩
    have hu' : ψ⁻¹ = (u : R) * (x : K) ^ n := by simpa using congrArg Subtype.val hu
    have hunit : ((u : R) : K) * ((↑u⁻¹ : R) : K) = 1 := by
      rw [← Subring.coe_mul, Units.mul_inv, Subring.coe_one]
    rw [Finset.prod_singleton, zpow_neg, zpow_natCast, ← inv_inv ψ, hu', mul_inv,
      ← eq_inv_of_mul_eq_one_right hunit]

/-- Statement `M_1(k)`, for every field `k`: the local ring of the integral closure `B` of `A` at the center of `V` is `V`, which is a discrete valuation ring. -/
theorem rankOneMonomializationOver_one (k : Type u) [Field k] : RankOneMonomializationOver k 1 := by
  intro K _ _ _ htr V hV _ A hA hAV Ψ hΨ
  have hV := ne_top_of_rankOne hV
  have hB := isAffineModel_integralClosureModel hA
  have := hA.2
  have := hB.2
  have hBV : ∀ b : integralClosureModel A, (b : K) ∈ V := fun b => integralClosureModel_le V hAV b b.2
  have : IsIntegrallyClosed (integralClosureModel A) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension (R := A) K (L := K)
  have := isDedekindDomain_of_trdeg_le_one hB (by exact_mod_cast htr)
  obtain ⟨hR, _⟩ := centerLocalRing_eq_and_isDiscreteValuationRing hV hBV
  exact ⟨_, V.toSubring, le_integralClosureModel A, hB, fun b hb => hBV ⟨b, hb⟩, hR.symm,
    exists_monomial_of_isDiscreteValuationRing V Ψ hΨ⟩

end MOne

/-- A valuation ring with an element of value neither `0` nor `1` has rational rank at least one: the `ℚ`-vector space `ℚ ⊗ Γ_V` is not zero, since the value group `Γ_V` is torsion free and not trivial. -/
theorem rank_valueGroup_ne_zero_of_valuation {K : Type u} [Field K] {V : ValuationSubring K}
    {x : K} (hx0 : V.valuation x ≠ 0) (hx1 : V.valuation x ≠ 1) :
    Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ) ≠ 0 := by
  let f := TensorProduct.mk ℤ ℚ (Additive V.ValueGroupˣ) 1
  have : IsLocalizedModule (nonZeroDivisors ℤ) f :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ) ℚ f).2 (TensorProduct.isBaseChange ℤ _ ℚ)
  rw [Ne, rank_zero_iff]
  intro hsub
  obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) f
    (m := Additive.ofMul (Units.mk0 _ hx0))).1 (Subsingleton.elim _ _)
  have hc' : (Units.mk0 _ hx0) ^ (c : ℤ) = 1 := by
    simpa [Submonoid.smul_def] using congrArg Additive.toMul hc
  rw [IsMulTorsionFree.zpow_eq_one_iff_left (nonZeroDivisors.coe_ne_zero c)] at hc'
  exact hx1 (congrArg Units.val hc')

/-- A non-trivial valuation has rational rank at least one. -/
theorem rank_valueGroup_ne_zero {K : Type u} [Field K] {v : Valuation K NNReal} (hv : v.IsNontrivial) :
    Module.rank ℚ (ℚ ⊗[ℤ] Additive v.valuationSubring.ValueGroupˣ) ≠ 0 := by
  obtain ⟨x, hx0, hx1⟩ := hv.exists_val_nontrivial
  have he := v.isEquiv_valuation_valuationSubring
  exact rank_valueGroup_ne_zero_of_valuation (x := x)
    (by rwa [Valuation.ne_zero_iff, ← Valuation.ne_zero_iff v]) fun h => hx1 (he.eq_one_iff_eq_one.2 h)

/-- Statement `F_1(k)`, for every field `k`. A function field of transcendence degree at most one carries no valuation that satisfies the hypotheses of Statement F: a non-trivial valuation has rational rank at least one, so `rr(v) + s(v) < trdeg_k K ≤ 1` fails. -/
theorem approximateAdditiveFlowOver_one (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] :
    ApproximateAdditiveFlowOver p k 1 := by
  intro K _ _ _ _ htr v hv _ _ _ hlt
  refine absurd ?_ (rank_valueGroup_ne_zero hv)
  exact Cardinal.lt_one_iff.1 ((self_le_add_right _ _).trans_lt (hlt.trans_le (by exact_mod_cast htr)))

/-- Proposition 22.3.1 of Volume 10, dimension one: Statements `M_1(k)` and `F_1(k)` hold. The book assumes that `k` is F-finite of characteristic `p`; the proof uses neither assumption, so the statement is for every field `k`. -/
theorem statementM_one_and_statementF_one (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] :
    RankOneMonomializationOver k 1 ∧ ApproximateAdditiveFlowOver p k 1 :=
  ⟨rankOneMonomializationOver_one k, approximateAdditiveFlowOver_one p k⟩

/-- The field `monomialization` of `PatchedKernelsInDim p 1`: Statement `M_1(k)` over every F-finite field of characteristic `p`, from Proposition 22.3.1. -/
theorem rankOneMonomializationFFiniteInDim_one (p : ℕ) [Fact p.Prime] :
    RankOneMonomializationFFiniteInDim.{u} p 1 :=
  fun k _ _ _ => rankOneMonomializationOver_one k

/-- The field `flows` of `PatchedKernelsInDim p 1`: Statement `F_1(k)` over every F-finite field of characteristic `p`, from Proposition 22.3.1. -/
theorem approximateAdditiveFlowFFiniteInDim_one (p : ℕ) [Fact p.Prime] :
    ApproximateAdditiveFlowFFiniteInDim.{u} p 1 :=
  fun k _ _ _ => approximateAdditiveFlowOver_one p k

end Singularity
