/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8FundamentalRoute
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-!
# The fundamental locus has codimension at least 2

This file proves box D1 of Target T8 (milestone S16, issue #686). Target T8 is Conjecture 2.9.7 of Volume 9 of the handbook (`Singularity.T8Statements.PatchFour`). Box D1 is Exercise 1 of Section 2.9 of Volume 9: the fundamental locus of a birational map `X ⇢ Y` from a normal model `X` to a complete model `Y` has codimension at least 2.

The models are the models of Zariski of `Singularity/Valuation/T8Statements.lean`. A point of a model `X` is a pair of a chart `C ∈ X` and a prime `P` of `C`. Its local ring is the localization `C_P`. The map `X ⇢ Y` is defined at this point if a chart of `Y` is contained in `C_P`, as a subset of the function field `K`. The fundamental locus is the set of the points where the map is not defined (`IsInFundamentalLocus`). In the language of valuations, the map is defined at the center of `V` if `Singularity.T8FundamentalRoute.IsDefinedAt V X Y` holds.

The point has codimension at most 1 if the Krull dimension of `C_P` is at most 1. So box D1 says that the map is defined at each point whose local ring has dimension at most 1.

## Main definitions

* `IsCompleteModel`: a model on which each valuation of `K/k` has a center. Unlike `Singularity.IsCompleteNormalModel`, the model need not be normal.
* `IsInFundamentalLocus`: the point `(C, P)` lies in the fundamental locus of `X ⇢ Y`.

## Main results

* `valuationRing_of_ringKrullDim_le_one`: a noetherian local domain of dimension at most 1 that is integrally closed is a valuation ring. If it is not a field, it is a discrete valuation ring.
* `mem_or_inv_mem_centerLocalRing`: if the local ring of a chart `C` at the center of `V` is a valuation ring, then for each `x ∈ K`, `x` or `x⁻¹` is in this local ring.
* `isDefinedAt_of_ringKrullDim_le_one`: box D1 in the language of valuations. If the local ring of a normal model `X` at the center of `V` has dimension at most 1, then `X ⇢ Y` is defined at the center of `V`.
* `not_isInFundamentalLocus_of_ringKrullDim_le_one`: box D1. A point of a normal model `X` whose local ring has dimension at most 1 is not in the fundamental locus of `X ⇢ Y`.

## The proof

Let `x` be a point of `X` with `dim 𝒪_{X,x} ≤ 1`. The ring `𝒪_{X,x}` is a noetherian local domain, and it is integrally closed because `X` is normal. So it is a valuation ring (`IsDiscreteValuationRing.TFAE`), and its fraction field is `K`. It contains `k`. The model `Y` is complete, so a chart `D` of `Y` is contained in this valuation ring. Then `𝒪_{X,x}` dominates the local ring of `Y` at the center of this valuation ring, and the map is defined at `x`.
-/

open IsLocalRing

namespace Singularity.T8FundamentalLocus

open T8Statements T8Models T8Reductions T8FundamentalRoute

/-! ### Valuation rings from dimension 1 -/

/-- A noetherian local domain of Krull dimension at most 1 that is integrally closed is a valuation ring. A nonzero prime is maximal because the dimension is at most 1, so the maximal ideal is the only nonzero prime. -/
theorem valuationRing_of_ringKrullDim_le_one (R : Type*) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsLocalRing R] [IsIntegrallyClosed R] (h : ringKrullDim R ≤ 1) :
    ValuationRing R := by
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by exact_mod_cast h)
  have h4 : IsIntegrallyClosed R ∧ ∀ P : Ideal R, P ≠ ⊥ → P.IsPrime → P = maximalIdeal R :=
    ⟨inferInstance, fun _ hP hPp => IsLocalRing.eq_maximalIdeal (hPp.isMaximal_of_ne_bot hP)⟩
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain R).out 2 4).mpr h4

section Model

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-! ### Complete models and the fundamental locus -/

variable (k) in
/-- The set `M` of affine models of `K/k` is a complete model of `K/k`: it is a model, and each valuation of `K/k` has a center on it. This is the valuative criterion of properness. Unlike `Singularity.IsCompleteNormalModel`, the model need not be normal. -/
def IsCompleteModel (M : Set (Subalgebra k K)) : Prop :=
  IsModel k M ∧ ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → HasCenterOn V M

/-- A complete normal model is a complete model. -/
theorem isCompleteModel_of_isCompleteNormalModel {M : Set (Subalgebra k K)}
    (hM : IsCompleteNormalModel k M) : IsCompleteModel k M :=
  ⟨isModel_of_isCompleteNormalModel hM, fun _ hV => hasCenterOn_of_isCompleteNormalModel hM hV⟩

/-- The point `(C, P)` of a model `X`, given by a chart `C` of `X` and a prime `P` of `C`, lies in the fundamental locus of the rational map `X ⇢ Y`: no chart `D` of `Y` is contained in the local ring `C_P`, as a subset of `K`. The elements of `C_P` are the fractions `a / s` with `a` and `s` in `C` and `s ∉ P`. -/
def IsInFundamentalLocus (Y : Set (Subalgebra k K)) (C : Subalgebra k K) (P : Ideal C) : Prop :=
  ¬ ∃ D ∈ Y, ∀ d ∈ D, ∃ a s : C, s ∉ P ∧ d = (a : K) / s

/-! ### The local ring at the center is a valuation ring -/

/-- An element `t` of a chart `C ⊆ V` outside the center of `V` has `t⁻¹ ∈ V`. -/
theorem inv_mem_of_not_mem_valuationCenter {V : ValuationSubring K} {C : Subalgebra k K}
    (hCV : ∀ c : C, (c : K) ∈ V) {t : C} (ht : t ∉ valuationCenter V C hCV) : (t : K)⁻¹ ∈ V := by
  have hlt : ¬ V.valuation (t : K) < 1 := fun h => ht ((V.valuation_lt_one_iff ⟨t, hCV t⟩).mpr h)
  have h1 : V.valuation (t : K) = 1 := le_antisymm (V.valuation_le_one ⟨t, hCV t⟩) (not_lt.mp hlt)
  rw [← V.valuation_le_one_iff, map_inv₀, h1, inv_one]

/-- Let `C ⊆ V` be a chart with fraction field `K`, and assume that the local ring of `C` at the center of `V` is a valuation ring. Then for each `x ∈ K`, `x` or `x⁻¹` is in this local ring, as a subset of `K`. Write `x = a / s` with `a` and `s` in `C`. In the local ring, `a` divides `s` or `s` divides `a`, with a quotient `b / t` and `t` outside the center. Then `x⁻¹ = b / t` or `x = b / t`. -/
theorem mem_or_inv_mem_centerLocalRing {V : ValuationSubring K} {C : Subalgebra k K}
    [IsFractionRing C K] (hCV : ∀ c : C, (c : K) ∈ V)
    [ValuationRing (Localization.AtPrime (valuationCenter V C hCV))] (x : K) :
    x ∈ centerLocalRing V C ∨ x⁻¹ ∈ centerLocalRing V C := by
  set q := valuationCenter V C hCV
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := C) x
  have hs0 : (s : K) ≠ 0 := fun h0 =>
    nonZeroDivisors.ne_zero hs (Subtype.ext (by simpa using h0))
  have hinj : Function.Injective (algebraMap C (Localization.AtPrime q)) :=
    IsLocalization.injective _ (Ideal.primeCompl_le_nonZeroDivisors q)
  obtain ⟨c, hc⟩ := ValuationRing.cond (algebraMap C (Localization.AtPrime q) a)
    (algebraMap C (Localization.AtPrime q) s)
  obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl c
  have ht0 : ((t : C) : K) ≠ 0 := by
    intro h0
    have : (t : C) = 0 := Subtype.ext h0
    exact t.2 (this ▸ q.zero_mem)
  have htV : ((t : C) : K)⁻¹ ∈ V := inv_mem_of_not_mem_valuationCenter hCV t.2
  have key : ∀ u w : C, algebraMap C (Localization.AtPrime q) u *
      IsLocalization.mk' (Localization.AtPrime q) b t = algebraMap C (Localization.AtPrime q) w →
      (u : K) * b = w * ((t : C) : K) := by
    intro u w h
    rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul] at h
    have h' := congrArg (fun z : C => (z : K)) (hinj h)
    simpa using h'
  have hmem : (b : K) / ((t : C) : K) ∈ centerLocalRing V C :=
    ⟨b, b.2, (t : C), (t : C).2, ht0, htV, rfl⟩
  change (a : K) / s ∈ centerLocalRing V C ∨ ((a : K) / s)⁻¹ ∈ centerLocalRing V C
  rw [inv_div]
  rcases hc with hc | hc
  · right
    have h := key a s hc
    have ha0 : (a : K) ≠ 0 := by
      intro ha0
      rw [ha0, zero_mul] at h
      exact mul_ne_zero hs0 ht0 h.symm
    convert hmem using 1
    rw [div_eq_div_iff ha0 ht0]
    linear_combination -h
  · left
    have h := key s a hc
    convert hmem using 1
    rw [div_eq_div_iff hs0 ht0]
    linear_combination -h

/-! ### Box D1 -/

/-- **Box D1** of #686 (Volume 9, Section 2.9, Exercise 1), in the language of valuations. Let `X` be a normal model and let `Y` be a complete model of `K/k`. Let `C ⊆ V` be a chart of `X` such that the local ring of `C` at the center of `V` has Krull dimension at most 1. Then the rational map `X ⇢ Y` is defined at the center of `V`.

The local ring is a noetherian local domain and integrally closed, so it is a valuation ring of `K` that contains `k` (`valuationRing_of_ringKrullDim_le_one`). The model `Y` is complete, so a chart of `Y` is contained in this valuation ring. The local ring does not depend on the chart, because `X` is separated. -/
theorem isDefinedAt_of_ringKrullDim_le_one {X Y : Set (Subalgebra k K)} (hX : IsModel k X)
    (hXn : ∀ C ∈ X, IsIntegrallyClosed C) (hY : IsCompleteModel k Y) {V : ValuationSubring K}
    {C : Subalgebra k K} (hC : C ∈ X) (hCV : ∀ c : C, (c : K) ∈ V)
    (hdim : ringKrullDim (Localization.AtPrime (valuationCenter V C hCV)) ≤ 1) :
    IsDefinedAt V X Y := by
  set q := valuationCenter V C hCV
  have hmod : IsAffineModel C := hX.2.2.1 C hC
  have : IsFractionRing C K := hmod.2
  have : IsNoetherianRing C := isNoetherianRing_of_fg hmod.1
  have : IsIntegrallyClosed C := hXn C hC
  have : IsIntegrallyClosed (Localization.AtPrime q) :=
    isIntegrallyClosed_of_isLocalization _ q.primeCompl (Ideal.primeCompl_le_nonZeroDivisors q)
  have : ValuationRing (Localization.AtPrime q) :=
    valuationRing_of_ringKrullDim_le_one _ hdim
  let W : ValuationSubring K :=
    { centerSubring V C.toSubring with
      mem_or_inv_mem' := by
        intro x
        have h := mem_or_inv_mem_centerLocalRing hCV x
        rw [centerLocalRing_eq_centerSubring hCV] at h
        exact h }
  have hW : (W : Set K) = centerLocalRing V C := (centerLocalRing_eq_centerSubring hCV).symm
  have hkW : ∀ c : k, algebraMap k K c ∈ W := fun c =>
    le_centerSubring C.toSubring (C.algebraMap_mem c)
  obtain ⟨D, hD, hDW⟩ := hY.2 W hkW
  intro C' hC' hC'V
  refine ⟨D, hD, fun d hd => ?_⟩
  rw [centerLocalRing_eq_of_isModel hX hC' hC hC'V hCV, ← hW]
  exact hDW ⟨d, hd⟩

/-- **Box D1** of #686 (Volume 9, Section 2.9, Exercise 1): the fundamental locus of a birational map from a normal model to a complete model has codimension at least 2. Let `X` be a normal model and let `Y` be a complete model of `K/k`. Let `P` be a prime of a chart `C` of `X` such that the local ring `C_P` has Krull dimension at most 1. Then the point `(C, P)` is not in the fundamental locus of `X ⇢ Y`.

A valuation `V` of `K` dominates `C_P` (`Singularity.exists_valuationSubring_of_isPrime`), so `P` is the center of `V` on `C`, and `isDefinedAt_of_ringKrullDim_le_one` applies. -/
theorem not_isInFundamentalLocus_of_ringKrullDim_le_one {X Y : Set (Subalgebra k K)}
    (hX : IsModel k X) (hXn : ∀ C ∈ X, IsIntegrallyClosed C) (hY : IsCompleteModel k Y)
    {C : Subalgebra k K} (hC : C ∈ X) (P : Ideal C) [P.IsPrime]
    (hdim : ringKrullDim (Localization.AtPrime P) ≤ 1) : ¬ IsInFundamentalLocus Y C P := by
  obtain ⟨V, -, hle, hP⟩ := exists_valuationSubring_of_isPrime C.toSubring P
  have hCV : ∀ c : C, (c : K) ∈ V := fun c => hle c.2
  have hq : valuationCenter V C hCV = P := by
    ext a
    exact (V.valuation_lt_one_iff ⟨a, hCV a⟩).trans (hP a).symm
  subst hq
  obtain ⟨D, hD, hDC⟩ := isDefinedAt_of_ringKrullDim_le_one hX hXn hY hC hCV hdim C hC hCV
  refine fun hF => hF ⟨D, hD, fun d hd => ?_⟩
  obtain ⟨a, ha, s, hs, hs0, hsV, hds⟩ := hDC hd
  refine ⟨⟨a, ha⟩, ⟨s, hs⟩, fun hsq => ?_, hds⟩
  have hlt : V.valuation s < 1 := (V.valuation_lt_one_iff ⟨s, hCV ⟨s, hs⟩⟩).mp hsq
  have hle1 : V.valuation s⁻¹ ≤ 1 := (V.valuation_le_one_iff _).mpr hsV
  rw [map_inv₀] at hle1
  have hpos : 0 < V.valuation s := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hs0)
  exact absurd ((inv_le_one₀ hpos).mp hle1) (not_le.mpr hlt)

end Model

end Singularity.T8FundamentalLocus
