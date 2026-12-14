/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Localization.AsSubring
import Singularity.MainTheorem.SmallDim

/-!
# The local ring at the center of a valuation

Let `B ⊆ V` be an affine model of `K/k` inside a valuation ring `V` of `K`. The local ring of `B` at the center `m_V ∩ B` of `V` is `centerLocalRing V B`, a set of elements of `K`. This file makes it a ring, `centerRing V hBV`, the localization of `B` at the center as a subalgebra of `K`, and describes its units and its maximal ideal by the valuation of `V`.

## Main definitions

* `centerRing V hBV`: the local ring of `B` at the center of `V`, as a `B`-subalgebra of `K`.

## Main results

* `coe_centerRing`: its elements are those of `centerLocalRing V B`.
* `isUnit_centerRing_iff`, `mem_maximalIdeal_centerRing_iff`: an element is a unit if its value is `1`, and lies in the maximal ideal if its value is less than `1`.
* `mem_centerRing_of_le`: the local ring grows with the model.
-/

open IsLocalRing

universe u

namespace Singularity

variable {k K : Type u} [Field k] [Field K] [Algebra k K] (V : ValuationSubring K)
  {B : Subalgebra k K} [IsFractionRing B K] (hBV : ∀ b : B, (b : K) ∈ V)

/-- The local ring of the model `B ⊆ V` at the center of `V`: the localization of `B` at the prime `m_V ∩ B`, as a `B`-subalgebra of `K`. -/
noncomputable abbrev centerRing : Subalgebra B K :=
  Localization.subalgebra.ofField K (valuationCenter V B hBV).primeCompl
    (valuationCenter V B hBV).primeCompl_le_nonZeroDivisors

omit [IsFractionRing B K] in
/-- An element of `B` lies outside the center of `V` if its value is `1`. -/
theorem mem_primeCompl_valuationCenter_iff {s : B} :
    s ∈ (valuationCenter V B hBV).primeCompl ↔ V.valuation (s : K) = 1 := by
  change ¬ _ ∈ maximalIdeal V ↔ _
  rw [V.valuation_lt_one_iff]
  exact ⟨fun h => (V.valuation_le_one_iff _ |>.2 (hBV s)).antisymm (not_lt.1 h),
    fun h => h ▸ lt_irrefl _⟩

variable {V hBV} in
/-- The elements of the local ring at the center are the fractions `a / s` of elements of `B` with `s` of value `1`. -/
theorem mem_centerRing {z : K} :
    z ∈ centerRing V hBV ↔ ∃ a s : B, V.valuation (s : K) = 1 ∧ z = a / s := by
  change (∃ (a s : B) (_ : s ∈ _), z = _ * _) ↔ _
  simp only [mem_primeCompl_valuationCenter_iff, exists_prop, div_eq_mul_inv]
  rfl

/-- The local ring at the center, as a set, is `centerLocalRing V B`. -/
theorem coe_centerRing : (centerRing V hBV : Set K) = centerLocalRing V B := by
  ext z
  change z ∈ centerRing V hBV ↔ _
  rw [mem_centerRing]
  constructor
  · rintro ⟨a, s, hs, rfl⟩
    have hs0 : (s : K) ≠ 0 := fun h => by simp [h] at hs
    refine ⟨a, a.2, s, s.2, hs0, ?_, rfl⟩
    rw [← V.valuation_le_one_iff, map_inv₀, hs, inv_one]
  · rintro ⟨a, ha, s, hs, hs0, hinv, rfl⟩
    refine ⟨⟨a, ha⟩, ⟨s, hs⟩, ?_, rfl⟩
    have h1 := (V.valuation_le_one_iff _).2 (hBV ⟨s, hs⟩)
    have h2 := (V.valuation_le_one_iff _).2 hinv
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hs0))] at h2
    exact h1.antisymm h2

variable {V hBV}

/-- The local ring at the center lies in `V`. -/
theorem mem_of_mem_centerRing {z : K} (hz : z ∈ centerRing V hBV) : z ∈ V := by
  obtain ⟨a, s, hs, rfl⟩ := mem_centerRing.1 hz
  rw [← V.valuation_le_one_iff, map_div₀, hs, div_one, V.valuation_le_one_iff]
  exact hBV a

/-- The local ring at the center contains `B`. -/
theorem mem_centerRing_of_mem {b : K} (hb : b ∈ B) : b ∈ centerRing V hBV :=
  mem_centerRing.2 ⟨⟨b, hb⟩, 1, by simp, by simp⟩

/-- The local ring at the center grows with the model: if `B ⊆ B' ⊆ V`, then the local ring of `B` at the center of `V` lies in that of `B'`. -/
theorem mem_centerRing_of_le {B' : Subalgebra k K} [IsFractionRing B' K]
    {hB'V : ∀ b : B', (b : K) ∈ V} (hBB' : B ≤ B') {z : K} (hz : z ∈ centerRing V hBV) :
    z ∈ centerRing V hB'V := by
  obtain ⟨a, s, hs, rfl⟩ := mem_centerRing.1 hz
  exact mem_centerRing.2 ⟨⟨a, hBB' a.2⟩, ⟨s, hBB' s.2⟩, hs, rfl⟩

/-- An element of the local ring at the center is a unit if and only if its value is `1`. -/
theorem isUnit_centerRing_iff (x : centerRing V hBV) : IsUnit x ↔ V.valuation (x : K) = 1 := by
  constructor
  · intro h
    let ι : centerRing V hBV →+* V :=
      (Subring.inclusion fun _ hz => mem_of_mem_centerRing hz : (centerRing V hBV).toSubring →+*
        V.toSubring)
    exact (V.valuation_eq_one_iff (ι x)).1 (h.map ι)
  · intro h
    obtain ⟨a, s, hs, hx⟩ := mem_centerRing.1 x.2
    have hs0 : (s : K) ≠ 0 := fun h0 => by simp [h0] at hs
    have ha : V.valuation (a : K) = 1 := by
      rw [show (a : K) = x * s by rw [hx, div_mul_cancel₀ _ hs0], map_mul, h, hs, one_mul]
    have ha0 : (a : K) ≠ 0 := fun h0 => by simp [h0] at ha
    refine IsUnit.of_mul_eq_one (a := x) ⟨s / a, mem_centerRing.2 ⟨s, a, ha, rfl⟩⟩ (Subtype.ext ?_)
    change (x : K) * (s / a) = 1
    rw [hx, div_mul_div_cancel₀ hs0, div_self ha0]

instance : IsLocalRing (centerRing V hBV) :=
  IsLocalization.AtPrime.isLocalRing _ (valuationCenter V B hBV)

/-- An element of the local ring at the center lies in its maximal ideal if and only if its value is less than `1`. -/
theorem mem_maximalIdeal_centerRing_iff (x : centerRing V hBV) :
    x ∈ maximalIdeal (centerRing V hBV) ↔ V.valuation (x : K) < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_centerRing_iff,
    lt_iff_le_and_ne, and_iff_right ((V.valuation_le_one_iff _).2 (mem_of_mem_centerRing x.2))]

instance [Algebra.FiniteType k B] : Algebra.EssFiniteType k (centerRing V hBV) :=
  have : Algebra.EssFiniteType B (centerRing V hBV) :=
    .of_isLocalization (centerRing V hBV) (valuationCenter V B hBV).primeCompl
  .comp k B _

instance [IsNoetherianRing B] : IsNoetherianRing (centerRing V hBV) :=
  IsLocalization.isNoetherianRing (valuationCenter V B hBV).primeCompl _ inferInstance

end Singularity
