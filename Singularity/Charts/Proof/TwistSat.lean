/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Singularity.Statements.StableChart

/-!
# Saturated elements of a twisted Taylor map

Let `τ : F → Ω⟦Y⟧` be a ring map on a subfield `F` of `Ω`, in any family of variables `Y`, with
constant coefficient the identity, such as the twisted Taylor map `u_i ↦ u_i (1 + Y_i)` of the
descent step. For a subring `T` of `Ω`, call `f ∈ F` saturated when every coefficient of `τ(f)`
lies in `T`. Condition (BL) of the descent step asks this of every element of the ring of a chart.
This file moves the condition from generators to the local ring they generate.

The series over `Ω` with coefficients in `T` form a subring `T⟦Y⟧` of `Ω⟦Y⟧`
(`Charts.mvSeriesSubring`), and the saturated elements form a subring of `Ω`, its preimage under
`τ` (`Charts.twistSat`). A series of `T⟦Y⟧` whose constant coefficient is a unit of `T` is a unit
of `T⟦Y⟧`, so if `U G = H` with `U, H ∈ T⟦Y⟧` then `G ∈ T⟦Y⟧`
(`Charts.mem_mvSeriesSubring_of_mul_eq`). Hence the inverse of a saturated `s` with `s⁻¹ ∈ T` is
saturated, since `τ(s) τ(s⁻¹) = 1` and the constant coefficient of `τ(s)` is `s`. If `T` holds
the inverses of its elements of absolute value `1`, the saturated elements contain the local ring
`{a / s : a, s ∈ k[S], |s| = 1}` as soon as they contain `S` and `τ` fixes `k`
(`Charts.localRing_le_twistSat`).

## Main definitions and results

* `Charts.mvSeriesSubring`: the series with coefficients in a subring `T`.
* `Charts.mem_mvSeriesSubring_of_mul_eq`: division by a series whose constant coefficient is a
  unit of `T`.
* `Charts.twistSat`: the saturated elements of `τ` for `T`, a subring of `Ω`.
* `Charts.inv_mem_twistSat`, `Charts.inv_mem_twistSat_of_absVal`: inverses of saturated elements.
* `Charts.mem_twistSat_of_fixed`: elements of `T` fixed by `τ`.
* `Charts.localRing_le_twistSat`, `Charts.ring_le_twistSat`: from generators to the local ring.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

universe u

namespace Singularity.Charts

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {υ : Type*}

section SeriesSubring

/-- The series over `Ω` whose coefficients lie in the subring `T`: the ring `T⟦Y⟧`, read inside
`Ω⟦Y⟧`. -/
def mvSeriesSubring (υ : Type*) (T : Subring (HahnSeries ℝ κ)) :
    Subring (MvPowerSeries υ (HahnSeries ℝ κ)) :=
  (MvPowerSeries.map (σ := υ) T.subtype).range

variable {T : Subring (HahnSeries ℝ κ)}

theorem mem_mvSeriesSubring {G : MvPowerSeries υ (HahnSeries ℝ κ)} :
    G ∈ mvSeriesSubring υ T ↔ ∀ n, MvPowerSeries.coeff n G ∈ T := by
  refine ⟨?_, fun hG => ⟨G.toSubring T hG, G.map_toSubring T hG⟩⟩
  rintro ⟨G', rfl⟩ n
  rw [MvPowerSeries.coeff_map]
  exact (MvPowerSeries.coeff n G').2

/-- If `U G = H` with `U` and `H` in `T⟦Y⟧` and the constant coefficient of `U` invertible in `T`,
then `G` lies in `T⟦Y⟧`: `U` is a unit of `T⟦Y⟧`. -/
theorem mem_mvSeriesSubring_of_mul_eq {U G H : MvPowerSeries υ (HahnSeries ℝ κ)}
    (hUG : U * G = H) (hU : U ∈ mvSeriesSubring υ T) (hH : H ∈ mvSeriesSubring υ T)
    (hU0 : MvPowerSeries.constantCoeff U ≠ 0) (hU0' : (MvPowerSeries.constantCoeff U)⁻¹ ∈ T) :
    G ∈ mvSeriesSubring υ T := by
  obtain ⟨U', rfl⟩ := hU
  obtain ⟨H', rfl⟩ := hH
  rw [MvPowerSeries.constantCoeff_map] at hU0 hU0'
  have hu : IsUnit U' := MvPowerSeries.isUnit_iff_constantCoeff.2 <|
    IsUnit.of_mul_eq_one ⟨_, hU0'⟩ (Subtype.ext (mul_inv_cancel₀ hU0))
  refine ⟨↑hu.unit⁻¹ * H', ?_⟩
  rw [map_mul, ← hUG, ← mul_assoc, ← map_mul, hu.val_inv_mul, map_one, one_mul]

end SeriesSubring

section Saturated

variable {F : IntermediateField k (HahnSeries ℝ κ)} (τ : F →+* MvPowerSeries υ (HahnSeries ℝ κ))
  {T : Subring (HahnSeries ℝ κ)}

/-- The elements `f` of `F` such that every coefficient of `τ(f)` lies in `T`, a subring of `Ω`. -/
def twistSat (T : Subring (HahnSeries ℝ κ)) : Subring (HahnSeries ℝ κ) :=
  ((mvSeriesSubring υ T).comap τ).map F.val.toRingHom

theorem mem_twistSat {f : HahnSeries ℝ κ} :
    f ∈ twistSat τ T ↔ ∃ h : f ∈ F, ∀ n, MvPowerSeries.coeff n (τ ⟨f, h⟩) ∈ T := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2, mem_mvSeriesSubring.1 (Subring.mem_comap.1 hx)⟩
  · rintro ⟨h, hf⟩
    exact ⟨⟨f, h⟩, Subring.mem_comap.2 (mem_mvSeriesSubring.2 hf), rfl⟩

variable {τ}

/-- The inverse of a saturated element `s ≠ 0` with `s⁻¹ ∈ T` is saturated. -/
theorem inv_mem_twistSat (hτ0 : ∀ f, MvPowerSeries.constantCoeff (τ f) = (f : HahnSeries ℝ κ))
    {s : HahnSeries ℝ κ} (hs : s ∈ twistSat τ T) (hs0 : s ≠ 0) (hsT : s⁻¹ ∈ T) :
    s⁻¹ ∈ twistSat τ T := by
  obtain ⟨hsF, hsτ⟩ := (mem_twistSat τ).1 hs
  refine (mem_twistSat τ).2 ⟨inv_mem hsF, mem_mvSeriesSubring.1 ?_⟩
  refine mem_mvSeriesSubring_of_mul_eq (U := τ ⟨s, hsF⟩) (H := 1) ?_
    (mem_mvSeriesSubring.2 hsτ) (one_mem _) (by rw [hτ0]; exact hs0) (by rw [hτ0]; exact hsT)
  rw [← map_mul, show (⟨s, hsF⟩ * ⟨s⁻¹, inv_mem hsF⟩ : F) = 1 from
    Subtype.ext (mul_inv_cancel₀ hs0), map_one]

/-- If `T` holds the inverses of its elements of absolute value `1`, so do the saturated elements:
`s` is the constant coefficient of `τ(s)`, so it lies in `T`. -/
theorem inv_mem_twistSat_of_absVal
    (hτ0 : ∀ f, MvPowerSeries.constantCoeff (τ f) = (f : HahnSeries ℝ κ))
    (hinv : ∀ s ∈ T, absVal s = 1 → s⁻¹ ∈ T) {s : HahnSeries ℝ κ} (hs : s ∈ twistSat τ T)
    (h1 : absVal s = 1) : s⁻¹ ∈ twistSat τ T := by
  obtain ⟨hsF, hsτ⟩ := (mem_twistSat τ).1 hs
  have hsT : s ∈ T := by
    have := hsτ 0
    rwa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hτ0] at this
  exact inv_mem_twistSat hτ0 hs (fun h => by simp [h] at h1) (hinv s hsT h1)

/-- An element of `T` fixed by `τ`, such as an element of `K ∩ T` for the twisted Taylor map over
`K`, is saturated. -/
theorem mem_twistSat_of_fixed {L : IntermediateField k (HahnSeries ℝ κ)}
    (hL : ∀ c (hc : c ∈ F), c ∈ L → τ ⟨c, hc⟩ = MvPowerSeries.C c) {c : HahnSeries ℝ κ}
    (hcF : c ∈ F) (hcL : c ∈ L) (hcT : c ∈ T) : c ∈ twistSat τ T := by
  classical
  refine (mem_twistSat τ).2 ⟨hcF, fun n => ?_⟩
  rw [hL c hcF hcL, MvPowerSeries.coeff_C]
  split_ifs
  exacts [hcT, zero_mem T]

/-- **From generators to the local ring.** Let `τ` fix `k`, with constant coefficient the
identity, and let `T` contain `k` and the inverses of its elements of absolute value `1`. If every
element of `S` is saturated, so is every element of the local ring
`{a / s : a, s ∈ k[S], |s| = 1}`. -/
theorem localRing_le_twistSat
    (hτ0 : ∀ f, MvPowerSeries.constantCoeff (τ f) = (f : HahnSeries ℝ κ))
    (hk : ∀ c : k, τ (algebraMap k F c) = MvPowerSeries.C (algebraMap k (HahnSeries ℝ κ) c))
    (hkT : ∀ c : k, algebraMap k (HahnSeries ℝ κ) c ∈ T)
    (hinv : ∀ s ∈ T, absVal s = 1 → s⁻¹ ∈ T) {S : Set (HahnSeries ℝ κ)}
    (hS : S ⊆ twistSat τ T) : ∀ f ∈ localRing (Algebra.adjoin k S), f ∈ twistSat τ T := by
  classical
  have hadj : ∀ a ∈ Algebra.adjoin k S, a ∈ twistSat τ T := by
    intro a ha
    have ha' : a ∈ Subring.closure (Set.range (algebraMap k (HahnSeries ℝ κ)) ∪ S) := by
      rw [← Algebra.adjoin_eq_ring_closure]
      exact ha
    refine Subring.closure_le.2 (Set.union_subset ?_ hS) ha'
    rintro _ ⟨c, rfl⟩
    refine ⟨algebraMap k F c, Subring.mem_comap.2 (mem_mvSeriesSubring.2 fun n => ?_), rfl⟩
    rw [hk, MvPowerSeries.coeff_C]
    split_ifs
    exacts [hkT c, zero_mem T]
  rintro _ ⟨a, ha, s, hs, hs1, rfl⟩
  rw [div_eq_mul_inv]
  exact mul_mem (hadj a ha) (inv_mem_twistSat_of_absVal hτ0 hinv (hadj s hs) hs1)

/-- `localRing_le_twistSat` at a chart whose model is `k[S]`: every element of the ring `R` of the
chart is saturated. -/
theorem ring_le_twistSat (hτ0 : ∀ f, MvPowerSeries.constantCoeff (τ f) = (f : HahnSeries ℝ κ))
    (hk : ∀ c : k, τ (algebraMap k F c) = MvPowerSeries.C (algebraMap k (HahnSeries ℝ κ) c))
    (hkT : ∀ c : k, algebraMap k (HahnSeries ℝ κ) c ∈ T)
    (hinv : ∀ s ∈ T, absVal s = 1 → s⁻¹ ∈ T) {C : Chart k κ} {S : Set (HahnSeries ℝ κ)}
    (hSC : Algebra.adjoin k S = C.model) (hS : S ⊆ twistSat τ T) {f : HahnSeries ℝ κ}
    (hf : f ∈ C.ring) : f ∈ twistSat τ T :=
  localRing_le_twistSat hτ0 hk hkT hinv hS f (by rw [hSC]; exact hf)

end Saturated

end

end Singularity.Charts
