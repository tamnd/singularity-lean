/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaStart
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

/-!
# The window of the start datum

This file proves that the field of the start datum of route Θ has values arbitrarily close to `1` from below (item Θ0-ii of Statement C, the window). The new variables `u₀, u₁` of the start data have values `r(F)` and `c`, and no positive power of `c` is an integer power of `r(F)`. So the values `r(F) ^ m c ^ n` form a dense subgroup of the positive reals, and some of them lie in any interval `(ρ', 1)`.

## Main results

* `Charts.exists_radius_avoid`: for `0 < r < 1` some `c ∈ (0, 1)` has no positive power equal to an integer power of `r`.
* `Charts.exists_pow_mul_pow_mem_Ioo`: for such `r` and `c`, every interval `(ρ', 1)` holds some `r ^ m c ^ n`.
* `Charts.IsStartData.window`: every `ρ' < 1` has an element `ν` of the start datum with `ρ' < |ν| < 1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- For `0 < r < 1` some `c ∈ (0, 1)` has `c ^ n ≠ r ^ m` for all `n > 0` and `m : ℤ`. The values `c` with `c ^ n = r ^ m` form a countable set, since positive `n`-th roots are unique, and `(0, 1)` is not countable. -/
theorem exists_radius_avoid (r : ℝ≥0) :
    ∃ c : ℝ≥0, 0 < c ∧ c < 1 ∧ ∀ (n : ℕ) (m : ℤ), 0 < n → c ^ n ≠ r ^ m := by
  set B : Set ℝ≥0 := ⋃ (n : ℕ) (m : ℤ), {c | 0 < n ∧ c ^ n = r ^ m}
  have hB : B.Countable := by
    refine Set.countable_iUnion fun n => Set.countable_iUnion fun m => Set.Subsingleton.countable ?_
    rintro c ⟨hn, hc⟩ d ⟨-, hd⟩
    rw [← NNReal.pow_rpow_inv_natCast c hn.ne', ← NNReal.pow_rpow_inv_natCast d hn.ne', hc, hd]
  have hU : ¬ (Set.Ioo (0 : ℝ) 1).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real zero_lt_one]
    exact not_le.2 Cardinal.aleph0_lt_continuum
  obtain ⟨x, hx, hxB⟩ := Set.not_subset.1 fun h => hU ((hB.image ((↑) : ℝ≥0 → ℝ)).mono h)
  refine ⟨⟨x, hx.1.le⟩, hx.1, hx.2, fun n m hn h => hxB ⟨⟨x, hx.1.le⟩, ?_, rfl⟩⟩
  exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨m, hn, h⟩⟩

/-- An equality of logarithms `n log c = m log r` gives `c ^ n = r ^ m`. -/
private theorem pow_eq_zpow_of_log {r c : ℝ≥0} (hr : 0 < r) (hc : 0 < c) {n : ℕ} {m : ℤ}
    (h : (n : ℝ) * Real.log c = m * Real.log r) : c ^ n = r ^ m := by
  have hc' : (0 : ℝ) < c := hc
  have hr' : (0 : ℝ) < r := hr
  apply NNReal.coe_injective
  rw [NNReal.coe_pow, NNReal.coe_zpow]
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (pow_pos hc' n)) (Set.mem_Ioi.2 (zpow_pos hr' m)) ?_
  rw [Real.log_pow, Real.log_zpow, h]

/-- For `0 < r, c < 1` with `c ^ n ≠ r ^ m` whenever `n > 0`, every interval `(ρ', 1)` holds some `r ^ m c ^ n` with `m, n ∈ ℤ`. The logarithms of `r` and `c` generate a subgroup of `ℝ` that is dense or cyclic, and a cyclic one would give `c ^ n = r ^ m` with `n > 0`. -/
theorem exists_pow_mul_pow_mem_Ioo {r c : ℝ≥0} (hr0 : 0 < r) (hr1 : r < 1) (hc0 : 0 < c)
    (hc1 : c < 1) (hrc : ∀ (n : ℕ) (m : ℤ), 0 < n → c ^ n ≠ r ^ m) {ρ' : ℝ≥0} (hρ' : ρ' < 1) :
    ∃ m n : ℤ, ρ' < r ^ m * c ^ n ∧ r ^ m * c ^ n < 1 := by
  have hr0' : (0 : ℝ) < r := hr0
  have hc0' : (0 : ℝ) < c := hc0
  have hx : Real.log r ≠ 0 := (Real.log_neg hr0' hr1).ne
  have hy : Real.log c ≠ 0 := (Real.log_neg hc0' hc1).ne
  set H := AddSubgroup.closure ({Real.log r, Real.log c} : Set ℝ)
  rcases AddSubgroup.dense_or_isCyclic H with hd | hcyc
  · set t := max ρ' r
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le hr0' (le_max_right (ρ' : ℝ) r)
    have ht1 : t < 1 := max_lt hρ' hr1
    obtain ⟨z, hz, hzt, hz0⟩ := hd.exists_between (Real.log_neg ht0 ht1)
    obtain ⟨m, n, rfl⟩ := AddSubgroup.mem_closure_pair.1 hz
    have hv : (0 : ℝ) < (r : ℝ) ^ m * (c : ℝ) ^ n := mul_pos (zpow_pos hr0' m) (zpow_pos hc0' n)
    have hlog : Real.log ((r : ℝ) ^ m * (c : ℝ) ^ n) = m • Real.log r + n • Real.log c := by
      rw [Real.log_mul (zpow_pos hr0' m).ne' (zpow_pos hc0' n).ne', Real.log_zpow, Real.log_zpow,
        zsmul_eq_mul, zsmul_eq_mul]
    refine ⟨m, n, ?_, ?_⟩
    · refine lt_of_le_of_lt (le_max_left ρ' r) ?_
      rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_zpow, NNReal.coe_zpow,
        ← Real.log_lt_log_iff ht0 hv, hlog]
      exact hzt
    · rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_zpow, NNReal.coe_zpow, NNReal.coe_one,
        ← Real.log_neg_iff hv, hlog]
      exact hz0
  · exfalso
    obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top H).1 hcyc
    have hxH : Real.log r ∈ AddSubgroup.zmultiples g := by
      rw [hg]; exact AddSubgroup.subset_closure (Set.mem_insert _ _)
    have hyH : Real.log c ∈ AddSubgroup.zmultiples g := by
      rw [hg]; exact AddSubgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.1 hxH
    obtain ⟨b, hb⟩ := AddSubgroup.mem_zmultiples_iff.1 hyH
    rw [zsmul_eq_mul] at ha hb
    have ha0 : a ≠ 0 := by rintro rfl; simp [← ha] at hx
    have hab : (a : ℝ) * Real.log c = b * Real.log r := by rw [← ha, ← hb]; ring
    rcases lt_or_gt_of_ne ha0 with hneg | hpos
    · refine hrc (-a).toNat (-b) (by omega) (pow_eq_zpow_of_log hr0 hc0 ?_)
      rw [show (((-a).toNat : ℕ) : ℝ) = -(a : ℝ) by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg], Int.cast_neg]
      linarith
    · refine hrc a.toNat b (by omega) (pow_eq_zpow_of_log hr0 hc0 ?_)
      rw [show ((a.toNat : ℕ) : ℝ) = a by rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos.le]]
      exact hab

/-- **The window.** For start data of `D` and `ρ' < 1`, the field of the start datum has an element `ν` with `ρ' < |ν| < 1`, a monomial `u₀ ^ m u₁ ^ n` in the new variables. -/
theorem IsStartData.window {G : (Ω ≃+* Ω) → Prop} {n : ℕ} {D : Datum k κ} {hN : 0 < D.N}
    {u : Fin 3 → Ω} {q₁ : ℕ} {g₁ : Fin q₁ → Ω ≃+* Ω} {C : Chart k κ} {F : FormalFlow D.field}
    {φ : Ω → (Ω ≃+* Ω)} {κ₀ : IntermediateField k κ}
    (hS : IsStartData G n D hN u g₁ C F φ κ₀) (ρ' : ℝ≥0) (hρ' : ρ' < 1) :
    ∃ ν ∈ (D.withStart u g₁).field, ρ' < absVal ν ∧ absVal ν < 1 := by
  obtain ⟨c, hc0, hc1, hrc, hg⟩ := hS.gauss
  obtain ⟨m, l, hm, hm1⟩ :=
    exists_pow_mul_pow_mem_Ioo hS.radius_pos F.radius_lt_one hc0 hc1 hrc hρ'
  have hu : ∀ i, u i ∈ (D.withStart u g₁).field := fun i => by
    simpa [Datum.field, Datum.withStart, Fin.append_right] using
      mem_adjoinTuple D.K₀ (Fin.append D.T u) (Fin.natAdd D.j i)
  have h0 : absVal (u 0) = F.radius := hg.absVal_eq 0
  have h1 : absVal (u 1) = c := hg.absVal_eq 1
  refine ⟨u 0 ^ m * u 1 ^ l, mul_mem (zpow_mem (hu 0) m) (zpow_mem (hu 1) l), ?_⟩
  rw [map_mul, map_zpow₀, map_zpow₀, h0, h1]
  exact ⟨hm, hm1⟩

end Singularity.Charts
