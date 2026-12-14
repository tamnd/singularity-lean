/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Basic.Setting
import Singularity.Monomialization.OneVariable.Disc

/-!
# Recentring axes by elements of the base field

Stage R of Lemma P0η (item P9 of Lemma AB, in the proof of Statement C, issue #1435). Once the distances `d_i = dist(x_i, F)` are exact and positive, each axis `x_i` is recentred by an element `β_i` of `F` that attains its distance up to a factor `1 + η`. A translation by an element of `F` changes neither the distance to `F` nor the total degree of a polynomial letter. The margin `η > 0` is chosen so that `(1 + η)^(D+1) ϑ < 1` for the group law ratio `ϑ < 1` and the letter degree `D`, which is the boundary condition at level `0`.

## Main results

* `Charts.Recentre.distance_sub_of_mem`: `dist(x - β, F) = dist(x, F)` for `β ∈ F`.
* `Charts.Recentre.exists_mem_absVal_sub_le`: some `β ∈ F` has `|x - β| ≤ (1 + η) dist(x, F)` when the distance is positive.
* `Charts.Recentre.exists_recentre`: the same for a family of axes, keeping the distances.
* `Charts.Recentre.exists_margin`: a margin `η > 0` with `(1 + η)^(D+1) ϑ < 1`.
* `Charts.Recentre.totalDegree_translate_le`: the substitution `y_j ↦ y_j + β_j` does not raise the total degree.
* `Charts.Recentre.exists_recentre_margin`: Stage R, packaged with the ratio `a = 1 + η`.
-/

open NNReal

universe u

namespace Singularity.Charts.Recentre

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- R1. A translation by an element `β` of `F` does not change the distance to `F`: `x - c = (x - β) - (c - β)` and `(x - β) - c = x - (β + c)`, and `c ↦ c - β` is a bijection of `F`. -/
theorem distance_sub_of_mem {F : IntermediateField k Ω} {x β : Ω} (hβ : β ∈ F) :
    distance F (x - β) = distance F x := by
  refine le_antisymm (le_distance_iff.2 fun c hc => ?_) (le_distance_iff.2 fun c hc => ?_)
  · simpa only [sub_sub_sub_cancel_right] using
      distance_le (F := F) (U := x - β) (sub_mem hc hβ)
  · simpa only [sub_sub] using distance_le (F := F) (U := x) (add_mem hβ hc)

/-- R2. Stage R on one axis: if `dist(x, F) > 0` and `η > 0`, then some `β ∈ F` has `|x - β| ≤ (1 + η) dist(x, F)`, since `(1 + η) dist(x, F)` is above the infimum. -/
theorem exists_mem_absVal_sub_le {F : IntermediateField k Ω} {x : Ω} {η : ℝ≥0} (hη : 0 < η)
    (hd : 0 < distance F x) :
    ∃ β ∈ F, absVal (x - β) ≤ (1 + η) * distance F x := by
  obtain ⟨β, hβ, hlt⟩ :=
    exists_lt_of_distance_lt (lt_mul_of_one_lt_left hd (lt_add_of_pos_right 1 hη))
  exact ⟨β, hβ, hlt.le⟩

/-- R3. Stage R on all axes at once, choosing `β_i` axis by axis: each `|x_i - β_i|` is at most `(1 + η) dist(x_i, F)`, and the distances are kept. -/
theorem exists_recentre {ι : Type*} {F : IntermediateField k Ω} {x : ι → Ω} {η : ℝ≥0}
    (hη : 0 < η) (hd : ∀ i, 0 < distance F (x i)) :
    ∃ β : ι → Ω, (∀ i, β i ∈ F) ∧
      (∀ i, absVal (x i - β i) ≤ (1 + η) * distance F (x i)) ∧
      ∀ i, distance F (x i - β i) = distance F (x i) := by
  choose β hβ hle using fun i => exists_mem_absVal_sub_le (F := F) hη (hd i)
  exact ⟨β, hβ, hle, fun i => distance_sub_of_mem (hβ i)⟩

/-- R4. The margin: for `ϑ < 1` and `D ∈ ℕ` there is `η > 0` with `(1 + η)^(D+1) ϑ < 1`, by continuity at `η = 0`. -/
theorem exists_margin {ϑ : ℝ≥0} (hϑ : ϑ < 1) (D : ℕ) :
    ∃ η : ℝ≥0, 0 < η ∧ (1 + η) ^ (D + 1) * ϑ < 1 := by
  have hc : Continuous fun η : ℝ≥0 => (1 + η) ^ (D + 1) * ϑ :=
    ((continuous_const.add continuous_id).pow _).mul continuous_const
  have h0 : ∀ᶠ η in nhds (0 : ℝ≥0), (1 + η) ^ (D + 1) * ϑ < 1 :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa using hϑ)
  obtain ⟨η, h, hη⟩ :=
    ((h0.filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Set.Ioi 0))).exists
  exact ⟨η, hη, h⟩

/-- R5. Recentring does not raise the letter degree: substituting `y_j + β_j` for `y_j` in a polynomial does not raise its total degree, since each monomial of degree `n` goes to a product of `n` factors of degree at most `1`. -/
theorem totalDegree_translate_le {ι : Type*} (P : MvPolynomial ι Ω) (β : ι → Ω) :
    (MvPolynomial.aeval (fun j => MvPolynomial.X j + MvPolynomial.C (β j)) P).totalDegree ≤
      P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun i _ => ?_).trans (MvPolynomial.le_totalDegree hm))
  have h1 : (MvPolynomial.X i + MvPolynomial.C (β i) : MvPolynomial ι Ω).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans
      (max_le (MvPolynomial.totalDegree_X i).le
        ((MvPolynomial.totalDegree_C _).trans_le zero_le_one))
  exact (MvPolynomial.totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left (m i) h1).trans (mul_one _).le)

/-- R6. Stage R, packaged for Lemma P0η: with exact positive distances, a ratio `ϑ < 1` and a degree `D`, there is a recentring by `F` whose separation ratio `a = 1 + η` satisfies the boundary condition `a^(D+1) ϑ < 1` at level `0`. -/
theorem exists_recentre_margin {ι : Type*} {F : IntermediateField k Ω} {x : ι → Ω}
    (hd : ∀ i, 0 < distance F (x i)) {ϑ : ℝ≥0} (hϑ : ϑ < 1) (D : ℕ) :
    ∃ (a : ℝ≥0) (β : ι → Ω), 1 < a ∧ a ^ (D + 1) * ϑ < 1 ∧ (∀ i, β i ∈ F) ∧
      (∀ i, absVal (x i - β i) ≤ a * distance F (x i)) ∧
      ∀ i, distance F (x i - β i) = distance F (x i) := by
  obtain ⟨η, hη, hm⟩ := exists_margin hϑ D
  obtain ⟨β, hβ, hle, hdist⟩ := exists_recentre (F := F) (x := x) hη hd
  exact ⟨1 + η, β, lt_add_of_pos_right 1 hη, hm, hβ, hle, hdist⟩

end Singularity.Charts.Recentre
