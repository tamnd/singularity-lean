/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.MaximalImmediate
import Singularity.Monomialization.Valuation.Multiplicativity

/-!
# Kaplansky's uniqueness theorem: hypothesis A in an immediate extension

Step 1 of the proof of A.4.15 of Volume 10 of the handbook, Kaplansky's uniqueness theorem for maximal immediate extensions under hypothesis A (Definition 5.2.1, `Singularity.Monomialization.SatisfiesHypothesisA`). Valuations are multiplicative.

## Main results

* `Singularity.Monomialization.surjective_residueMap_of_isImmediate`: in an immediate extension `(L, w) / (K, v)` the map `κ_v → κ_w` of residue fields is onto.
* `Singularity.Monomialization.SatisfiesHypothesisA.of_isImmediate`: Step 1. An immediate extension of a field that satisfies hypothesis A satisfies hypothesis A.

## The proof

An immediate extension has the same value group and the same residue field. A value `γ` of `w` is `w(y)` for some `y ≠ 0`, and an approximation `c ∈ K` with `w(y - c) < w(y)` has `w(c) = w(y)`. A `p`-th root of `v(c)` in `Γ_v` is the value of some `d ∈ K`, and `w(d)^p = w(c) = γ`, since `w` restricts to a valuation equivalent to `v`. For the residue fields, the coefficients of an additive equation over `κ_w` come from `κ_v`, and the image of a root in `κ_v` is a root in `κ_w`.

## References

* [Kap42] I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942), Theorem 5.
-/

open IsLocalRing

universe u v

namespace Singularity.Monomialization

section HypothesisA

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
  {V : ValuationSubring K} {W : ValuationSubring L}

/-- In an immediate extension `(L, w) / (K, v)` the map `κ_v → κ_w` of residue fields is onto: the residue fields are the same. -/
theorem surjective_residueMap_of_isImmediate (hi : IsImmediate K W) :
    Function.Surjective (residueMap W (algebraMap K L)) := by
  intro z
  obtain ⟨y, rfl⟩ := residue_surjective z
  by_cases hy : IsUnit y
  · have hv : W.valuation y = 1 := (W.valuation_eq_one_iff _).mp hy
    have hy0 : (y : L) ≠ 0 := fun h => by simp [h] at hv
    obtain ⟨c, hc⟩ := isImmediate_iff.mp hi y hy0
    rw [hv] at hc
    have hcv : W.valuation (algebraMap K L c) = 1 := by
      rw [← hv]
      exact Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap, hv])
    have hcW : c ∈ W.comap (algebraMap K L) := (W.valuation_le_one_iff _).mp hcv.le
    refine ⟨residue _ ⟨c, hcW⟩, ?_⟩
    rw [residueMap, ResidueField.map_residue, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    refine (W.valuation_lt_one_iff _).mpr ?_
    show W.valuation (algebraMap K L c - y) < 1
    rwa [Valuation.map_sub_swap]
  · exact ⟨0, by rw [map_zero, eq_comm]; exact (residue_eq_zero_iff _).mpr hy⟩

/-- **Step 1 of the proof of A.4.15.** Let `(L, w) / (K, v)` be an immediate extension. If `(K, v)` satisfies hypothesis A for `p`, so does `(L, w)`: the value groups and the residue fields are the same. -/
theorem SatisfiesHypothesisA.of_isImmediate {p : ℕ} (hA : SatisfiesHypothesisA V p)
    (hW : IsExtension V W) (hi : IsImmediate K W) : SatisfiesHypothesisA W p := by
  refine ⟨fun γ => ?_, fun n hn b c => ?_⟩
  · have hequiv := isEquiv_comap_of_isExtension (v := V.valuation)
      (by rwa [V.valuationSubring_valuation])
    obtain ⟨y, hy⟩ := W.valuation_surjective γ
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [map_zero] at hy
      exact γ.ne_zero hy.symm
    obtain ⟨c, hc⟩ := isImmediate_iff.mp hi y hy0
    have hcy : W.valuation (algebraMap K L c) = W.valuation y :=
      Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
    have hc0 : V.valuation c ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      rintro rfl
      rw [map_zero, map_zero, eq_comm, Valuation.zero_iff] at hcy
      exact hy0 hcy
    obtain ⟨δ, hδ⟩ := hA.1 (Units.mk0 _ hc0)
    obtain ⟨d, hd⟩ := V.valuation_surjective δ
    have hd0 : W.valuation (algebraMap K L d) ≠ 0 := by
      rw [Valuation.ne_zero_iff, map_ne_zero]
      rintro rfl
      rw [map_zero] at hd
      exact δ.ne_zero hd.symm
    have hdc : V.valuation (d ^ p) = V.valuation c := by
      rw [map_pow, hd, ← Units.val_pow_eq_pow_val, hδ, Units.val_mk0]
    refine ⟨Units.mk0 _ hd0, Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, ← map_pow, ← hy, ← hcy]
    exact hequiv.eq_iff.mpr hdc
  · subst hW
    choose g hg using surjective_residueMap_of_isImmediate hi
    obtain ⟨x, hx⟩ := hA.2 n hn (fun i => g (b i)) (g c)
    refine ⟨residueMap W (algebraMap K L) x, ?_⟩
    simpa [hg] using congrArg (residueMap W (algebraMap K L)) hx

end HypothesisA

end Singularity.Monomialization
