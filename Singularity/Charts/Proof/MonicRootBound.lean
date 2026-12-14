/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import Singularity.Statements.StableChart

/-!
# Root bounds for monic relations

A monic relation `z ^ N + ∑ j, c j * z ^ j = 0` over the Hahn field `Ω = HahnSeries ℝ κ` ties the
absolute values of its roots to those of its coefficients, by the ultrametric inequality.

## Main results

* `HenselFun.absVal_coeff_le_of_roots`: over an algebraically closed `Ω`, if every root has
  absolute value at most `B`, then `|c j| ≤ B ^ (N - j)`.
* `HenselFun.absVal_le_of_monic_eq_zero`: if `|c j| ≤ B ^ (N - j)` for every `j`, then every root
  has absolute value at most `B`.
* `HenselFun.coeff_eq_zero_of_roots_eq_zero`: over an algebraically closed `Ω`, if every root is
  `0`, then every `c j` is `0`.

## The proof

Over an algebraically closed field the monic polynomial `X ^ N + ∑ j, c j X ^ j` has `N` roots
with multiplicity, and by Vieta's formula `c j` is, up to sign, the elementary symmetric function
of degree `N - j` of the roots. Each of its terms is a product of `N - j` roots, so the
ultrametric inequality gives the first bound, and the third result is the case `B = 0`.
Conversely, if `|z| > B`, each term `c j z ^ j` has absolute value less than `|z| ^ N`, so the
relation cannot hold.
-/

open NNReal Polynomial

universe u

namespace Singularity.Charts.HenselFun

variable {κ : Type u} [Field κ]

/-- **Coefficient bound from a root bound.** Over an algebraically closed `Ω`, if every root of
`z ^ N + ∑ j, c j * z ^ j` has absolute value at most `B`, then `|c j| ≤ B ^ (N - j)`. -/
theorem absVal_coeff_le_of_roots [IsAlgClosed (HahnSeries ℝ κ)] {N : ℕ}
    (c : Fin N → HahnSeries ℝ κ) (B : ℝ≥0)
    (h : ∀ z, z ^ N + ∑ j, c j * z ^ (j : ℕ) = 0 → absVal z ≤ B) (j : Fin N) :
    absVal (c j) ≤ B ^ (N - j) := by
  classical
  have hdeg : (∑ i : Fin N, C (c i) * X ^ (i : ℕ)).degree <
      (X ^ N : (HahnSeries ℝ κ)[X]).degree := by
    rw [degree_X_pow]
    exact degree_sum_fin_lt c
  set p : (HahnSeries ℝ κ)[X] := X ^ N + ∑ i : Fin N, C (c i) * X ^ (i : ℕ) with hp
  have hmon : p.Monic := monic_X_pow_add (degree_sum_fin_lt c)
  have hnat : p.natDegree = N := by
    rw [hp, natDegree_add_eq_left_of_degree_lt hdeg, natDegree_X_pow]
  have hcoeff : p.coeff j = c j := by
    simp only [hp, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow,
      Nat.ne_of_lt j.isLt, ite_false, zero_add]
    simp [Fin.val_inj]
  have hroot : ∀ z ∈ p.roots, absVal z ≤ B := fun z hz => by
    have hz' := (mem_roots hmon.ne_zero).1 hz
    apply h
    simpa [hp, IsRoot.def, eval_finsetSum] using hz'
  have hv := coeff_eq_esymm_roots_of_card IsAlgClosed.card_roots_eq_natDegree
    (k := j) (by rw [hnat]; exact j.isLt.le)
  rw [hcoeff, hmon.leadingCoeff, hnat, one_mul] at hv
  rw [hv, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul, Multiset.esymm]
  have hsum : ∀ m : Multiset (HahnSeries ℝ κ), (∀ x ∈ m, absVal x ≤ B ^ (N - j)) →
      absVal m.sum ≤ B ^ (N - j) := by
    intro m
    induction m using Multiset.induction_on with
    | empty => intro _; simp
    | cons x m ih =>
      intro hm
      rw [Multiset.sum_cons]
      exact Valuation.map_add_le _ (hm x (Multiset.mem_cons_self x m))
        (ih fun y hy => hm y (Multiset.mem_cons_of_mem hy))
  refine hsum _ fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨hts, htc⟩ := Multiset.mem_powersetCard.1 ht
  rw [map_multiset_prod]
  calc (t.map absVal).prod ≤ B ^ Multiset.card (t.map absVal) :=
        Multiset.prod_le_pow_card _ _ fun y hy => by
          obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
          exact hroot z (Multiset.mem_of_le hts hz)
    _ = B ^ (N - j) := by rw [Multiset.card_map, htc]

/-- **Root bound from a coefficient bound.** If `|c j| ≤ B ^ (N - j)` for every `j`, then every
root of `z ^ N + ∑ j, c j * z ^ j` has absolute value at most `B`. -/
theorem absVal_le_of_monic_eq_zero {N : ℕ} (c : Fin N → HahnSeries ℝ κ) (B : ℝ≥0)
    (hc : ∀ j, absVal (c j) ≤ B ^ (N - j)) (z : HahnSeries ℝ κ)
    (hz : z ^ N + ∑ j, c j * z ^ (j : ℕ) = 0) : absVal z ≤ B := by
  by_contra hB
  rw [not_le] at hB
  have hz0 : 0 < absVal z := lt_of_le_of_lt zero_le hB
  have hlt : absVal (∑ j, c j * z ^ (j : ℕ)) < absVal (z ^ N) := by
    refine Valuation.map_sum_lt _ (by rw [map_pow]; exact pow_ne_zero _ hz0.ne') fun j _ => ?_
    rw [map_mul, map_pow, map_pow]
    calc absVal (c j) * absVal z ^ (j : ℕ) ≤ B ^ (N - j) * absVal z ^ (j : ℕ) :=
          mul_le_mul_of_nonneg_right (hc j) zero_le
      _ < absVal z ^ (N - j) * absVal z ^ (j : ℕ) :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hB zero_le (Nat.sub_ne_zero_of_lt j.isLt))
            (pow_pos hz0 _)
      _ = absVal z ^ N := by rw [← pow_add, Nat.sub_add_cancel j.isLt.le]
  have he := Valuation.map_add_eq_of_lt_left _ hlt
  rw [hz, map_zero, map_pow] at he
  exact (pow_ne_zero _ hz0.ne') he.symm

/-- **Zero roots give zero coefficients.** Over an algebraically closed `Ω`, if every root of
`z ^ N + ∑ j, c j * z ^ j` is `0`, then every `c j` is `0`. -/
theorem coeff_eq_zero_of_roots_eq_zero [IsAlgClosed (HahnSeries ℝ κ)] {N : ℕ}
    (c : Fin N → HahnSeries ℝ κ) (h : ∀ z, z ^ N + ∑ j, c j * z ^ (j : ℕ) = 0 → z = 0)
    (j : Fin N) : c j = 0 := by
  have hj := absVal_coeff_le_of_roots c 0 (fun z hz => le_of_eq (by rw [h z hz, map_zero])) j
  rwa [zero_pow (Nat.sub_ne_zero_of_lt j.isLt), nonpos_iff_eq_zero, Valuation.zero_iff] at hj

end Singularity.Charts.HenselFun
