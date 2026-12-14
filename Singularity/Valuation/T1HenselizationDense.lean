/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1DescentAssembly
import Singularity.Valuation.ExtensionComparable
import Singularity.Valuation.HenselizationClosure

/-!
# The density of a field in its henselization

This file is part of the Lean proof of Target T1 (milestone S10). It proves the hypothesis `Singularity.T1DescentAssembly.HenselizationDense` of `Singularity.Valuation.T1DescentAssembly`. This is Lemma 4.5.1 of the handbook (Volume 9), with Section 3.45, fact (b): in the setting of Target T1, each intermediate field `F` of `Ω/k` is dense in its henselization `F^h`.

## The proof

The handbook uses the completion of `F`. The completion is henselian because the valuation has rank 1, and `F^h` embeds in it. This file does not use the completion. It uses the closure of `F` in `Ω` instead. Steps 1 to 3 are in `Singularity.Valuation.HenselizationClosure`, and step 4 is in this file.

1. Let `C` be the set of the `z ∈ Ω` that are limits of elements of `F`: for each `y ≠ 0` there is `c ∈ F` with `w(z - c) < w(y)` (`Singularity.IsValuationLimit`). The set `C` is a field that contains `F` (`Singularity.valuationClosure`). This does not use the rank.
2. Let the value group of `Ω` be archimedean: for `w(e) < 1` and `y ≠ 0` there is `n` with `w(e) ^ n < w(y)`. Then `C` is henselian (`Singularity.henselianLocalRing_valuationClosure`). Let `g` be a monic polynomial over the valuation ring of `C`, and let `a₀` be a simple root of `g` modulo the maximal ideal. In `Ω` there is a root `α` of `g` with `w(α - a₀) < 1`, and `w(g'(α)) = 1`. The Newton step `x ↦ x - g(x) / g'(x)` keeps `C`, and the Taylor expansion of `g` at `x` gives `w(x' - α) ≤ w(x - α) ^ 2`. So there are `x_n ∈ C` with `w(x_n - α) ≤ w(a₀ - α) ^ (n + 1)`. The group is archimedean, so `α` is a limit of elements of `C`, and so of elements of `F`. Thus `α ∈ C`.
3. The henselization is in each henselian intermediate field (`Singularity.henselizationOver_le`). So `F^h ⊆ C`. This is the density.
4. In the setting of Target T1, the valuation subring `V` of `K` has dimension 1. Then the value group of `V` is archimedean (`Singularity.exists_valuation_pow_lt_of_ringKrullDim_eq_one`): for `b ∈ V` with `0 < w(b) < 1`, the `x ∈ V` with `w(x) ^ n < w(b)` for some `n` form a nonzero prime ideal, so they form the maximal ideal. The field `Ω` is algebraic over `K`, so a power of each value of `Ω` is a value of `K` (`Singularity.exists_pow_valuation_eq_algebraMap`). So the value group of `Ω` is also archimedean (`Singularity.exists_valuation_pow_lt_of_comap_eq`).

The handbook assumes that the valuation is not trivial on `F`. The proof here does not use this.

## Main results

* `Singularity.exists_valuation_pow_lt_of_ringKrullDim_eq_one`: a valuation ring of dimension 1 has an archimedean value group.
* `Singularity.exists_valuation_pow_lt_of_comap_eq`: the value group of `Ω` is archimedean in the setting of Target T1.
* `Singularity.T1HenselizationDense.henselizationDense_holds`: the hypothesis `HenselizationDense p r` holds.

## References

* The handbook, Volume 9, Lemma 4.5.1 and Section 3.45, fact (b).
* A. J. Engler and A. Prestel, *Valued fields*, Section 1.3 (Hensel's lemma by the Newton method).
-/

open Polynomial IntermediateField IsLocalRing

namespace Singularity

universe u

/-! ### Rank one -/

section RankOne

/-- **A valuation ring of dimension 1 has an archimedean value group.** Let `V` be a valuation subring of `K` with `dim V = 1`, let `w(a) < 1` and let `b ≠ 0`. Then there is `n` with `w(a) ^ n < w(b)`. If `w(b) < 1`, the elements `x ∈ V` with `w(x) ^ n < w(b)` for some `n` form a prime ideal that contains `b`. It is the maximal ideal, because `dim V = 1`. So it contains `a`. -/
theorem exists_valuation_pow_lt_of_ringKrullDim_eq_one {K : Type*} [Field K]
    (V : ValuationSubring K) (hV : ringKrullDim V = 1) {a b : K} (ha : V.valuation a < 1)
    (hb : b ≠ 0) : ∃ n : ℕ, V.valuation a ^ n < V.valuation b := by
  by_cases hb1 : 1 ≤ V.valuation b
  · exact ⟨1, by rw [pow_one]; exact ha.trans_le hb1⟩
  push Not at hb1
  have hb0 : 0 < V.valuation b := zero_lt_iff.2 ((V.valuation.ne_zero_iff).2 hb)
  have hv1 : ∀ x : V, V.valuation (x : K) ≤ 1 := fun x => V.valuation_le_one x
  let Q : Ideal V :=
    { carrier := {x | ∃ n : ℕ, V.valuation (x : K) ^ n < V.valuation b}
      zero_mem' := ⟨1, by
        show V.valuation (0 : K) ^ 1 < V.valuation b
        rw [map_zero, pow_one]
        exact hb0⟩
      add_mem' := by
        rintro x y ⟨m, hm⟩ ⟨n, hn⟩
        rcases le_total (V.valuation (x : K)) (V.valuation (y : K)) with hxy | hxy
        · refine ⟨n, lt_of_le_of_lt (pow_le_pow_left' ?_ n) hn⟩
          exact Valuation.map_add_le _ hxy le_rfl
        · refine ⟨m, lt_of_le_of_lt (pow_le_pow_left' ?_ m) hm⟩
          exact Valuation.map_add_le _ le_rfl hxy
      smul_mem' := by
        rintro c x ⟨n, hn⟩
        refine ⟨n, lt_of_le_of_lt (pow_le_pow_left' ?_ n) hn⟩
        show V.valuation ((c : K) * x) ≤ _
        rw [map_mul]
        exact mul_le_of_le_one_left' (hv1 c) }
  have hQ : Q.IsPrime := by
    refine Ideal.isPrime_iff.2 ⟨(Ideal.ne_top_iff_one _).2 ?_, ?_⟩
    · rintro ⟨n, hn⟩
      have h1 : V.valuation ((1 : V) : K) ^ n = 1 := by
        rw [show ((1 : V) : K) = 1 from rfl, map_one, one_pow]
      rw [h1] at hn
      exact absurd (hn.trans hb1) (lt_irrefl _)
    · rintro x y ⟨n, hn⟩
      have hxy : V.valuation ((x * y : V) : K) = V.valuation (x : K) * V.valuation (y : K) := by
        rw [show ((x * y : V) : K) = (x : K) * y from rfl, map_mul]
      rw [hxy] at hn
      rcases le_total (V.valuation (x : K)) (V.valuation (y : K)) with h | h
      · refine Or.inl ⟨2 * n, lt_of_le_of_lt ?_ hn⟩
        rw [pow_mul, pow_two]
        exact pow_le_pow_left' (mul_le_mul' le_rfl h) n
      · refine Or.inr ⟨2 * n, lt_of_le_of_lt ?_ hn⟩
        rw [pow_mul, pow_two]
        exact pow_le_pow_left' (mul_le_mul' h le_rfl) n
  have hbV : b ∈ V := (V.valuation_le_one_iff b).1 hb1.le
  have hQ0 : Q ≠ ⊥ := by
    intro h
    have hbQ : (⟨b, hbV⟩ : V) ∈ Q := ⟨2, by
      show V.valuation b ^ 2 < V.valuation b
      rw [pow_two]
      exact mul_lt_of_lt_one_right hb0 hb1⟩
    rw [h, Ideal.mem_bot] at hbQ
    exact hb (congrArg Subtype.val hbQ)
  have : Ring.KrullDimLE 1 V := Ring.krullDimLE_iff.2 (by rw [hV]; exact_mod_cast le_rfl)
  have hQm : Q = maximalIdeal V := IsLocalRing.eq_maximalIdeal (hQ.isMaximal_of_ne_bot hQ0)
  have haV : a ∈ V := (V.valuation_le_one_iff a).1 ha.le
  have haQ : (⟨a, haV⟩ : V) ∈ Q := by
    rw [hQm, ValuationSubring.valuation_lt_one_iff]
    exact ha
  exact haQ

/-- **The value group of an algebraic extension of a rank one valuation is archimedean.** Let `Ω/K` be algebraic, let `W` be a valuation subring of `Ω` and let `V = W ∩ K` have dimension 1. If `w(e) < 1` and `y ≠ 0`, then there is `n` with `w(e) ^ n < w(y)`. Powers `e ^ m` and `y ^ l` have the values of elements `a, b` of `K` (`Singularity.exists_pow_valuation_eq_algebraMap`), and `w(a) ^ n < w(b)` for some `n`. -/
theorem exists_valuation_pow_lt_of_comap_eq {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] {V : ValuationSubring K} {W : ValuationSubring Ω}
    (hW : W.comap (algebraMap K Ω) = V) (hV : ringKrullDim V = 1) {e y : Ω}
    (he : W.valuation e < 1) (hy : y ≠ 0) : ∃ n : ℕ, W.valuation e ^ n < W.valuation y := by
  have hy0 : 0 < W.valuation y := zero_lt_iff.2 ((W.valuation.ne_zero_iff).2 hy)
  by_cases he0 : e = 0
  · exact ⟨1, by rw [he0, map_zero, pow_one]; exact hy0⟩
  obtain ⟨m, hm, a, ha⟩ := exists_pow_valuation_eq_algebraMap (K := K) (w := W.valuation) he0
    (Algebra.IsAlgebraic.isAlgebraic e)
  obtain ⟨l, hl, b, hb⟩ := exists_pow_valuation_eq_algebraMap (K := K) (w := W.valuation) hy
    (Algebra.IsAlgebraic.isAlgebraic y)
  rw [map_pow] at ha hb
  have ha1 : V.valuation a < 1 := by
    rw [← map_one V.valuation, T1DescentAssembly.valuation_lt_iff_of_comap_eq hW, map_one,
      map_one, ← ha]
    exact pow_lt_one' he hm.ne'
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hb
    exact pow_ne_zero l hy0.ne' hb
  obtain ⟨n, hn⟩ := exists_valuation_pow_lt_of_ringKrullDim_eq_one V hV ha1 hb0
  rw [← map_pow, T1DescentAssembly.valuation_lt_iff_of_comap_eq hW, map_pow, map_pow, ← ha, ← hb,
    ← pow_mul] at hn
  refine ⟨m * n, lt_of_not_ge fun hle => ?_⟩
  have h1 : W.valuation e ^ (m * n) ≤ 1 := pow_le_one' he.le _
  have h2 : W.valuation y ^ l ≤ (W.valuation e ^ (m * n)) ^ l := pow_le_pow_left' hle l
  have h3 : (W.valuation e ^ (m * n)) ^ l ≤ W.valuation e ^ (m * n) := by
    have := pow_le_pow_right_of_le_one' h1 (Nat.one_le_iff_ne_zero.2 hl.ne')
    rwa [pow_one] at this
  exact absurd (h2.trans h3) (not_le.2 hn)

end RankOne

namespace T1HenselizationDense

open T1DescentAssembly

/-- **The hypothesis `HenselizationDense` holds** (Volume 9, Lemma 4.5.1 of the handbook, with Section 3.45, fact (b)). In the setting of Target T1, each intermediate field `F` of `Ω/k` is dense in its henselization. The valuation subring `V` has dimension 1, so the value group of `Ω` is archimedean (`Singularity.exists_valuation_pow_lt_of_comap_eq`). Then `Singularity.exists_valuation_sub_lt_of_mem_henselization` applies. -/
theorem henselizationDense_holds (p r : ℕ) : HenselizationDense.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS F z y hz hy
  exact exists_valuation_sub_lt_of_mem_henselization W
    (fun e y he hy => exists_valuation_pow_lt_of_comap_eq hS.comap_eq hS.data.ringKrullDim_eq he hy)
    F hz hy

end T1HenselizationDense

end Singularity
