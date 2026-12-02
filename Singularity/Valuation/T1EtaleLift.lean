/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.EtaleGenerator
import Singularity.Valuation.DenseSubfield
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# The étale lift from a dense subfield

This file is a part of the Lean proof of Target T1 (milestone S10). It proves the étale lift of Level 6 of the plan for Target T1. Let `E` be a subfield of `K` that contains `k`, and let `V` be a valuation subring of `K`. Suppose that `K/E` is finite and separable, and that `E` is dense in `K` for `V`. Then there is an étale generator of `K` over `E` for `V`, and local uniformization of `V ∩ E` gives local uniformization of `V`.

In the proof of T1, `E` is the field of Lemma 4.6.14 of the handbook. It is a finite separable extension of a rational function field over `k`, and it is dense in `K` because `K` is in the henselization of `E` and the rank is one.

## The proof

Write `v` for the valuation of `V`.

1. A primitive element `α₀` of `K/E` times a suitable `c ∈ E` is a primitive element `α` whose minimal polynomial `f` has coefficients in `V`. Then `α ∈ V`.
2. Put `η = v(f'(α))`. Separability gives `η ≠ 0`. If `v` is trivial on `E`, then `E = K` and `0` is an étale generator. Otherwise there is `d ∈ E` with `v(d) < η`, and density gives `a ∈ E` with `v(α - a) < v(d) η`.
3. Let `t_j` be the Taylor coefficients of `f` at `a`. Then `v(t_0) ≤ v(α - a)` and `v(t_1) = η`. Put `h_j = t_j d^j / (d t_1)`. Then `h_1 = 1` and `v(h_j) < 1` for `j ≠ 1`. With `Z = (α - a)/d`, the sum of the `h_j Z^j` is `0`.
4. Put `β = d / (α - a - d) = 1/(Z - 1)`. Then `v(β) = 1` and `v(β + 1) < 1`. Let `G` be the sum of the `h_j (X + 1)^j X^(n - j)`, with `n` the degree of `f`. Its coefficient of `X^n` is `H = Σ h_j`, and `v(H) = 1`. The polynomial `P = H⁻¹ G` is monic of degree `n`, has coefficients in `V`, and `P(β) = 0`.
5. `α = a + d + d/β`, so `E(β) = K` and `P` is the minimal polynomial of `β`. The derivative `G'(β)` is `β^(n-1)` plus terms of value less than `1`. So `v(P'(β)) = 1`, and `β` is an étale generator.

## Main results

* `Singularity.T1EtaleLift.exists_isEtaleGenerator`: if `K/E` is finite and separable and `E` is dense in `K` for `V`, then there is an étale generator of `K` over `E` for `V`.
* `Singularity.T1EtaleLift.hasLocalUniformization_of_denseSubfield`: under the same conditions, local uniformization of `V ∩ E` gives local uniformization of `V`.

## Comparison with the handbook

Lemma 4.6.14 of the handbook takes the generator from Hensel's lemma and checks that the center is regular with the factoriality of regular local rings and the lemma of Gauss. The proof here uses the explicit generator `β = 1/(Z - 1)`. It needs only density, and not the henselization. The density of `E` in `K` is the hypothesis `hE`. In the handbook it comes from `K ⊆ E^h` and rank one. This file does not prove that step.

## What is not proved

* The file does not prove that the field `E` of Lemma 4.6.14 is dense in `K`. This is a hypothesis.
* The file does not prove T1. Local uniformization in characteristic `p` in transcendence degree 4 or more is open. Resolution of singularities in characteristic `p` in dimension 4 or more is open. This file does not prove them.

## References

* The handbook, Volume 9, Section 4.6, Lemma 4.6.14.
* The handbook, Volume 5, Definition 1.3.2 and Theorem 1.3.4.
* H. Knaf and F.-V. Kuhlmann, Abhyankar places admit local uniformization in any characteristic, Ann. Sci. École Norm. Sup. 38 (2005).
-/

open Polynomial

namespace Singularity

namespace T1EtaleLift

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {E : IntermediateField k K} {V : ValuationSubring K}

/-- A polynomial over `E` with coefficients in `V` takes values in `V` on `V`. -/
theorem aeval_mem {p : E[X]} (hp : ∀ i, algebraMap E K (p.coeff i) ∈ V) {x : K} (hx : x ∈ V) :
    aeval x p ∈ V := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hp i) (pow_mem hx i)

/-- The derivative of a polynomial with coefficients in `V` has coefficients in `V`. -/
theorem derivative_coeff_mem {p : E[X]} (hp : ∀ i, algebraMap E K (p.coeff i) ∈ V) (i : ℕ) :
    algebraMap E K ((derivative p).coeff i) ∈ V := by
  rw [coeff_derivative, map_mul]
  refine mul_mem (hp _) ?_
  rw [map_add, map_one, map_natCast]
  exact add_mem (natCast_mem V i) (one_mem V)

/-- The Taylor coefficients at a point of `V` of a polynomial with coefficients in `V` are in `V`. -/
theorem taylor_coeff_mem {p : E[X]} (hp : ∀ i, algebraMap E K (p.coeff i) ∈ V) {a : E}
    (ha : algebraMap E K a ∈ V) (j : ℕ) : algebraMap E K ((taylor a p).coeff j) ∈ V := by
  rw [taylor_coeff, eval_eq_sum_range, map_sum]
  refine sum_mem fun i _ => ?_
  rw [hasseDeriv_coeff, map_mul, map_mul, map_pow, map_natCast]
  exact mul_mem (mul_mem (natCast_mem V _) (hp _)) (pow_mem ha _)

/-- The Taylor expansion at `a`, evaluated at `x - a`, is the value at `x`. -/
theorem aeval_taylor_sub (p : E[X]) (a : E) (x : K) :
    aeval (x - algebraMap E K a) (taylor a p) = aeval x p := by
  rw [taylor_apply, aeval_comp]
  simp

theorem derivative_taylor (p : E[X]) (a : E) :
    derivative (taylor a p) = taylor a (derivative p) := by
  rw [taylor_apply, taylor_apply, derivative_comp, derivative_X_add_C, one_mul]

/-- If `p` has coefficients in `V` and `v(x) ≤ 1`, then `v(p(x) - p(0)) ≤ v(x)`. -/
theorem valuation_aeval_sub_coeff_zero_le {p : E[X]} (hp : ∀ i, algebraMap E K (p.coeff i) ∈ V)
    {x : K} (hx : V.valuation x ≤ 1) :
    V.valuation (aeval x p - algebraMap E K (p.coeff 0)) ≤ V.valuation x := by
  rw [aeval_eq_sum_range, Finset.sum_range_succ']
  simp only [pow_zero, Algebra.smul_def, mul_one, add_sub_cancel_right]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  calc _ ≤ 1 * V.valuation x ^ (i + 1) :=
        mul_le_mul' ((V.valuation_le_one_iff _).mpr (hp _)) le_rfl
    _ ≤ V.valuation x := by
        rw [one_mul]
        exact pow_le_of_le_one zero_le hx (Nat.succ_ne_zero i)

/-- A root of a monic polynomial with coefficients in `V` is in `V`. -/
theorem mem_of_monic_of_aeval_eq_zero {p : E[X]} (hm : p.Monic)
    (hp : ∀ i, algebraMap E K (p.coeff i) ∈ V) {x : K} (hx : aeval x p = 0) : x ∈ V := by
  rw [← V.valuation_le_one_iff]
  by_contra hlt
  rw [not_le] at hlt
  have hpos : (0 : _) < V.valuation x := zero_lt_one.trans hlt
  have h1 : ∑ i ∈ Finset.range p.natDegree, algebraMap E K (p.coeff i) * x ^ i =
      -x ^ p.natDegree := by
    rw [← add_eq_zero_iff_eq_neg, ← hx, aeval_eq_sum_range, Finset.sum_range_succ,
      hm.coeff_natDegree, one_smul]
    simp only [Algebra.smul_def]
  cases h : p.natDegree with
  | zero =>
    rw [h, Finset.sum_range_zero, pow_zero] at h1
    exact one_ne_zero (neg_eq_zero.mp h1.symm)
  | succ m =>
    have hle : V.valuation (∑ i ∈ Finset.range p.natDegree,
        algebraMap E K (p.coeff i) * x ^ i) ≤ V.valuation x ^ m := by
      refine Valuation.map_sum_le _ fun i hi => ?_
      rw [map_mul, map_pow]
      calc _ ≤ 1 * V.valuation x ^ i :=
            mul_le_mul' ((V.valuation_le_one_iff _).mpr (hp i)) le_rfl
        _ ≤ _ := by
            rw [one_mul]
            rw [Finset.mem_range] at hi
            exact pow_le_pow_right₀ hlt.le (by omega)
    rw [h1, Valuation.map_neg, map_pow, h, pow_succ] at hle
    have hlt' : V.valuation x ^ m * 1 < V.valuation x ^ m * V.valuation x :=
      mul_lt_mul_of_pos_left hlt (pow_pos hpos m)
    rw [mul_one] at hlt'
    exact absurd hle (not_le.mpr hlt')

/-- **Step 1.** If `K/E` is finite and separable, then there is a primitive element `α ∈ V` of `K/E` whose minimal polynomial has coefficients in `V`. -/
theorem exists_primitive_coeff_mem [FiniteDimensional E K] [Algebra.IsSeparable E K] :
    ∃ α : K, α ∈ V ∧ IntermediateField.adjoin E {α} = ⊤ ∧
      ∀ i, algebraMap E K ((minpoly E α).coeff i) ∈ V := by
  classical
  obtain ⟨α₀, hα₀⟩ := Field.exists_primitive_element E K
  have hint₀ : IsIntegral E α₀ := Algebra.IsIntegral.isIntegral α₀
  have hmon : (minpoly E α₀).Monic := minpoly.monic hint₀
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image (Finset.range ((minpoly E α₀).natDegree + 1))
    (fun i => V.valuation (algebraMap E K ((minpoly E α₀).coeff i)))
    ⟨_, Finset.self_mem_range_succ _⟩
  have hge : 1 ≤ V.valuation (algebraMap E K ((minpoly E α₀).coeff i₀)) := by
    have := hi₀ _ (Finset.self_mem_range_succ (minpoly E α₀).natDegree)
    rwa [hmon.coeff_natDegree, map_one, map_one] at this
  have hbpos : 0 < V.valuation (algebraMap E K ((minpoly E α₀).coeff i₀)) :=
    zero_lt_one.trans_le hge
  have hb0 : (minpoly E α₀).coeff i₀ ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero] at hbpos
    exact lt_irrefl _ hbpos
  set c : E := ((minpoly E α₀).coeff i₀)⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero hb0
  have hcb : ∀ i, V.valuation (algebraMap E K (c * (minpoly E α₀).coeff i)) ≤ 1 := by
    intro i
    by_cases hi : i ≤ (minpoly E α₀).natDegree
    · rw [hc, map_mul, map_inv₀, map_mul, map_inv₀, inv_mul_eq_div, div_le_one₀ hbpos]
      exact hi₀ i (Finset.mem_range_succ_iff.mpr hi)
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hi), mul_zero, map_zero, map_zero]
      exact zero_le
  have hcle : V.valuation (algebraMap E K c) ≤ 1 := by
    have := hcb (minpoly E α₀).natDegree
    rwa [hmon.coeff_natDegree, mul_one] at this
  set α : K := algebraMap E K c * α₀ with hα
  have hαroot : aeval α (scaleRoots (minpoly E α₀) c) = 0 :=
    scaleRoots_aeval_eq_zero (minpoly.aeval E α₀)
  have hint : IsIntegral E α := Algebra.IsIntegral.isIntegral α
  have htop : IntermediateField.adjoin E {α} = ⊤ := by
    rw [eq_top_iff, ← hα₀, IntermediateField.adjoin_simple_le_iff]
    have : α₀ = algebraMap E K c⁻¹ * α := by
      rw [hα, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
    rw [this]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.mem_adjoin_simple_self E α)
  have hdeg : (minpoly E α).natDegree = (minpoly E α₀).natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, ← IntermediateField.adjoin.finrank hint₀, htop,
      hα₀]
  have hmin : scaleRoots (minpoly E α₀) c = minpoly E α :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) ((monic_scaleRoots_iff c).mpr hmon)
      (minpoly.dvd E α hαroot) (by rw [natDegree_scaleRoots, hdeg])
  have hcoeff : ∀ i, algebraMap E K ((minpoly E α).coeff i) ∈ V := by
    intro i
    rw [← hmin, coeff_scaleRoots, ← V.valuation_le_one_iff]
    rcases lt_or_ge i (minpoly E α₀).natDegree with hi | hi
    · obtain ⟨m, hm⟩ : ∃ m, (minpoly E α₀).natDegree - i = m + 1 :=
        ⟨(minpoly E α₀).natDegree - i - 1, by omega⟩
      have : (minpoly E α₀).coeff i * c ^ (m + 1) = (c * (minpoly E α₀).coeff i) * c ^ m := by
        ring
      rw [hm, this, map_mul, map_mul, map_pow]
      refine mul_le_one' (hcb i) ?_
      rw [map_pow]
      exact pow_le_one' hcle m
    · rw [Nat.sub_eq_zero_of_le hi, pow_zero, mul_one]
      rcases hi.eq_or_lt with h | h
      · rw [← h, hmon.coeff_natDegree, map_one, map_one]
      · rw [coeff_eq_zero_of_natDegree_lt h, map_zero, map_zero]
        exact zero_le
  exact ⟨α, mem_of_monic_of_aeval_eq_zero (minpoly.monic hint) hcoeff (minpoly.aeval E α),
    htop, hcoeff⟩

/-- A polynomial whose coefficients are in `V ∩ E` has coefficients in `V`. -/
theorem coeff_mem_of_mem_lifts {p : E[X]}
    (hp : p ∈ lifts (V.comap (algebraMap E K)).subtype) (i : ℕ) :
    algebraMap E K (p.coeff i) ∈ V := by
  obtain ⟨w, hw⟩ := (lifts_iff_coeff_lifts p).mp hp i
  rw [← hw]
  exact ValuationSubring.mem_comap.mp w.2

/-- **The étale lift** (Level 6 of the plan for Target T1, after Lemma 4.6.14 of the handbook). Let `E` be a subfield of `K` that contains `k`, with `K/E` finite and separable. If `E` is dense in `K` for `V`, then there is an étale generator of `K` over `E` for `V`. -/
theorem exists_isEtaleGenerator [FiniteDimensional E K] [Algebra.IsSeparable E K]
    (hE : DenseSubfield V.valuation E.toSubfield) : ∃ β : K, IsEtaleGenerator E V β := by
  classical
  by_cases htriv : ∀ c ∈ E.toSubfield, c ≠ 0 → V.valuation c = 1
  · -- If `v` is trivial on `E`, then `E = K`, and `0` is an étale generator.
    have htop := hE.eq_top_of_valuation_eq_one htriv
    refine ⟨0, zero_mem V, ?_, ?_, ?_⟩
    · rw [IntermediateField.adjoin_zero, eq_top_iff]
      intro x _
      have hx : x ∈ E.toSubfield := htop ▸ Subfield.mem_top x
      exact IntermediateField.mem_bot.mpr ⟨⟨x, hx⟩, rfl⟩
    · intro i
      rw [minpoly.zero, coeff_X]
      split_ifs
      · exact one_mem V
      · exact zero_mem V
    · rw [minpoly.zero, derivative_X, map_one, map_one]
  push Not at htriv
  obtain ⟨d₀, -, hd₀0, hd₀1⟩ := htriv
  have hsmall : ∃ e : K, e ≠ 0 ∧ V.valuation e < 1 := by
    rcases lt_or_gt_of_ne hd₀1 with h | h
    · exact ⟨d₀, hd₀0, h⟩
    · exact ⟨d₀⁻¹, inv_ne_zero hd₀0, (Valuation.one_lt_val_iff _ hd₀0).mp h⟩
  obtain ⟨e, he0, he1⟩ := hsmall
  -- Step 1.
  obtain ⟨α, hαV, hαtop, hαcoeff⟩ := exists_primitive_coeff_mem (E := E) (V := V)
  have hαint : IsIntegral E α := Algebra.IsIntegral.isIntegral α
  have hfα : aeval α (minpoly E α) = 0 := minpoly.aeval E α
  have hf'0 : aeval α (derivative (minpoly E α)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable E α).aeval_derivative_ne_zero hfα
  have hη1 : V.valuation (aeval α (derivative (minpoly E α))) ≤ 1 :=
    (V.valuation_le_one_iff _).mpr (aeval_mem (derivative_coeff_mem hαcoeff) hαV)
  have hηpos : 0 < V.valuation (aeval α (derivative (minpoly E α))) :=
    zero_lt_iff.mpr (V.valuation.ne_zero_iff.mpr hf'0)
  -- Step 2: the elements `d` and `a`.
  obtain ⟨d, hdE, -, hdv⟩ := hE.exists_valuation_sub_lt (mul_ne_zero he0 hf'0)
  obtain ⟨d, rfl⟩ : ∃ d' : E, algebraMap E K d' = d := ⟨⟨d, hdE⟩, rfl⟩
  have hd0' : algebraMap E K d ≠ 0 := by
    rw [← V.valuation.ne_zero_iff, hdv, V.valuation.ne_zero_iff]
    exact mul_ne_zero he0 hf'0
  have hd0 : d ≠ 0 := fun h => hd0' (by rw [h, map_zero])
  have hdpos : 0 < V.valuation (algebraMap E K d) :=
    zero_lt_iff.mpr (V.valuation.ne_zero_iff.mpr hd0')
  have hdη : V.valuation (algebraMap E K d) < V.valuation (aeval α (derivative (minpoly E α))) := by
    rw [hdv, map_mul]
    simpa using mul_lt_mul_of_pos_right he1 hηpos
  have hd1 : V.valuation (algebraMap E K d) ≤ 1 := hdη.le.trans hη1
  obtain ⟨a, haE, ha⟩ := hE α (algebraMap E K d * aeval α (derivative (minpoly E α)))
    (mul_ne_zero hd0' hf'0)
  obtain ⟨a, rfl⟩ : ∃ a' : E, algebraMap E K a' = a := ⟨⟨a, haE⟩, rfl⟩
  rw [map_mul] at ha
  have hαad : V.valuation (α - algebraMap E K a) < V.valuation (algebraMap E K d) :=
    ha.trans_le (mul_le_of_le_one_right' hη1)
  have hαa1 : V.valuation (α - algebraMap E K a) ≤ 1 := (hαad.trans_le hd1).le
  have haV : algebraMap E K a ∈ V := by
    have := sub_mem hαV ((V.valuation_le_one_iff _).mp hαa1)
    rwa [sub_sub_cancel] at this
  -- Step 3: the Taylor coefficients `t j` of `f` at `a`.
  have hT : ∀ j, algebraMap E K ((taylor a (minpoly E α)).coeff j) ∈ V :=
    taylor_coeff_mem hαcoeff haV
  have hTv : ∀ j, V.valuation (algebraMap E K ((taylor a (minpoly E α)).coeff j)) ≤ 1 :=
    fun j => (V.valuation_le_one_iff _).mpr (hT j)
  have hTsum : ∑ j ∈ Finset.range ((minpoly E α).natDegree + 1),
      algebraMap E K ((taylor a (minpoly E α)).coeff j) * (α - algebraMap E K a) ^ j = 0 := by
    have := aeval_taylor_sub (minpoly E α) a α
    rw [hfα, aeval_eq_sum_range, natDegree_taylor] at this
    simpa only [Algebra.smul_def] using this
  have ht0 : V.valuation (algebraMap E K ((taylor a (minpoly E α)).coeff 0)) ≤
      V.valuation (α - algebraMap E K a) := by
    have := valuation_aeval_sub_coeff_zero_le hT hαa1
    rwa [aeval_taylor_sub, hfα, zero_sub, Valuation.map_neg] at this
  have ht1 : V.valuation (algebraMap E K ((taylor a (minpoly E α)).coeff 1)) =
      V.valuation (aeval α (derivative (minpoly E α))) := by
    have hD : ∀ i, algebraMap E K ((derivative (taylor a (minpoly E α))).coeff i) ∈ V :=
      derivative_coeff_mem hT
    have := valuation_aeval_sub_coeff_zero_le hD hαa1
    rw [derivative_taylor, aeval_taylor_sub, ← derivative_taylor, coeff_derivative] at this
    simp only [Nat.cast_zero, zero_add, mul_one] at this
    refine Valuation.map_eq_of_sub_lt _ ?_
    rw [Valuation.map_sub_swap]
    exact this.trans_lt (hαad.trans hdη)
  have ht10' : algebraMap E K ((taylor a (minpoly E α)).coeff 1) ≠ 0 := by
    rw [← V.valuation.ne_zero_iff, ht1]
    exact hηpos.ne'
  have ht10 : (taylor a (minpoly E α)).coeff 1 ≠ 0 := fun h => ht10' (by rw [h, map_zero])
  -- The coefficients `h j`.
  obtain ⟨h, hh⟩ : ∃ h : ℕ → E, ∀ j, h j =
      (taylor a (minpoly E α)).coeff j * d ^ j / (d * (taylor a (minpoly E α)).coeff 1) :=
    ⟨_, fun _ => rfl⟩
  have hh1 : h 1 = 1 := by
    rw [hh, pow_one, mul_comm, div_self (mul_ne_zero hd0 ht10)]
  have hdenpos : 0 < V.valuation (algebraMap E K d) *
      V.valuation (algebraMap E K ((taylor a (minpoly E α)).coeff 1)) := by
    rw [← map_mul]
    exact zero_lt_iff.mpr (V.valuation.ne_zero_iff.mpr (mul_ne_zero hd0' ht10'))
  have hhlt : ∀ j, j ≠ 1 → V.valuation (algebraMap E K (h j)) < 1 := by
    intro j hj
    rw [hh, map_div₀, map_mul, map_mul, map_pow, map_div₀, map_mul, map_mul, map_pow,
      div_lt_one₀ hdenpos, ht1]
    rcases Nat.lt_or_ge j 1 with hj0 | hj2
    · obtain rfl : j = 0 := by omega
      rw [pow_zero, mul_one]
      exact ht0.trans_lt ha
    · have hj2 : 2 ≤ j := by omega
      calc _ ≤ 1 * V.valuation (algebraMap E K d) ^ 2 :=
            mul_le_mul' (hTv j) (pow_le_pow_right_of_le_one' hd1 hj2)
        _ = V.valuation (algebraMap E K d) * V.valuation (algebraMap E K d) := by
            rw [one_mul, sq]
        _ < _ := mul_lt_mul_of_pos_left hdη hdpos
  have hhV : ∀ j, algebraMap E K (h j) ∈ V := by
    intro j
    by_cases hj : j = 1
    · rw [hj, hh1, map_one]
      exact one_mem V
    · exact (V.valuation_le_one_iff _).mp (hhlt j hj).le
  set n := (minpoly E α).natDegree with hn
  have hn1 : 1 ∈ Finset.range (n + 1) := by
    have := minpoly.natDegree_pos hαint
    rw [Finset.mem_range]
    omega
  -- The sum of the `h j Z ^ j` is zero.
  have hZsum : ∑ j ∈ Finset.range (n + 1), algebraMap E K (h j) *
      ((α - algebraMap E K a) / algebraMap E K d) ^ j = 0 := by
    have hterm : ∀ j, algebraMap E K (h j) * ((α - algebraMap E K a) / algebraMap E K d) ^ j =
        algebraMap E K ((taylor a (minpoly E α)).coeff j) * (α - algebraMap E K a) ^ j /
          (algebraMap E K d * algebraMap E K ((taylor a (minpoly E α)).coeff 1)) := by
      intro j
      rw [hh, map_div₀, map_mul, map_mul, map_pow, div_pow]
      field_simp
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_div, hTsum, zero_div]
  -- The sum `H` of the `h j`.
  have hH : V.valuation (∑ j ∈ Finset.range (n + 1), algebraMap E K (h j)) = 1 := by
    rw [← Finset.add_sum_erase _ _ hn1, hh1, map_one]
    rw [Valuation.map_add_eq_of_lt_left _ ?_, map_one]
    rw [map_one]
    exact Valuation.map_sum_lt _ one_ne_zero fun j hj => hhlt j (Finset.ne_of_mem_erase hj)
  have hH0 : (∑ j ∈ Finset.range (n + 1), h j) ≠ 0 := by
    intro h0
    rw [← map_sum, h0, map_zero, map_zero] at hH
    exact zero_ne_one hH
  -- Step 4: the element `β`.
  have hden : V.valuation (α - algebraMap E K a - algebraMap E K d) =
      V.valuation (algebraMap E K d) := Valuation.map_sub_eq_of_lt_right _ hαad
  have hden0 : α - algebraMap E K a - algebraMap E K d ≠ 0 := by
    rw [← V.valuation.ne_zero_iff, hden]
    exact hdpos.ne'
  obtain ⟨β, hβ⟩ : ∃ β : K, β = algebraMap E K d / (α - algebraMap E K a - algebraMap E K d) :=
    ⟨_, rfl⟩
  have hβv : V.valuation β = 1 := by
    rw [hβ, map_div₀, hden, div_self hdpos.ne']
  have hβV : β ∈ V := (V.valuation_le_one_iff _).mp hβv.le
  have hβ1 : β + 1 = (α - algebraMap E K a) / algebraMap E K d * β := by
    rw [hβ, div_add_one hden0, div_mul_div_cancel₀ hd0']
    congr 1
    ring
  have hβ1v : V.valuation (β + 1) < 1 := by
    rw [hβ1, map_mul, hβv, mul_one, map_div₀, div_lt_one₀ hdpos]
    exact hαad
  have hβ1V : β + 1 ∈ V := (V.valuation_le_one_iff _).mp hβ1v.le
  -- The polynomials `S j = (X + 1) ^ j * X ^ (n - j)`.
  obtain ⟨S, hS⟩ : ∃ S : ℕ → E[X], ∀ j, S j = (X + C 1) ^ j * X ^ (n - j) := ⟨_, fun _ => rfl⟩
  have hSmon : ∀ j, (S j).Monic := fun j => by
    rw [hS]
    exact ((monic_X_add_C 1).pow j).mul (monic_X_pow _)
  have hSdeg : ∀ j ∈ Finset.range (n + 1), (S j).natDegree = n := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [hS, ((monic_X_add_C 1).pow j).natDegree_mul (monic_X_pow _),
      (monic_X_add_C 1).natDegree_pow, natDegree_X_add_C, natDegree_X_pow]
    omega
  set ι := (V.comap (algebraMap E K)).subtype with hι
  have hSlifts : ∀ j, S j ∈ lifts ι := by
    intro j
    rw [hS]
    refine mul_mem (pow_mem (add_mem (X_mem_lifts ι) ?_) j) (pow_mem (X_mem_lifts ι) _)
    rw [C_1]
    exact one_mem _
  have hSaeval : ∀ j, aeval β (S j) = (β + 1) ^ j * β ^ (n - j) := by
    intro j
    rw [hS]
    simp
  -- The polynomial `P`.
  obtain ⟨P, hP⟩ : ∃ P : E[X], P = C (∑ j ∈ Finset.range (n + 1), h j)⁻¹ *
      ∑ j ∈ Finset.range (n + 1), C (h j) * S j := ⟨_, rfl⟩
  have hPdeg_le : P.natDegree ≤ n := by
    rw [hP]
    refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun j hj => ?_)
    exact (natDegree_C_mul_le _ _).trans (hSdeg j hj).le
  have hPcoeff_n : P.coeff n = 1 := by
    rw [hP, coeff_C_mul, finsetSum_coeff]
    have : ∀ j ∈ Finset.range (n + 1), (C (h j) * S j).coeff n = h j := by
      intro j hj
      rw [coeff_C_mul, ← hSdeg j hj, (hSmon j).coeff_natDegree, mul_one]
    rw [Finset.sum_congr rfl this, inv_mul_cancel₀ hH0]
  have hPmon : P.Monic := monic_of_natDegree_le_of_coeff_eq_one n hPdeg_le hPcoeff_n
  have hPdeg : P.natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero hPdeg_le (by rw [hPcoeff_n]; exact one_ne_zero)
  have hHinvV : algebraMap E K (∑ j ∈ Finset.range (n + 1), h j)⁻¹ ∈ V := by
    rw [← V.valuation_le_one_iff, map_inv₀, map_inv₀, map_sum, hH, inv_one]
  have hPlifts : P ∈ lifts ι := by
    rw [hP]
    refine mul_mem (C_mem_lifts ι ⟨_, ValuationSubring.mem_comap.mpr hHinvV⟩) ?_
    exact sum_mem fun j _ =>
      mul_mem (C_mem_lifts ι ⟨_, ValuationSubring.mem_comap.mpr (hhV j)⟩) (hSlifts j)
  have hPcoeff : ∀ i, algebraMap E K (P.coeff i) ∈ V := coeff_mem_of_mem_lifts hPlifts
  have hPβ : aeval β P = 0 := by
    rw [hP, map_mul, aeval_C, map_sum]
    have : ∀ j ∈ Finset.range (n + 1), aeval β (C (h j) * S j) =
        β ^ n * (algebraMap E K (h j) * ((α - algebraMap E K a) / algebraMap E K d) ^ j) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [map_mul, aeval_C, hSaeval, hβ1, mul_pow]
      have : β ^ n = β ^ j * β ^ (n - j) := by rw [← pow_add]; congr 1; omega
      rw [this]
      ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hZsum, mul_zero, mul_zero]
  -- Step 5: `E(β) = K`, and `P` is the minimal polynomial of `β`.
  have hβtop : IntermediateField.adjoin E {β} = ⊤ := by
    rw [eq_top_iff, ← hαtop, IntermediateField.adjoin_simple_le_iff]
    have hβ0 : β ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hβv
      exact zero_ne_one hβv
    have : α = algebraMap E K a + algebraMap E K d + algebraMap E K d / β := by
      rw [hβ, div_div_eq_mul_div, mul_div_cancel_left₀ _ hd0']
      ring
    rw [this]
    exact add_mem (add_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.algebraMap_mem _ _)) (div_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.mem_adjoin_simple_self E β))
  have hβint : IsIntegral E β := Algebra.IsIntegral.isIntegral β
  have hminβ : P = minpoly E β := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hβint) hPmon
      (minpoly.dvd E β hPβ) ?_
    rw [hPdeg, hn, ← IntermediateField.adjoin.finrank hβint,
      ← IntermediateField.adjoin.finrank hαint, hβtop, hαtop]
  -- The derivative.
  have hSD : ∀ j, aeval β (derivative (S j)) ∈ V := fun j =>
    aeval_mem (derivative_coeff_mem (coeff_mem_of_mem_lifts (hSlifts j))) hβV
  have hSD1 : V.valuation (aeval β (derivative (S 1))) = 1 := by
    rw [hS, pow_one, derivative_mul, derivative_X_add_C, one_mul, map_add, map_mul]
    have hX : V.valuation (aeval β ((X : E[X]) ^ (n - 1))) = 1 := by
      rw [map_pow, aeval_X, map_pow, hβv, one_pow]
    rw [Valuation.map_add_eq_of_lt_left _ ?_, hX]
    rw [hX, map_mul]
    have hw : aeval β (derivative ((X : E[X]) ^ (n - 1))) ∈ V := by
      refine aeval_mem (derivative_coeff_mem fun i => ?_) hβV
      rw [coeff_X_pow]
      split_ifs
      · rw [map_one]; exact one_mem V
      · rw [map_zero]; exact zero_mem V
    calc _ ≤ V.valuation (aeval β (X + C 1 : E[X])) * 1 :=
          mul_le_mul' le_rfl ((V.valuation_le_one_iff _).mpr hw)
      _ < 1 := by
          rw [mul_one]
          simpa using hβ1v
  have hDsum : V.valuation (∑ j ∈ Finset.range (n + 1),
      algebraMap E K (h j) * aeval β (derivative (S j))) = 1 := by
    rw [← Finset.add_sum_erase _ _ hn1, hh1, map_one, one_mul,
      Valuation.map_add_eq_of_lt_left _ ?_, hSD1]
    rw [hSD1]
    refine Valuation.map_sum_lt _ one_ne_zero fun j hj => ?_
    rw [map_mul]
    calc _ ≤ V.valuation (algebraMap E K (h j)) * 1 :=
          mul_le_mul' le_rfl ((V.valuation_le_one_iff _).mpr (hSD j))
      _ < 1 := by
          rw [mul_one]
          exact hhlt j (Finset.ne_of_mem_erase hj)
  have hPD : V.valuation (aeval β (derivative P)) = 1 := by
    rw [hP, derivative_C_mul, derivative_sum, map_mul, aeval_C, map_sum, map_mul]
    simp only [derivative_C_mul, map_mul, aeval_C]
    rw [hDsum, mul_one, map_inv₀, map_inv₀, map_sum, hH, inv_one]
  refine ⟨β, hβV, hβtop, fun i => ?_, ?_⟩
  · rw [← hminβ]
    exact hPcoeff i
  · rw [← hminβ]
    exact hPD

/-- **Local uniformization along the étale lift** (Level 6 of the plan for Target T1). Let `E` be a subfield of `K` that contains `k`, with `K/E` finite and separable, and let `E` be dense in `K` for `V`. If `V ∩ E` has local uniformization as a valuation of `E/k`, then `V` has local uniformization as a valuation of `K/k`. -/
theorem hasLocalUniformization_of_denseSubfield [FiniteDimensional E K]
    [Algebra.IsSeparable E K] (hE : DenseSubfield V.valuation E.toSubfield)
    (h : HasLocalUniformization k (V.comap (algebraMap E K))) : HasLocalUniformization k V := by
  obtain ⟨β, hβ⟩ := exists_isEtaleGenerator hE
  exact hasLocalUniformization_of_etaleGenerator hβ h

end T1EtaleLift

end Singularity
