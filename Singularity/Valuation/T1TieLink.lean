/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.TranscendentalDistance
import Singularity.Valuation.T1TieTheorem

/-!
# The link between Lemmas A3.1 and A3.2 and the tie theorem

This file is part of the Lean proof of Target T1 (milestone S10). It connects Level 1 of the plan (`Singularity/Valuation/TranscendentalDistance.lean`, Lemmas A3.1 and A3.2) with Level 2a (`Singularity/Valuation/T1TieTheorem.lean`, the tie theorem). It proves from the hypothesis `IsTranscendentalPseudoLimit W c t` two of the hypotheses of `Singularity.tie_value_mem_pGroup`: that each tied index is a power of `p`, and that there are approximants of `t` that are as close as necessary.

Let `K ⊆ F` be fields, let `W` be a valuation subring of `F`, and let `t ∈ F` be a limit of a pseudo Cauchy sequence `c` in `K` of transcendental type. Let `f ∈ K[X]`, and put `β_j = w(f_j(t))` with `f_j` the `j`-th Hasse derivative. The tie theorem works over `F` with the polynomial `f` mapped to `F[X]`. Let `Λ ∈ F` have the value `w(Λ) = λ`, the distance of `t` from `K`. In multiplicative notation, `w(Λ)` is the greatest lower bound of the values `w(t - a)` with `a ∈ K`. This is the hypothesis `IsGLB`. Step 1 of the tie theorem (the tame base change) makes `λ` an element of the value group, so that `Λ` exists. Let `m ∈ F` have the value `w(m) = μ`, the distance of `f(t)` from `K`, so that `β_j * w(Λ) ^ j ≤ w(m)` for each `j`.

## Main results

* `Singularity.exists_one_lt_pow_lt`: in a densely ordered group with zero, for each `x > 1` and each `n` there is `y > 1` with `y ^ n < x`.
* `Singularity.valuation_tieCoeff_map`: the value of the tie coefficient of `f` mapped to `F[X]` is `β_j * w(Λ) ^ j * w(m)⁻¹`.
* `Singularity.valuation_eval_sub_aeval_le_taylorMax`: the Taylor bound `w(g(a) - g(t)) ≤ taylorMax W t g (w(t - a))`.
* `Singularity.IsTranscendentalPseudoLimit.exists_eq_pow_of_isMax`: Lemma A3.2 in multiplicative form, with a lower bound `L ≠ 0` of the values `w(t - a)` in place of the distance.
* `Singularity.IsTranscendentalPseudoLimit.tie_index_eq_pow`: the hypothesis `hpow` of the tie theorem. Each index `j` where the tie coefficient has value `1` is a power of `p`.
* `Singularity.IsTranscendentalPseudoLimit.exists_close`: one constant `δ < 1` that bounds the relative change of all the Hasse derivatives near the endpoint.
* `Singularity.IsTranscendentalPseudoLimit.exists_approx`: the hypothesis `happrox` of the tie theorem, with the approximants `c n`.
* `Singularity.IsTranscendentalPseudoLimit.tie_value_mem_pGroup`: the tie theorem `β_J ∈ pΓ` from `IsTranscendentalPseudoLimit` and the remaining hypotheses.

## The proof

The tied indices. Let `L = w(Λ)` and let `k` be an index with `β_k L ^ k = w(m)`, so that `β_i L ^ i ≤ β_k L ^ k` for each `i`. If `k` is not a power of `p`, then there is `i = p ^ e < k` with `p ∤ C(k, i)`, and the step of Lemma A3.2 with the theorem of Lucas gives `a₀ ∈ K` with `β_k w(t - a₀) ^ (k - i) < β_i`. Since `L ≤ w(t - a₀)`, this gives `β_k L ^ k < β_i L ^ i`, a contradiction.

The closeness. For each `j` with `f_j` not constant, the distance of `f_j(t)` from `K` is not attained (Lemma A3.1). Since `0 ∈ K`, some `a` has `taylorMax W t f_j (w(t - a)) < β_j`. The values `w(t - c n)` decrease and are cofinal, so one index `N` serves all `j`. The Taylor bound gives `w(f_j(a) - f_j(t)) ≤ taylorMax W t f_j (w(t - a))` for each `a ∈ K`. A finite family of values below `1` has a common bound `δ < 1`. If `f_j` is constant, then `f_j(a) = f_j(t)`.

The approximants. Put `ε = max δ η₀ < 1`. The values `w(t - c n) * L⁻¹` are larger than `1` and come as near to `1` as necessary, so the value group is densely ordered near `1`. Repeated halving gives `y > 1` with `y ^ d < ε⁻¹`. Some `c n` with `n ≥ N` has `w(t - c n) < L y`, so `ε * max 1 (w((t - c n) / Λ)) ^ d ≤ ε y ^ d < 1`. This is the uniform error bound of A9.10, Step 3 (R3 of the audit). The root bound of `Singularity/Valuation/T1TieUniformGain.lean` is not necessary here: the transcendental type gives the closeness directly.

## What is not proved

* The hypothesis `1 ∈ M` (the tie coefficient of index `1` has value `1`) is not proved. It is a hypothesis of the tie theorem itself (Theorem A3.11 of the transcript): the theorem is about an endpoint tie that contains the linear term.
* The approximation type is a hypothesis (Lemma A2 of the proof of T1).
* Step 1 of the tie theorem, the tame base change that makes `λ` an element of the value group, is not proved. The element `Λ` with the value `λ` is given.
* Steps 5 and 6 are the hypothesis `TieObstruction` of `Singularity/Valuation/T1TieTheorem.lean`.
* The residue section `ι`, the algebraically closed residue field and the henselian valuation ring are hypotheses.
* Target T1 is not proved. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Chapter 4, Section 4.4, Theorem 4.4.2.
* The proof of T1, Lemmas A3.1 and A3.2, Theorem A3.11 and A9.10, Steps 2 to 4.
-/

open Finset Polynomial

namespace Singularity

section Dense

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **Halving.** Assume that each `x > 1` has some `y` with `1 < y < x`. Then each `x > 1` has some `y > 1` with `y * y < x`. -/
theorem exists_one_lt_mul_self_lt (hdense : ∀ x : Γ₀, 1 < x → ∃ y, 1 < y ∧ y < x) {x : Γ₀}
    (hx : 1 < x) : ∃ y, 1 < y ∧ y * y < x := by
  obtain ⟨y, hy1, hyx⟩ := hdense x hx
  have hy0 : 0 < y := lt_trans zero_lt_one hy1
  have hxy : 1 < x * y⁻¹ := by
    rw [lt_mul_inv_iff₀ hy0, one_mul]
    exact hyx
  obtain ⟨z, hz1, hz⟩ := hdense (min y (x * y⁻¹)) (lt_min hy1 hxy)
  have hz0 : 0 < z := lt_trans zero_lt_one hz1
  refine ⟨z, hz1, ?_⟩
  calc z * z < z * (x * y⁻¹) := mul_lt_mul_of_pos_left (lt_of_lt_of_le hz (min_le_right _ _)) hz0
    _ ≤ y * (x * y⁻¹) := mul_le_mul' (lt_of_lt_of_le hz (min_le_left _ _)).le le_rfl
    _ = x := by rw [mul_comm x, ← mul_assoc, mul_inv_cancel₀ hy0.ne', one_mul]

/-- Under the hypothesis of `exists_one_lt_mul_self_lt`, each `x > 1` has some `y > 1` with `y ^ (2 ^ n) < x`. -/
theorem exists_one_lt_pow_two_pow_lt (hdense : ∀ x : Γ₀, 1 < x → ∃ y, 1 < y ∧ y < x) (n : ℕ) :
    ∀ {x : Γ₀}, 1 < x → ∃ y, 1 < y ∧ y ^ (2 ^ n) < x := by
  induction n with
  | zero =>
    intro x hx
    obtain ⟨y, hy1, hy⟩ := hdense x hx
    exact ⟨y, hy1, by rw [pow_zero, pow_one]; exact hy⟩
  | succ n ih =>
    intro x hx
    obtain ⟨z, hz1, hz⟩ := exists_one_lt_mul_self_lt hdense hx
    obtain ⟨y, hy1, hy⟩ := ih hz1
    have hz0 : 0 < z := lt_trans zero_lt_one hz1
    refine ⟨y, hy1, ?_⟩
    rw [pow_succ, pow_mul, sq]
    calc y ^ (2 ^ n) * y ^ (2 ^ n) ≤ y ^ (2 ^ n) * z := mul_le_mul' le_rfl hy.le
      _ < z * z := mul_lt_mul_of_pos_right hy hz0
      _ < x := hz

/-- **Roots near `1`.** Assume that each `x > 1` has some `y` with `1 < y < x`. Then for each `x > 1` and each `n` there is `y > 1` with `y ^ n < x`. -/
theorem exists_one_lt_pow_lt (hdense : ∀ x : Γ₀, 1 < x → ∃ y, 1 < y ∧ y < x) (n : ℕ) {x : Γ₀}
    (hx : 1 < x) : ∃ y, 1 < y ∧ y ^ n < x := by
  obtain ⟨y, hy1, hy⟩ := exists_one_lt_pow_two_pow_lt hdense n hx
  exact ⟨y, hy1, lt_of_le_of_lt (pow_le_pow_right₀ hy1.le n.lt_two_pow_self.le) hy⟩

end Dense

section Link

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {W : ValuationSubring F} {t : F}

/-- The Hasse derivatives of `f ∈ K[X]` mapped to `F[X]`: `(D^[j] f)(x) = aeval x (D^[j] f)`. -/
theorem eval_hasseDeriv_map_algebraMap (f : K[X]) (j : ℕ) (x : F) :
    (hasseDeriv j (f.map (algebraMap K F))).eval x = aeval x (hasseDeriv j f) := by
  rw [hasseDeriv_map, eval_map_algebraMap]

/-- **The value of a tie coefficient.** For `f ∈ K[X]` mapped to `F[X]`, the tie coefficient of index `j` has the value `β_j * w(Λ) ^ j * w(m)⁻¹`. -/
theorem valuation_tieCoeff_map (f : K[X]) (Λ m : F) (j : ℕ) :
    W.valuation (tieCoeff (f.map (algebraMap K F)) Λ m t j) =
      W.valuation (aeval t (hasseDeriv j f)) * W.valuation Λ ^ j * (W.valuation m)⁻¹ := by
  rw [tieCoeff, eval_hasseDeriv_map_algebraMap, map_mul, map_mul, map_pow, map_inv₀]
  exact (mul_rotate _ _ _).symm

/-- The tie coefficient of index `j` has value at most `1` if and only if `β_j * w(Λ) ^ j ≤ w(m)`. -/
theorem valuation_tieCoeff_map_le_one_iff (f : K[X]) (Λ : F) {m : F} (hm : m ≠ 0) (j : ℕ) :
    W.valuation (tieCoeff (f.map (algebraMap K F)) Λ m t j) ≤ 1 ↔
      W.valuation (aeval t (hasseDeriv j f)) * W.valuation Λ ^ j ≤ W.valuation m := by
  rw [valuation_tieCoeff_map, mul_inv_le_iff₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hm)),
    one_mul]

/-- The tie coefficient of index `j` has value `1` if and only if `β_j * w(Λ) ^ j = w(m)`. -/
theorem valuation_tieCoeff_map_eq_one_iff (f : K[X]) (Λ : F) {m : F} (hm : m ≠ 0) (j : ℕ) :
    W.valuation (tieCoeff (f.map (algebraMap K F)) Λ m t j) = 1 ↔
      W.valuation (aeval t (hasseDeriv j f)) * W.valuation Λ ^ j = W.valuation m := by
  rw [valuation_tieCoeff_map, mul_inv_eq_one₀ ((Valuation.ne_zero_iff _).mpr hm)]

/-- **The Taylor bound.** For `g ∈ K[X]` and `a ∈ K`, `w(g(a) - g(t)) ≤ taylorMax W t g (w(t - a))`. -/
theorem valuation_eval_sub_aeval_le_taylorMax (g : K[X]) (a : K) :
    W.valuation (algebraMap K F (g.eval a) - aeval t g) ≤
      taylorMax W t g (W.valuation (t - algebraMap K F a)) := by
  have h := eval_sub_eval_eq_sum_hasseDeriv (g.map (algebraMap K F))
    (natDegree_map (algebraMap K F)).le t (algebraMap K F a)
  rw [eval_map_algebraMap, eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval] at h
  rw [h]
  refine W.valuation.map_sum_le fun j hj => ?_
  rw [map_mul, map_pow, eval_hasseDeriv_map_algebraMap, Valuation.map_sub_swap _ (algebraMap K F a) t]
  exact le_taylorMax g _ hj

namespace IsTranscendentalPseudoLimit

variable {c : ℕ → K} (h : IsTranscendentalPseudoLimit W c t)
include h

/-- **Lemma A3.2 of the proof of T1 in multiplicative form.** Let `K` have characteristic `p`, and let `L ≠ 0` be a lower bound of the values `w(t - a)` with `a ∈ K`. Let `k ≥ 1` with `f_k ≠ 0`, and assume that `β_i * L ^ i ≤ β_k * L ^ k` for each `1 ≤ i < k`. Then `k` is a power of `p`. With `L` the distance of `t` from `K`, this is the statement `M(f) ⊆ {1, p, p^2, ...}`. -/
theorem exists_eq_pow_of_isMax {p : ℕ} [CharP K p] (hp : p.Prime) (f : K[X]) {L : W.ValueGroup}
    (hL0 : L ≠ 0) (hL : ∀ a : K, L ≤ W.valuation (t - algebraMap K F a)) {k : ℕ} (hk1 : 1 ≤ k)
    (hkf : hasseDeriv k f ≠ 0)
    (hmax : ∀ i, 1 ≤ i → i < k →
      W.valuation (aeval t (hasseDeriv i f)) * L ^ i ≤ W.valuation (aeval t (hasseDeriv k f)) * L ^ k) :
    ∃ e, k = p ^ e := by
  by_contra hpow
  obtain ⟨e, he, hd⟩ := exists_pow_lt_not_dvd_choose hp hk1 hpow
  obtain ⟨a₀, ha₀⟩ := h.exists_valuation_hasseDeriv_mul_pow_lt hp f he hd hkf
  have h1 : W.valuation (aeval t (hasseDeriv k f)) * L ^ (k - p ^ e) <
      W.valuation (aeval t (hasseDeriv (p ^ e) f)) :=
    lt_of_le_of_lt (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (hL a₀) _)) ha₀
  have h2 : W.valuation (aeval t (hasseDeriv k f)) * L ^ k <
      W.valuation (aeval t (hasseDeriv (p ^ e) f)) * L ^ (p ^ e) := by
    calc W.valuation (aeval t (hasseDeriv k f)) * L ^ k
        = W.valuation (aeval t (hasseDeriv k f)) * L ^ (k - p ^ e) * L ^ (p ^ e) := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel he.le]
      _ < W.valuation (aeval t (hasseDeriv (p ^ e) f)) * L ^ (p ^ e) :=
          mul_lt_mul_of_pos_right h1 (zero_lt_iff.mpr (pow_ne_zero _ hL0))
  exact not_le.mpr h2 (hmax _ (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero e hp.ne_zero)) he)

/-- **The tied indices are powers of `p`.** This is the hypothesis `hpow` of `Singularity.tie_value_mem_pGroup`. Let `K` have characteristic `p`, let `Λ, m ≠ 0`, let `w(Λ)` be a lower bound of the values `w(t - a)` with `a ∈ K`, and let the tie coefficients of `f` have value at most `1` for `1 ≤ j ≤ d`. Then each `j` where the value is `1` is a power of `p`. -/
theorem tie_index_eq_pow {p : ℕ} [CharP K p] (hp : p.Prime) (f : K[X]) {d : ℕ} {Λ m : F}
    (hΛ : Λ ≠ 0) (hm : m ≠ 0) (hL : ∀ a : K, W.valuation Λ ≤ W.valuation (t - algebraMap K F a))
    (hdom : ∀ j ∈ Icc 1 d, W.valuation (tieCoeff (f.map (algebraMap K F)) Λ m t j) ≤ 1) :
    ∀ j ∈ Icc 1 d, W.valuation (tieCoeff (f.map (algebraMap K F)) Λ m t j) = 1 → ∃ i, j = p ^ i := by
  intro j hj hj1
  rw [valuation_tieCoeff_map_eq_one_iff f Λ hm] at hj1
  have hβ : W.valuation (aeval t (hasseDeriv j f)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hj1
    exact (W.valuation.ne_zero_iff.mpr hm) hj1.symm
  have hjf : hasseDeriv j f ≠ 0 := fun h0 => hβ (by rw [h0, map_zero, map_zero])
  refine h.exists_eq_pow_of_isMax hp f (W.valuation.ne_zero_iff.mpr hΛ) hL (mem_Icc.mp hj).1 hjf
    fun i hi1 hij => ?_
  rw [hj1]
  exact (valuation_tieCoeff_map_le_one_iff f Λ hm i).mp
    (hdom i (mem_Icc.mpr ⟨hi1, by have := (mem_Icc.mp hj).2; omega⟩))

/-- **The uniform closeness near the endpoint.** There are `N` and one `δ < 1` such that for each `a ∈ K` with `w(t - a) ≤ w(t - c N)` and each `1 ≤ j ≤ d`, `w(f_j(a) - f_j(t)) ≤ δ * w(f_j(t))`. In additive notation, the change of each Hasse derivative near the endpoint is larger than its value by a fixed gap. -/
theorem exists_close (f : K[X]) (d : ℕ) :
    ∃ N, ∃ δ : W.ValueGroup, δ < 1 ∧ ∀ a : K,
      W.valuation (t - algebraMap K F a) ≤ W.valuation (t - algebraMap K F (c N)) →
      ∀ j ∈ Icc 1 d, W.valuation (algebraMap K F ((hasseDeriv j f).eval a) - aeval t (hasseDeriv j f)) ≤
        δ * W.valuation (aeval t (hasseDeriv j f)) := by
  classical
  set s := (Icc 1 d).filter fun j => 0 < (hasseDeriv j f).natDegree with hs
  have hev : ∀ᶠ n in Filter.atTop, ∀ j ∈ s,
      taylorMax W t (hasseDeriv j f) (W.valuation (t - algebraMap K F (c n))) <
        W.valuation (aeval t (hasseDeriv j f)) := by
    rw [Filter.eventually_all_finset]
    intro j hj
    obtain ⟨a, ha⟩ := h.exists_taylorMax_lt (hasseDeriv j f) (mem_filter.mp hj).2 0
    rw [map_zero, sub_zero] at ha
    obtain ⟨m, hm⟩ := h.exists_lt_valuation_sub a
    exact Filter.eventually_atTop.mpr ⟨m, fun n hn =>
      lt_of_le_of_lt (taylorMax_mono _ ((h.strictAnti.antitone hn).trans hm.le)) ha⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have hN' := hN N le_rfl
  have hβ : ∀ j ∈ s, 0 < W.valuation (aeval t (hasseDeriv j f)) :=
    fun j hj => lt_of_le_of_lt zero_le (hN' j hj)
  obtain ⟨δ, hδ, hδle⟩ := exists_lt_one_forall_le s
    (fun j => taylorMax W t (hasseDeriv j f) (W.valuation (t - algebraMap K F (c N))) *
      (W.valuation (aeval t (hasseDeriv j f)))⁻¹)
    (fun j hj => by
      rw [mul_inv_lt_iff₀ (hβ j hj), one_mul]
      exact hN' j hj)
  refine ⟨N, δ, hδ, fun a ha j hj => ?_⟩
  refine (valuation_eval_sub_aeval_le_taylorMax _ a).trans ((taylorMax_mono _ ha).trans ?_)
  by_cases hjs : j ∈ s
  · exact (mul_inv_le_iff₀ (hβ j hjs)).mp (hδle j hjs)
  · have h0 : (hasseDeriv j f).natDegree = 0 := by
      rw [hs, mem_filter, not_and, not_lt] at hjs
      exact Nat.le_zero.mp (hjs hj)
    rw [taylorMax, h0, Icc_eq_empty (show ¬ (1 : ℕ) ≤ 0 by omega), sup_empty]
    exact bot_le

/-- **The values near `1` are dense.** Let `Λ ≠ 0` and let `w(Λ)` be the greatest lower bound of the values `w(t - a)` with `a ∈ K`. Then each value `x > 1` has some value `y` with `1 < y < x`. -/
theorem dense_of_isGLB {Λ : F} (hΛ : Λ ≠ 0)
    (hglb : IsGLB (Set.range fun a : K => W.valuation (t - algebraMap K F a)) (W.valuation Λ)) :
    ∀ x : W.ValueGroup, 1 < x → ∃ y, 1 < y ∧ y < x := by
  intro x hx
  have hL0 : 0 < W.valuation Λ := zero_lt_iff.mpr (W.valuation.ne_zero_iff.mpr hΛ)
  have hLx : W.valuation Λ < W.valuation Λ * x := by
    calc W.valuation Λ = W.valuation Λ * 1 := (mul_one _).symm
      _ < W.valuation Λ * x := mul_lt_mul_of_pos_left hx hL0
  obtain ⟨_, ⟨a, rfl⟩, -, ha⟩ := hglb.exists_between hLx
  obtain ⟨n, hn⟩ := h.exists_lt_valuation_sub a
  refine ⟨W.valuation (t - algebraMap K F (c n)) * (W.valuation Λ)⁻¹, ?_, ?_⟩
  · rw [lt_mul_inv_iff₀ hL0, one_mul]
    exact lt_of_le_of_lt (hglb.1 (Set.mem_range_self (c (n + 1)))) (h.strictAnti (Nat.lt_succ_self n))
  · rw [mul_inv_lt_iff₀ hL0, mul_comm]
    exact hn.trans ha

/-- **The close approximants.** This is the hypothesis `happrox` of `Singularity.tie_value_mem_pGroup`, with the approximants `c n`. Let `Λ ≠ 0` and let `w(Λ)` be the greatest lower bound of the values `w(t - a)` with `a ∈ K`. Then for each `η₀ < 1` there are `n` and `δ` such that `c n` is close to `t` with the constant `δ` for the Hasse derivatives of `f` of index `1 ≤ j ≤ d`, and `max δ η₀ * max 1 (w z) ^ d < 1` for `z = (t - c n) / Λ`. -/
theorem exists_approx (f : K[X]) (d : ℕ) {Λ : F} (hΛ : Λ ≠ 0)
    (hglb : IsGLB (Set.range fun a : K => W.valuation (t - algebraMap K F a)) (W.valuation Λ))
    {η₀ : W.ValueGroup} (hη₀ : η₀ < 1) :
    ∃ n, ∃ δ : W.ValueGroup, (∀ j ∈ Icc 1 d,
      W.valuation ((hasseDeriv j (f.map (algebraMap K F))).eval (algebraMap K F (c n)) -
          (hasseDeriv j (f.map (algebraMap K F))).eval t) ≤
        δ * W.valuation ((hasseDeriv j (f.map (algebraMap K F))).eval t)) ∧
      max δ η₀ * max 1 (W.valuation ((t - algebraMap K F (c n)) * Λ⁻¹)) ^ d < 1 := by
  obtain ⟨N, δ, hδ, hclose⟩ := h.exists_close f d
  have hL0 : 0 < W.valuation Λ := zero_lt_iff.mpr (W.valuation.ne_zero_iff.mpr hΛ)
  obtain ⟨n, hnN, hn⟩ : ∃ n, N ≤ n ∧ max δ η₀ *
      max 1 (W.valuation (t - algebraMap K F (c n)) * (W.valuation Λ)⁻¹) ^ d < 1 := by
    by_cases hε0 : max δ η₀ = 0
    · exact ⟨N, le_rfl, by rw [hε0, zero_mul]; exact zero_lt_one⟩
    have hε : 0 < max δ η₀ := zero_lt_iff.mpr hε0
    have hεinv : 1 < (max δ η₀)⁻¹ := (one_lt_inv₀ hε).mpr (max_lt hδ hη₀)
    obtain ⟨y, hy1, hyd⟩ := exists_one_lt_pow_lt (h.dense_of_isGLB hΛ hglb) d hεinv
    have hLy : W.valuation Λ < W.valuation Λ * y := by
      calc W.valuation Λ = W.valuation Λ * 1 := (mul_one _).symm
        _ < W.valuation Λ * y := mul_lt_mul_of_pos_left hy1 hL0
    obtain ⟨_, ⟨a, rfl⟩, -, ha⟩ := hglb.exists_between hLy
    obtain ⟨m, hm⟩ := h.exists_lt_valuation_sub a
    refine ⟨max m N, le_max_right _ _, ?_⟩
    have hz : W.valuation (t - algebraMap K F (c (max m N))) * (W.valuation Λ)⁻¹ ≤ y := by
      rw [mul_inv_le_iff₀ hL0, mul_comm]
      exact ((h.strictAnti.antitone (le_max_left m N)).trans hm.le).trans ha.le
    calc max δ η₀ * max 1 (W.valuation (t - algebraMap K F (c (max m N))) *
          (W.valuation Λ)⁻¹) ^ d
        ≤ max δ η₀ * y ^ d := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (max_le hy1.le hz) d)
      _ < max δ η₀ * (max δ η₀)⁻¹ := mul_lt_mul_of_pos_left hyd hε
      _ = 1 := mul_inv_cancel₀ hε0
  refine ⟨n, δ, fun j hj => ?_, ?_⟩
  · rw [eval_hasseDeriv_map_algebraMap, eval_hasseDeriv_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval]
    exact hclose (c n) (h.strictAnti.antitone hnN) j hj
  · rw [map_mul, map_inv₀]
    exact hn

/-- **The tie theorem from the approximation type** (Theorem A3.11 of the proof of T1, Theorem 4.4.2 of Volume 9 of the handbook). Let `K` and the residue field `k` have characteristic `p`, let `k` be algebraically closed, let `W` be henselian, and let `ι : k →+* F` be a section of the residue map. Let `t` be a limit of the pseudo Cauchy sequence `c` of transcendental type, and let `f ∈ K[X]`. Let `Λ ≠ 0` have the value `λ`: `w(Λ)` is the greatest lower bound of the values `w(t - a)` with `a ∈ K` (Step 1, the tame base change, makes this possible). Let `m` have the value `μ`: `β_j * w(Λ) ^ j ≤ w(m)` for each `1 ≤ j ≤ deg f`, with equality for `j = 1` and for some `J` with `1 < J ≤ deg f`. Let `TieObstruction` (Steps 5 and 6) hold for a set `S` that contains the elements `c n`. Then `β_J = w(f_J(t))` is a `p`-th power of a value of `F`. In additive notation, `β_J ∈ pΓ`. -/
theorem tie_value_mem_pGroup {k : Type*} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime]
    [CharP K p] [CharP k p] [HenselianLocalRing W] (f : K[X]) {Λ m : F} (hΛ : Λ ≠ 0)
    (hglb : IsGLB (Set.range fun a : K => W.valuation (t - algebraMap K F a)) (W.valuation Λ))
    (hμ : ∀ j ∈ Icc 1 f.natDegree,
      W.valuation (aeval t (hasseDeriv j f)) * W.valuation Λ ^ j ≤ W.valuation m)
    (h1 : W.valuation (aeval t (hasseDeriv 1 f)) * W.valuation Λ = W.valuation m) {J : ℕ}
    (hJ1 : 1 < J) (hJd : J ≤ f.natDegree)
    (hJ : W.valuation (aeval t (hasseDeriv J f)) * W.valuation Λ ^ J = W.valuation m)
    (ι : k →+* F) (hι : ∀ e : k, e ≠ 0 → W.valuation (ι e) = 1)
    (hres : ∀ y : F, W.valuation y ≤ 1 → ∃ e : k, W.valuation (y - ι e) < 1) {S : Set F}
    (hS : ∀ n, algebraMap K F (c n) ∈ S)
    (hobs : TieObstruction W.valuation ι p (f.map (algebraMap K F)) t m S) :
    ∃ y : F, W.valuation (aeval t (hasseDeriv J f)) = W.valuation y ^ p := by
  have hp : p.Prime := Fact.out
  by_cases hm : m = 0
  · refine ⟨0, ?_⟩
    rw [hm, map_zero] at hJ
    rw [map_zero, zero_pow hp.ne_zero]
    exact (mul_eq_zero.mp hJ).resolve_right (pow_ne_zero _ (W.valuation.ne_zero_iff.mpr hΛ))
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  have : HenselianLocalRing W.valuation.valuationSubring := by
    rw [W.valuationSubring_valuation]
    infer_instance
  have hdom : ∀ j ∈ Icc 1 f.natDegree,
      W.valuation (tieCoeff (f.map (algebraMap K F)) Λ m t j) ≤ 1 :=
    fun j hj => (valuation_tieCoeff_map_le_one_iff f Λ hm j).mpr (hμ j hj)
  have hL : ∀ a : K, W.valuation Λ ≤ W.valuation (t - algebraMap K F a) :=
    fun a => hglb.1 (Set.mem_range_self a)
  obtain ⟨y, hy⟩ := _root_.Singularity.tie_value_mem_pGroup (w := W.valuation)
    (f.map (algebraMap K F)) (natDegree_map (algebraMap K F)).le hΛ hm ι hι hres hdom
    (h.tie_index_eq_pow hp f hΛ hm hL hdom)
    ((valuation_tieCoeff_map_eq_one_iff f Λ hm 1).mpr (by rw [pow_one]; exact h1)) hJ1 hJd
    ((valuation_tieCoeff_map_eq_one_iff f Λ hm J).mpr hJ)
    (fun η₀ hη₀ => by
      obtain ⟨n, δ, hclose, hlt⟩ := h.exists_approx f f.natDegree hΛ hglb hη₀
      exact ⟨_, hS n, δ, hclose, hlt⟩)
    hobs
  rw [eval_hasseDeriv_map_algebraMap] at hy
  exact ⟨y, hy⟩

end IsTranscendentalPseudoLimit

end Link

end Singularity
