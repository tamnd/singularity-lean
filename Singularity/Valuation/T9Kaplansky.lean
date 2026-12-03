/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.TranscendentalDistance

/-!
# Kaplansky's lemma in the Hasse form

This file is Level 1 of the Lean work on Target T9 (milestone S13, issue #677). It proves Kaplansky's lemma in the Hasse form (Volume 9, Lemma 3.58.3 of the handbook) for a pseudo Cauchy sequence indexed by `ℕ`. These are the boxes B1 to B5 of the proof tree of #677.

Let `E ⊆ F` be fields (`[Algebra E F]`), let `W` be a valuation subring of `F`, let `c` be a sequence in `E` and let `t ∈ F`. The hypotheses of Target T9 on `c` and `t` are `IsPseudoCauchySeq`, `IsPseudoLimit` and `IsTranscendentalType` of `Singularity/Valuation/PropertyM.lean`. Together they are the structure `Singularity.IsTranscendentalPseudoLimit W c t` of `Singularity/Valuation/TranscendentalDistance.lean` (`Singularity.T9Kaplansky.isTranscendentalPseudoLimit_iff`). This file uses that structure and the results of `TranscendentalDistance.lean`.

The valuations are multiplicative, as in the other files of the repository. A large additive value is a small multiplicative value. Write `v = W.valuation`, `f_i` for the `i`-th Hasse derivative `hasseDeriv i f`, and `γ_n = v(t - c n)`. For `n < σ` we have `γ_n = v(c σ - c n)` (`Singularity.T9Kaplansky.valuation_sub_eq`). This is the number `γ_n` of the handbook.

## Main results

* `Singularity.T9Kaplansky.aeval_eq_sum_hasseDeriv` (B1): the Taylor formula `f(b) = ∑ i, f_i(a) (b - a)^i` for `a, b ∈ F` and `f` over `E`.
* `Singularity.T9Kaplansky.exists_valuation_eval_eq_aeval` (B4): for each `f`, the value `v(f(c n))` is eventually `v(f(t))`. With `Singularity.IsTranscendentalPseudoLimit.valuation_aeval_ne_zero`, this is part 3 of the lemma.
* `Singularity.T9Kaplansky.exists_valuation_eval_ne_zero` (B2): for `f ≠ 0`, the eventual value of `v(f(c n))` is not `0`. In additive notation it is not `∞`. Apply it to `f = f_i` for part 1 of the lemma.
* `Singularity.T9Kaplansky.exists_dominant_index` (B3): for `deg f ≥ 1`, there are `N` and `1 ≤ k ≤ deg f` with `v(f(t) - f(c n)) = v(f_k(c n)) * γ_n ^ k` for `n ≥ N`, and this value decreases strictly. This is part 2 of the lemma.
* `Singularity.T9Kaplansky.exists_valuation_aeval_hasseDeriv_mul_lt` (B5, the form at `t`): for `f ≠ 0`, there is `N` such that for `n ≥ N` we have `v(f_j(c n)) = v(f_j(t))` for each `j`, and `v(f_i(t)) * γ_n ^ i < v(f(t))` for each `i ≥ 1`.
* `Singularity.T9Kaplansky.exists_valuation_eval_hasseDeriv_mul_lt` (B5, the form of the handbook): for `f ≠ 0`, there is `N` such that for `N ≤ n < σ` and `i ≥ 1` we have `v(f_i(c n)) * v(c σ - c n) ^ i < v(f(c n))`. In additive notation, `ν(f(c_n)) < ν(f^[i](c_n)) + iγ_n`. This is part 4 of the lemma.

## The proof

The proof uses `Singularity.IsTranscendentalPseudoLimit.exists_valuation_sub_eq_seq` of `TranscendentalDistance.lean`. For `deg f ≥ 1` it gives `N` and a dominant index `1 ≤ k ≤ deg f` with `β_k = v(f_k(t)) ≠ 0` such that `v(f(t) - f(c n)) = β_k * γ_n ^ k` for `n > N`, and such that the term of index `k` is strictly the largest of the terms `v(f_j(t)) * γ_n ^ j` with `1 ≤ j ≤ deg f`. This value decreases strictly in `n`.

Part 3. The value `v(f(c n))` is eventually a constant `B`. If `B ≠ v(f(t))`, then `v(f(t) - f(c n))` is eventually the constant `max (v(f(t)), B)`. This contradicts the strict decrease. So `B = v(f(t))`, and `v(f(t)) ≠ 0` because `t` is transcendental over `E`. Note that the handbook proves part 1 first, with the roots of `f_i`. Here part 1 follows from part 3 for `f_i`.

Part 4. Eventually `v(f(c n)) = v(f(t))`, so `v(f(t) - f(c n)) ≤ v(f(t))`. The value `v(f(t) - f(c n))` decreases strictly, so eventually it is strictly less than `v(f(t))`. For `1 ≤ i ≤ deg f` the term `v(f_i(t)) * γ_n ^ i` is at most the dominant term, and the dominant term is `v(f(t) - f(c n))`. For `i > deg f` we have `f_i = 0`. With part 3 for each `f_j`, the values at `t` are the values at `c n`.

## References

* The handbook, Volume 9, Section 3.58 (the step of transcendental type), Definition 3.58.1 and Lemma 3.58.3.
* I. Kaplansky, "Maximal fields with valuations", Duke Math. J. 9 (1942).
-/

open Finset Polynomial

namespace Singularity

namespace T9Kaplansky

variable {E F : Type*} [Field E] [Field F] [Algebra E F]

/-- **The Taylor formula with Hasse derivatives** (B1). Let `f` be a polynomial over `E` and let `a, b ∈ F`. Then `f(b) = ∑_{0 ≤ i ≤ deg f} f_i(a) (b - a)^i`, where `f_i` is the `i`-th Hasse derivative of `f`. -/
theorem aeval_eq_sum_hasseDeriv (f : E[X]) (a b : F) :
    aeval b f = ∑ i ∈ range (f.natDegree + 1), aeval a (hasseDeriv i f) * (b - a) ^ i := by
  have h := Singularity.eval_eq_sum_hasseDeriv (f.map (algebraMap E F)) natDegree_map_le a b
  rw [eval_map_algebraMap] at h
  rw [h, range_eq_Ico, Ico_add_one_right_eq_Icc]
  refine sum_congr rfl fun i _ => ?_
  rw [hasseDeriv_map, eval_map_algebraMap]

variable {W : ValuationSubring F} {c : ℕ → E} {t : F}

/-- **The bridge to `IsTranscendentalPseudoLimit`.** The hypotheses of Target T9 on the sequence `c` and on `t` are the three fields of `Singularity.IsTranscendentalPseudoLimit W c t`. -/
theorem isTranscendentalPseudoLimit_iff :
    IsTranscendentalPseudoLimit W c t ↔
      IsPseudoCauchySeq W (fun n => algebraMap E F (c n)) ∧
        IsPseudoLimit W (fun n => algebraMap E F (c n)) t ∧ IsTranscendentalType W c :=
  ⟨fun h => ⟨h.pseudoCauchy, h.pseudoLimit, h.transcendentalType⟩,
    fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- **The number `γ_ρ` does not depend on `σ`.** For `ρ < σ` we have `v(c σ - c ρ) = v(t - c ρ)`. In the handbook this value is `γ_ρ`. -/
theorem valuation_sub_eq (h : IsTranscendentalPseudoLimit W c t) {ρ σ : ℕ} (hρσ : ρ < σ) :
    W.valuation (algebraMap E F (c σ - c ρ)) = W.valuation (t - algebraMap E F (c ρ)) := by
  rw [map_sub, h.pseudoLimit ρ σ hρσ]

/-- **The eventual value is the value at `t`** (B4, Lemma 3.58.3, part 3). For each polynomial `f` over `E` there is `N` with `v(f(c n)) = v(f(t))` for `n ≥ N`. In additive notation, `ν(f(t)) = β_0`. For `f ≠ 0` this value is not `0` (`Singularity.IsTranscendentalPseudoLimit.valuation_aeval_ne_zero`). -/
theorem exists_valuation_eval_eq_aeval (h : IsTranscendentalPseudoLimit W c t) (f : E[X]) :
    ∃ N, ∀ n, N ≤ n →
      W.valuation (algebraMap E F (f.eval (c n))) = W.valuation (aeval t f) := by
  rcases Nat.eq_zero_or_pos f.natDegree with hd | hd
  · refine ⟨0, fun n _ => ?_⟩
    rw [eq_C_of_natDegree_eq_zero hd, eval_C, aeval_C]
  obtain ⟨N, k, hk, hβk, hN⟩ := h.exists_valuation_sub_eq_seq f hd
  obtain ⟨M, hM⟩ := h.exists_valuation_eval_eq f
  have hk0 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
  refine ⟨M, fun n hn => ?_⟩
  rw [hM n hn]
  by_contra hne
  obtain ⟨m, hmM, hmN⟩ : ∃ m, M ≤ m ∧ N + 1 ≤ m :=
    ⟨max M (N + 1), le_max_left _ _, le_max_right _ _⟩
  have hconst : ∀ m', m ≤ m' →
      W.valuation (aeval t (hasseDeriv k f)) * W.valuation (t - algebraMap E F (c m')) ^ k =
        max (W.valuation (aeval t f)) (W.valuation (algebraMap E F (f.eval (c M)))) := by
    intro m' hm'
    rw [← (hN _ (h.strictAnti (show N < m' by omega))).2.1, sub_eq_add_neg,
      Valuation.map_add_of_distinct_val, Valuation.map_neg, hM m' (by omega)]
    rw [Valuation.map_neg, hM m' (by omega)]
    exact fun h' => hne h'.symm
  exact (mul_pow_lt_mul_pow hβk hk0 (h.strictAnti (Nat.lt_succ_self m))).ne
    ((hconst (m + 1) (by omega)).trans (hconst m le_rfl).symm)

/-- **The eventual value is not `0`** (B2, Lemma 3.58.3, part 1). Let `f ≠ 0`. Then the value `v(f(c n))` is constant from some index `N` on, and this value is not `0`. In additive notation, the eventual value `β` is finite. Apply this to the Hasse derivative `f = g_i ≠ 0` of a polynomial `g` for part 1 of the lemma. -/
theorem exists_valuation_eval_ne_zero (h : IsTranscendentalPseudoLimit W c t) {f : E[X]}
    (hf : f ≠ 0) :
    ∃ N, ∀ n, N ≤ n →
      W.valuation (algebraMap E F (f.eval (c n))) = W.valuation (algebraMap E F (f.eval (c N))) ∧
        W.valuation (algebraMap E F (f.eval (c N))) ≠ 0 := by
  obtain ⟨N, hN⟩ := exists_valuation_eval_eq_aeval h f
  exact ⟨N, fun n hn => ⟨by rw [hN n hn, hN N le_rfl], by
    rw [hN N le_rfl]; exact h.valuation_aeval_ne_zero hf⟩⟩

/-- **The dominant index** (B3, Lemma 3.58.3, part 2). Let `deg f ≥ 1`. There are `N` and an index `1 ≤ k ≤ deg f` such that for `n ≥ N` the value `v(f_k(c n))` is not `0`, `v(f(t) - f(c n)) = v(f_k(c n)) * γ_n ^ k`, and this value decreases strictly in `n`. In additive notation, `ν(f(t) - f(c_n)) = β_k + kγ_n`, and it increases strictly. -/
theorem exists_dominant_index (h : IsTranscendentalPseudoLimit W c t) (f : E[X])
    (hf : 0 < f.natDegree) :
    ∃ N, ∃ k ∈ Icc 1 f.natDegree, ∀ n, N ≤ n →
      W.valuation (algebraMap E F ((hasseDeriv k f).eval (c n))) ≠ 0 ∧
      W.valuation (aeval t f - algebraMap E F (f.eval (c n))) =
        W.valuation (algebraMap E F ((hasseDeriv k f).eval (c n))) *
          W.valuation (t - algebraMap E F (c n)) ^ k ∧
      W.valuation (aeval t f - algebraMap E F (f.eval (c (n + 1)))) <
        W.valuation (aeval t f - algebraMap E F (f.eval (c n))) := by
  obtain ⟨N₀, k, hk, hβk, hN₀⟩ := h.exists_valuation_sub_eq_seq f hf
  obtain ⟨M, hM⟩ := exists_valuation_eval_eq_aeval h (hasseDeriv k f)
  have hk0 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
  have hD : ∀ n, N₀ < n → W.valuation (aeval t f - algebraMap E F (f.eval (c n))) =
      W.valuation (aeval t (hasseDeriv k f)) * W.valuation (t - algebraMap E F (c n)) ^ k :=
    fun n hn => (hN₀ _ (h.strictAnti hn)).2.1
  refine ⟨max (N₀ + 1) M, k, hk, fun n hn => ?_⟩
  rw [hM n (by omega)]
  refine ⟨hβk, hD n (by omega), ?_⟩
  rw [hD n (by omega), hD (n + 1) (by omega)]
  exact mul_pow_lt_mul_pow hβk hk0 (h.strictAnti (Nat.lt_succ_self n))

/-- **The strict inequality at `t`** (B5, Lemma 3.58.3, part 4, in the form with the values at `t`). Let `f ≠ 0`. There is `N` such that for each `n ≥ N`:
* `v(f_j(c n)) = v(f_j(t))` for each `j`;
* `v(f_i(t)) * γ_n ^ i < v(f(t))` for each `i ≥ 1`, with `γ_n = v(t - c n)`.

In additive notation, `β_j` is the eventual value of `ν(f_j(c_n))`, and `β_0 < β_i + iγ_n` for each `i ≥ 1`. For `f_i = 0` the inequality says `0 < v(f(t))`. -/
theorem exists_valuation_aeval_hasseDeriv_mul_lt (h : IsTranscendentalPseudoLimit W c t)
    {f : E[X]} (hf : f ≠ 0) :
    ∃ N, ∀ n, N ≤ n →
      (∀ j, W.valuation (algebraMap E F ((hasseDeriv j f).eval (c n))) =
        W.valuation (aeval t (hasseDeriv j f))) ∧
      ∀ i, 1 ≤ i → W.valuation (aeval t (hasseDeriv i f)) *
        W.valuation (t - algebraMap E F (c n)) ^ i < W.valuation (aeval t f) := by
  have hft := h.valuation_aeval_ne_zero hf
  -- The values of the Hasse derivatives.
  have hA : ∀ᶠ n in Filter.atTop, ∀ j, W.valuation (algebraMap E F ((hasseDeriv j f).eval (c n))) =
      W.valuation (aeval t (hasseDeriv j f)) := by
    have hfin : ∀ᶠ n in Filter.atTop, ∀ j ∈ range (f.natDegree + 1),
        W.valuation (algebraMap E F ((hasseDeriv j f).eval (c n))) =
          W.valuation (aeval t (hasseDeriv j f)) := by
      rw [Filter.eventually_all_finset]
      intro j _
      exact Filter.eventually_atTop.mpr (exists_valuation_eval_eq_aeval h (hasseDeriv j f))
    filter_upwards [hfin] with n hn j
    by_cases hj : j < f.natDegree + 1
    · exact hn j (mem_range.mpr hj)
    · rw [hasseDeriv_eq_zero_of_lt_natDegree f j (by omega), eval_zero, map_zero, map_zero,
        map_zero, map_zero]
  -- The strict inequality.
  have hB : ∀ᶠ n in Filter.atTop, ∀ i, 1 ≤ i → W.valuation (aeval t (hasseDeriv i f)) *
      W.valuation (t - algebraMap E F (c n)) ^ i < W.valuation (aeval t f) := by
    rcases Nat.eq_zero_or_pos f.natDegree with hd | hd
    · refine Filter.Eventually.of_forall fun n i hi => ?_
      rw [hasseDeriv_eq_zero_of_lt_natDegree f i (by omega), map_zero, map_zero, zero_mul]
      exact zero_lt_iff.mpr hft
    obtain ⟨N₀, k, hk, hβk, hN₀⟩ := h.exists_valuation_sub_eq_seq f hd
    obtain ⟨M, hM⟩ := exists_valuation_eval_eq_aeval h f
    have hk0 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
    obtain ⟨m, hmN, hmM⟩ : ∃ m, N₀ + 1 ≤ m ∧ M ≤ m :=
      ⟨max (N₀ + 1) M, le_max_left _ _, le_max_right _ _⟩
    have hnear : ∀ n, m ≤ n →
        W.valuation (t - algebraMap E F (c n)) < W.valuation (t - algebraMap E F (c N₀)) :=
      fun n hn => h.strictAnti (by omega)
    -- The dominant term at `c m` is at most `v(f(t))`.
    have hm : W.valuation (aeval t (hasseDeriv k f)) * W.valuation (t - algebraMap E F (c m)) ^ k ≤
        W.valuation (aeval t f) := by
      rw [← (hN₀ _ (hnear m le_rfl)).2.1]
      refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [hM m hmM, max_self]
    refine Filter.eventually_atTop.mpr ⟨m + 1, fun n hn i hi => ?_⟩
    have hlt : W.valuation (aeval t (hasseDeriv k f)) * W.valuation (t - algebraMap E F (c n)) ^ k <
        W.valuation (aeval t f) :=
      lt_of_lt_of_le (mul_pow_lt_mul_pow hβk hk0 (h.strictAnti (show m < n by omega))) hm
    by_cases hid : i ≤ f.natDegree
    · by_cases hik : i = k
      · rw [hik]; exact hlt
      · exact lt_trans ((hN₀ _ (hnear n (by omega))).1 i (mem_Icc.mpr ⟨hi, hid⟩) hik) hlt
    · rw [hasseDeriv_eq_zero_of_lt_natDegree f i (by omega), map_zero, map_zero, zero_mul]
      exact zero_lt_iff.mpr hft
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hA.and hB)
  exact ⟨N, hN⟩

/-- **Kaplansky's lemma, part 4** (B5, Lemma 3.58.3, part 4, in the form of the handbook). Let `f ≠ 0`. There is `N` such that for `N ≤ n < σ` and each `i ≥ 1` we have `v(f_i(c n)) * v(c σ - c n) ^ i < v(f(c n))`. In additive notation, `ν(f(c_n)) < ν(f^[i](c_n)) + iγ_n`. For `f_i = 0` the inequality says `f(c n) ≠ 0`. -/
theorem exists_valuation_eval_hasseDeriv_mul_lt (h : IsTranscendentalPseudoLimit W c t)
    {f : E[X]} (hf : f ≠ 0) :
    ∃ N, ∀ n, N ≤ n → ∀ σ, n < σ → ∀ i, 1 ≤ i →
      W.valuation (algebraMap E F ((hasseDeriv i f).eval (c n))) *
          W.valuation (algebraMap E F (c σ - c n)) ^ i <
        W.valuation (algebraMap E F (f.eval (c n))) := by
  obtain ⟨N, hN⟩ := exists_valuation_aeval_hasseDeriv_mul_lt h hf
  refine ⟨N, fun n hn σ hσ i hi => ?_⟩
  have h0 := (hN n hn).1 0
  rw [hasseDeriv_zero'] at h0
  rw [(hN n hn).1 i, valuation_sub_eq h hσ, h0]
  exact (hN n hn).2 i hi

end T9Kaplansky

end Singularity
