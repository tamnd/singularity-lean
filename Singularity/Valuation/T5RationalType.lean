/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T9Kaplansky
import Singularity.Valuation.T1ApproximationType

/-!
# Rational functions keep the transcendental type

This file is part of the Lean work on Target T5 (milestone S13, issue #678). It proves Volume 9, Lemma 9.4.7, of the handbook in the case where `η` is not dense, in the form of sequences. This is the input of Theorem 9.4.10, parts A3 and A4.

Let `K ⊆ F` be fields, let `W` be a valuation subring of `F`, and let `t ∈ F` be a limit of a pseudo Cauchy sequence `c` in `K` of transcendental type (`Singularity.IsTranscendentalPseudoLimit W c t`). Let `P, Q ∈ K[X]` with `Q ≠ 0`, and assume that `P` is not a constant multiple of `Q`, so that `R = P / Q` is not constant. Then a tail of the sequence `R(c n)` in `K` is a pseudo Cauchy sequence of transcendental type with the limit `R(t)`.

The valuations are multiplicative, as in the other files of the repository. A large additive value is a small multiplicative value.

## Main results

* `Singularity.IsTranscendentalPseudoLimit.exists_valuation_eval_eq_mul_pow`: let `g ∈ F[X]` be nonzero with `g(t) = 0`. Then there are `N` and `k ≥ 1` with `w(g_k(t)) ≠ 0` such that `w(g(c n)) = w(g_k(t)) * w(t - c n) ^ k` for each `n ≥ N`. Here `g_k` is the `k`-th Hasse derivative of `g`. The coefficients of `g` need not lie in `K`.
* `Singularity.IsTranscendentalPseudoLimit.exists_isTranscendentalPseudoLimit_div`: Lemma 9.4.7 for `η` not dense, in the form of sequences. The tail of `R(c n)` from some index `N` on is a pseudo Cauchy sequence in `K` of transcendental type with the limit `R(t)`, and `Q(c n) ≠ 0` for `n ≥ N`.
* `Singularity.IsTranscendentalPseudoLimit.exists_isTranscendentalPseudoLimit_of_mem_adjoin`: the same for an element `y ∈ K(t)` with `y ∉ K`.
* `Singularity.IsTranscendentalPseudoLimit.exists_isTranscendentalPseudoLimit_of_mem_sup`: the same for `K = B` an intermediate field of `F/k` and an element `y ∈ B ⊔ k(t)` with `y ∉ B`. This is the form that the proof of Theorem 9.4.10, part A3, uses.

## The proof

The proof is the proof of the handbook. Put `u = R(t)`. The element `t` is transcendental over `K` (`Singularity.IsTranscendentalPseudoLimit.transcendental`), so `Q(t) ≠ 0`, and by Kaplansky's lemma `w(Q(c n)) = w(Q(t)) ≠ 0` for large `n` (`Singularity.T9Kaplansky.exists_valuation_eval_eq_aeval`). Put `G(X) = Q(t) P(X) - P(t) Q(X) ∈ F[X]`. Then `G(t) = 0`, and `G ≠ 0`: otherwise `u = R(a)` for an element `a = c n` with `Q(a) ≠ 0`, and `t` is a root of `P - R(a) Q ≠ 0`. For `a ∈ K` with `Q(a) ≠ 0` we have `(R(a) - u) Q(a) Q(t) = G(a)`.

The dominant index. The Taylor formula at `t` gives `G(c n) = ∑_{i ≥ 1} G_i(t) (c n - t)^i`. Two terms `w(G_i(t)) * γ ^ i` with distinct indices change their order at most once as `γ` decreases (`Singularity.IsTranscendentalPseudoLimit.exists_order_near_of_ne`). So from some index on one term is strictly the largest, and `w(G(c n)) = w(G_k(t)) * w(t - c n) ^ k` with `k ≥ 1`. This is the argument of `Singularity.IsTranscendentalPseudoLimit.exists_dominant_index_seq`, for a polynomial over `F` in place of a polynomial over `K`. So `w(R(c n) - u)` decreases strictly for large `n`, and the tail is a pseudo Cauchy sequence with the limit `u` (`Singularity.isPseudoCauchySeq_of_strictAnti`, `Singularity.isPseudoLimit_of_strictAnti`).

The transcendental type. Let `f ∈ K[X]` have degree `e`, and put `P_f = ∑ f_i P^i Q^(e - i)`. Then `f(R(a)) Q(a)^e = P_f(a)` if `Q(a) ≠ 0`. The values of `P_f(c n)` and of `Q(c n)` are constant from some index on, so the value of `f(R(c n))` is constant from some index on. The proof does not need `P_f ≠ 0`.

## What is not proved

* The dense case of Lemma 9.4.7 is not proved here.
* The statement on the approximation type (Volume 9, Definition 3.58.2) is not proved here. The sequence form is what the proof of Theorem 9.4.10 uses: an element with the distances of `R(t)` to `K` is a limit of the same sequence (`Singularity.T5ExchangeOneStep.isTranscendentalPseudoLimit_of_valuation_sub_eq`), so it is transcendental over `K`.
* The rank of `W` is arbitrary. The handbook states the lemma in rank one, and its proof uses the rank to choose the sequence. Here the sequence is given.
* Theorem 9.4.10 and Target T5 are not proved here.

## References

* The handbook, Volume 9, Lemma 9.4.7 and Theorem 9.4.10.
* The handbook, Volume 9, Lemma 3.58.3 (Kaplansky's lemma) and Lemma 3.58.4.
* I. Kaplansky, "Maximal fields with valuations", Duke Math. J. 9 (1942), for pseudo Cauchy sequences of transcendental type.
-/

open Finset Polynomial

namespace Singularity

namespace IsTranscendentalPseudoLimit

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {W : ValuationSubring F} {c : ℕ → K}
  {t : F}

/-- **The dominant index for a polynomial over `F` with the root `t`.** Let `t` be a limit of a pseudo Cauchy sequence `c` in `K` of transcendental type, and let `g ∈ F[X]` be nonzero with `g(t) = 0`. Then there are `N` and an index `k ≥ 1` with `w(g_k(t)) ≠ 0` such that `w(g(c n)) = w(g_k(t)) * w(t - c n) ^ k` for each `n ≥ N`. Here `g_k` is the `k`-th Hasse derivative of `g`. -/
theorem exists_valuation_eval_eq_mul_pow (h : IsTranscendentalPseudoLimit W c t) {g : F[X]}
    (hg : g ≠ 0) (hgt : g.eval t = 0) :
    ∃ N k, 1 ≤ k ∧ W.valuation ((hasseDeriv k g).eval t) ≠ 0 ∧ ∀ n, N ≤ n →
      W.valuation (g.eval (algebraMap K F (c n))) =
        W.valuation ((hasseDeriv k g).eval t) * W.valuation (t - algebraMap K F (c n)) ^ k := by
  classical
  set β : ℕ → W.ValueGroup := fun j => W.valuation ((hasseDeriv j g).eval t)
  set γ : K → W.ValueGroup := fun a => W.valuation (t - algebraMap K F a)
  have hd : 0 < g.natDegree := by
    rcases Nat.eq_zero_or_pos g.natDegree with h0 | h0
    · rw [eq_C_of_natDegree_eq_zero h0, eval_C] at hgt
      exact (hg (by rw [eq_C_of_natDegree_eq_zero h0, hgt, C_0])).elim
    · exact h0
  set S := (Icc 1 g.natDegree).filter fun j => β j ≠ 0
  have hdS : g.natDegree ∈ S := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hd, le_rfl⟩, ?_⟩
    have hC : hasseDeriv g.natDegree g = C g.leadingCoeff := by
      have hle : (hasseDeriv g.natDegree g).natDegree ≤ 0 := by
        have := natDegree_hasseDeriv_le g g.natDegree
        omega
      rw [eq_C_of_natDegree_le_zero hle, hasseDeriv_coeff, zero_add, Nat.choose_self,
        Nat.cast_one, one_mul]
      rfl
    show W.valuation ((hasseDeriv g.natDegree g).eval t) ≠ 0
    rw [hC, eval_C, Ne, Valuation.zero_iff]
    exact leadingCoeff_ne_zero.mpr hg
  -- A common bound for all the pairs of indices in `S`.
  have hev : ∀ᶠ N in Filter.atTop, ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (∀ a : K, γ a < γ (c N) → β i * γ a ^ i < β j * γ a ^ j) ∨
        (∀ a : K, γ a < γ (c N) → β j * γ a ^ j < β i * γ a ^ i) := by
    rw [Filter.eventually_all_finset]
    intro i hi
    rw [Filter.eventually_all_finset]
    intro j hj
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h' => absurd hij h'
    obtain ⟨N₀, hN₀⟩ := h.exists_order_near_of_ne hij (mem_filter.mp hi).2 (mem_filter.mp hj).2
    refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN _ => ?_⟩
    rcases hN₀ with hN₀ | hN₀
    · exact Or.inl fun a ha => hN₀ a (h.valuation_sub_lt_of_le hN ha)
    · exact Or.inr fun a ha => hN₀ a (h.valuation_sub_lt_of_le hN ha)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have hNN := hN N le_rfl
  -- The largest term at the reference point `c (N + 1)`.
  obtain ⟨k, hkS, hkmax⟩ := exists_max_image S (fun j => β j * γ (c (N + 1)) ^ j) ⟨_, hdS⟩
  obtain ⟨hk, hβk⟩ := mem_filter.mp hkS
  have href : γ (c (N + 1)) < γ (c N) := h.strictAnti (Nat.lt_succ_self N)
  have hdom : ∀ a : K, γ a < γ (c N) → ∀ j ∈ Icc 1 g.natDegree, j ≠ k →
      β j * γ a ^ j < β k * γ a ^ k := by
    intro a ha j hj hjk
    by_cases hβj : β j = 0
    · rw [hβj, zero_mul]
      exact zero_lt_iff.mpr (mul_ne_zero hβk (pow_ne_zero _ (h.valuation_sub_ne_zero a)))
    · have hjS : j ∈ S := mem_filter.mpr ⟨hj, hβj⟩
      rcases hNN j hjS k hkS hjk with hjk' | hjk'
      · exact hjk' a ha
      · exact absurd (hjk' _ href) (not_lt.mpr (hkmax j hjS))
  refine ⟨N + 1, k, (mem_Icc.mp hk).1, hβk, fun n hn => ?_⟩
  have hn' : γ (c n) < γ (c N) := h.strictAnti (by omega)
  have hsw : W.valuation (algebraMap K F (c n) - t) = γ (c n) :=
    Valuation.map_sub_swap _ _ _
  have key := valuation_eval_sub_eval_eq_of_dominant W.valuation g t (algebraMap K F (c n)) hk
    (fun j hj hjk => by rw [hsw]; exact hdom (c n) hn' j hj hjk)
  rw [hgt, sub_zero, hsw] at key
  exact key

/-- **Lemma 9.4.7 for `η` not dense, in the form of sequences** (Volume 9 of the handbook). Let `t` be a limit of a pseudo Cauchy sequence `c` in `K` of transcendental type. Let `P, Q ∈ K[X]` with `Q ≠ 0`, and assume that `P` is not a constant multiple of `Q`. Then there is `N` such that `Q(c n) ≠ 0` for `n ≥ N`, and the sequence `P(c (n + N)) / Q(c (n + N))` in `K` is a pseudo Cauchy sequence of transcendental type with the limit `P(t) / Q(t)`. -/
theorem exists_isTranscendentalPseudoLimit_div (h : IsTranscendentalPseudoLimit W c t)
    {P Q : K[X]} (hQ : Q ≠ 0) (hPQ : ∀ r : K, P ≠ C r * Q) :
    ∃ N, (∀ n, N ≤ n → Q.eval (c n) ≠ 0) ∧
      IsTranscendentalPseudoLimit W (fun n => P.eval (c (n + N)) / Q.eval (c (n + N)))
        (aeval t P / aeval t Q) := by
  have hQtv : W.valuation (aeval t Q) ≠ 0 := h.valuation_aeval_ne_zero hQ
  have hQt : aeval t Q ≠ 0 := (Valuation.ne_zero_iff _).mp hQtv
  -- Kaplansky's lemma for `Q`.
  obtain ⟨N₁, hN₁⟩ := T9Kaplansky.exists_valuation_eval_eq_aeval h Q
  have hQa : ∀ n, N₁ ≤ n → algebraMap K F (Q.eval (c n)) ≠ 0 := fun n hn h0 => by
    have := hN₁ n hn
    rw [h0, map_zero] at this
    exact hQtv this.symm
  have hQaK : ∀ n, N₁ ≤ n → Q.eval (c n) ≠ 0 := fun n hn h0 => hQa n hn (by rw [h0, map_zero])
  -- The polynomial `G = Q(t) P - P(t) Q` over `F`.
  set G : F[X] := C (aeval t Q) * P.map (algebraMap K F) - C (aeval t P) * Q.map (algebraMap K F)
    with hG
  have hGt : G.eval t = 0 := by
    rw [hG, eval_sub, eval_mul, eval_mul, eval_C, eval_C, eval_map_algebraMap, eval_map_algebraMap]
    ring
  have hGa : ∀ a : K, G.eval (algebraMap K F a) =
      aeval t Q * algebraMap K F (P.eval a) - aeval t P * algebraMap K F (Q.eval a) := fun a => by
    rw [hG, eval_sub, eval_mul, eval_mul, eval_C, eval_C, eval_map_algebraMap, eval_map_algebraMap,
      aeval_algebraMap_apply_eq_algebraMap_eval, aeval_algebraMap_apply_eq_algebraMap_eval]
  -- The difference `R(a) - u` in terms of `G`.
  have hid : ∀ a : K, algebraMap K F (Q.eval a) ≠ 0 →
      (algebraMap K F (P.eval a / Q.eval a) - aeval t P / aeval t Q) *
        (algebraMap K F (Q.eval a) * aeval t Q) = G.eval (algebraMap K F a) := fun a ha => by
    have e1 : algebraMap K F (P.eval a) / algebraMap K F (Q.eval a) * algebraMap K F (Q.eval a) =
        algebraMap K F (P.eval a) := div_mul_cancel₀ _ ha
    have e2 : aeval t P / aeval t Q * aeval t Q = aeval t P := div_mul_cancel₀ _ hQt
    rw [hGa, map_div₀]
    linear_combination (aeval t Q) * e1 - (algebraMap K F (Q.eval a)) * e2
  have hG0 : G ≠ 0 := by
    intro hG0
    have ha := hQa N₁ le_rfl
    have hE : aeval t Q * algebraMap K F (P.eval (c N₁)) -
        aeval t P * algebraMap K F (Q.eval (c N₁)) = 0 := by
      rw [← hGa, hG0, eval_zero]
    have hzero : aeval t (P - C (P.eval (c N₁) / Q.eval (c N₁)) * Q) = 0 := by
      rw [map_sub, map_mul, aeval_C, map_div₀, div_mul_eq_mul_div, sub_eq_zero, eq_div_iff ha]
      linear_combination (-1 : F) * hE
    exact h.transcendental ⟨_, sub_ne_zero.mpr (hPQ _), hzero⟩
  -- The dominant index of `G`.
  obtain ⟨N₂, k, hk, hβk, hN₂⟩ := h.exists_valuation_eval_eq_mul_pow hG0 hGt
  obtain ⟨N, hN₁N, hN₂N⟩ : ∃ N, N₁ ≤ N ∧ N₂ ≤ N := ⟨max N₁ N₂, le_max_left _ _, le_max_right _ _⟩
  have hval : ∀ m, N ≤ m →
      W.valuation (aeval t P / aeval t Q - algebraMap K F (P.eval (c m) / Q.eval (c m))) *
        (W.valuation (aeval t Q) * W.valuation (aeval t Q)) =
      W.valuation ((hasseDeriv k G).eval t) * W.valuation (t - algebraMap K F (c m)) ^ k := by
    intro m hm
    have hm₁ : N₁ ≤ m := le_trans hN₁N hm
    have hm₂ : N₂ ≤ m := le_trans hN₂N hm
    calc W.valuation (aeval t P / aeval t Q - algebraMap K F (P.eval (c m) / Q.eval (c m))) *
          (W.valuation (aeval t Q) * W.valuation (aeval t Q))
        = W.valuation (algebraMap K F (P.eval (c m) / Q.eval (c m)) - aeval t P / aeval t Q) *
          (W.valuation (algebraMap K F (Q.eval (c m))) * W.valuation (aeval t Q)) := by
          rw [Valuation.map_sub_swap W.valuation (aeval t P / aeval t Q), hN₁ m hm₁]
      _ = W.valuation ((algebraMap K F (P.eval (c m) / Q.eval (c m)) - aeval t P / aeval t Q) *
          (algebraMap K F (Q.eval (c m)) * aeval t Q)) := by rw [map_mul, map_mul]
      _ = W.valuation (G.eval (algebraMap K F (c m))) := by rw [hid (c m) (hQa m hm₁)]
      _ = _ := hN₂ m hm₂
  have hanti : StrictAnti fun n => W.valuation (aeval t P / aeval t Q -
      algebraMap K F (P.eval (c (n + N)) / Q.eval (c (n + N)))) := by
    refine strictAnti_nat_of_succ_lt fun n => ?_
    refine lt_of_mul_lt_mul_right' (b := W.valuation (aeval t Q) * W.valuation (aeval t Q)) ?_
    rw [hval (n + 1 + N) (by omega), hval (n + N) (by omega)]
    exact mul_pow_lt_mul_pow hβk (by omega) (h.strictAnti (show n + N < n + 1 + N by omega))
  refine ⟨N, fun n hn => hQaK n (le_trans hN₁N hn),
    isPseudoCauchySeq_of_strictAnti hanti, isPseudoLimit_of_strictAnti hanti, fun f => ?_⟩
  -- The transcendental type: `f(R(a)) Q(a)^e = P_f(a)`.
  obtain ⟨Pf, hPf⟩ : ∃ Pf : K[X], Pf = ∑ i ∈ range (f.natDegree + 1),
      C (f.coeff i) * P ^ i * Q ^ (f.natDegree - i) := ⟨_, rfl⟩
  have hfR : ∀ a : K, Q.eval a ≠ 0 →
      f.eval (P.eval a / Q.eval a) * Q.eval a ^ f.natDegree = Pf.eval a := by
    intro a ha
    rw [eval_eq_sum_range (p := f), Finset.sum_mul, hPf, eval_finset_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [eval_mul, eval_C, eval_pow]
    rw [← pow_sub_mul_pow (Q.eval a) hi', div_pow]
    have e3 : P.eval a ^ i / Q.eval a ^ i * Q.eval a ^ i = P.eval a ^ i :=
      div_mul_cancel₀ _ (pow_ne_zero i ha)
    linear_combination (f.coeff i * Q.eval a ^ (f.natDegree - i)) * e3
  obtain ⟨N₃, hN₃⟩ := h.transcendentalType Pf
  have hD : W.valuation (aeval t Q) ^ f.natDegree ≠ 0 := pow_ne_zero _ hQtv
  have hfv : ∀ n, N₃ ≤ n →
      W.valuation (algebraMap K F (f.eval (P.eval (c (n + N)) / Q.eval (c (n + N))))) *
        W.valuation (aeval t Q) ^ f.natDegree = W.valuation (algebraMap K F (Pf.eval (c N₃))) := by
    intro n hn
    have hm₁ : N₁ ≤ n + N := by omega
    rw [← hN₁ (n + N) hm₁, ← map_pow, ← map_mul, ← map_pow, ← map_mul, hfR _ (hQaK _ hm₁)]
    exact hN₃ (n + N) (by omega)
  refine ⟨N₃, fun n hn => ?_⟩
  exact mul_right_cancel₀ hD ((hfv n hn).trans (hfv N₃ le_rfl).symm)

/-- **Lemma 9.4.7 for an element of `K(t)`** (Volume 9 of the handbook, the case where `η` is not dense). Let `t` be a limit of a pseudo Cauchy sequence `c` in `K` of transcendental type, and let `y ∈ K(t)` with `y ∉ K`. Then `y` is a limit of a pseudo Cauchy sequence in `K` of transcendental type. -/
theorem exists_isTranscendentalPseudoLimit_of_mem_adjoin (h : IsTranscendentalPseudoLimit W c t)
    {y : F} (hy : y ∈ IntermediateField.adjoin K {t}) (hyK : y ∉ Set.range (algebraMap K F)) :
    ∃ c' : ℕ → K, IsTranscendentalPseudoLimit W c' y := by
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := K) y).mp hy
  have hQ : Q ≠ 0 := by
    rintro rfl
    exact hyK ⟨0, by simp⟩
  have hQt : aeval t Q ≠ 0 := (Valuation.ne_zero_iff _).mp (h.valuation_aeval_ne_zero hQ)
  have hPQ : ∀ r : K, P ≠ C r * Q := by
    rintro r rfl
    exact hyK ⟨r, by rw [map_mul, aeval_C, mul_div_assoc, div_self hQt, mul_one]⟩
  obtain ⟨N, -, hN⟩ := h.exists_isTranscendentalPseudoLimit_div hQ hPQ
  exact ⟨_, hN⟩

/-- **Lemma 9.4.7 for an element of `B ⊔ k(t)`** (Volume 9 of the handbook, the case where `η` is not dense, in the form of the proof of Theorem 9.4.10, part A3). Let `B` be an intermediate field of `F/k`, let `t` be a limit of a pseudo Cauchy sequence `c` in `B` of transcendental type, and let `y ∈ B ⊔ k(t)` with `y ∉ B`. Then `y` is a limit of a pseudo Cauchy sequence in `B` of transcendental type. -/
theorem exists_isTranscendentalPseudoLimit_of_mem_sup {k : Type*} [Field k] [Algebra k F]
    {B : IntermediateField k F} {c : ℕ → B} (h : IsTranscendentalPseudoLimit W c t) {y : F}
    (hy : y ∈ B ⊔ IntermediateField.adjoin k {t}) (hyB : y ∉ B) :
    ∃ c' : ℕ → B, IsTranscendentalPseudoLimit W c' y := by
  refine h.exists_isTranscendentalPseudoLimit_of_mem_adjoin ?_ ?_
  · rw [← IntermediateField.restrictScalars_adjoin_eq_sup] at hy
    exact hy
  · rintro ⟨b, rfl⟩
    exact hyB b.2

end IsTranscendentalPseudoLimit

end Singularity
