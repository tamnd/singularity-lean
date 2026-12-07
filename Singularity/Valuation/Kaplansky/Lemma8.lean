/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.Kaplansky.Algebraic

/-!
# Lemma 8 of Kaplansky for each polynomial

Let `a` be a pseudo Cauchy sequence in a valued field `(K, v)`. This file proves Lemma 8 of [Kap42] for each polynomial `f`: the value `v (f (a n))` is eventually constant, or eventually strictly decreasing. In the precise form, `v (f (a n)) = c * gap n ^ j` eventually, for some `c ≠ 0` and `j ≤ deg f`.

## Main results

* `Singularity.Kaplansky.IsPseudoCauchy.exists_eventually_valuation_eval_eq_mul_gap_pow`: for `f ≠ 0`, eventually `v (f (a n)) = c * gap n ^ j` with `c ≠ 0` and `j ≤ deg f`.
* `Singularity.Kaplansky.IsPseudoCauchy.valEventuallyConst_or_eventually_strictAnti`: **Lemma 8 of [Kap42].** The value `v (f (a n))` is eventually constant, or eventually a strictly decreasing sequence.

## The proof

There are three cases. If `a` has a pseudo limit `y ∈ K`, the Taylor expansion of `f` at `y` and Lemma 5 give the form (`exists_eventually_valuation_eval_eq_mul_pow`). If `a` is of transcendental type, the value is eventually constant. Otherwise `a` is of algebraic type with no pseudo limit in `K`, and Theorem 3 of [Kap42] gives the extension `K[X] / (q)` in which the root of `q` is a pseudo limit of `a`. The Taylor expansion at this root gives the form.

## References

* I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942), 303 to 321, Lemma 8.
-/

open Filter Polynomial

namespace Singularity.Kaplansky

variable {ι K Γ₀ : Type*} [LinearOrder ι] [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] [Field K]
  [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀} {a : ι → K}

/-- **The value of a polynomial along a pseudo Cauchy sequence.** For `f ≠ 0`, eventually `v (f (a n)) = c * gap n ^ j` with `c ≠ 0` and `j ≤ deg f`. -/
theorem IsPseudoCauchy.exists_eventually_valuation_eval_eq_mul_gap_pow (ha : IsPseudoCauchy v a)
    {f : K[X]} (hf : f ≠ 0) :
    ∃ c : Γ₀, c ≠ 0 ∧ ∃ j ≤ f.natDegree, ∀ᶠ n in atTop, v (f.eval (a n)) = c * gap v a n ^ j := by
  by_cases hlim : ∃ y, IsPseudoLimit v a y
  · obtain ⟨y, hy⟩ := hlim
    exact exists_eventually_valuation_eval_eq_mul_pow v ha.gap_strictAnti
      (fun n => by rw [v.map_sub_swap]; exact ha.isPseudoLimit_iff.1 hy n) hf
  push Not at hlim
  by_cases ht : IsTranscendentalType v a
  · refine ⟨evalVal v a f, (ha.evalVal_eq_zero_iff (ht f)).not.2 hf, 0, Nat.zero_le _, ?_⟩
    simpa using (ht f).eventually_eq
  obtain ⟨q, hq⟩ := exists_isMinimalPoly ht
  have : Fact (Irreducible q) := ⟨hq.irreducible⟩
  have h1 := hq.one_lt_natDegree ha hlim
  have hu := extends_adjoinRootValuation ha hq
  have hx := (ha.isPseudoLimit_map_iff hu).1 (isPseudoLimit_root ha hq h1)
  have hinj := (algebraMap K (AdjoinRoot q)).injective
  obtain ⟨c, hc, j, hj, hev⟩ := exists_eventually_valuation_eval_eq_mul_pow
    (adjoinRootValuation ha hq) (b := fun n => algebraMap K (AdjoinRoot q) (a n))
    ha.gap_strictAnti (x := AdjoinRoot.root q)
    (fun n => by rw [Valuation.map_sub_swap]; exact hx n) ((Polynomial.map_ne_zero_iff hinj).2 hf)
  refine ⟨c, hc, j, by rwa [natDegree_map_eq_of_injective hinj] at hj, ?_⟩
  filter_upwards [hev] with n hn
  rw [← hn, eval_map, eval₂_at_apply, hu]

/-- **Lemma 8 of [Kap42].** Along a pseudo Cauchy sequence `a`, the value `v (f (a n))` of each polynomial `f` is eventually constant, or eventually a strictly decreasing sequence. -/
theorem IsPseudoCauchy.valEventuallyConst_or_eventually_strictAnti (ha : IsPseudoCauchy v a)
    (f : K[X]) :
    ValEventuallyConst v a f ∨ ∃ δ : ι → Γ₀, StrictAnti δ ∧ ∀ᶠ n in atTop, v (f.eval (a n)) = δ n := by
  by_cases hf : f = 0
  · subst hf
    exact Or.inl ⟨0, Eventually.of_forall fun n => by simp⟩
  obtain ⟨c, hc, j, -, hev⟩ := ha.exists_eventually_valuation_eval_eq_mul_gap_pow hf
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact Or.inl ⟨c, hev.mono fun n hn => by rw [hn, pow_zero, mul_one]⟩
  · exact Or.inr ⟨_, strictAnti_const_mul_pow ha.gap_strictAnti hc (by omega), hev⟩

/-- A pseudo Cauchy sequence is of algebraic type if and only if some polynomial has an eventually strictly decreasing value along it. -/
theorem IsPseudoCauchy.isAlgebraicType_iff (ha : IsPseudoCauchy v a) :
    IsAlgebraicType v a ↔
      ∃ f : K[X], ∃ δ : ι → Γ₀, StrictAnti δ ∧ ∀ᶠ n in atTop, v (f.eval (a n)) = δ n := by
  constructor
  · intro h
    unfold IsAlgebraicType IsTranscendentalType at h
    push Not at h
    obtain ⟨f, hf⟩ := h
    exact ⟨f, (ha.valEventuallyConst_or_eventually_strictAnti f).resolve_left hf⟩
  · rintro ⟨f, δ, hδ, hev⟩ ht
    obtain ⟨c, hc⟩ := ht f
    exact not_eventually_eq_of_strictAnti hδ c ((hev.and hc).mono fun n hn => hn.1.symm.trans hn.2)

end Singularity.Kaplansky
