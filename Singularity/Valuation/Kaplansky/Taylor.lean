/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.Kaplansky.Lemma5
import Singularity.Valuation.TaylorDominantIndex

/-!
# Lemma 8 of Kaplansky: polynomials along a pseudo Cauchy sequence

This file applies Lemma 5 of [Kap42] to the Taylor expansion of a polynomial. It gives the behaviour of `v (f (a n))` along a pseudo Cauchy sequence `a`, in the form that the theorems 2 and 3 of [Kap42] use.

Write `f_j` for the `j`-th Hasse derivative of `f`. The Taylor expansion at a center `c` is `f(z) = ∑_j f_j(c) (z - c)^j` (`Singularity.eval_eq_sum_hasseDeriv`).

## Main results

* `Singularity.Kaplansky.exists_eventually_valuation_eval_eq_mul_pow`: **Lemma 8 of [Kap42] at a fixed center.** Let `u (b n - x) = g n` with `g` strictly decreasing, and let `f ≠ 0`. Then there are `c ≠ 0` and `j ≤ deg f` with `u (f (b n)) = c * g n ^ j` eventually. So `u (f (b n))` is eventually constant (`j = 0`) or eventually strictly decreasing (`j ≥ 1`).
* `Singularity.Kaplansky.exists_eventually_valuation_eval_sub_eval`: **Lemma 8 of [Kap42] at a moving center.** Let `deg f ≥ 1`, and let the values `u (f_j (b n))` be eventually constant for each `j ≥ 1`. Then there are `c ≠ 0` and `j ≥ 1` such that eventually `u (f(z) - f(b n)) = c * g n ^ j` for each `z` with `u (z - b n) = g n`.
* `Singularity.Kaplansky.IsPseudoCauchy.exists_strictAnti_sub`: for `f` with Hasse derivatives of eventually constant value along a pseudo Cauchy sequence `a`, the sequence `f (a n)` is eventually pseudo Cauchy: `v (f (a n) - f (a m)) = δ m` for `N ≤ m < n`, with `δ` strictly decreasing.
* `Singularity.Kaplansky.IsPseudoCauchy.valEventuallyConst_or_strictAnti`: for such `f`, the value `v (f (a n))` is eventually constant, or it is eventually a strictly decreasing sequence.
* `Singularity.Kaplansky.IsPseudoCauchy.eventually_evalVal_sub_lt`: the approximation. If `v (f (a n))` has the eventual value `β ≠ 0`, then eventually `f - f (a n)` has an eventual value smaller than `β`.
* `Singularity.Kaplansky.IsPseudoCauchy.valuation_aeval_eq_evalVal`: **the value at a pseudo limit.** Let `(L, u)` extend `(K, v)` and let `x ∈ L` be a pseudo limit of `a`. Then `u (f(x))` is the eventual value of `v (f (a n))`.
* `Singularity.Kaplansky.IsPseudoCauchy.eventually_valuation_aeval_sub_lt`: then eventually `u (f(x) - f (a n)) < u (f(x))`.

## References

* I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942), 303 to 321, Lemmas 5 to 8.
-/

open Filter Polynomial Order

namespace Singularity.Kaplansky

section Field

variable {ι L Γ₀ : Type*} [LinearOrder ι] [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] [Field L]
  [LinearOrderedCommGroupWithZero Γ₀] (u : Valuation L Γ₀)

/-- The Hasse derivative of order `deg f` is the leading coefficient. -/
theorem eval_hasseDeriv_natDegree (f : L[X]) (x : L) :
    (hasseDeriv f.natDegree f).eval x = f.leadingCoeff := by
  have h : (hasseDeriv f.natDegree f).natDegree = 0 := by
    have := natDegree_hasseDeriv_le f f.natDegree
    omega
  rw [eq_C_of_natDegree_eq_zero h, eval_C, hasseDeriv_coeff, zero_add, Nat.choose_self,
    Nat.cast_one, one_mul, leadingCoeff]

/-- **Lemma 8 of [Kap42] at a fixed center.** Let `u (b n - x) = g n` with `g` strictly decreasing, and let `f ≠ 0`. Then `u (f (b n)) = c * g n ^ j` eventually, for some `c ≠ 0` and `j ≤ deg f`. -/
theorem exists_eventually_valuation_eval_eq_mul_pow {b : ι → L} {g : ι → Γ₀} (hg : StrictAnti g)
    {x : L} (hx : ∀ n, u (b n - x) = g n) {f : L[X]} (hf : f ≠ 0) :
    ∃ c : Γ₀, c ≠ 0 ∧ ∃ j ≤ f.natDegree, ∀ᶠ n in atTop, u (f.eval (b n)) = c * g n ^ j := by
  classical
  set c : ℕ → Γ₀ := fun k => u ((hasseDeriv k f).eval x) with hc
  set S := (Finset.Icc 0 f.natDegree).filter fun k => c k ≠ 0 with hS
  have hdS : f.natDegree ∈ S := by
    rw [hS, Finset.mem_filter, Finset.mem_Icc, hc]
    refine ⟨⟨Nat.zero_le _, le_rfl⟩, ?_⟩
    simp only [eval_hasseDeriv_natDegree, ne_eq, map_eq_zero, leadingCoeff_eq_zero]
    exact hf
  obtain ⟨j, hjS, hev⟩ :=
    exists_eventually_dominant hg c ⟨_, hdS⟩ fun k hk => (Finset.mem_filter.1 hk).2
  have hjc : c j ≠ 0 := (Finset.mem_filter.1 hjS).2
  have hjd : j ∈ Finset.Icc 0 f.natDegree := (Finset.mem_filter.1 hjS).1
  refine ⟨c j, hjc, j, (Finset.mem_Icc.1 hjd).2, ?_⟩
  filter_upwards [hev] with n hn
  rw [eval_eq_sum_hasseDeriv f le_rfl x (b n), u.map_sum_eq_of_lt hjd]
  · rw [map_mul, map_pow, hx]
  · intro k hk
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hk
    rw [map_mul, map_pow, map_mul, map_pow, hx]
    by_cases hck : c k = 0
    · rw [show u ((hasseDeriv k f).eval x) = 0 from hck, zero_mul]
      exact zero_lt_iff.2 (mul_ne_zero hjc (pow_ne_zero _ (ne_zero_of_strictAnti hg n)))
    · exact hn k (Finset.mem_filter.2 ⟨hk.1, hck⟩) hk.2

/-- **Lemma 8 of [Kap42] at a moving center.** Let `g` be strictly decreasing, let `deg f ≥ 1`, and let `u (f_j (b n)) = β j` eventually for each `1 ≤ j ≤ deg f`. Then there are `c ≠ 0` and `j ≥ 1` such that eventually `u (f(z) - f(b n)) = c * g n ^ j` for each `z` with `u (z - b n) = g n`. -/
theorem exists_eventually_valuation_eval_sub_eval {b : ι → L} {g : ι → Γ₀} (hg : StrictAnti g)
    {f : L[X]} (hf : 0 < f.natDegree) (β : ℕ → Γ₀)
    (hβ : ∀ j ∈ Finset.Icc 1 f.natDegree, ∀ᶠ n in atTop, u ((hasseDeriv j f).eval (b n)) = β j) :
    ∃ c : Γ₀, c ≠ 0 ∧ ∃ j, 1 ≤ j ∧ ∀ᶠ n in atTop, ∀ z, u (z - b n) = g n →
      u (f.eval z - f.eval (b n)) = c * g n ^ j := by
  classical
  have hdI : f.natDegree ∈ Finset.Icc 1 f.natDegree := Finset.mem_Icc.2 ⟨hf, le_rfl⟩
  have hβd : β f.natDegree ≠ 0 := by
    obtain ⟨n, hn⟩ := (hβ _ hdI).exists
    rw [← hn, eval_hasseDeriv_natDegree, ne_eq, map_eq_zero, leadingCoeff_eq_zero]
    rintro rfl
    simp at hf
  set S := (Finset.Icc 1 f.natDegree).filter fun k => β k ≠ 0 with hS
  have hdS : f.natDegree ∈ S := Finset.mem_filter.2 ⟨hdI, hβd⟩
  obtain ⟨j, hjS, hev⟩ :=
    exists_eventually_dominant hg β ⟨_, hdS⟩ fun k hk => (Finset.mem_filter.1 hk).2
  have hjc : β j ≠ 0 := (Finset.mem_filter.1 hjS).2
  have hjd : j ∈ Finset.Icc 1 f.natDegree := (Finset.mem_filter.1 hjS).1
  refine ⟨β j, hjc, j, (Finset.mem_Icc.1 hjd).1, ?_⟩
  filter_upwards [hev, (Filter.eventually_all_finset _).2 hβ] with n hn hβn z hz
  rw [valuation_eval_sub_eval_eq_of_dominant u f (b n) z hjd, hβn j hjd, hz]
  intro k hk hne
  rw [hβn k hk, hβn j hjd, hz]
  by_cases hck : β k = 0
  · rw [hck, zero_mul]
    exact zero_lt_iff.2 (mul_ne_zero hjc (pow_ne_zero _ (ne_zero_of_strictAnti hg n)))
  · exact hn k (Finset.mem_filter.2 ⟨hk, hck⟩) hne

end Field

section Sequence

variable {ι K Γ₀ : Type*} [LinearOrder ι] [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] [Field K]
  [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀} {a : ι → K}

variable (v a) in
/-- The Hasse derivatives `f_j` of order `j ≥ 1` have eventually constant values along `a`. -/
def HasseConst (f : K[X]) : Prop :=
  ∀ j ∈ Finset.Icc 1 f.natDegree, ValEventuallyConst v a (hasseDeriv j f)

omit [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] in
/-- If each polynomial of degree smaller than `deg f` has an eventually constant value, then the Hasse derivatives of `f` of order `j ≥ 1` have eventually constant values. -/
theorem hasseConst_of_lt {f : K[X]}
    (h : ∀ g : K[X], g.natDegree < f.natDegree → ValEventuallyConst v a g) : HasseConst v a f :=
  fun j hj => h _ (lt_of_le_of_lt (natDegree_hasseDeriv_le f j)
    (by have := (Finset.mem_Icc.1 hj).1; have := (Finset.mem_Icc.1 hj).2; omega))

omit [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] in
theorem HasseConst.sub_C {f : K[X]} (hf : HasseConst v a f) (c : K) : HasseConst v a (f - C c) := by
  intro j hj
  rw [natDegree_sub_C] at hj
  rw [map_sub, hasseDeriv_C _ _ (Finset.mem_Icc.1 hj).1, sub_zero]
  exact hf j hj

/-- For `f` of degree `≥ 1` whose Hasse derivatives have eventually constant values along a pseudo Cauchy sequence `a`, the sequence `f (a n)` is eventually pseudo Cauchy: `v (f (a n) - f (a m)) = δ m` for `N ≤ m < n`, with `δ` strictly decreasing. -/
theorem IsPseudoCauchy.exists_strictAnti_sub (ha : IsPseudoCauchy v a) {f : K[X]}
    (hf : 0 < f.natDegree) (hH : HasseConst v a f) :
    ∃ δ : ι → Γ₀, StrictAnti δ ∧ ∃ N, ∀ m n, N ≤ m → m < n →
      v (f.eval (a n) - f.eval (a m)) = δ m := by
  obtain ⟨c, hc, j, hj, hev⟩ := exists_eventually_valuation_eval_sub_eval v ha.gap_strictAnti hf
    (fun j => evalVal v a (hasseDeriv j f)) fun j hj => (hH j hj).eventually_eq
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  exact ⟨_, strictAnti_const_mul_pow ha.gap_strictAnti hc (by omega), N,
    fun m n hm hmn => hN m hm (a n) (ha.valuation_sub_eq_gap hmn)⟩

/-- **Lemma 8 of [Kap42].** For `f` whose Hasse derivatives of order `j ≥ 1` have eventually constant values along a pseudo Cauchy sequence `a`, the value `v (f (a n))` is eventually constant or eventually a strictly decreasing sequence. -/
theorem IsPseudoCauchy.valEventuallyConst_or_strictAnti (ha : IsPseudoCauchy v a) {f : K[X]}
    (hH : HasseConst v a f) :
    ValEventuallyConst v a f ∨ ∃ δ : ι → Γ₀, StrictAnti δ ∧ ∀ᶠ n in atTop, v (f.eval (a n)) = δ n := by
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · rw [eq_C_of_natDegree_eq_zero h0]
    exact Or.inl (valEventuallyConst_C _)
  obtain ⟨δ, hδ, N, hN⟩ := ha.exists_strictAnti_sub hpos hH
  rcases eventually_const_or_eq v hN hδ 0 with ⟨M, c, hM⟩ | h
  · exact Or.inl ⟨c, eventually_atTop.2 ⟨M, fun n hn => by
      rw [← (hM n hn).1, zero_sub, v.map_neg]⟩⟩
  · exact Or.inr ⟨δ, hδ, eventually_atTop.2 ⟨N, fun n hn => by
      rw [← h n hn, zero_sub, v.map_neg]⟩⟩

/-- **The approximation.** Let the value of `f` and of its Hasse derivatives of order `j ≥ 1` be eventually constant along a pseudo Cauchy sequence `a`, and let the eventual value of `f` be `≠ 0`. Then eventually the value of `f - f (a n)` is eventually constant, with an eventual value smaller than that of `f`. -/
theorem IsPseudoCauchy.eventually_evalVal_sub_lt (ha : IsPseudoCauchy v a) {f : K[X]}
    (hH : HasseConst v a f) (hf : ValEventuallyConst v a f) (hne : evalVal v a f ≠ 0) :
    ∀ᶠ n in atTop, ValEventuallyConst v a (f - C (f.eval (a n))) ∧
      evalVal v a (f - C (f.eval (a n))) < evalVal v a f := by
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · refine Eventually.of_forall fun n => ?_
    have hz : f - C (f.eval (a n)) = C 0 := by
      conv_lhs => rw [eq_C_of_natDegree_eq_zero h0]
      simp
    rw [hz, evalVal_C, v.map_zero]
    exact ⟨valEventuallyConst_C _, zero_lt_iff.2 hne⟩
  obtain ⟨δ, hδ, N, hN⟩ := ha.exists_strictAnti_sub hpos hH
  have hval : ∀ n, N ≤ n → ∀ᶠ m in atTop, v ((f - C (f.eval (a n))).eval (a m)) = δ n :=
    fun n hn => eventually_atTop.2 ⟨succ n, fun m hm => by
      rw [eval_sub, eval_C, hN n m hn (succ_le_iff.1 hm)]⟩
  have hlt : ∀ᶠ n in atTop, δ n < evalVal v a f := by
    refine (eventually_lt_and_eq v (y := fun n => f.eval (a (succ n))) (w := fun n => f.eval (a n))
      hδ (eventually_atTop.2 ⟨N, fun n hn => hN n (succ n) hn (lt_succ n)⟩)
      hf.eventually_eq
      ((tendsto_atTop_mono le_succ tendsto_id).eventually hf.eventually_eq)).2
  filter_upwards [hlt, eventually_ge_atTop N] with n hn hNn
  exact ⟨⟨_, hval n hNn⟩, by rw [evalVal_eq (hval n hNn)]; exact hn⟩

end Sequence

section Extension

variable {ι K L Γ₀ : Type*} [LinearOrder ι] [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] [Field K]
  [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀}
  {u : Valuation L Γ₀} {a : ι → K}

/-- **The value at a pseudo limit.** Let `(L, u)` extend `(K, v)`, let `a` be pseudo Cauchy, and let `x ∈ L` be a pseudo limit of `a`. Let the value of `f` and of its Hasse derivatives of order `j ≥ 1` be eventually constant along `a`. Then `u (f(x))` is the eventual value of `v (f (a n))`. -/
theorem IsPseudoCauchy.valuation_aeval_eq_evalVal (hu : Extends v u) (ha : IsPseudoCauchy v a)
    {x : L} (hx : IsPseudoLimit u (fun n => algebraMap K L (a n)) x) {f : K[X]}
    (hH : HasseConst v a f) (hf : ValEventuallyConst v a f) :
    u (aeval x f) = evalVal v a f := by
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · rw [eq_C_of_natDegree_eq_zero h0, aeval_C, hu, evalVal_C]
  have hx' := (ha.isPseudoLimit_map_iff hu).1 hx
  have hmap : ∀ (g : K[X]) (n : ι),
      u ((g.map (algebraMap K L)).eval (algebraMap K L (a n))) = v (g.eval (a n)) := fun g n => by
    rw [eval_map, eval₂_at_apply, hu]
  have hdeg : (f.map (algebraMap K L)).natDegree = f.natDegree := natDegree_map_eq_of_injective (algebraMap K L).injective f
  obtain ⟨c, hc, j, hj, hev⟩ := exists_eventually_valuation_eval_sub_eval u
    (b := fun n => algebraMap K L (a n)) ha.gap_strictAnti (f := f.map (algebraMap K L))
    (by rw [hdeg]; exact hpos) (fun j => evalVal v a (hasseDeriv j f)) fun j hj => by
      rw [hdeg] at hj
      filter_upwards [(hH j hj).eventually_eq] with n hn
      rw [hasseDeriv_map, hmap, hn]
  have key := eventually_lt_and_eq u (y := fun _ => (f.map (algebraMap K L)).eval x)
    (w := fun n => (f.map (algebraMap K L)).eval (algebraMap K L (a n)))
    (strictAnti_const_mul_pow ha.gap_strictAnti hc (by omega))
    (hev.mono fun n hn => hn x (hx' n))
    (hf.eventually_eq.mono fun n hn => by rw [hmap, hn]) (Eventually.of_forall fun _ => rfl)
  rw [aeval_def, ← eval_map]
  exact key.1

/-- At a pseudo limit `x`, the element `f(x)` is approximated by `f (a n)`: eventually `u (f(x) - f (a n)) < u (f(x))`, if `u (f(x)) ≠ 0`. -/
theorem IsPseudoCauchy.eventually_valuation_aeval_sub_lt (hu : Extends v u)
    (ha : IsPseudoCauchy v a) {x : L} (hx : IsPseudoLimit u (fun n => algebraMap K L (a n)) x)
    {f : K[X]} (hH : HasseConst v a f) (hf : ValEventuallyConst v a f)
    (hne : evalVal v a f ≠ 0) :
    ∀ᶠ n in atTop, u (aeval x f - algebraMap K L (f.eval (a n))) < u (aeval x f) := by
  filter_upwards [ha.eventually_evalVal_sub_lt hH hf hne] with n hn
  rw [ha.valuation_aeval_eq_evalVal hu hx hH hf, ← aeval_C, ← map_sub,
    ha.valuation_aeval_eq_evalVal hu hx (hH.sub_C _) hn.1]
  exact hn.2

end Extension

end Singularity.Kaplansky
