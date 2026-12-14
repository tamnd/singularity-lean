/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5SettingSRoot
import Singularity.Valuation.DominantIndexPower
import Singularity.Valuation.T5OstrowskiImmediate

/-!
# The theorem of Ostrowski for immediate extensions and part 6 of Proposition 3.59.4

This file is about the hypothesis `Singularity.T5SettingS.OstrowskiImmediate` of `Singularity.Valuation.T5SettingSRoot`. It proves part 6 of Proposition 3.59.4 of Volume 9 of the handbook without this hypothesis, and it proves the theorem of Ostrowski for immediate simple extensions when the degree is prime to the residue characteristic, by the mean of the conjugates. The case where the residue characteristic divides the degree is the named statement `OstrowskiDvdCase`. It holds (`ostrowskiDvdCase_holds`), since `Singularity.Valuation.T5OstrowskiImmediate` proves the full theorem of Ostrowski (`Singularity.T5SettingS.ostrowskiImmediate_holds`) from Theorem 4.4.4 of Volume 10.

The field `Ω` is algebraically closed, `W` is a valuation subring of `Ω`, and `p` is the characteristic exponent of the residue field of `W`. The values are in multiplicative notation: a smaller value means that two elements are nearer.

1. **The mean of the conjugates** (`exists_best_approximation`). Let `W ∩ H` be henselian, and let `x` be integral over `H` of degree `m` with `v(m) = 1`. The conjugates `x_1, ..., x_m` of `x` over `H` have the same distance `v(x_j - b) = v(x - b)` to each `b ∈ H`. Their mean `a = (x_1 + ... + x_m) / m` is in `H`, and `m (a - b)` is the sum of the `x_j - b`. So `v(a - b) ≤ v(x - b)` and `v(x - a) ≤ v(x - b)`. Thus `a` is a best approximation of `x` in `H`.
2. **No best approximation in an immediate extension** (`mem_of_best_approximation`). Let `H(x)/H` be immediate and `x ∉ H`. For `a ∈ H` there is `e ∈ H` with `v(x - a) = v(e)`, and there is `f ∈ H` with `v((x - a) / e - f) < 1`. Then `v(x - a - f e) < v(x - a)`. So `x` has no best approximation in `H`.
3. **A degree prime to `p`** (`mem_of_valuation_natDegree_eq_one` and `natDegree_minpoly_eq_one`). From parts 1 and 2: if `H` is henselian, `H(x)/H` is immediate and `p` does not divide the degree `m`, then `v(m) = 1` and `x ∈ H`. So `m = 1`. If the residue field has characteristic `0`, then this gives the theorem of Ostrowski with `p = 1` (`ostrowskiImmediate_of_charZero`). In general it reduces the theorem to the case `p ∣ m` (`ostrowskiImmediate_of_dvdCase`).
4. **Part 6 of Proposition 3.59.4** (`SettingS.exists_eq_prime_pow_holds`). This is the argument of Kaplansky on the Hasse derivatives, and it does not use the theorem of Ostrowski. In Setting S, let `G` be `g` over `Eʰ`, let `η` be a root of `g` that is a limit of `c`, and let `γ_n = v(t - c n) = v(η - c n)`. The values `γ_n` decrease strictly. For `k ≥ 1` the Hasse derivative `G_k` has degree `< d`, so its value `β_k` along `c` is eventually constant (part 2 of Proposition 3.59.4), and `G_d = 1`. Two values `β_k γ_n ^ k` and `β_l γ_n ^ l` with `k ≠ l` are eventually different. The Taylor formula `0 - G(c n) = Σ_{k ≥ 1} G_k(c n) (η - c n) ^ k` and `v(G(c n)) = γ_n ^ d` give `β_i γ_n ^ i ≤ γ_n ^ d`. Let `0 < i < d` with `v(C(d, i)) = 1`, and let `h = G_i`. The Hasse derivatives of `h` are `h_j = C(i + j, j) G_{i+j}`, so the Taylor term of index `d - i` of `h` has the value `γ_n ^ (d - i)`. Part 5 of Proposition 3.59.4 gives `v(h(η) - h(c n)) < v(h(c n)) = β_i`. So `γ_n ^ (d - i) < β_i`, and `γ_n ^ d < β_i γ_n ^ i`, which is a contradiction (`SettingS.valuation_choose_ne_one`). If `d` is not a power of `p`, then such an `i` exists: by the theorem of Lucas, `i = p ^ j` for some `j` if `p` is prime (`Singularity.exists_pow_lt_not_dvd_choose`), and `i = 1` if `p = 1`. So `d = p ^ e`, and `e ≥ 1` because `d ≥ 2`.

## Main results

* `exists_best_approximation` and `mem_of_best_approximation`: parts 1 and 2.
* `mem_of_valuation_natDegree_eq_one` and `natDegree_minpoly_eq_one`: part 3, the theorem of Ostrowski when `p` does not divide the degree.
* `ostrowskiImmediate_of_charZero`: the theorem of Ostrowski (`OstrowskiImmediate 1 K W`) when the residue field has characteristic `0`.
* `OstrowskiDvdCase`: the case `p ∣ m` of the theorem of Ostrowski, as a named statement.
* `ostrowskiImmediate_of_dvdCase`: `OstrowskiDvdCase K W` gives `OstrowskiImmediate p K W` with `p` the characteristic exponent of the residue field.
* `ostrowskiDvdCase_holds`: `OstrowskiDvdCase K W` holds, from `Singularity.T5SettingS.ostrowskiImmediate_holds`.
* `SettingS.valuation_choose_ne_one`: in Setting S, `v(C(d, i)) ≠ 1` for each `0 < i < d`.
* `SettingS.exists_eq_prime_pow_holds`: part 6 of Proposition 3.59.4 without a hypothesis. In Setting S, `d = p ^ e` with `e ≥ 1`.

## Remarks

* The proof of `ostrowskiImmediate_holds` in `Singularity.Valuation.T5OstrowskiImmediate` uses the multiplicativity of the defect (Theorem 4.4.4 of Volume 10), not the mean of the conjugates. So the parts 1 to 3 of this file are not needed for it, and they give a second proof when `p` does not divide the degree.

## References

* The handbook, Volume 9, Proposition 3.59.4, part 6 (the degree of `g`).
* The handbook, Volume 3, Theorem 3.1.4 (Ostrowski).
* I. Kaplansky, "Maximal fields with valuations", Duke Math. J. 9 (1942), Lemma 8 and Theorem 3.
* F.-V. Kuhlmann, "Valuation theory", book in preparation, the lemma of Ostrowski.
-/

open Polynomial IntermediateField Finset Filter

namespace Singularity

namespace T5Ostrowski

open T5SettingS

/-! ### Values of sums -/

section Values

variable {Ω Γ₀ : Type*} [Field Ω] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation Ω Γ₀)

/-- **A sum with distinct values.** Let the nonzero values of the terms `f i` with `i ∈ s` be different from the values of the other terms. Then the value of each term is at most the value of the sum. -/
theorem valuation_le_sum_of_ne {ι : Type*} {s : Finset ι} {f : ι → Ω}
    (hne : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v (f i) ≠ 0 → v (f i) ≠ v (f j)) {i : ι} (hi : i ∈ s) :
    v (f i) ≤ v (∑ j ∈ s, f j) := by
  classical
  obtain ⟨k, hk, hmax⟩ := s.exists_max_image (fun j => v (f j)) ⟨i, hi⟩
  rcases eq_or_ne (v (f k)) 0 with h0 | h0
  · calc v (f i) ≤ v (f k) := hmax i hi
      _ = 0 := h0
      _ ≤ v (∑ j ∈ s, f j) := zero_le
  · rw [Valuation.map_sum_eq_of_lt v hk fun j hj => ?_]
    · exact hmax i hi
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hj
    exact lt_of_le_of_ne (hmax j hj.1) (hne k hk j hj.1 (Ne.symm hj.2) h0).symm

/-- **The terms of a sum with distinct values.** Let `v (f k) = b k * x ^ k` for each `k ∈ s`, and let each value `b k * x ^ k` with `b k ≠ 0` be different from the other values `b l * x ^ l`. Then `b k * x ^ k ≤ v (Σ f)` for each `k ∈ s`. -/
theorem mul_pow_le_valuation_sum {s : Finset ℕ} {f : ℕ → Ω} {b : ℕ → Γ₀} {x : Γ₀}
    (hf : ∀ k ∈ s, v (f k) = b k * x ^ k)
    (hne : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → b k ≠ 0 → b k * x ^ k ≠ b l * x ^ l) {k : ℕ}
    (hk : k ∈ s) : b k * x ^ k ≤ v (∑ l ∈ s, f l) := by
  rw [← hf k hk]
  refine valuation_le_sum_of_ne v (fun i hi j hj hij h0 => ?_) hk
  rw [hf i hi] at h0
  rw [hf i hi, hf j hj]
  exact hne i hi j hj hij (left_ne_zero_of_mul h0)

/-- **A sum with a common bound.** If `v a ≤ r` for each `a ∈ s`, then `v (Σ s) ≤ r`. -/
theorem valuation_multiset_sum_le (s : Multiset Ω) {r : Γ₀} (h : ∀ a ∈ s, v a ≤ r) :
    v s.sum ≤ r := by
  revert h
  refine Multiset.induction_on s (fun _ => ?_) (fun a s ih h => ?_)
  · rw [Multiset.sum_zero, map_zero]
    exact zero_le
  · rw [Multiset.sum_cons]
    exact v.map_add_le (h a (Multiset.mem_cons.2 (Or.inl rfl)))
      (ih fun b hb => h b (Multiset.mem_cons.2 (Or.inr hb)))

end Values

/-! ### Two values meet at most once -/

section Meet

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **Two values meet at most once.** Let `γ` be strictly decreasing with nonzero values, let `b ≠ 0` and `i ≠ j`. Then `b * γ n ^ i ≠ b' * γ n ^ j` for all large `n`. -/
theorem eventually_mul_pow_ne_of_strictAnti {γ : ℕ → Γ₀} (hγ : StrictAnti γ)
    (hγ0 : ∀ n, γ n ≠ 0) {b b' : Γ₀} (hb : b ≠ 0) {i j : ℕ} (hij : i ≠ j) :
    ∀ᶠ n in atTop, b * γ n ^ i ≠ b' * γ n ^ j := by
  have key : ∀ {a a' : Γ₀} {k l : ℕ} {x y : Γ₀}, k < l → a' ≠ 0 → x ≠ 0 → y ≠ 0 → y < x →
      a * x ^ k = a' * x ^ l → a * y ^ k = a' * y ^ l → False := by
    intro a a' k l x y hkl ha' hx hy hyx hx' hy'
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hkl
    have e : ∀ z : Γ₀, z ≠ 0 → a * z ^ k = a' * z ^ (k + m + 1) → a = a' * z ^ (m + 1) :=
      fun z hz h => by
        apply mul_right_cancel₀ (pow_ne_zero k hz)
        rw [h, mul_assoc, ← pow_add, show m + 1 + k = k + m + 1 by omega]
    have h := mul_left_cancel₀ ha' ((e y hy hy').symm.trans (e x hx hx'))
    exact (pow_lt_pow_left₀ hyx zero_le (Nat.succ_ne_zero m)).ne h
  by_cases h : ∃ n₀, b * γ n₀ ^ i = b' * γ n₀ ^ j
  · obtain ⟨n₀, h₀⟩ := h
    have hb' : b' ≠ 0 := by
      rintro rfl
      rw [zero_mul] at h₀
      exact mul_ne_zero hb (pow_ne_zero i (hγ0 n₀)) h₀
    refine eventually_atTop.2 ⟨n₀ + 1, fun n hn hn' => ?_⟩
    have hlt : γ n < γ n₀ := hγ (by omega)
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact key hij hb' (hγ0 n₀) (hγ0 n) hlt h₀ hn'
    · exact key hij hb (hγ0 n₀) (hγ0 n) hlt h₀.symm hn'.symm
  · push Not at h
    exact Eventually.of_forall h

/-- **Distinct values for all large `n`.** Let `γ` be strictly decreasing with nonzero values, and let `s` be a finite set of indices. Then for all large `n`, each value `b k * γ n ^ k` with `k ∈ s` and `b k ≠ 0` is different from the values `b l * γ n ^ l` with `l ∈ s` and `l ≠ k`. -/
theorem eventually_pairwise_mul_pow_ne {γ : ℕ → Γ₀} (hγ : StrictAnti γ) (hγ0 : ∀ n, γ n ≠ 0)
    (b : ℕ → Γ₀) (s : Finset ℕ) :
    ∀ᶠ n in atTop, ∀ k ∈ s, ∀ l ∈ s, k ≠ l → b k ≠ 0 → b k * γ n ^ k ≠ b l * γ n ^ l := by
  refine (eventually_all_finset s).2 fun k _ => (eventually_all_finset s).2 fun l _ => ?_
  by_cases hkl : k = l
  · exact Eventually.of_forall fun _ h => absurd hkl h
  by_cases hb : b k = 0
  · exact Eventually.of_forall fun _ _ h => absurd hb h
  exact (eventually_mul_pow_ne_of_strictAnti hγ hγ0 hb hkl).mono fun _ h _ _ => h

end Meet

/-! ### The Taylor formula and the residue field -/

section Taylor

variable {Ω : Type*} [Field Ω]

/-- **The Taylor formula in `Ω`.** For `f` over a field `R ⊆ Ω`, `a, b ∈ Ω` and `N ≥ deg f`, `f(b) - f(a) = Σ_{1 ≤ k ≤ N} f_k(a) (b - a) ^ k`, with `f_k` the `k`-th Hasse derivative of `f`. -/
theorem aeval_sub_aeval_eq_sum_hasseDeriv {R : Type*} [Field R] [Algebra R Ω] (f : R[X]) {N : ℕ}
    (hN : f.natDegree ≤ N) (a b : Ω) :
    aeval b f - aeval a f = ∑ k ∈ Icc 1 N, aeval a (hasseDeriv k f) * (b - a) ^ k := by
  have h := eval_sub_eval_eq_sum_hasseDeriv (f.map (algebraMap R Ω))
    (natDegree_map_le.trans hN) a b
  rw [eval_map_algebraMap, eval_map_algebraMap] at h
  rw [h]
  refine sum_congr rfl fun k _ => ?_
  rw [hasseDeriv_map, eval_map_algebraMap]

/-- **A sum of differences.** `Σ_{r ∈ s} (r - b) = Σ s - |s| b`. -/
theorem multiset_sum_map_sub (s : Multiset Ω) (b : Ω) :
    (s.map fun r => r - b).sum = s.sum - (Multiset.card s : Ω) * b := by
  refine Multiset.induction_on s (by simp) fun a s ih => ?_
  rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.sum_cons, Multiset.card_cons]
  push_cast
  ring

/-- **A unit of the residue field.** If the image of `n` in the residue field of `W` is not `0`, then `v(n) = 1`. -/
theorem valuation_natCast_eq_one_of_residue (W : ValuationSubring Ω) {n : ℕ}
    (hn : (n : IsLocalRing.ResidueField W) ≠ 0) : W.valuation (n : Ω) = 1 := by
  have hu : IsUnit (n : W) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast]
    exact hn
  have h := (W.valuation_eq_one_iff (n : W)).1 hu
  simpa using h

/-- **Prime to the characteristic exponent.** In a field `k` of characteristic exponent `p`, a natural number `n ≠ 0` with `p ∤ n` is not `0`. -/
theorem natCast_ne_zero_of_not_dvd (k : Type*) [Field k] {n : ℕ} (hn0 : n ≠ 0)
    (hn : ¬ ringExpChar k ∣ n) : (n : k) ≠ 0 := by
  obtain ⟨q, hq⟩ := ExpChar.exists k
  cases hq with
  | zero => exact Nat.cast_ne_zero.2 hn0
  | prime hp =>
    rw [ringExpChar.eq_iff.2 (ExpChar.prime hp : ExpChar k q)] at hn
    rwa [Ne, CharP.cast_eq_zero_iff k q]

/-- **A binomial coefficient prime to `p`.** Let `k` be a field of characteristic exponent `p`, and let `d ≥ 2` be not a power of `p`. Then some `0 < i < d` has `C(d, i) ≠ 0` in `k`. If `p` is prime, then `i` is a power of `p` (the theorem of Lucas). If `p = 1`, then `i = 1`. -/
theorem exists_choose_ne_zero (k : Type*) [Field k] {d : ℕ} (hd : 2 ≤ d)
    (hpow : ¬ ∃ e, d = ringExpChar k ^ e) : ∃ i, 0 < i ∧ i < d ∧ (d.choose i : k) ≠ 0 := by
  obtain ⟨q, hq⟩ := ExpChar.exists k
  cases hq with
  | zero =>
    refine ⟨1, one_pos, by omega, ?_⟩
    rw [Nat.choose_one_right]
    exact Nat.cast_ne_zero.2 (by omega)
  | prime hp =>
    rw [ringExpChar.eq_iff.2 (ExpChar.prime hp : ExpChar k q)] at hpow
    obtain ⟨j, hj, hdvd⟩ := exists_pow_lt_not_dvd_choose hp (by omega) hpow
    exact ⟨q ^ j, pow_pos hp.pos j, hj, by rwa [Ne, CharP.cast_eq_zero_iff k q]⟩

end Taylor

/-! ### A degree prime to `p` -/

section General

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (W : ValuationSubring Ω)

/-- **The mean of the conjugates is a best approximation** (part 1). Let `W ∩ H` be henselian, and let `x` be integral over `H` of degree `m` with `v(m) = 1`. Then the mean `a` of the conjugates of `x` over `H` is in `H`, and `v(x - a) ≤ v(x - b)` for each `b ∈ H`. -/
theorem exists_best_approximation {H : IntermediateField K Ω}
    [HenselianLocalRing (W.comap (algebraMap H Ω))] {x : Ω} (hx : IsIntegral H x)
    (hm : W.valuation ((minpoly H x).natDegree : Ω) = 1) :
    ∃ a ∈ H, ∀ b ∈ H, W.valuation (x - a) ≤ W.valuation (x - b) := by
  have hmon : ((minpoly H x).map (algebraMap H Ω)).Monic := (minpoly.monic hx).map _
  have hs : ((minpoly H x).map (algebraMap H Ω)).roots.sum =
      -(algebraMap H Ω (minpoly H x).nextCoeff) := by
    rw [← nextCoeff_map (algebraMap H Ω).injective,
      (IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic hmon, neg_neg]
  have hcard : (Multiset.card ((minpoly H x).map (algebraMap H Ω)).roots : Ω) =
      ((minpoly H x).natDegree : Ω) := by
    rw [card_roots_map]
  have hm0 : ((minpoly H x).natDegree : Ω) ≠ 0 := fun h => by
    rw [h, map_zero] at hm
    exact zero_ne_one hm
  refine ⟨((minpoly H x).map (algebraMap H Ω)).roots.sum / (minpoly H x).natDegree, ?_,
    fun b hb => ?_⟩
  · rw [hs]
    exact div_mem (neg_mem (minpoly H x).nextCoeff.2) (_root_.natCast_mem H _)
  · have hroot : ∀ r ∈ ((minpoly H x).map (algebraMap H Ω)).roots,
        W.valuation (r - b) ≤ W.valuation (x - b) := fun r hr => by
      have hconj : IsConjRoot H x r :=
        isConjRoot_of_aeval_eq_zero hx ((mem_roots_iff (minpoly.ne_zero hx)).1 hr)
      rw [Valuation.map_sub_swap, valuation_sub_eq_of_isConjRoot W hx hconj hb,
        Valuation.map_sub_swap]
    have hab : W.valuation (((minpoly H x).map (algebraMap H Ω)).roots.sum /
        (minpoly H x).natDegree - b) ≤ W.valuation (x - b) := by
      have he : ((minpoly H x).map (algebraMap H Ω)).roots.sum / (minpoly H x).natDegree - b =
          (((minpoly H x).map (algebraMap H Ω)).roots.map fun r => r - b).sum /
            (minpoly H x).natDegree := by
        rw [multiset_sum_map_sub, hcard, eq_div_iff hm0, sub_mul, div_mul_cancel₀ _ hm0]
        ring
      rw [he, map_div₀, hm, div_one]
      refine valuation_multiset_sum_le _ _ fun y hy => ?_
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
      exact hroot r hr
    calc W.valuation (x - ((minpoly H x).map (algebraMap H Ω)).roots.sum /
          (minpoly H x).natDegree) =
        W.valuation ((x - b) - (((minpoly H x).map (algebraMap H Ω)).roots.sum /
          (minpoly H x).natDegree - b)) := by ring_nf
      _ ≤ max (W.valuation (x - b)) (W.valuation (((minpoly H x).map
          (algebraMap H Ω)).roots.sum / (minpoly H x).natDegree - b)) :=
        W.valuation.map_sub _ _
      _ ≤ W.valuation (x - b) := max_le le_rfl hab

omit [IsAlgClosed Ω] in
/-- **No best approximation in an immediate extension** (part 2). Let `H(x)/H` be immediate, let `a ∈ H`, and let `v(x - a) ≤ v(x - b)` for each `b ∈ H`. Then `x ∈ H`. -/
theorem mem_of_best_approximation {H : IntermediateField K Ω} {x : Ω}
    (hI : IsImmediateOver W H ((adjoin H {x}).restrictScalars K)) {a : Ω} (ha : a ∈ H)
    (hbest : ∀ b ∈ H, W.valuation (x - a) ≤ W.valuation (x - b)) : x ∈ H := by
  by_contra hx
  have hxa : x - a ≠ 0 := sub_ne_zero.2 fun h => hx (h ▸ ha)
  have hmemL : ∀ y ∈ H, y ∈ (adjoin H {x}).restrictScalars K := fun y hy => by
    rw [mem_restrictScalars]
    exact (adjoin H {x}).algebraMap_mem ⟨y, hy⟩
  have hxL : x ∈ (adjoin H {x}).restrictScalars K := by
    rw [mem_restrictScalars]
    exact mem_adjoin_simple_self H x
  have hzL : x - a ∈ (adjoin H {x}).restrictScalars K := sub_mem hxL (hmemL a ha)
  obtain ⟨e, he, hev⟩ := hI.1 (x - a) hzL
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [map_zero] at hev
    exact hxa ((Valuation.zero_iff _).1 hev)
  have hve : W.valuation e ≠ 0 := (Valuation.ne_zero_iff _).2 he0
  have hq : W.valuation ((x - a) / e) = 1 := by
    rw [map_div₀, hev, div_self hve]
  obtain ⟨f, hf, hlt⟩ := hI.2 _ (div_mem hzL (hmemL e he)) hq
  have key : W.valuation (x - (a + f * e)) < W.valuation (x - a) := by
    have h1 : x - (a + f * e) = ((x - a) / e - f) * e := by
      rw [sub_mul, div_mul_cancel₀ _ he0]
      ring
    rw [h1, map_mul, hev]
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 hve) hlt
  exact absurd (hbest _ (add_mem ha (mul_mem hf he))) (not_le.2 key)

/-- **A degree with a unit value** (part 3). Let `W ∩ H` be henselian, let `x` be integral over `H`, let `H(x)/H` be immediate, and let `v(m) = 1` for the degree `m` of `x` over `H`. Then `x ∈ H`. -/
theorem mem_of_valuation_natDegree_eq_one {H : IntermediateField K Ω}
    (hH : IsHenselianIn W.valuation H) {x : Ω} (hx : IsIntegral H x)
    (hI : IsImmediateOver W H ((adjoin H {x}).restrictScalars K))
    (hm : W.valuation ((minpoly H x).natDegree : Ω) = 1) : x ∈ H := by
  have : HenselianLocalRing (W.comap (algebraMap H Ω)) := by
    unfold IsHenselianIn at hH
    rwa [ValuationSubring.valuationSubring_valuation] at hH
  obtain ⟨a, ha, hbest⟩ := exists_best_approximation W hx hm
  exact mem_of_best_approximation W hI ha hbest

/-- **The theorem of Ostrowski for a degree prime to `p`** (part 3). Let `p` be the characteristic exponent of the residue field of `W`, let `H` be henselian, let `x` be integral over `H`, and let `H(x)/H` be immediate. If `p` does not divide the degree of `x` over `H`, then this degree is `1`. -/
theorem natDegree_minpoly_eq_one {H : IntermediateField K Ω} (hH : IsHenselianIn W.valuation H)
    {x : Ω} (hx : IsIntegral H x) (hI : IsImmediateOver W H ((adjoin H {x}).restrictScalars K))
    (hp : ¬ ringExpChar (IsLocalRing.ResidueField W) ∣ (minpoly H x).natDegree) :
    (minpoly H x).natDegree = 1 := by
  have hm := valuation_natCast_eq_one_of_residue W
    (natCast_ne_zero_of_not_dvd _ (minpoly.natDegree_pos hx).ne' hp)
  exact minpoly.natDegree_eq_one_iff.2 ⟨⟨x, mem_of_valuation_natDegree_eq_one W hH hx hI hm⟩, rfl⟩

/-- **The theorem of Ostrowski in residue characteristic `0`.** If the residue field of `W` has characteristic `0`, then each immediate simple extension of a henselian intermediate field has degree `1 = 1 ^ e`. Then the characteristic exponent of the residue field is `1`. -/
theorem ostrowskiImmediate_of_charZero [CharZero (IsLocalRing.ResidueField W)] :
    OstrowskiImmediate 1 K W where
  natDegree_minpoly H hH x hx hI := by
    refine ⟨0, ?_⟩
    rw [pow_zero]
    have hm := valuation_natCast_eq_one_of_residue W
      (Nat.cast_ne_zero.2 (minpoly.natDegree_pos hx).ne' :
        ((minpoly H x).natDegree : IsLocalRing.ResidueField W) ≠ 0)
    exact minpoly.natDegree_eq_one_iff.2
      ⟨⟨x, mem_of_valuation_natDegree_eq_one W hH hx hI hm⟩, rfl⟩

end General

/-! ### The case `p ∣ m` -/

/-- **The case `p ∣ m` of the theorem of Ostrowski.** Let `p` be the characteristic exponent of the residue field of `W`. For each henselian intermediate field `H` of `Ω/K` and each `x` integral over `H` with `H(x)/H` immediate, if `p` divides the degree of `x` over `H`, then this degree is a power of `p`.

It is a named statement, not an axiom, and it holds (`ostrowskiDvdCase_holds`). The case where `p` does not divide the degree is proved here by the mean of the conjugates (`natDegree_minpoly_eq_one`), and in residue characteristic `0` the full theorem follows (`ostrowskiImmediate_of_charZero`). -/
structure OstrowskiDvdCase (K : Type*) {Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (W : ValuationSubring Ω) : Prop where
  /-- A degree divisible by `p` is a power of `p`. -/
  natDegree_minpoly : ∀ H : IntermediateField K Ω, IsHenselianIn W.valuation H → ∀ x : Ω,
    IsIntegral H x → IsImmediateOver W H ((adjoin H {x}).restrictScalars K) →
      ringExpChar (IsLocalRing.ResidueField W) ∣ (minpoly H x).natDegree →
        ∃ e : ℕ, (minpoly H x).natDegree = ringExpChar (IsLocalRing.ResidueField W) ^ e

/-- **The reduction to the case `p ∣ m`.** The statement `OstrowskiDvdCase K W` gives the theorem of Ostrowski `OstrowskiImmediate p K W`, with `p` the characteristic exponent of the residue field of `W`. If `p` does not divide the degree, then the degree is `1 = p ^ 0` (`natDegree_minpoly_eq_one`). -/
theorem ostrowskiImmediate_of_dvdCase {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] {W : ValuationSubring Ω} (h : OstrowskiDvdCase K W) :
    OstrowskiImmediate (ringExpChar (IsLocalRing.ResidueField W)) K W where
  natDegree_minpoly H hH x hx hI := by
    by_cases hp : ringExpChar (IsLocalRing.ResidueField W) ∣ (minpoly H x).natDegree
    · exact h.natDegree_minpoly H hH x hx hI hp
    · exact ⟨0, by rw [pow_zero]; exact natDegree_minpoly_eq_one W hH hx hI hp⟩

/-- **The case `p ∣ m` holds.** It is a special case of the theorem of Ostrowski `Singularity.T5SettingS.ostrowskiImmediate_holds`, proved from Theorem 4.4.4 of Volume 10. -/
theorem ostrowskiDvdCase_holds {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (W : ValuationSubring Ω) : OstrowskiDvdCase K W where
  natDegree_minpoly H hH x hx hI _ :=
    (ostrowskiImmediate_holds (K := K) W).natDegree_minpoly H hH x hx hI

/-! ### Part 6 of Proposition 3.59.4 -/

namespace SettingS

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {W : ValuationSubring Ω}
  {E : IntermediateField K Ω} {t : Ω} {c : ℕ → Ω} {g : E[X]}

/-- **The Hasse derivatives have eventually constant values.** In Setting S, for each `k ≥ 1` the value of the `k`-th Hasse derivative of `g` over `Eʰ` along `c` is eventually constant, because its degree is `< d` (part 2 of Proposition 3.59.4). -/
theorem exists_eventually_valuation_hasseDeriv_eq (S : T5SettingS.SettingS W E t c g) {k : ℕ}
    (hk : 0 < k) : ∃ κ, ∀ᶠ n in atTop,
      W.valuation (aeval (c n) (hasseDeriv k (mapHenselization W g))) = κ := by
  by_cases h0 : hasseDeriv k (mapHenselization W g) = 0
  · exact ⟨0, Eventually.of_forall fun n => by rw [h0, map_zero, map_zero]⟩
  · refine (isEventuallyConstValue_iff W _ _).1 (S.isEventuallyConstValue_of_natDegree_lt h0 ?_)
    have h1 := natDegree_hasseDeriv_le (mapHenselization W g) k
    have h2 := S.two_le_natDegree
    rw [natDegree_mapHenselization] at h1
    omega

/-- **The top Hasse derivative.** In Setting S, the `d`-th Hasse derivative of `g` over `Eʰ` is `1`, because `g` is monic of degree `d`. -/
theorem aeval_hasseDeriv_natDegree (S : T5SettingS.SettingS W E t c g) (x : Ω) :
    aeval x (hasseDeriv g.natDegree (mapHenselization W g)) = 1 := by
  have hm : (mapHenselization W g).Monic := S.monic.map _
  have h := hasseDeriv_natDegree_eq_C (f := mapHenselization W g)
  rw [natDegree_mapHenselization, hm.leadingCoeff] at h
  rw [h, aeval_C, map_one]

/-- **No binomial coefficient of `d` has the value `1`** (the argument of Kaplansky). In Setting S, `v(C(d, i)) ≠ 1` for each `0 < i < d`. -/
theorem valuation_choose_ne_one (S : T5SettingS.SettingS W E t c g) {i : ℕ} (hi0 : 0 < i)
    (hid : i < g.natDegree) : W.valuation (g.natDegree.choose i : Ω) ≠ 1 := by
  intro hv
  obtain ⟨η, hη, hlim⟩ := S.exists_isPseudoLimit_root
  have hγ : StrictAnti fun n => W.valuation (t - c n) :=
    S.isPseudoLimit.strictAnti S.isPseudoCauchy
  have hγ0 : ∀ n, W.valuation (t - c n) ≠ 0 := fun n =>
    (Valuation.ne_zero_iff _).2 (S.sub_ne_zero_of_mem (S.mem n))
  have hηc : ∀ n, W.valuation (η - c n) = W.valuation (t - c n) := fun n =>
    T5SettingS.IsPseudoLimit.valuation_sub_eq W hlim S.isPseudoLimit n
  -- the eventual values of the Hasse derivatives
  have hβ : ∀ k : ℕ, ∃ κ, 0 < k → ∀ᶠ n in atTop,
      W.valuation (aeval (c n) (hasseDeriv k (mapHenselization W g))) = κ := fun k => by
    by_cases hk : 0 < k
    · obtain ⟨κ, hκ⟩ := exists_eventually_valuation_hasseDeriv_eq S hk
      exact ⟨κ, fun _ => hκ⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose β hβ using hβ
  have hβd : β g.natDegree = 1 := by
    obtain ⟨n, hn⟩ := (hβ g.natDegree (by omega)).exists
    rw [aeval_hasseDeriv_natDegree S, map_one] at hn
    exact hn.symm
  -- the polynomial `h = G_i`
  have hhd : (hasseDeriv i (mapHenselization W g)).natDegree < g.natDegree := by
    have h1 := natDegree_hasseDeriv_le (mapHenselization W g) i
    rw [natDegree_mapHenselization] at h1
    omega
  have hh0 : hasseDeriv i (mapHenselization W g) ≠ 0 := by
    intro h0
    have e : aeval (c 0) (hasseDeriv (g.natDegree - i)
        (hasseDeriv i (mapHenselization W g))) = 0 := by
      rw [h0, map_zero, map_zero]
    rw [hasseDeriv_hasseDeriv_eq, map_mul, map_natCast, Nat.sub_add_cancel hid.le,
      Nat.choose_symm hid.le, aeval_hasseDeriv_natDegree S, mul_one] at e
    rw [e, map_zero] at hv
    exact zero_ne_one hv
  -- the eventual facts
  have hE1 : ∀ᶠ n in atTop, ∀ k ∈ Icc 1 (2 * g.natDegree),
      W.valuation (aeval (c n) (hasseDeriv k (mapHenselization W g))) = β k :=
    (eventually_all_finset _).2 fun k hk =>
      hβ k (Nat.lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.1 hk).1)
  have hE2 := eventually_pairwise_mul_pow_ne hγ hγ0 β (Icc 1 g.natDegree)
  have hE3 := eventually_pairwise_mul_pow_ne hγ hγ0
    (fun j => W.valuation (((j + i).choose j : ℕ) : Ω) * β (j + i)) (Icc 1 g.natDegree)
  have hE4 := S.eventually_valuation_aeval_sub_lt hh0 hhd hlim
  obtain ⟨n, h1, h2, h3, h4⟩ := (hE1.and (hE2.and (hE3.and hE4))).exists
  -- the Taylor formula of `G` at `c n`
  have hlow : β i * W.valuation (t - c n) ^ i ≤ W.valuation (t - c n) ^ g.natDegree := by
    have hT := aeval_sub_aeval_eq_sum_hasseDeriv (mapHenselization W g)
      (natDegree_mapHenselization W g).le (c n) η
    rw [T5SettingS.SettingS.aeval_mapHenselization, T5SettingS.SettingS.aeval_mapHenselization,
      hη, zero_sub] at hT
    have hval := congrArg W.valuation hT
    rw [Valuation.map_neg, S.valuation_aeval_eq_pow n] at hval
    rw [hval]
    refine mul_pow_le_valuation_sum W.valuation (fun k hk => ?_) h2 (mem_Icc.2 ⟨hi0, hid.le⟩)
    simp only [map_mul, map_pow]
    rw [hηc n, h1 k (mem_Icc.2 ⟨(mem_Icc.1 hk).1, by have := (mem_Icc.1 hk).2; omega⟩)]
  -- the Taylor formula of `h` at `c n`
  have hup : W.valuation (t - c n) ^ (g.natDegree - i) < β i := by
    have hT := aeval_sub_aeval_eq_sum_hasseDeriv (hasseDeriv i (mapHenselization W g))
      hhd.le (c n) η
    have h5 := h4.trans_eq (h1 i (mem_Icc.2 ⟨hi0, by omega⟩))
    rw [hT] at h5
    refine lt_of_le_of_lt ?_ h5
    have hf : ∀ j ∈ Icc 1 g.natDegree,
        W.valuation (aeval (c n) (hasseDeriv j (hasseDeriv i (mapHenselization W g))) *
          (η - c n) ^ j) =
        (W.valuation (((j + i).choose j : ℕ) : Ω) * β (j + i)) * W.valuation (t - c n) ^ j := by
      intro j hj
      simp only [hasseDeriv_hasseDeriv_eq, map_mul, map_natCast, map_pow]
      rw [hηc n, h1 (j + i) (mem_Icc.2 ⟨by omega, by have := (mem_Icc.1 hj).2; omega⟩)]
    have hle := mul_pow_le_valuation_sum W.valuation hf h3
      (k := g.natDegree - i) (mem_Icc.2 ⟨by omega, by omega⟩)
    have hb : W.valuation ((((g.natDegree - i) + i).choose (g.natDegree - i) : ℕ) : Ω) *
        β ((g.natDegree - i) + i) = 1 := by
      rw [Nat.sub_add_cancel hid.le, Nat.choose_symm hid.le, hv, hβd, one_mul]
    rwa [hb, one_mul] at hle
  have hlt : W.valuation (t - c n) ^ (g.natDegree - i) * W.valuation (t - c n) ^ i <
      β i * W.valuation (t - c n) ^ i :=
    mul_lt_mul_of_pos_right hup (zero_lt_iff.2 (pow_ne_zero _ (hγ0 n)))
  rw [← pow_add, Nat.sub_add_cancel hid.le] at hlt
  exact lt_irrefl _ (hlt.trans_le hlow)

/-- **Part 6 of Proposition 3.59.4** (Volume 9 of the handbook), without a hypothesis. In Setting S, `d = p ^ e` with `e ≥ 1`, where `p` is the characteristic exponent of the residue field of `W`. If `d` is not a power of `p`, then some `0 < i < d` has `C(d, i) ≠ 0` in the residue field, so `v(C(d, i)) = 1`, and this contradicts `valuation_choose_ne_one`. -/
theorem exists_eq_prime_pow_holds (S : T5SettingS.SettingS W E t c g) :
    ∃ e : ℕ, 1 ≤ e ∧ g.natDegree = ringExpChar (IsLocalRing.ResidueField W) ^ e := by
  have h2 := S.two_le_natDegree
  by_contra hcon
  obtain ⟨i, hi0, hid, hne⟩ := exists_choose_ne_zero (IsLocalRing.ResidueField W) h2
    fun ⟨e, he⟩ => hcon ⟨e, Nat.one_le_iff_ne_zero.2 fun h0 => by
      rw [h0, pow_zero] at he
      omega, he⟩
  exact valuation_choose_ne_one S hi0 hid (valuation_natCast_eq_one_of_residue W hne)

end SettingS

end T5Ostrowski

end Singularity
