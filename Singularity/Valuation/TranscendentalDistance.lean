/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.Temkin.DominantIndexLimit
import Singularity.Valuation.PropertyM

/-!
# The distance of a polynomial value from a transcendental type

This file is part of the Lean proof of Target T1 (milestone S10). It proves Lemmas A3.1 and A3.2 of the proof of T1, with the approximation type of `t` as a hypothesis.

Let `K ⊆ F` be fields and let `W` be a valuation subring of `F`. Let `t ∈ F` be a limit of a pseudo Cauchy sequence `c` in `K` of transcendental type (`Singularity.IsTranscendentalType`). The file takes these three properties as the hypothesis `IsTranscendentalPseudoLimit W c t`. Let `f ∈ K[X]` be a polynomial of degree `d ≥ 1`, let `f_j` be its `j`-th Hasse derivative, and put `β_j = w(f_j(t))` and `γ(a) = w(t - a)` for `a ∈ K`. In additive notation, with `λ` the distance of `t` from `K`, Lemma A3.1 says that the distance of `f(t)` from `K` is `min_{j ≥ 1} (β_j + jλ)` and that this distance is not attained. Lemma A3.2 says that each index `j` where the minimum is attained is a power of `p`.

The valuations are multiplicative, as in the other files of the repository. A large additive value is a small multiplicative value. The distance need not be an element of the value group, so the file states the results in cut form, as `Singularity.frobenius_cut_iff` does. The statement "the distance of `u` is larger than `-log r`" is the statement `∃ b : K, w (u - b) < r`. The additive expression `min_{j ≥ 1} (β_j + jγ)` is `Singularity.taylorMax W t f γ`, the largest of the values `β_j * γ ^ j` with `1 ≤ j ≤ d`.

## Main definitions

* `Singularity.IsTranscendentalPseudoLimit W c t`: the sequence `c` in `K` is pseudo Cauchy for `W`, the element `t` is a limit of `c`, and `c` is of transcendental type.
* `Singularity.taylorMax W t f γ`: the largest of the values `w(f_j(t)) * γ ^ j` with `1 ≤ j ≤ deg f`.

## Main results

* `Singularity.IsTranscendentalPseudoLimit.exists_lt_valuation_sub`: for each `b ∈ K` some `c n` is closer to `t` than `b`. In additive notation, the distances `ν(t - c n)` are cofinal in the distance of `t`.
* `Singularity.IsTranscendentalPseudoLimit.exists_dominant_index`: the exact value near the endpoint. There are `a₀ ∈ K` and an index `k` such that for each `a ∈ K` closer to `t` than `a₀`, the Taylor term of index `k` of `f` at `t` in the direction `a - t` is strictly larger than each other term, and `w(f(t) - f(a)) = β_k * γ(a) ^ k = taylorMax W t f γ(a)`.
* `Singularity.IsTranscendentalPseudoLimit.exists_valuation_sub_lt_iff`: Lemma A3.1 in cut form. For each `r`, `(∃ b : K, w (f(t) - b) < r) ↔ ∃ a : K, taylorMax W t f (γ a) < r`.
* `Singularity.IsTranscendentalPseudoLimit.exists_valuation_sub_lt_valuation_sub`: the distance of `f(t)` is not attained.
* `Singularity.IsTranscendentalPseudoLimit.transcendental`: the element `t` is transcendental over `K`.
* `Singularity.IsTranscendentalPseudoLimit.exists_valuation_hasseDeriv_mul_lt`: the step of Lemma A3.2 that uses the theorem of Lucas. In characteristic `p`, if `i < j`, `p ∤ C(j, i)` and `f_j ≠ 0`, then there is `a₀ ∈ K` with `β_j * γ(a) ^ j < β_i * γ(a) ^ i` for each `a` with `γ(a) ≤ γ(a₀)`. In additive notation, `β_i + iλ < β_j + jλ`.
* `Singularity.IsTranscendentalPseudoLimit.exists_pow_lt_of_not_pow`: if `f_j ≠ 0` and `j ≥ 1` is not a power of `p`, then a term of index `p ^ e < j` is strictly larger than the term of index `j` near the endpoint.
* `Singularity.IsTranscendentalPseudoLimit.exists_pow_dominant_index`: the dominant index of `f` near the endpoint is a power of `p`.
* `Singularity.IsTranscendentalPseudoLimit.exists_eq_pow_of_isMin`: Lemma A3.2 in additive form. Let `e` be a map from the values to the real numbers that turns products of nonzero values into sums and reverses the order, and let `Λ` be an upper bound of the numbers `e(γ(a))`. Then each index `k ≥ 1` with `f_k ≠ 0` where `e(β_k) + kΛ` has its least value is a power of `p`.

## The proof

The proof is the proof of Lemmas A3.1 and A3.2. Write `γ_n = γ(c n)`. The values `γ_n` decrease strictly (`Singularity.IsPseudoLimit.strictAnti`).

Cofinality. Let `b ∈ K` with `w(t - b) ≤ γ_n` for each `n`. Then `w(t - b) ≤ γ_{n+1} < γ_n`, so `w(c n - b) = γ_n` for each `n`. This contradicts the transcendental type for the polynomial `X - b`. The same argument, with `f(c n)` in place of `c n`, gives the cut for `f(t)` (`Singularity.exists_lt_valuation_sub_of_strictAnti`).

The dominant index. For two indices `i < j` with `β_i ≠ 0`, if `β_j γ^j ≤ β_i γ^i` at one value `γ`, then `β_j γ'^j < β_i γ'^i` for each nonzero `γ' < γ` (`Singularity.mul_pow_lt_mul_pow_of_le`). With the cofinality, the order of the two terms is the same for all `a ∈ K` near the endpoint. A finite number of pairs of indices have a common bound. So the order of the nonzero terms is the same for all `a` near the endpoint, and one term is strictly the largest. The Taylor formula at `t` (`Singularity.valuation_eval_sub_eval_eq_of_dominant`, applied to `f` over `F`) gives the value of `f(t) - f(a)`.

The cut. The values `taylorMax W t f γ_n` decrease strictly near the endpoint, and they are the values `w(f(t) - f(c n))`. Cofinality for `f(t)` gives one direction, and the elements `f(c n)` give the other direction.

The theorem of Lucas. Let `h = f_i`. Then `h_{j - i} = C(j, i) f_j` (`Singularity.hasseDeriv_sub_hasseDeriv_eq`), and `w(C(j, i)) = 1` if `p ∤ C(j, i)` (`Singularity.valuation_natCast_eq_one`). The distance of `h(t)` is not attained, and `0 ∈ K`, so some `a` has `taylorMax W t h γ(a) < w(h(t)) = β_i`. The term of index `j - i` of `taylorMax` is `β_j * γ(a) ^ (j - i)`. If `j ≥ 1` is not a power of `p`, then `j = p^e q` with `p ∤ q` and `q > 1`, and `p ∤ C(j, p^e)` (`Singularity.exists_pow_lt_not_dvd_choose`). The additive form uses `Singularity.exists_eq_pow_of_isMin_of_near`.

## What is not proved

* The approximation type is a hypothesis. The file does not prove that `t` is a limit of a pseudo Cauchy sequence of transcendental type. In the proof of T1 this is Lemma A2 for an immediate extension `K(t)/K` of finite distance over `K = k(x_1, ..., x_m)^h`.
* The distance is not defined as an element of an ordered set. The results are stated for the cuts. The additive form of Lemma A3.2 takes the map `e` and the bound `Λ` as hypotheses.
* Theorem A3 (a representative with the dominant index `1`) is not proved here. It needs the Hahn representative, the tie theorem and the descent of the later levels of the plan.
* Target T1 is not proved here. This file proves two lemmas of its proof. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 5, Chapter 4, Section 4.5, Lemmas 4.5.9, 4.5.10 and 4.5.11, and Volume 9, Chapter 4, Section 4.4 (the dominant index theorem).
* I. Kaplansky, "Maximal fields with valuations", Duke Math. J. 9 (1942), for pseudo Cauchy sequences of transcendental type.
* E. Lucas, "Théorie des fonctions numériques simplement périodiques", Amer. J. Math. 1 (1878), for the congruence of binomial coefficients.
-/

open Finset Polynomial

namespace Singularity

section Order

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- A term `β * γ ^ k` with `β ≠ 0` and `k ≥ 1` decreases strictly with `γ`. -/
theorem mul_pow_lt_mul_pow {β γ γ' : Γ₀} {k : ℕ} (hβ : β ≠ 0) (hk : k ≠ 0) (h : γ' < γ) :
    β * γ' ^ k < β * γ ^ k :=
  mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h zero_le hk) (zero_lt_iff.mpr hβ)

/-- **Two lines cross at most once.** Let `i < j`, `β_i ≠ 0`, `γ' ≠ 0` and `γ' < γ`. If `β_j * γ ^ j ≤ β_i * γ ^ i`, then `β_j * γ' ^ j < β_i * γ' ^ i`. In additive notation: if the line of slope `j` is not below the line of slope `i` at one point, then it is strictly above it at each larger point. -/
theorem mul_pow_lt_mul_pow_of_le {βi βj γ γ' : Γ₀} {i j : ℕ} (hij : i < j) (hβi : βi ≠ 0)
    (hγ' : γ' ≠ 0) (hlt : γ' < γ) (h : βj * γ ^ j ≤ βi * γ ^ i) :
    βj * γ' ^ j < βi * γ' ^ i := by
  obtain ⟨m, rfl⟩ : ∃ m, j = i + (m + 1) := ⟨j - i - 1, by omega⟩
  have hγ : γ ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  have h1 : βj * γ ^ (m + 1) ≤ βi := by
    have h' : βj * γ ^ (m + 1) * γ ^ i ≤ βi * γ ^ i := by
      calc βj * γ ^ (m + 1) * γ ^ i = βj * γ ^ (i + (m + 1)) := by
            rw [mul_assoc, ← pow_add, add_comm]
        _ ≤ βi * γ ^ i := h
    exact le_of_mul_le_mul_right h' (zero_lt_iff.mpr (pow_ne_zero i hγ))
  have h2 : βj * γ' ^ (m + 1) < βi := by
    rcases eq_or_ne βj 0 with rfl | hβj
    · rw [zero_mul]
      exact zero_lt_iff.mpr hβi
    · exact lt_of_lt_of_le (mul_pow_lt_mul_pow hβj (by omega) hlt) h1
  calc βj * γ' ^ (i + (m + 1)) = βj * γ' ^ (m + 1) * γ' ^ i := by
        rw [mul_assoc, ← pow_add, add_comm]
    _ < βi * γ' ^ i := mul_lt_mul_of_pos_right h2 (zero_lt_iff.mpr (pow_ne_zero i hγ'))

end Order

section Cofinal

variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀]

/-- **The cut of a limit.** Let `v` be a valuation of `F`, let `u ∈ F` and let `x` be a sequence in `F`. Assume that `v(u - x n) = μ n` for `n ≥ N₀`, that `μ` decreases strictly from `N₀` on, and that the values `v(x n - b)` are constant from some index on. Then `μ n < v(u - b)` for some `n`. -/
theorem exists_lt_valuation_sub_of_strictAnti (v : Valuation F Γ₀) {u b : F} {x : ℕ → F}
    {μ : ℕ → Γ₀} {N₀ : ℕ} (hμ : ∀ n, N₀ ≤ n → μ (n + 1) < μ n)
    (hx : ∀ n, N₀ ≤ n → v (u - x n) = μ n)
    (hb : ∃ N, ∀ n, N ≤ n → v (x n - b) = v (x N - b)) : ∃ n, μ n < v (u - b) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨N, hN⟩ := hb
  have key : ∀ n, N₀ ≤ n → v (x n - b) = μ n := by
    intro n hn
    have h1 : v (u - b) < v (u - x n) := by
      rw [hx n hn]
      exact lt_of_le_of_lt (hcon (n + 1)) (hμ n hn)
    rw [show x n - b = (u - b) - (u - x n) by ring, v.map_sub_eq_of_lt_right h1, hx n hn]
  set M := max N₀ N
  have h1 := key M (le_max_left _ _)
  have h2 := key (M + 1) (by omega)
  rw [hN M (le_max_right _ _)] at h1
  rw [hN (M + 1) (by omega), h1] at h2
  exact (hμ M (le_max_left _ _)).ne h2.symm

end Cofinal

section Hypothesis

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- **A limit of a pseudo Cauchy sequence of transcendental type.** The sequence `c` in `K` is pseudo Cauchy for the valuation subring `W` of `F`, the element `t ∈ F` is a limit of `c`, and `c` is of transcendental type. In the proof of Target T1 this is Lemma A2 for an immediate extension `K(t)/K` of finite distance. -/
structure IsTranscendentalPseudoLimit (W : ValuationSubring F) (c : ℕ → K) (t : F) : Prop where
  /-- The sequence `c` is pseudo Cauchy. -/
  pseudoCauchy : IsPseudoCauchySeq W (fun n => algebraMap K F (c n))
  /-- The element `t` is a limit of `c`. -/
  pseudoLimit : IsPseudoLimit W (fun n => algebraMap K F (c n)) t
  /-- The sequence `c` is of transcendental type. -/
  transcendentalType : IsTranscendentalType W c

variable (W : ValuationSubring F) (t : F)

/-- **The Taylor maximum.** The largest of the values `w(f_j(t)) * γ ^ j` with `1 ≤ j ≤ deg f`, where `f_j` is the `j`-th Hasse derivative of `f`. It is `0` if `f` is constant. In additive notation it is `min_{j ≥ 1} (ν(f_j(t)) + jγ)`. -/
noncomputable def taylorMax (f : K[X]) (γ : W.ValueGroup) : W.ValueGroup :=
  (Icc 1 f.natDegree).sup fun j => W.valuation (aeval t (hasseDeriv j f)) * γ ^ j

variable {W t}

/-- The Taylor maximum increases with `γ`. -/
theorem taylorMax_mono (f : K[X]) {γ γ' : W.ValueGroup} (h : γ ≤ γ') :
    taylorMax W t f γ ≤ taylorMax W t f γ' :=
  sup_mono_fun fun j _ => mul_le_mul_right (pow_le_pow_left₀ zero_le h j) _

/-- Each term of the Taylor maximum is at most the Taylor maximum. -/
theorem le_taylorMax (f : K[X]) (γ : W.ValueGroup) {j : ℕ} (hj : j ∈ Icc 1 f.natDegree) :
    W.valuation (aeval t (hasseDeriv j f)) * γ ^ j ≤ taylorMax W t f γ :=
  le_sup (f := fun j => W.valuation (aeval t (hasseDeriv j f)) * γ ^ j) hj

/-- **The Taylor formula at `t`.** Let `a ∈ K`, and assume that the Taylor term of index `k` of `f` at `t` in the direction `a - t` is strictly larger than each other term of index `1 ≤ j ≤ deg f`. Then `w(f(t) - f(a)) = w(f_k(t)) * w(t - a) ^ k`. -/
theorem valuation_aeval_sub_eq_of_dominant (f : K[X]) (a : K) {k : ℕ}
    (hk : k ∈ Icc 1 f.natDegree)
    (hlt : ∀ j ∈ Icc 1 f.natDegree, j ≠ k →
      W.valuation (aeval t (hasseDeriv j f)) * W.valuation (t - algebraMap K F a) ^ j <
        W.valuation (aeval t (hasseDeriv k f)) * W.valuation (t - algebraMap K F a) ^ k) :
    W.valuation (aeval t f - algebraMap K F (f.eval a)) =
      W.valuation (aeval t (hasseDeriv k f)) * W.valuation (t - algebraMap K F a) ^ k := by
  set g := f.map (algebraMap K F)
  have hdeg : g.natDegree = f.natDegree := natDegree_map _
  have hH : ∀ j, (hasseDeriv j g).eval t = aeval t (hasseDeriv j f) := fun j => by
    rw [hasseDeriv_map, eval_map_algebraMap]
  have hsw : W.valuation (algebraMap K F a - t) = W.valuation (t - algebraMap K F a) :=
    Valuation.map_sub_swap _ _ _
  have h := valuation_eval_sub_eval_eq_of_dominant W.valuation g t (algebraMap K F a)
    (kstar := k) (by rwa [hdeg]) (fun j hj hjk => by
      rw [hH, hH, hsw]
      exact hlt j (by rwa [← hdeg]) hjk)
  rw [hH, hsw, eval_map_algebraMap, eval_map_algebraMap,
    aeval_algebraMap_apply_eq_algebraMap_eval] at h
  rw [Valuation.map_sub_swap, h]

namespace IsTranscendentalPseudoLimit

variable {c : ℕ → K} (h : IsTranscendentalPseudoLimit W c t)
include h

/-- The values `w(t - c n)` decrease strictly. -/
theorem strictAnti : StrictAnti fun n => W.valuation (t - algebraMap K F (c n)) :=
  h.pseudoLimit.strictAnti h.pseudoCauchy

/-- The values of a polynomial at the elements `c n` are constant from some index on. -/
theorem exists_valuation_eval_eq (f : K[X]) : ∃ N, ∀ n, N ≤ n →
    W.valuation (algebraMap K F (f.eval (c n))) = W.valuation (algebraMap K F (f.eval (c N))) :=
  h.transcendentalType f

/-- The values of `f(c n) - b` are constant from some index on. -/
theorem exists_valuation_eval_sub_eq (f : K[X]) (b : K) : ∃ N, ∀ n, N ≤ n →
    W.valuation (algebraMap K F (f.eval (c n)) - algebraMap K F b) =
      W.valuation (algebraMap K F (f.eval (c N)) - algebraMap K F b) := by
  obtain ⟨N, hN⟩ := h.exists_valuation_eval_eq (f - C b)
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  simp only [eval_sub, eval_C, map_sub] at this
  exact this

/-- **Cofinality.** For each `b ∈ K` some `c n` is strictly closer to `t` than `b`: `w(t - c n) < w(t - b)`. In additive notation, the distances `ν(t - c n)` are cofinal in the distance of `t` from `K`. -/
theorem exists_lt_valuation_sub (b : K) :
    ∃ n, W.valuation (t - algebraMap K F (c n)) < W.valuation (t - algebraMap K F b) := by
  refine exists_lt_valuation_sub_of_strictAnti W.valuation (N₀ := 0)
    (x := fun n => algebraMap K F (c n)) (fun n _ => h.strictAnti (Nat.lt_succ_self n))
    (fun n _ => rfl) ?_
  obtain ⟨N, hN⟩ := h.exists_valuation_eval_sub_eq X b
  exact ⟨N, fun n hn => by simpa using hN n hn⟩

/-- The element `t` is not in `K`: each value `w(t - b)` with `b ∈ K` is not zero. -/
theorem valuation_sub_ne_zero (b : K) : W.valuation (t - algebraMap K F b) ≠ 0 := by
  obtain ⟨n, hn⟩ := h.exists_lt_valuation_sub b
  exact (lt_of_le_of_lt zero_le hn).ne'

/-- If `w(t - a) < w(t - c N)` then `w(t - a) < w(t - c n)` for each `n ≤ N`. -/
theorem valuation_sub_lt_of_le {a : K} {N n : ℕ} (hn : n ≤ N)
    (ha : W.valuation (t - algebraMap K F a) < W.valuation (t - algebraMap K F (c N))) :
    W.valuation (t - algebraMap K F a) < W.valuation (t - algebraMap K F (c n)) :=
  lt_of_lt_of_le ha (h.strictAnti.antitone hn)

/-- **Two terms in a fixed order near the endpoint.** Let `i < j` and `β_i ≠ 0`. There is `N` such that either `β_i * w(t - a) ^ i < β_j * w(t - a) ^ j` for each `a ∈ K` with `w(t - a) < w(t - c N)`, or the opposite strict inequality holds for each such `a`. -/
theorem exists_order_near {βi βj : W.ValueGroup} {i j : ℕ} (hij : i < j) (hβi : βi ≠ 0) :
    ∃ N, (∀ a : K, W.valuation (t - algebraMap K F a) < W.valuation (t - algebraMap K F (c N)) →
        βi * W.valuation (t - algebraMap K F a) ^ i < βj * W.valuation (t - algebraMap K F a) ^ j) ∨
      (∀ a : K, W.valuation (t - algebraMap K F a) < W.valuation (t - algebraMap K F (c N)) →
        βj * W.valuation (t - algebraMap K F a) ^ j < βi * W.valuation (t - algebraMap K F a) ^ i) := by
  by_cases hA : ∃ n, βj * W.valuation (t - algebraMap K F (c n)) ^ j ≤
      βi * W.valuation (t - algebraMap K F (c n)) ^ i
  · obtain ⟨n, hn⟩ := hA
    exact ⟨n, Or.inr fun a ha =>
      mul_pow_lt_mul_pow_of_le hij hβi (h.valuation_sub_ne_zero a) ha hn⟩
  · push Not at hA
    refine ⟨0, Or.inl fun a _ => ?_⟩
    by_contra hle
    push Not at hle
    obtain ⟨m, hm⟩ := h.exists_lt_valuation_sub a
    exact lt_asymm (hA m)
      (mul_pow_lt_mul_pow_of_le hij hβi (h.valuation_sub_ne_zero (c m)) hm hle)

/-- **Two terms in a fixed order near the endpoint**, for two different indices with nonzero coefficients. -/
theorem exists_order_near_of_ne {βi βj : W.ValueGroup} {i j : ℕ} (hij : i ≠ j) (hβi : βi ≠ 0)
    (hβj : βj ≠ 0) :
    ∃ N, (∀ a : K, W.valuation (t - algebraMap K F a) < W.valuation (t - algebraMap K F (c N)) →
        βi * W.valuation (t - algebraMap K F a) ^ i < βj * W.valuation (t - algebraMap K F a) ^ j) ∨
      (∀ a : K, W.valuation (t - algebraMap K F a) < W.valuation (t - algebraMap K F (c N)) →
        βj * W.valuation (t - algebraMap K F a) ^ j < βi * W.valuation (t - algebraMap K F a) ^ i) := by
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact h.exists_order_near hlt hβi
  · obtain ⟨N, hN⟩ := h.exists_order_near (βj := βi) hlt hβj
    exact ⟨N, hN.symm⟩

omit h in
/-- The value of the leading Hasse derivative: if `f ≠ 0`, then `w(f_d(t)) ≠ 0` with `d = deg f`. -/
theorem valuation_aeval_hasseDeriv_natDegree_ne_zero {f : K[X]} (hf : f ≠ 0) :
    W.valuation (aeval t (hasseDeriv f.natDegree f)) ≠ 0 := by
  have hC : hasseDeriv f.natDegree f = C f.leadingCoeff := by
    have hle : (hasseDeriv f.natDegree f).natDegree ≤ 0 := by
      have := natDegree_hasseDeriv_le f f.natDegree
      omega
    rw [eq_C_of_natDegree_le_zero hle, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one,
      one_mul]
    rfl
  rw [hC, aeval_C, Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap K F).injective]
  exact leadingCoeff_ne_zero.mpr hf

/-- **The dominant index near the endpoint.** Let `f` have degree at least `1`. There are `N` and an index `1 ≤ k ≤ deg f` with `w(f_k(t)) ≠ 0` such that for each `a ∈ K` with `w(t - a) < w(t - c N)`, the term `w(f_k(t)) * w(t - a) ^ k` is strictly larger than each other term of index `1 ≤ j ≤ deg f`. -/
theorem exists_dominant_index_seq (f : K[X]) (hf : 0 < f.natDegree) :
    ∃ N, ∃ k ∈ Icc 1 f.natDegree, W.valuation (aeval t (hasseDeriv k f)) ≠ 0 ∧
      ∀ a : K, W.valuation (t - algebraMap K F a) < W.valuation (t - algebraMap K F (c N)) →
        ∀ j ∈ Icc 1 f.natDegree, j ≠ k →
          W.valuation (aeval t (hasseDeriv j f)) * W.valuation (t - algebraMap K F a) ^ j <
            W.valuation (aeval t (hasseDeriv k f)) * W.valuation (t - algebraMap K F a) ^ k := by
  classical
  set β : ℕ → W.ValueGroup := fun j => W.valuation (aeval t (hasseDeriv j f)) with hβ
  set γ : K → W.ValueGroup := fun a => W.valuation (t - algebraMap K F a) with hγ
  set S := (Icc 1 f.natDegree).filter fun j => β j ≠ 0 with hS
  have hf0 : f ≠ 0 := fun h0 => by simp [h0] at hf
  have hdS : f.natDegree ∈ S := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hf, le_rfl⟩, valuation_aeval_hasseDeriv_natDegree_ne_zero (W := W) (t := t) hf0⟩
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
  refine ⟨N, k, hk, hβk, fun a ha j hj hjk => ?_⟩
  by_cases hβj : β j = 0
  · change β j * γ a ^ j < β k * γ a ^ k
    rw [hβj, zero_mul]
    exact zero_lt_iff.mpr (mul_ne_zero hβk (pow_ne_zero _ (h.valuation_sub_ne_zero a)))
  · have hjS : j ∈ S := mem_filter.mpr ⟨hj, hβj⟩
    rcases hNN j hjS k hkS hjk with hjk' | hjk'
    · exact hjk' a ha
    · exact absurd (hjk' _ href) (not_lt.mpr (hkmax j hjS))

/-- **The exact value near the endpoint** (Lemma A3.1 of the proof of T1, first part). Let `f` have degree at least `1`. There are `N` and an index `1 ≤ k ≤ deg f` with `w(f_k(t)) ≠ 0` such that for each `a ∈ K` with `w(t - a) < w(t - c N)`, the term of index `k` is strictly the largest, and `w(f(t) - f(a)) = w(f_k(t)) * w(t - a) ^ k = taylorMax W t f (w(t - a))`. -/
theorem exists_valuation_sub_eq_seq (f : K[X]) (hf : 0 < f.natDegree) :
    ∃ N, ∃ k ∈ Icc 1 f.natDegree, W.valuation (aeval t (hasseDeriv k f)) ≠ 0 ∧
      ∀ a : K, W.valuation (t - algebraMap K F a) < W.valuation (t - algebraMap K F (c N)) →
        (∀ j ∈ Icc 1 f.natDegree, j ≠ k →
          W.valuation (aeval t (hasseDeriv j f)) * W.valuation (t - algebraMap K F a) ^ j <
            W.valuation (aeval t (hasseDeriv k f)) * W.valuation (t - algebraMap K F a) ^ k) ∧
        W.valuation (aeval t f - algebraMap K F (f.eval a)) =
          W.valuation (aeval t (hasseDeriv k f)) * W.valuation (t - algebraMap K F a) ^ k ∧
        taylorMax W t f (W.valuation (t - algebraMap K F a)) =
          W.valuation (aeval t (hasseDeriv k f)) * W.valuation (t - algebraMap K F a) ^ k := by
  obtain ⟨N, k, hk, hβk, hN⟩ := h.exists_dominant_index_seq f hf
  refine ⟨N, k, hk, hβk, fun a ha => ⟨hN a ha, valuation_aeval_sub_eq_of_dominant f a hk (hN a ha),
    le_antisymm (Finset.sup_le fun j hj => ?_) (le_taylorMax f _ hk)⟩⟩
  by_cases hjk : j = k
  · rw [hjk]
  · exact (hN a ha j hj hjk).le

/-- **The exact value near the endpoint** (Lemma A3.1 of the proof of T1, first part). Let `f` have degree at least `1`. There are `a₀ ∈ K` and an index `1 ≤ k ≤ deg f` with `w(f_k(t)) ≠ 0` such that for each `a ∈ K` with `w(t - a) < w(t - a₀)`, the Taylor term of index `k` of `f` at `t` in the direction `a - t` is strictly larger than each other term, and `w(f(t) - f(a)) = w(f_k(t)) * w(t - a) ^ k = taylorMax W t f (w(t - a))`. -/
theorem exists_dominant_index (f : K[X]) (hf : 0 < f.natDegree) :
    ∃ a₀ : K, ∃ k ∈ Icc 1 f.natDegree, W.valuation (aeval t (hasseDeriv k f)) ≠ 0 ∧
      ∀ a : K, W.valuation (t - algebraMap K F a) < W.valuation (t - algebraMap K F a₀) →
        (∀ j ∈ Icc 1 f.natDegree, j ≠ k →
          W.valuation (aeval t (hasseDeriv j f)) * W.valuation (t - algebraMap K F a) ^ j <
            W.valuation (aeval t (hasseDeriv k f)) * W.valuation (t - algebraMap K F a) ^ k) ∧
        W.valuation (aeval t f - algebraMap K F (f.eval a)) =
          W.valuation (aeval t (hasseDeriv k f)) * W.valuation (t - algebraMap K F a) ^ k ∧
        taylorMax W t f (W.valuation (t - algebraMap K F a)) =
          W.valuation (aeval t (hasseDeriv k f)) * W.valuation (t - algebraMap K F a) ^ k :=
  let ⟨N, k, hk, hβk, hN⟩ := h.exists_valuation_sub_eq_seq f hf
  ⟨c N, k, hk, hβk, hN⟩

/-- **Cofinality for `f(t)`.** Let `f` have degree at least `1`. For each `b ∈ K` there is `a ∈ K` with `taylorMax W t f (w(t - a)) < w(f(t) - b)`. -/
theorem exists_taylorMax_lt (f : K[X]) (hf : 0 < f.natDegree) (b : K) :
    ∃ a : K, taylorMax W t f (W.valuation (t - algebraMap K F a)) <
      W.valuation (aeval t f - algebraMap K F b) := by
  obtain ⟨N, k, hk, hβk, hN⟩ := h.exists_valuation_sub_eq_seq f hf
  have hk0 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
  have hnear : ∀ n, N + 1 ≤ n →
      W.valuation (t - algebraMap K F (c n)) < W.valuation (t - algebraMap K F (c N)) :=
    fun n hn => h.strictAnti (by omega)
  obtain ⟨n, hn⟩ := exists_lt_valuation_sub_of_strictAnti W.valuation (N₀ := N + 1)
    (u := aeval t f) (b := algebraMap K F b) (x := fun n => algebraMap K F (f.eval (c n)))
    (μ := fun n => taylorMax W t f (W.valuation (t - algebraMap K F (c n))))
    (fun n hn => by
      rw [(hN _ (hnear (n + 1) (by omega))).2.2, (hN _ (hnear n hn)).2.2]
      exact mul_pow_lt_mul_pow hβk hk0 (h.strictAnti (Nat.lt_succ_self n)))
    (fun n hn => by
      rw [(hN _ (hnear n hn)).2.1, (hN _ (hnear n hn)).2.2])
    (h.exists_valuation_eval_sub_eq f b)
  exact ⟨c n, hn⟩

/-- **Lemma A3.1 of the proof of T1 in cut form.** Let `f` have degree at least `1`. For each `r`, some `b ∈ K` has `w(f(t) - b) < r` if and only if some `a ∈ K` has `taylorMax W t f (w(t - a)) < r`. In additive notation, the distance of `f(t)` from `K` is `min_{j ≥ 1} (β_j + jλ)`, where `β_j = ν(f_j(t))` and `λ` is the distance of `t` from `K`. -/
theorem exists_valuation_sub_lt_iff (f : K[X]) (hf : 0 < f.natDegree) (r : W.ValueGroup) :
    (∃ b : K, W.valuation (aeval t f - algebraMap K F b) < r) ↔
      ∃ a : K, taylorMax W t f (W.valuation (t - algebraMap K F a)) < r := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := h.exists_taylorMax_lt f hf b
    exact ⟨a, ha.trans hb⟩
  · rintro ⟨a, ha⟩
    obtain ⟨N, k, -, -, hN⟩ := h.exists_valuation_sub_eq_seq f hf
    obtain ⟨m, hm⟩ := h.exists_lt_valuation_sub a
    set n := max m (N + 1)
    have hn : W.valuation (t - algebraMap K F (c n)) < W.valuation (t - algebraMap K F (c N)) :=
      h.strictAnti (by omega)
    refine ⟨f.eval (c n), ?_⟩
    rw [(hN _ hn).2.1, ← (hN _ hn).2.2]
    refine lt_of_le_of_lt (taylorMax_mono f ?_) ha
    exact le_trans (h.strictAnti.antitone (le_max_left m (N + 1))) hm.le

/-- **The distance of `f(t)` is not attained** (Lemma A3.1 of the proof of T1, second part). Let `f` have degree at least `1`. For each `b ∈ K` there is `b' ∈ K` with `w(f(t) - b') < w(f(t) - b)`. -/
theorem exists_valuation_sub_lt_valuation_sub (f : K[X]) (hf : 0 < f.natDegree) (b : K) :
    ∃ b' : K, W.valuation (aeval t f - algebraMap K F b') <
      W.valuation (aeval t f - algebraMap K F b) :=
  (h.exists_valuation_sub_lt_iff f hf _).mpr (h.exists_taylorMax_lt f hf b)

/-- **The element `t` is transcendental over `K`.** A nonzero polynomial `g` over `K` has `g(t) ≠ 0`: if `g` is constant this is clear, and otherwise the distance of `g(t)` from `0 ∈ K` is not attained. -/
theorem transcendental : Transcendental K t := by
  rw [transcendental_iff]
  intro g hg
  by_contra hg0
  rcases Nat.eq_zero_or_pos g.natDegree with hd | hd
  · rw [eq_C_of_natDegree_eq_zero hd, aeval_C, map_eq_zero_iff _ (algebraMap K F).injective]
      at hg
    exact hg0 (by rw [eq_C_of_natDegree_eq_zero hd, hg, C_0])
  · obtain ⟨a, ha⟩ := h.exists_taylorMax_lt g hd 0
    rw [map_zero, sub_zero, hg, map_zero] at ha
    exact not_lt.mpr zero_le ha

/-- A nonzero polynomial over `K` has a nonzero value at `t`. -/
theorem valuation_aeval_ne_zero {g : K[X]} (hg : g ≠ 0) : W.valuation (aeval t g) ≠ 0 := by
  rw [Ne, Valuation.zero_iff]
  exact fun h0 => hg ((transcendental_iff.mp h.transcendental) g h0)

/-- **The step of Lemma A3.2 with the theorem of Lucas.** Let `K` have characteristic `p`, let `i < j` with `p ∤ C(j, i)`, and let `f_j ≠ 0`. Then there is `a₀ ∈ K` with `w(f_j(t)) * w(t - a₀) ^ (j - i) < w(f_i(t))`. In additive notation, `β_i < β_j + (j - i)ν(t - a₀)`, so `β_i + iλ < β_j + jλ`. -/
theorem exists_valuation_hasseDeriv_mul_pow_lt {p : ℕ} [CharP K p] (hp : p.Prime) (f : K[X])
    {i j : ℕ} (hij : i < j) (hd : ¬ p ∣ j.choose i) (hj : hasseDeriv j f ≠ 0) :
    ∃ a₀ : K, W.valuation (aeval t (hasseDeriv j f)) *
      W.valuation (t - algebraMap K F a₀) ^ (j - i) < W.valuation (aeval t (hasseDeriv i f)) := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  set g := hasseDeriv i f
  have hg : hasseDeriv (j - i) g = (j.choose i : K[X]) * hasseDeriv j f :=
    hasseDeriv_sub_hasseDeriv_eq f hij.le
  have hc : (j.choose i : K) ≠ 0 := fun h0 => hd ((CharP.cast_eq_zero_iff K p _).mp h0)
  have hg0 : hasseDeriv (j - i) g ≠ 0 := by
    rw [hg, ← C_eq_natCast]
    exact mul_ne_zero (C_ne_zero.mpr hc) hj
  have hji : j - i ≤ g.natDegree := by
    by_contra hlt
    exact hg0 (hasseDeriv_eq_zero_of_lt_natDegree g _ (not_le.mp hlt))
  obtain ⟨a, ha⟩ := h.exists_taylorMax_lt g (by omega) 0
  rw [map_zero, sub_zero] at ha
  refine ⟨a, lt_of_le_of_lt ?_ ha⟩
  have hle := le_taylorMax (t := t) (W := W) g (W.valuation (t - algebraMap K F a))
    (j := j - i) (mem_Icc.mpr ⟨by omega, hji⟩)
  rw [hg, map_mul, map_natCast, map_mul, valuation_natCast_eq_one W.valuation hp hd,
    one_mul] at hle
  exact hle

/-- **The step of Lemma A3.2 with the theorem of Lucas, near the endpoint.** Let `K` have characteristic `p`, let `i < j` with `p ∤ C(j, i)`, and let `f_j ≠ 0`. Then there is `a₀ ∈ K` such that `w(f_j(t)) * w(t - a) ^ j < w(f_i(t)) * w(t - a) ^ i` for each `a ∈ K` with `w(t - a) ≤ w(t - a₀)`. In additive notation, `β_i + iλ < β_j + jλ`: the term of index `j` is not dominant near the endpoint. -/
theorem exists_valuation_hasseDeriv_mul_lt {p : ℕ} [CharP K p] (hp : p.Prime) (f : K[X])
    {i j : ℕ} (hij : i < j) (hd : ¬ p ∣ j.choose i) (hj : hasseDeriv j f ≠ 0) :
    ∃ a₀ : K, ∀ a : K, W.valuation (t - algebraMap K F a) ≤ W.valuation (t - algebraMap K F a₀) →
      W.valuation (aeval t (hasseDeriv j f)) * W.valuation (t - algebraMap K F a) ^ j <
        W.valuation (aeval t (hasseDeriv i f)) * W.valuation (t - algebraMap K F a) ^ i := by
  obtain ⟨a₀, ha₀⟩ := h.exists_valuation_hasseDeriv_mul_pow_lt hp f hij hd hj
  refine ⟨a₀, fun a ha => ?_⟩
  have h1 : W.valuation (aeval t (hasseDeriv j f)) * W.valuation (t - algebraMap K F a) ^ (j - i) <
      W.valuation (aeval t (hasseDeriv i f)) :=
    lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left₀ zero_le ha _) _) ha₀
  calc W.valuation (aeval t (hasseDeriv j f)) * W.valuation (t - algebraMap K F a) ^ j
      = W.valuation (aeval t (hasseDeriv j f)) * W.valuation (t - algebraMap K F a) ^ (j - i) *
          W.valuation (t - algebraMap K F a) ^ i := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hij.le]
    _ < W.valuation (aeval t (hasseDeriv i f)) * W.valuation (t - algebraMap K F a) ^ i :=
        mul_lt_mul_of_pos_right h1 (zero_lt_iff.mpr (pow_ne_zero _ (h.valuation_sub_ne_zero a)))

/-- **An index that is not a power of `p` is not dominant** (Lemma A3.2 of the proof of T1). Let `K` have characteristic `p`, let `j ≥ 1` with `f_j ≠ 0`, and let `j` not be a power of `p`. Then there are `p ^ e < j` and `a₀ ∈ K` such that the term of index `p ^ e` is strictly larger than the term of index `j` for each `a ∈ K` with `w(t - a) ≤ w(t - a₀)`. -/
theorem exists_pow_lt_of_not_pow {p : ℕ} [CharP K p] (hp : p.Prime) (f : K[X]) {j : ℕ}
    (hj1 : 1 ≤ j) (hj : hasseDeriv j f ≠ 0) (hpow : ¬ ∃ e, j = p ^ e) :
    ∃ e, p ^ e < j ∧ ∃ a₀ : K, ∀ a : K,
      W.valuation (t - algebraMap K F a) ≤ W.valuation (t - algebraMap K F a₀) →
        W.valuation (aeval t (hasseDeriv j f)) * W.valuation (t - algebraMap K F a) ^ j <
          W.valuation (aeval t (hasseDeriv (p ^ e) f)) *
            W.valuation (t - algebraMap K F a) ^ (p ^ e) := by
  obtain ⟨e, he, hd⟩ := exists_pow_lt_not_dvd_choose hp hj1 hpow
  exact ⟨e, he, h.exists_valuation_hasseDeriv_mul_lt hp f he hd hj⟩

/-- **The dominant index near the endpoint is a power of `p`** (Lemma A3.2 of the proof of T1, with Lemma A3.1). Let `K` have characteristic `p` and let `f` have degree at least `1`. There are `a₀ ∈ K` and `e` with `1 ≤ p ^ e ≤ deg f` such that for each `a ∈ K` with `w(t - a) < w(t - a₀)`, the term of index `p ^ e` is strictly larger than each other term, and `w(f(t) - f(a)) = w(f_{p^e}(t)) * w(t - a) ^ (p ^ e)`. -/
theorem exists_pow_dominant_index {p : ℕ} [CharP K p] (hp : p.Prime) (f : K[X])
    (hf : 0 < f.natDegree) :
    ∃ a₀ : K, ∃ e, p ^ e ∈ Icc 1 f.natDegree ∧
      W.valuation (aeval t (hasseDeriv (p ^ e) f)) ≠ 0 ∧
      ∀ a : K, W.valuation (t - algebraMap K F a) < W.valuation (t - algebraMap K F a₀) →
        (∀ j ∈ Icc 1 f.natDegree, j ≠ p ^ e →
          W.valuation (aeval t (hasseDeriv j f)) * W.valuation (t - algebraMap K F a) ^ j <
            W.valuation (aeval t (hasseDeriv (p ^ e) f)) *
              W.valuation (t - algebraMap K F a) ^ (p ^ e)) ∧
        W.valuation (aeval t f - algebraMap K F (f.eval a)) =
          W.valuation (aeval t (hasseDeriv (p ^ e) f)) *
            W.valuation (t - algebraMap K F a) ^ (p ^ e) := by
  obtain ⟨N, k, hk, hβk, hN⟩ := h.exists_valuation_sub_eq_seq f hf
  by_cases hpow : ∃ e, k = p ^ e
  · obtain ⟨e, rfl⟩ := hpow
    exact ⟨c N, e, hk, hβk, fun a ha => ⟨(hN a ha).1, (hN a ha).2.1⟩⟩
  exfalso
  have hkf : hasseDeriv k f ≠ 0 := fun h0 => hβk (by rw [h0, map_zero, map_zero])
  obtain ⟨hk1, hkd⟩ := mem_Icc.mp hk
  obtain ⟨e, he, a₁, ha₁⟩ := h.exists_pow_lt_of_not_pow hp f hk1 hkf hpow
  obtain ⟨m, hm⟩ := h.exists_lt_valuation_sub a₁
  set n := max m (N + 1)
  have hn1 : W.valuation (t - algebraMap K F (c n)) ≤ W.valuation (t - algebraMap K F a₁) :=
    le_trans (h.strictAnti.antitone (le_max_left m (N + 1))) hm.le
  have hn2 : W.valuation (t - algebraMap K F (c n)) < W.valuation (t - algebraMap K F (c N)) :=
    h.strictAnti (by omega)
  have hpe : p ^ e ∈ Icc 1 f.natDegree :=
    mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (pow_ne_zero e hp.ne_zero), by omega⟩
  exact lt_asymm (ha₁ (c n) hn1) ((hN (c n) hn2).1 (p ^ e) hpe he.ne)

/-- **Lemma A3.2 of the proof of T1 in additive form.** Let `K` have characteristic `p`. Let `e` be a map from the values to the real numbers with `e(x * y) = e(x) + e(y)` for nonzero `x, y` and `e(y) < e(x)` for nonzero `x < y`, and let `Λ` be an upper bound of the numbers `e(w(t - a))` with `a ∈ K`. Let `S` be the set of the indices `1 ≤ k ≤ deg f` with `f_k ≠ 0`. Then each `k ∈ S` where `e(w(f_k(t))) + kΛ` has its least value on `S` is a power of `p`. With `Λ` the distance of `t` from `K`, this is the statement `M(f) ⊆ {1, p, p^2, ...}` of Lemma A3.2. -/
theorem exists_eq_pow_of_isMin {p : ℕ} [CharP K p] (hp : p.Prime) (f : K[X])
    (e : W.ValueGroup → ℝ) (he : ∀ x y, x ≠ 0 → y ≠ 0 → e (x * y) = e x + e y)
    (he' : ∀ x y, x ≠ 0 → x < y → e y < e x) (Λ : ℝ)
    (hΛ : ∀ a : K, e (W.valuation (t - algebraMap K F a)) ≤ Λ) {k : ℕ}
    (hk : k ∈ Icc 1 f.natDegree) (hkf : hasseDeriv k f ≠ 0)
    (hmin : ∀ j ∈ Icc 1 f.natDegree, hasseDeriv j f ≠ 0 →
      e (W.valuation (aeval t (hasseDeriv k f))) + k * Λ ≤
        e (W.valuation (aeval t (hasseDeriv j f))) + j * Λ) :
    ∃ a, k = p ^ a := by
  classical
  have hpow : ∀ (x : W.ValueGroup) (n : ℕ), x ≠ 0 → e (x ^ n) = n * e x := by
    intro x n hx
    induction n with
    | zero =>
      have h1 := he 1 1 one_ne_zero one_ne_zero
      rw [mul_one] at h1
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      linarith
    | succ n ih =>
      rw [pow_succ, he _ _ (pow_ne_zero n hx) hx, ih, Nat.cast_succ]
      ring
  refine exists_eq_pow_of_isMin_of_near hp ((Icc 1 f.natDegree).filter fun j => hasseDeriv j f ≠ 0)
    (fun j => e (W.valuation (aeval t (hasseDeriv j f)))) Λ
    (fun j hj => (mem_Icc.mp (mem_filter.mp hj).1).1) ?_ (mem_filter.mpr ⟨hk, hkf⟩)
    (fun j hj => hmin j (mem_filter.mp hj).1 (mem_filter.mp hj).2)
  intro j hj i hi0 hij hd
  obtain ⟨hjI, hjf⟩ := mem_filter.mp hj
  have hif : hasseDeriv i f ≠ 0 := by
    intro h0
    have hg := hasseDeriv_sub_hasseDeriv_eq f hij.le
    rw [h0, map_zero, ← C_eq_natCast] at hg
    have hc : (j.choose i : K) ≠ 0 := fun h0 => hd ((CharP.cast_eq_zero_iff K p _).mp h0)
    exact mul_ne_zero (C_ne_zero.mpr hc) hjf hg.symm
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hi0, by have := (mem_Icc.mp hjI).2; omega⟩, hif⟩, ?_⟩
  obtain ⟨a₀, ha₀⟩ := h.exists_valuation_hasseDeriv_mul_pow_lt hp f hij hd hjf
  obtain ⟨m, hm⟩ := h.exists_lt_valuation_sub a₀
  refine ⟨e (W.valuation (t - algebraMap K F a₀)),
    lt_of_lt_of_le (he' _ _ (h.valuation_sub_ne_zero _) hm) (hΛ _), ?_⟩
  have hβj := h.valuation_aeval_ne_zero hjf
  have hγ := h.valuation_sub_ne_zero a₀
  have h1 := he' _ _ (mul_ne_zero hβj (pow_ne_zero _ hγ)) ha₀
  rw [he _ _ hβj (pow_ne_zero _ hγ), hpow _ _ hγ, Nat.cast_sub hij.le] at h1
  exact h1

end IsTranscendentalPseudoLimit

end Hypothesis

end Singularity
