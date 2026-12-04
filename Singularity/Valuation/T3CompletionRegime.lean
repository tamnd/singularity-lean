/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3HRSmall
import Singularity.Valuation.T3CompletionEmbedding
import Singularity.Valuation.T3PDegreeAtMostM

/-!
# The completion in the case `d = r + 1`

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B3a of the proof tree. It gives two facts on the completion that the proof of HR in the case `d = r + 1` uses (box B7c).

1. The completion of an algebraically closed valued field of rank one is algebraically closed. This is fact (F6) of Section 7.2 of Volume 9 of the handbook, the part on completions. The handbook quotes it from [Kuh-book]. Here it is proved by root approximation. The named statement `Singularity.T3HRSmall.CompletionIsAlgClosed` is the same fact, and this file proves it.
2. The statement `IsAnalyticCompletion p r V` holds if and only if the completion of `K` has the `p`-degree `p ^ (r + 1)`. This is Lemma 7.2.3 of the handbook (Lemma 6.1.3), the case `d = r + 1`, for the completion of the library. So the closure of `K` in each complete field over `K` with the same valuation has the `p`-degree `p ^ (r + 1)`.

## Main results

* `Singularity.T3CompletionRegime.valuation_le_of_eval_eq_zero`: a root of a monic polynomial with coefficients of value at most `M ≥ 1` has value at most `M`.
* `Singularity.T3CompletionRegime.isAlgClosed_completion`: the completion of an algebraically closed field with a valuation of rank one is algebraically closed.
* `Singularity.T3CompletionRegime.completionIsAlgClosed`: the named statement `T3HRSmall.CompletionIsAlgClosed` holds.
* `Singularity.T3CompletionRegime.isUniformInducing_of_lt_iff`: a ring map between valued fields of rank one with the same order of values is a uniform embedding.
* `Singularity.T3CompletionRegime.isAnalyticCompletion_iff`: `IsAnalyticCompletion p r V` holds if and only if `[K̂ : K̂^p] = p ^ (r + 1)`.
* `Singularity.T3CompletionRegime.pDegree_closure_of_isAnalyticCompletion`: if `IsAnalyticCompletion p r V` holds, then the closure of `K` in a complete field `Ω` with the valuation of `K` has the `p`-degree `p ^ (r + 1)`.

## The proof

**The root approximation.** Let `L` be algebraically closed with a valuation `v` of rank one, and let `f` be a monic polynomial of degree `n ≥ 1` over the completion `L̂`. Let `M ≥ 1` bound the values of the coefficients of `f`. Then each root of `f` has value at most `M`. The field `L` is dense in `L̂`, so for each `k` there is a monic polynomial `g_k` of degree `n` with coefficients in `L` and `v (f (z) - g_k (z)) ≤ 2 ^ (-k n)` for `v (z) ≤ M`. The polynomial `g_k` splits over `L`. Let `β_k` be a root of `g_k`. Then `g_{k+1} (β_k) = ∏ (β_k - α)` over the roots `α` of `g_{k+1}`, and its value is at most `2 ^ (-k n)`. So one root `β_{k+1}` of `g_{k+1}` has `v (β_k - β_{k+1}) ≤ 2 ^ (-k)`. The sequence `β_k` is a Cauchy sequence, and its limit `β` is a root of `f`, since `v (f (β)) ≤ max (v (f (β) - g_k (β)), v (g_k (β)))` and `v (g_k (β)) ≤ v (β - β_k) M ^ n`. This proof does not use the characteristic.

**The `p`-degree.** Let `(L, w)` be the field of `IsAnalyticCompletion p r V`. The valuations of `K` and of `L` have the same order on `K`, and both have rank one. So the map `K → L` is a uniform embedding, and it extends to an isomorphism of `K̂` with the closure of `K` in `L`. This closure is `L`, since `K` is dense in `L`. An isomorphism keeps the `p`-degree.

## The scope

* The handbook quotes fact (F6) from [Kuh-book]. Here it is proved, so it is not a named hypothesis.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.2: the Setting, fact (F6) and Lemma 7.2.3 (Lemma 6.1.3).
* [Kuh-book] F.-V. Kuhlmann, Valuation Theory, book in preparation: the source of fact (F6).
-/

open scoped NNReal

open Polynomial

namespace Singularity

namespace T3CompletionRegime

open T3CompletionDegree T3CompletionEmbedding T3Assembly

universe u

/-! ### Roots and the values of the coefficients -/

section Roots

variable {L : Type*} [Field L] [Valued L ℝ≥0]

/-- **A bound for the values of a polynomial.** If the coefficients of `h` have value at most `ε`, the degree of `h` is at most `n`, `M ≥ 1` and `v (z) ≤ M`, then `v (h (z)) ≤ ε M ^ n`. -/
theorem valuation_eval_le {h : L[X]} {n : ℕ} (hn : h.natDegree ≤ n) {ε M : ℝ≥0}
    (hM : 1 ≤ M) (hc : ∀ i, Valued.v (h.coeff i) ≤ ε) {z : L} (hz : Valued.v z ≤ M) :
    Valued.v (h.eval z) ≤ ε * M ^ n := by
  rw [eval_eq_sum_range]
  refine (Valued.v : Valuation L ℝ≥0).map_sum_le fun i hi => ?_
  have hi' : i ≤ n := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hn
  rw [map_mul, map_pow]
  exact mul_le_mul' (hc i) ((pow_le_pow_left₀ zero_le hz i).trans (pow_le_pow_right₀ hM hi'))

/-- **The bound for the roots** (for Volume 9, Section 7.2, fact (F6), of the handbook). Let `f` be monic with coefficients of value at most `M`, with `M ≥ 1`. Then each root `z` of `f` has `v (z) ≤ M`. -/
theorem valuation_le_of_eval_eq_zero {f : L[X]} (hf : f.Monic) {M : ℝ≥0} (hM : 1 ≤ M)
    (hc : ∀ i, Valued.v (f.coeff i) ≤ M) {z : L} (hz : f.eval z = 0) : Valued.v z ≤ M := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 : 1 < Valued.v z := hM.trans_lt hlt
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at h1
    exact absurd h1 (not_lt.2 zero_le)
  set n := f.natDegree
  have hsum : f.eval z = z ^ n + ∑ i ∈ Finset.range n, f.coeff i * z ^ i := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hf.coeff_natDegree, one_mul, add_comm]
  have hlt' : Valued.v (∑ i ∈ Finset.range n, f.coeff i * z ^ i) < Valued.v (z ^ n) := by
    refine (Valued.v : Valuation L ℝ≥0).map_sum_lt
      ((_root_.map_ne_zero _).2 (pow_ne_zero _ hz0)) fun i hi => ?_
    have hi' : i + 1 ≤ n := Finset.mem_range.1 hi
    rw [map_mul, map_pow, map_pow]
    calc Valued.v (f.coeff i) * Valued.v z ^ i ≤ M * Valued.v z ^ i :=
          mul_le_mul_left (hc i) _
      _ < Valued.v z * Valued.v z ^ i :=
          mul_lt_mul_of_pos_right hlt (pow_pos (zero_lt_one.trans h1) i)
      _ = Valued.v z ^ (i + 1) := (pow_succ' _ _).symm
      _ ≤ Valued.v z ^ n := pow_le_pow_right₀ h1.le hi'
  have h := congrArg (Valued.v : Valuation L ℝ≥0) hz
  rw [hsum, (Valued.v : Valuation L ℝ≥0).map_add_eq_of_lt_left hlt', map_zero, map_pow] at h
  exact pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hz0) h

/-- **A near root of a split polynomial.** Let `G` be monic of degree `n > 0` and split. For each `x` some root `a` of `G` has `v (x - a) ^ n ≤ v (G (x))`. -/
theorem exists_mem_roots_pow_le {G : L[X]} (hG : G.Splits) (hmon : G.Monic)
    (hn : 0 < G.natDegree) (x : L) :
    ∃ a ∈ G.roots, Valued.v (x - a) ^ G.natDegree ≤ Valued.v (G.eval x) := by
  classical
  have hcard : Multiset.card G.roots = G.natDegree := splits_iff_card_roots.1 hG
  have hne : G.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    intro h0
    rw [h0, Multiset.card_zero] at hcard
    omega
  obtain ⟨a, ha, hmin⟩ := G.roots.toFinset.exists_min_image (fun b => Valued.v (x - b)) hne
  refine ⟨a, Multiset.mem_toFinset.1 ha, ?_⟩
  rw [hG.eval_eq_prod_roots_of_monic hmon, map_multiset_prod, Multiset.map_map]
  have h := Multiset.pow_card_le_prod
    (s := G.roots.map ((Valued.v : Valuation L ℝ≥0) ∘ (x - ·)))
    (a := Valued.v (x - a)) fun y hy => by
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hy
      exact hmin b (Multiset.mem_toFinset.2 hb)
  rwa [Multiset.card_map, hcard] at h

/-- **The value of a split polynomial near a root.** Let `G` be monic and split, and let `a` be a root of `G`. If `v (x - b) ≤ M` for each root `b`, with `M ≥ 1`, then `v (G (x)) ≤ v (x - a) M ^ n` with `n` the degree of `G`. -/
theorem valuation_eval_le_of_mem_roots {G : L[X]} (hG : G.Splits) (hmon : G.Monic) {M : ℝ≥0}
    (hM : 1 ≤ M) {x : L} (hx : ∀ b ∈ G.roots, Valued.v (x - b) ≤ M) {a : L}
    (ha : a ∈ G.roots) :
    Valued.v (G.eval x) ≤ Valued.v (x - a) * M ^ G.natDegree := by
  classical
  rw [hG.eval_eq_prod_roots_of_monic hmon, ← Multiset.cons_erase ha, Multiset.map_cons,
    Multiset.prod_cons, map_mul, map_multiset_prod]
  refine mul_le_mul_right ((Multiset.prod_le_pow_card _ M fun y hy => ?_).trans
    (pow_le_pow_right₀ hM ?_)) _
  · obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hy
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hc
    exact hx b (Multiset.mem_of_mem_erase hb)
  · rw [Multiset.card_map, Multiset.card_map]
    exact Multiset.card_erase_le.trans (card_roots' G)

end Roots

/-! ### The completion of an algebraically closed field -/

section AlgClosed

variable {L : Type*} [Field L] [Valued L ℝ≥0] [(Valued.v : Valuation L ℝ≥0).IsNontrivial]
  [IsAlgClosed L]

/-- **Monic split polynomials near `f`** (for Volume 9, Section 7.2, fact (F6), of the handbook). Let `f` be monic over the completion `L̂` with coefficients of value at most `M ≥ 1`, and let `η > 0`. Then there is a monic polynomial `G` over `L̂` with the degree of `f`, coefficients in `L`, and so split, with coefficients of value at most `M`, such that `v (f (z) - G (z)) ≤ η` for `v (z) ≤ M`. -/
theorem exists_monic_splits_near {f : (UniformSpace.Completion L)[X]} (hf : f.Monic) {M : ℝ≥0}
    (hM : 1 ≤ M) (hc : ∀ i, Valued.v (f.coeff i) ≤ M) {η : ℝ≥0} (hη : 0 < η) :
    ∃ G : (UniformSpace.Completion L)[X], G.Monic ∧ G.natDegree = f.natDegree ∧ G.Splits ∧
      (∀ i, Valued.v (G.coeff i) ≤ M) ∧
      ∀ z, Valued.v z ≤ M → Valued.v (f.eval z - G.eval z) ≤ η := by
  classical
  set n := f.natDegree
  have hMn : 0 < M ^ n := pow_pos (zero_lt_one.trans_le hM) n
  set ε : ℝ≥0 := min 1 (η / M ^ n) with hεdef
  have hε : 0 < ε := lt_min one_pos (div_pos hη hMn)
  choose c hc' using fun i => T3HRSmall.exists_valuation_sub_coe_lt (f.coeff i) hε
  set S : L[X] := ∑ i ∈ Finset.range n, C (c i) * X ^ i with hSdef
  have hS : ∀ j, S.coeff j = if j < n then c j else 0 := by
    intro j
    simp only [hSdef, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range]
  have hSdeg : S.degree < n := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [hS, ite_eq_right (not_lt.2 hm)]
  set g : L[X] := X ^ n + S with hgdef
  have hg : g.Monic := monic_X_pow_add hSdeg
  have hgdeg : g.natDegree = n := by
    rw [hgdef, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  set G := g.map (UniformSpace.Completion.coeRingHom : L →+* UniformSpace.Completion L) with hGdef
  have hGc : ∀ j, G.coeff j =
      (((if j = n then 1 else 0) + (if j < n then c j else 0) : L) : UniformSpace.Completion L) :=
    fun j => by
      rw [hGdef, coeff_map, hgdef, coeff_add, coeff_X_pow, hS]
      rfl
  have hdiff : ∀ j, Valued.v (f.coeff j - G.coeff j) ≤ ε := by
    intro j
    rw [hGc]
    rcases lt_trichotomy j n with hj | rfl | hj
    · rw [ite_eq_right hj.ne, ite_eq_left hj, zero_add]
      exact (hc' j).le
    · rw [ite_eq_left rfl, ite_eq_right (lt_irrefl _), add_zero, hf.coeff_natDegree,
        UniformSpace.Completion.coe_one, sub_self, map_zero]
      exact zero_le
    · rw [ite_eq_right hj.ne', ite_eq_right (not_lt.2 hj.le), add_zero,
        coeff_eq_zero_of_natDegree_lt hj, UniformSpace.Completion.coe_zero, sub_self, map_zero]
      exact zero_le
  have hGdeg : G.natDegree = n := by
    rw [hGdef, natDegree_map, hgdeg]
  refine ⟨G, hg.map _, hGdeg, (IsAlgClosed.splits g).map _, fun i => ?_, fun z hz => ?_⟩
  · have e : G.coeff i = f.coeff i - (f.coeff i - G.coeff i) := by ring
    rw [e]
    exact ((Valued.v : Valuation (UniformSpace.Completion L) ℝ≥0).map_sub _ _).trans
      (max_le (hc i) ((hdiff i).trans ((min_le_left _ _).trans hM)))
  · rw [← eval_sub]
    refine (valuation_eval_le (n := n) (ε := ε) ?_ hM (fun j => ?_) hz).trans ?_
    · exact (natDegree_sub_le _ _).trans (max_le le_rfl hGdeg.le)
    · rw [coeff_sub]
      exact hdiff j
    · calc ε * M ^ n ≤ η / M ^ n * M ^ n := mul_le_mul_left (min_le_right _ _) _
        _ = η := div_mul_cancel₀ η hMn.ne'

/-- **The completion of an algebraically closed field is algebraically closed** (Volume 9, Section 7.2 of the handbook, fact (F6), the part on completions). Let `L` be an algebraically closed field with a valuation of rank one with values in `ℝ≥0`. Then the completion `L̂` is algebraically closed. The proof is the root approximation in the module docstring. It does not use the characteristic. -/
theorem isAlgClosed_completion : IsAlgClosed (UniformSpace.Completion L) := by
  refine IsAlgClosed.of_exists_root _ fun f hf hirr => ?_
  set n := f.natDegree with hndef
  have hn : 0 < n := hirr.natDegree_pos
  set M : ℝ≥0 := 1 + ∑ i ∈ Finset.range (n + 1), Valued.v (f.coeff i) with hMdef
  have hM : 1 ≤ M := le_self_add
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hc : ∀ i, Valued.v (f.coeff i) ≤ M := by
    intro i
    by_cases hi : i ≤ n
    · exact (Finset.single_le_sum (f := fun i => Valued.v (f.coeff i)) (fun _ _ => zero_le)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).trans le_add_self
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi), map_zero]
      exact zero_le
  set δ : ℝ≥0 := 2⁻¹ with hδdef
  have hδ0 : 0 < δ := inv_pos.2 two_pos
  have hδ1 : δ < 1 := inv_lt_one_of_one_lt₀ one_lt_two
  have hη : ∀ k : ℕ, 0 < (δ ^ k) ^ n := fun k => pow_pos (pow_pos hδ0 k) n
  choose G hGm hGd hGs hGc hGf using fun k : ℕ => exists_monic_splits_near hf hM hc (hη k)
  have hroot : ∀ k z, (G k).eval z = 0 → Valued.v z ≤ M := fun k z hz =>
    valuation_le_of_eval_eq_zero (hGm k) hM (hGc k) hz
  have hstep : ∀ (k : ℕ) (z : UniformSpace.Completion L), ∃ y : UniformSpace.Completion L,
      (G k).eval z = 0 → (G (k + 1)).eval y = 0 ∧ Valued.v (z - y) ≤ δ ^ k := by
    intro k z
    by_cases hz : (G k).eval z = 0
    · have hzM := hroot k z hz
      have hval : Valued.v ((G (k + 1)).eval z) ≤ (δ ^ k) ^ n := by
        have e : (G (k + 1)).eval z =
            (f.eval z - (G k).eval z) - (f.eval z - (G (k + 1)).eval z) := by
          rw [hz]
          ring
        rw [e]
        refine ((Valued.v : Valuation (UniformSpace.Completion L) ℝ≥0).map_sub _ _).trans
          (max_le (hGf k z hzM) ((hGf (k + 1) z hzM).trans ?_))
        exact pow_le_pow_left₀ zero_le (pow_le_pow_of_le_one zero_le hδ1.le (Nat.le_succ k)) n
      obtain ⟨a, ha, hle⟩ := exists_mem_roots_pow_le (hGs (k + 1)) (hGm (k + 1))
        (by rw [hGd]; exact hn) z
      rw [hGd] at hle
      exact ⟨a, fun _ => ⟨isRoot_of_mem_roots ha,
        (pow_le_pow_iff_left₀ zero_le zero_le hn.ne').1 (hle.trans hval)⟩⟩
    · exact ⟨z, fun h => absurd h hz⟩
  choose step hstep using hstep
  obtain ⟨b₀, hb₀⟩ : ∃ b, (G 0).eval b = 0 := (hGs 0).exists_eval_eq_zero (by
    rw [degree_eq_natDegree (hGm 0).ne_zero, hGd]
    exact_mod_cast hn.ne')
  set β : ℕ → UniformSpace.Completion L := fun k => Nat.rec b₀ (fun k z => step k z) k
    with hβdef
  have hβroot : ∀ k, (G k).eval (β k) = 0 := by
    intro k
    induction k with
    | zero => exact hb₀
    | succ k ih => exact (hstep k (β k) ih).1
  have hβstep : ∀ k, Valued.v (β k - β (k + 1)) ≤ δ ^ k := fun k =>
    (hstep k (β k) (hβroot k)).2
  have hβ : ∀ N j, N ≤ j → Valued.v (β j - β N) ≤ δ ^ N := by
    intro N j hj
    induction j, hj using Nat.le_induction with
    | base => rw [sub_self, map_zero]; exact zero_le
    | succ j hj ih =>
      have e : β (j + 1) - β N = (β j - β N) - (β j - β (j + 1)) := by ring
      rw [e]
      exact ((Valued.v : Valuation (UniformSpace.Completion L) ℝ≥0).map_sub _ _).trans
        (max_le ih ((hβstep j).trans (pow_le_pow_of_le_one zero_le hδ1.le hj)))
  obtain ⟨β', hlim⟩ := isSequentiallyComplete_of_completeSpace β fun ε hε => by
    obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hε hδ1
    refine ⟨N, fun i j hi hj => ?_⟩
    have e : β i - β j = (β i - β N) - (β j - β N) := by ring
    rw [e]
    exact (((Valued.v : Valuation (UniformSpace.Completion L) ℝ≥0).map_sub _ _).trans
      (max_le (hβ N i hi) (hβ N j hj))).trans_lt hN
  refine ⟨β', ?_⟩
  obtain ⟨N₁, hN₁⟩ := hlim 1 one_pos
  have hβM : Valued.v β' ≤ M := by
    have e : β' = β N₁ - (β N₁ - β') := by ring
    rw [e]
    exact ((Valued.v : Valuation (UniformSpace.Completion L) ℝ≥0).map_sub _ _).trans
      (max_le (hroot _ _ (hβroot N₁)) ((hN₁ N₁ le_rfl).le.trans hM))
  by_contra hne
  have hpos : 0 < Valued.v (f.eval β') := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hne)
  have hMn : 0 < M ^ n := pow_pos hM0 n
  obtain ⟨k₀, hk₀⟩ := NNReal.exists_pow_lt_of_lt_one (div_pos hpos hMn) hδ1
  obtain ⟨N, hN⟩ := hlim (δ ^ k₀) (pow_pos hδ0 _)
  set k := max k₀ N
  have hk : δ ^ k ≤ δ ^ k₀ := pow_le_pow_of_le_one zero_le hδ1.le (le_max_left _ _)
  have h1 : Valued.v (f.eval β' - (G k).eval β') ≤ δ ^ k₀ * M ^ n := by
    refine (hGf k β' hβM).trans ?_
    calc (δ ^ k) ^ n ≤ δ ^ k := pow_le_of_le_one zero_le (pow_le_one₀ zero_le hδ1.le) hn.ne'
      _ ≤ δ ^ k₀ := hk
      _ = δ ^ k₀ * 1 := (mul_one _).symm
      _ ≤ δ ^ k₀ * M ^ n := mul_le_mul_right (one_le_pow₀ hM) _
  have h2 : Valued.v ((G k).eval β') ≤ δ ^ k₀ * M ^ n := by
    have hmem : β k ∈ (G k).roots := (mem_roots (hGm k).ne_zero).2 (hβroot k)
    have hle := valuation_eval_le_of_mem_roots (hGs k) (hGm k) hM (x := β')
      (fun b hb => ((Valued.v : Valuation (UniformSpace.Completion L) ℝ≥0).map_sub _ _).trans
        (max_le hβM (hroot k b (isRoot_of_mem_roots hb)))) hmem
    rw [hGd] at hle
    refine hle.trans (mul_le_mul_left ?_ _)
    rw [Valuation.map_sub_swap]
    exact (hN k (le_max_right _ _)).le
  have h3 : Valued.v (f.eval β') ≤ δ ^ k₀ * M ^ n := by
    have e : f.eval β' = (f.eval β' - (G k).eval β') + (G k).eval β' := by ring
    rw [e]
    exact ((Valued.v : Valuation (UniformSpace.Completion L) ℝ≥0).map_add _ _).trans
      (max_le h1 h2)
  exact absurd ((lt_div_iff₀ hMn).1 hk₀) (not_lt.2 h3)

end AlgClosed

/-- **Fact (F6), the part on completions, holds** (Volume 9, Section 7.2 of the handbook, fact (F6)). The named statement `Singularity.T3HRSmall.CompletionIsAlgClosed` holds. -/
theorem completionIsAlgClosed : T3HRSmall.CompletionIsAlgClosed.{u} := by
  intro L _ _ _ h
  exact isAlgClosed_completion

/-! ### Uniform embeddings for valuations with the same order -/

section Uniform

variable {F : Type*} [Field F] [Valued F ℝ≥0] [(Valued.v : Valuation F ℝ≥0).IsNontrivial]
  {L : Type*} [Field L] [Valued L ℝ≥0] [(Valued.v : Valuation L ℝ≥0).IsNontrivial]

omit [(Valued.v : Valuation L ℝ≥0).IsNontrivial] in
/-- **Small elements for two valuations.** Let `f : F → L` keep the order of the values. For each `ε > 0` there is `z ≠ 0` in `F` with `v (z) < ε` and `v (f (z)) < ε`. -/
theorem exists_valuation_lt_of_lt_iff (f : F →+* L)
    (hf : ∀ x y : F, Valued.v (f x) < Valued.v (f y) ↔ Valued.v x < Valued.v y) {ε : ℝ≥0}
    (hε : 0 < ε) : ∃ z : F, z ≠ 0 ∧ Valued.v z < ε ∧ Valued.v (f z) < ε := by
  obtain ⟨a, ha0, ha1⟩ :=
    Valuation.IsNontrivial.exists_lt_one (v := (Valued.v : Valuation F ℝ≥0))
  have hfa1 : Valued.v (f a) < 1 := by
    have h := (hf a 1).2 (by rwa [map_one])
    rwa [map_one, map_one] at h
  obtain ⟨n₁, hn₁⟩ := NNReal.exists_pow_lt_of_lt_one hε ha1
  obtain ⟨n₂, hn₂⟩ := NNReal.exists_pow_lt_of_lt_one hε hfa1
  refine ⟨a ^ (n₁ + n₂), pow_ne_zero _ ha0, ?_, ?_⟩
  · rw [map_pow]
    exact (pow_le_pow_of_le_one zero_le ha1.le (Nat.le_add_right _ _)).trans_lt hn₁
  · rw [map_pow, map_pow]
    exact (pow_le_pow_of_le_one zero_le hfa1.le (Nat.le_add_left _ _)).trans_lt hn₂

/-- **A map that keeps the order of the values is a uniform embedding.** Let `F` and `L` be valued fields with values in `ℝ≥0` and valuations that are not trivial. A ring map `f : F → L` with `v (f x) < v (f y)` if and only if `v x < v y` is a uniform embedding. -/
theorem isUniformInducing_of_lt_iff (f : F →+* L)
    (hf : ∀ x y : F, Valued.v (f x) < Valued.v (f y) ↔ Valued.v x < Valued.v y) :
    IsUniformInducing f := by
  let := rankOne (Valued.v : Valuation F ℝ≥0)
  let := Valued.toNormedField F ℝ≥0
  let := rankOne (Valued.v : Valuation L ℝ≥0)
  let := Valued.toNormedField L ℝ≥0
  rw [Metric.isUniformInducing_iff]
  refine ⟨Metric.uniformContinuous_iff.2 fun ε hε => ?_, fun δ hδ => ?_⟩
  · obtain ⟨z, hz0, -, hz⟩ := exists_valuation_lt_of_lt_iff f hf (ε := ⟨ε, hε.le⟩) hε
    refine ⟨((Valued.v z : ℝ≥0) : ℝ),
      NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hz0)),
      fun {x y} hxy => ?_⟩
    rw [dist_eq_norm, norm_eq] at hxy
    rw [dist_eq_norm, ← map_sub, norm_eq]
    have h := (hf (x - y) z).2 (by exact_mod_cast hxy)
    exact (NNReal.coe_lt_coe.2 (h.trans hz)).trans_eq rfl
  · obtain ⟨z, hz0, hz, -⟩ := exists_valuation_lt_of_lt_iff f hf (ε := ⟨δ, hδ.le⟩) hδ
    refine ⟨((Valued.v (f z) : ℝ≥0) : ℝ), NNReal.coe_pos.2 (pos_iff_ne_zero.2
      ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero f).2 hz0))), fun {x y} hxy => ?_⟩
    rw [dist_eq_norm, ← map_sub, norm_eq] at hxy
    rw [dist_eq_norm, norm_eq]
    have h := (hf (x - y) z).1 (by exact_mod_cast hxy)
    exact (NNReal.coe_lt_coe.2 (h.trans hz)).trans_eq rfl

end Uniform

/-! ### `IsAnalyticCompletion` and the `p`-degree of the completion -/

section Regime

variable {p r : ℕ} {K : Type u} [Field K] {V : ValuationSubring K}
  [Valued K ℝ≥0] [(Valued.v : Valuation K ℝ≥0).IsNontrivial]

/-- **`IsAnalyticCompletion` gives `[K̂ : K̂^p] = p ^ (r + 1)`** (Volume 9, Lemma 7.2.3 of the handbook, which is Lemma 6.1.3, the case `d = r + 1`). Let the valuation of `K` with values in `ℝ≥0` have the order of `V`. If `IsAnalyticCompletion p r V` holds, then the completion `K̂` has `[K̂ : K̂^p] = p ^ (r + 1)`. -/
theorem pDegree_completion_of_isAnalyticCompletion
    (hV : ∀ x y : K, Valued.v x < Valued.v y ↔ V.valuation x < V.valuation y)
    (h : IsAnalyticCompletion p r V) : pDegree (UniformSpace.Completion K) p = p ^ (r + 1) := by
  obtain ⟨L, _, _, w, hequiv, hcomp, hdense, hdeg⟩ := h
  let : Valued L ℝ≥0 := Valued.mk' w
  have hf : ∀ x y : K, Valued.v (algebraMap K L x) < Valued.v (algebraMap K L y) ↔
      Valued.v x < Valued.v y := fun x y => by
    rw [hV]
    exact hequiv.lt_iff_lt
  obtain ⟨a, ha0, ha1⟩ :=
    Valuation.IsNontrivial.exists_lt_one (v := (Valued.v : Valuation K ℝ≥0))
  have hfa1 : Valued.v (algebraMap K L a) < 1 := by
    have h := (hf a 1).2 (by rwa [map_one])
    rwa [map_one, map_one] at h
  have hfa0 : Valued.v (algebraMap K L a) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 ha0)
  have : (Valued.v : Valuation L ℝ≥0).IsNontrivial :=
    ⟨⟨algebraMap K L a, hfa0, hfa1.ne⟩⟩
  have := T3RationalDense.completeSpace_of_isSequentiallyComplete (L := L) hcomp
  have hfu := isUniformInducing_of_lt_iff (algebraMap K L) hf
  have htop : (algebraMap K L).fieldRange.topologicalClosure = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    change z ∈ closure ((algebraMap K L).fieldRange : Set L)
    rw [T3PDegreeAtMostM.mem_closure_iff_valuation]
    intro ε hε
    obtain ⟨y, hy0, -, hy⟩ := exists_valuation_lt_of_lt_iff (algebraMap K L) hf hε
    obtain ⟨c, hc, hzc⟩ := hdense z (algebraMap K L y) ((_root_.map_ne_zero _).2 hy0)
    exact ⟨c, hc, hzc.trans hy⟩
  rw [pDegree_eq_of_ringEquiv (completionEquiv _ hfu), htop,
    pDegree_eq_of_ringEquiv (Subfield.topEquiv : (⊤ : Subfield L) ≃+* L)]
  exact (isAnalyticRegime_iff p r).1 hdeg

/-- **`[K̂ : K̂^p] = p ^ (r + 1)` gives `IsAnalyticCompletion`.** Let the valuation of `K` with values in `ℝ≥0` have the order of `V`. If the completion `K̂` has `[K̂ : K̂^p] = p ^ (r + 1)`, then `K̂` is a witness of `IsAnalyticCompletion p r V`. -/
theorem isAnalyticCompletion_of_pDegree_completion
    (hV : ∀ x y : K, Valued.v x < Valued.v y ↔ V.valuation x < V.valuation y)
    (h : pDegree (UniformSpace.Completion K) p = p ^ (r + 1)) : IsAnalyticCompletion p r V := by
  let : Algebra K (UniformSpace.Completion K) :=
    (UniformSpace.Completion.coeRingHom : K →+* UniformSpace.Completion K).toAlgebra
  refine ⟨UniformSpace.Completion K, inferInstance, inferInstance, Valued.v, fun a b => ?_,
    isSequentiallyComplete_of_completeSpace, T3HRSmall.denseSubfield_completion,
    (isAnalyticRegime_iff p r).2 h⟩
  change Valued.v (a : UniformSpace.Completion K) ≤ Valued.v (b : UniformSpace.Completion K) ↔ _
  rw [Valued.valuedCompletion_apply, Valued.valuedCompletion_apply]
  exact T3HRSmall.le_iff_of_lt_iff hV a b

/-- **`IsAnalyticCompletion` and the `p`-degree of the completion** (Volume 9, Lemma 7.2.3 of the handbook, which is Lemma 6.1.3, the case `d = r + 1`). Let the valuation of `K` with values in `ℝ≥0` have the order of `V`. Then `IsAnalyticCompletion p r V` holds if and only if `[K̂ : K̂^p] = p ^ (r + 1)`. -/
theorem isAnalyticCompletion_iff
    (hV : ∀ x y : K, Valued.v x < Valued.v y ↔ V.valuation x < V.valuation y) :
    IsAnalyticCompletion p r V ↔ pDegree (UniformSpace.Completion K) p = p ^ (r + 1) :=
  ⟨pDegree_completion_of_isAnalyticCompletion hV, isAnalyticCompletion_of_pDegree_completion hV⟩

/-- **The closure of `K` in a complete field** (Volume 9, Lemma 7.2.3 of the handbook, the case `d = r + 1`, for the closure). Let `Ω` be a complete valued field with values in `ℝ≥0`, and let `φ : K → Ω` keep the values. Let the valuation of `K` have the order of `V`, and let `IsAnalyticCompletion p r V` hold. Then the closure `L̂` of `φ (K)` in `Ω` has `[L̂ : L̂^p] = p ^ (r + 1)`. -/
theorem pDegree_closure_of_isAnalyticCompletion {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0]
    [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [CompleteSpace Ω] (φ : K →+* Ω)
    (hφ : ∀ x, Valued.v (φ x) = Valued.v x)
    (hV : ∀ x y : K, Valued.v x < Valued.v y ↔ V.valuation x < V.valuation y)
    (h : IsAnalyticCompletion p r V) :
    pDegree φ.fieldRange.topologicalClosure p = p ^ (r + 1) := by
  rw [← pDegree_eq_of_ringEquiv (completionEquiv φ (isUniformInducing_of_valuation_eq φ hφ))]
  exact pDegree_completion_of_isAnalyticCompletion hV h

end Regime

end T3CompletionRegime

end Singularity
