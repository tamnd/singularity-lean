/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5TestTwoHahn

/-!
# Target T5, Part T5-R: the block lemma for the generic point

This module is part of Target T5 (issue #678). It proves the arithmetic core of the generic point
lemma (Lemma 9.22.14 of the handbook) and of Theorem 9.31.2. The exponents are sums
`∑ 2ᵇ λ^{m_b}` with `λ = √2 - 1`, and the tool is the cluster lemma (Lemma 9.22.10) together with
the 2-adic lemma (Lemma 9.22.11).

## Main results

* `exists_free_window`: if a set of at most `s` natural numbers is given, each run of `s + 1`
  windows of width `W` contains a window with no point of the set inside.
* `cluster_window`: the cluster lemma for a signed sum, cut at a free window.
* `exists_block_bound`: the block lemma. Let `∑_{b ∈ S} N 2ᵇ λ^{m_b} - ∑_{l ∈ L} N 2^{l+j} λ^{n_l}`
  be an element `δ` of `ℤ√2` with a bounded conjugate. If the points `n_l` are far apart and far
  from `0`, then a subset `J ⊆ S` alone sums to `δ`, and `∑_J 2ᵇ + 2ʲ ∑_L 2ˡ ≤ ∑_S 2ᵇ`. In the
  case of equality, each `b ∈ S` outside `J` is a point `l + j` with `m_b = n_l`.
-/

namespace Singularity.T5TestTwoBlock

open Set
open Singularity.T5TestTwoExponents Singularity.T5TestTwoHahn

/-- **A free window.** For a set `S` of at most `s` indices with values `m x`, one of the `s + 1`
windows `(B + qW, B + qW + W)` with `q ≤ s` contains no value `m x`. -/
theorem exists_free_window {ι : Type*} (S : Finset ι) (m : ι → ℕ) (B W s : ℕ) (hW : 0 < W)
    (hS : S.card ≤ s) :
    ∃ q ≤ s, ∀ x ∈ S, m x ≤ B + q * W ∨ B + q * W + W ≤ m x := by
  classical
  have hlt : (S.image fun x => (m x - (B + 1)) / W).card < (Finset.range (s + 1)).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt (Finset.card_image_le.trans hS) (Nat.lt_succ_self s)
  obtain ⟨q, hq, hqn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨q, Nat.lt_succ_iff.1 (Finset.mem_range.1 hq), fun x hx => ?_⟩
  by_contra h
  push_neg at h
  obtain ⟨h1, h2⟩ := h
  apply hqn
  refine Finset.mem_image.2 ⟨x, hx, le_antisymm ?_ ?_⟩
  · have : (m x - (B + 1)) / W < q + 1 := by
      rw [Nat.div_lt_iff_lt_mul hW, add_mul, one_mul]
      omega
    omega
  · rw [Nat.le_div_iff_mul_le hW]
    omega

/-- **The cluster lemma at a free window.** If no exponent of the signed sum
`∑_S c_x λ^{m_x} - ∑_L c'_l λ^{n_l} = δ` lies strictly between `a` and `b`, and the gap `b - a` is
large, then the terms with exponent at most `a` alone sum to `δ`. -/
theorem cluster_window (S L : Finset ℕ) (c c' : ℕ → ℤ) (m n : ℕ → ℕ) (δ : ℤ√2) {a b : ℕ}
    {K C : ℝ} (hab : a ≤ b) (hK : ∑ x ∈ S, |(c x : ℝ)| + ∑ l ∈ L, |(c' l : ℝ)| ≤ K)
    (hC : |conjR δ| ≤ C) (hsmall : K * (K + C) * lam ^ (b - a) < 1)
    (hm : ∀ x ∈ S, m x ≤ a ∨ b ≤ m x) (hn : ∀ l ∈ L, n l ≤ a ∨ b ≤ n l)
    (hrel : ∑ x ∈ S, (c x : ℤ√2) * lamZ ^ m x - ∑ l ∈ L, (c' l : ℤ√2) * lamZ ^ n l = δ) :
    ∑ x ∈ S.filter (fun x => m x ≤ a), (c x : ℤ√2) * lamZ ^ m x -
      ∑ l ∈ L.filter (fun l => n l ≤ a), (c' l : ℤ√2) * lamZ ^ n l = δ := by
  classical
  have hsum : ∀ s t : Finset ℕ,
      ∑ u ∈ s.disjSum t, ((Sum.elim c (fun l => -c' l) u : ℤ) : ℤ√2) * lamZ ^ Sum.elim m n u =
        ∑ x ∈ s, (c x : ℤ√2) * lamZ ^ m x - ∑ l ∈ t, (c' l : ℤ√2) * lamZ ^ n l := by
    intro s t
    rw [Finset.sum_disjSum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp
  have habs : ∀ s t : Finset ℕ, s ⊆ S → t ⊆ L →
      ∑ u ∈ s.disjSum t, |((Sum.elim c (fun l => -c' l) u : ℤ) : ℝ)| ≤ K := by
    intro s t hs ht
    rw [Finset.sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr, Int.cast_neg, abs_neg]
    exact le_trans (add_le_add
      (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => abs_nonneg _)
      (Finset.sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => abs_nonneg _)) hK
  have key := cluster_core ((S.filter fun x => m x ≤ a).disjSum (L.filter fun l => n l ≤ a))
    ((S.filter fun x => ¬m x ≤ a).disjSum (L.filter fun l => ¬n l ≤ a))
    (Sum.elim c fun l => -c' l) (Sum.elim m n) δ (a := a) (b := b) ?_ ?_ hab
    (habs _ _ (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    (habs _ _ (Finset.filter_subset _ _) (Finset.filter_subset _ _)) hC hsmall ?_
  · rwa [hsum] at key
  · rintro (x | l) hu
    · simp only [Finset.inl_mem_disjSum, Finset.mem_filter] at hu
      exact hu.2
    · simp only [Finset.inr_mem_disjSum, Finset.mem_filter] at hu
      exact hu.2
  · rintro (x | l) hu
    · simp only [Finset.inl_mem_disjSum, Finset.mem_filter] at hu
      exact (hm x hu.1).resolve_left hu.2
    · simp only [Finset.inr_mem_disjSum, Finset.mem_filter] at hu
      exact (hn l hu.1).resolve_left hu.2
  · rw [hsum, hsum, ← hrel, ← Finset.sum_filter_add_sum_filter_not S (fun x => m x ≤ a),
      ← Finset.sum_filter_add_sum_filter_not L (fun l => n l ≤ a)]
    ring

/-- **The block lemma** (the arithmetic core of Lemma 9.22.14 and Theorem 9.31.2). For `N`, `d`,
`J₀` and a bound `C` there is a separation `R` with this property. Let `L ⊆ [0, d]` and let the
points `n_l` (`l ∈ L`) be at least `R` and at least `R` apart. Let `S ⊆ [0, d]`, `j ≤ J₀` and
`∑_{b ∈ S} N 2ᵇ λ^{m_b} - ∑_{l ∈ L} N 2^{l+j} λ^{n_l} = δ` with `|δ'| ≤ C`. Then a subset `J ⊆ S`
alone sums to `δ`, `∑_J 2ᵇ + 2ʲ ∑_L 2ˡ ≤ ∑_S 2ᵇ`, and in the case of equality each `b ∈ S \ J` is
a point `l + j` with `l ∈ L` and `m_b = n_l`. -/
theorem exists_block_bound (N d J0 : ℕ) (C : ℝ) :
    ∃ R : ℕ, ∀ (L : Finset ℕ) (n : ℕ → ℕ), (∀ l ∈ L, l ≤ d) → (∀ l ∈ L, R ≤ n l) →
      (∀ l ∈ L, ∀ l' ∈ L, l < l' → n l + R ≤ n l') →
      ∀ (S : Finset ℕ) (m : ℕ → ℕ) (j : ℕ) (δ : ℤ√2), 0 < N → (∀ b ∈ S, b ≤ d) → j ≤ J0 →
      |conjR δ| ≤ C →
      ∑ b ∈ S, ((N * 2 ^ b : ℕ) : ℤ√2) * lamZ ^ m b -
        ∑ l ∈ L, ((N * 2 ^ (l + j) : ℕ) : ℤ√2) * lamZ ^ n l = δ →
      ∃ J ⊆ S, ∑ b ∈ J, ((N * 2 ^ b : ℕ) : ℤ√2) * lamZ ^ m b = δ ∧
        ∑ b ∈ J, 2 ^ b + 2 ^ j * ∑ l ∈ L, 2 ^ l ≤ ∑ b ∈ S, 2 ^ b ∧
        (∑ b ∈ J, 2 ^ b + 2 ^ j * ∑ l ∈ L, 2 ^ l = ∑ b ∈ S, 2 ^ b →
          ∀ b ∈ S, b ∉ J → ∃ l ∈ L, b = l + j ∧ m b = n l) := by
  classical
  -- The constants.
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * ((d + 1) * (N * 2 ^ (d + J0))) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hP0 : 0 ≤ K * (K + |C|) := by positivity
  obtain ⟨W0, hW0⟩ := exists_lam_pow_lt (show (0 : ℝ) < 1 / (K * (K + |C|) + 1) by positivity)
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = W0 + 1 := ⟨_, rfl⟩
  have hWpos : 0 < W := by omega
  have hsmall : K * (K + |C|) * lam ^ W < 1 := by
    have h := hW0 W (by omega)
    rw [lt_div_iff₀ (by positivity)] at h
    have := lam_pow_pos W
    nlinarith
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = d + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = s * W + W := ⟨_, rfl⟩
  refine ⟨2 * Q + 1, ?_⟩
  intro L n hLd hnR hngap S m j δ hN hSd hj hC hrel
  -- The coefficients.
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℤ, c = fun b => ((N * 2 ^ b : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ → ℤ, c' = fun l => ((N * 2 ^ (l + j) : ℕ) : ℤ) := ⟨_, rfl⟩
  have hcb : ∀ b, c b = ((N * 2 ^ b : ℕ) : ℤ) := fun b => by rw [hc]
  have hcb' : ∀ l, c' l = ((N * 2 ^ (l + j) : ℕ) : ℤ) := fun l => by rw [hc']
  have hrel' : ∑ b ∈ S, (c b : ℤ√2) * lamZ ^ m b - ∑ l ∈ L, (c' l : ℤ√2) * lamZ ^ n l = δ := by
    simp only [hcb, hcb', Int.cast_natCast]
    exact hrel
  have hcard : ∀ T : Finset ℕ, (∀ x ∈ T, x ≤ d) → T.card ≤ s := fun T hT => by
    rw [hs]
    exact (Finset.card_le_card (fun x hx => Finset.mem_range.2 (Nat.lt_succ_of_le (hT x hx)))).trans
      (Finset.card_range _).le
  have hbound : ∀ (T : Finset ℕ) (e : ℕ → ℕ), (∀ x ∈ T, x ≤ d) → (∀ x ∈ T, e x ≤ d + J0) →
      ∑ x ∈ T, |(((N * 2 ^ e x : ℕ) : ℤ) : ℝ)| ≤ (d + 1) * (N * 2 ^ (d + J0)) := by
    intro T e hT he
    have hc : (T.card : ℝ) ≤ d + 1 := by
      have := hcard T hT
      rw [hs] at this
      exact_mod_cast this
    calc ∑ x ∈ T, |(((N * 2 ^ e x : ℕ) : ℤ) : ℝ)| ≤ ∑ _x ∈ T, ((N : ℝ) * 2 ^ (d + J0)) := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
          push_cast
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (he x hx))
            (Nat.cast_nonneg _)
      _ = T.card * (N * 2 ^ (d + J0)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d + 1) * (N * 2 ^ (d + J0)) := by gcongr
  have hKb : ∑ x ∈ S, |((c x : ℤ) : ℝ)| + ∑ l ∈ L, |((c' l : ℤ) : ℝ)| ≤ K := by
    have h1 : ∑ x ∈ S, |(((N * 2 ^ x : ℕ) : ℤ) : ℝ)| ≤ (d + 1) * (N * 2 ^ (d + J0)) :=
      hbound S (fun b => b) hSd (fun b hb => by have := hSd b hb; omega)
    have h2 : ∑ l ∈ L, |(((N * 2 ^ (l + j) : ℕ) : ℤ) : ℝ)| ≤ (d + 1) * (N * 2 ^ (d + J0)) :=
      hbound L (fun l => l + j) hLd (fun l hl => by have := hLd l hl; omega)
    simp only [hcb, hcb']
    rw [hK]
    linarith
  have hwin : ∀ a, (∀ x ∈ S, m x ≤ a ∨ a + W ≤ m x) → (∀ l ∈ L, n l ≤ a ∨ a + W ≤ n l) →
      ∑ x ∈ S.filter (fun x => m x ≤ a), (c x : ℤ√2) * lamZ ^ m x -
        ∑ l ∈ L.filter (fun l => n l ≤ a), (c' l : ℤ√2) * lamZ ^ n l = δ := fun a hm hn =>
    cluster_window S L c c' m n δ (Nat.le_add_right a W) hKb (hC.trans (le_abs_self C))
      (by rwa [Nat.add_sub_cancel_left]) hm hn hrel'
  have hqs : ∀ q ≤ s, q * W ≤ s * W := fun q hq => Nat.mul_le_mul_right W hq
  -- The low window.
  obtain ⟨q0, hq0s, hq0⟩ := exists_free_window S m 0 W s hWpos (hcard S hSd)
  have hq0W := hqs q0 hq0s
  have hlow0 := hwin (0 + q0 * W) hq0 (fun l hl => Or.inr (by have := hnR l hl; omega))
  have hLempty : L.filter (fun l => n l ≤ 0 + q0 * W) = ∅ :=
    Finset.filter_eq_empty_iff.2 (fun l hl => by have := hnR l hl; omega)
  rw [hLempty, Finset.sum_empty, sub_zero] at hlow0
  -- The windows around each `n l`.
  have hlo : ∀ l, ∃ q ≤ s, ∀ x ∈ S, m x ≤ n l - Q + q * W ∨ n l - Q + q * W + W ≤ m x :=
    fun l => exists_free_window S m (n l - Q) W s hWpos (hcard S hSd)
  have hhi : ∀ l, ∃ q ≤ s, ∀ x ∈ S, m x ≤ n l + q * W ∨ n l + q * W + W ≤ m x :=
    fun l => exists_free_window S m (n l) W s hWpos (hcard S hSd)
  choose ql hqls hql using hlo
  choose qh hqhs hqh using hhi
  obtain ⟨alo, halo⟩ : ∃ f : ℕ → ℕ, f = fun l => n l - Q + ql l * W := ⟨_, rfl⟩
  obtain ⟨ahi, hahi⟩ : ∃ f : ℕ → ℕ, f = fun l => n l + qh l * W := ⟨_, rfl⟩
  have haloE : ∀ l, alo l = n l - Q + ql l * W := fun l => by rw [halo]
  have hahiE : ∀ l, ahi l = n l + qh l * W := fun l => by rw [hahi]
  have hpos : ∀ l ∈ L, alo l + W ≤ n l ∧ n l ≤ ahi l ∧ Q + 1 ≤ alo l ∧ ahi l + W ≤ n l + Q ∧
      n l ≤ alo l + Q := by
    intro l hl
    have h1 := hnR l hl
    have h2 := hqs _ (hqls l)
    have h3 := hqs _ (hqhs l)
    rw [haloE, hahiE]
    omega
  have hfar : ∀ l ∈ L, ∀ l' ∈ L, l ≠ l' → n l' + (2 * Q + 1) ≤ n l ∨ n l + (2 * Q + 1) ≤ n l' := by
    intro l hl l' hl' hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inr (hngap l hl l' hl' h)
    · exact Or.inl (hngap l' hl' l hl h)
  have hcutlo : ∀ l ∈ L,
      ∑ x ∈ S.filter (fun x => m x ≤ alo l), (c x : ℤ√2) * lamZ ^ m x -
        ∑ l' ∈ L.filter (fun l' => n l' ≤ alo l), (c' l' : ℤ√2) * lamZ ^ n l' = δ := by
    intro l hl
    refine hwin (alo l) (fun x hx => by rw [haloE]; exact hql l x hx) (fun l' hl' => ?_)
    obtain ⟨h1, h2, h3, h4, h5⟩ := hpos l hl
    by_cases he : l = l'
    · subst he
      exact Or.inr h1
    · rcases hfar l hl l' hl' he with h | h
      · left; omega
      · right; omega
  have hcuthi : ∀ l ∈ L,
      ∑ x ∈ S.filter (fun x => m x ≤ ahi l), (c x : ℤ√2) * lamZ ^ m x -
        ∑ l' ∈ L.filter (fun l' => n l' ≤ ahi l), (c' l' : ℤ√2) * lamZ ^ n l' = δ := by
    intro l hl
    refine hwin (ahi l) (fun x hx => by rw [hahiE]; exact hqh l x hx) (fun l' hl' => ?_)
    obtain ⟨h1, h2, h3, h4, h5⟩ := hpos l hl
    by_cases he : l = l'
    · subst he
      exact Or.inl h2
    · rcases hfar l hl l' hl' he with h | h
      · left; omega
      · right; omega
  -- The blocks.
  obtain ⟨I, hI⟩ : ∃ I : ℕ → Finset ℕ,
      I = fun l => (S.filter fun x => m x ≤ ahi l).filter fun x => ¬m x ≤ alo l := ⟨_, rfl⟩
  have hmemI : ∀ l x, x ∈ I l ↔ x ∈ S ∧ m x ≤ ahi l ∧ ¬m x ≤ alo l := fun l x => by
    rw [hI]
    simp only [Finset.mem_filter, and_assoc]
  have hIsum : ∀ l ∈ L, ∑ x ∈ I l, (c x : ℤ√2) * lamZ ^ m x = (c' l : ℤ√2) * lamZ ^ n l := by
    intro l hl
    obtain ⟨h1, h2, h3, h4, h5⟩ := hpos l hl
    have e1 := hcuthi l hl
    have e2 := hcutlo l hl
    have hS1 : ∑ x ∈ S.filter (fun x => m x ≤ ahi l), (c x : ℤ√2) * lamZ ^ m x =
        ∑ x ∈ S.filter (fun x => m x ≤ alo l), (c x : ℤ√2) * lamZ ^ m x +
          ∑ x ∈ I l, (c x : ℤ√2) * lamZ ^ m x := by
      rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun x => m x ≤ ahi l))
        (fun x => m x ≤ alo l), Finset.filter_filter, hI]
      congr 1
      refine Finset.sum_congr (Finset.filter_congr fun x _ => ?_) fun _ _ => rfl
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨by omega, h⟩
    have hnot : l ∉ L.filter (fun l' => n l' ≤ alo l) := by
      simp only [Finset.mem_filter, not_and]
      intro _
      omega
    have hL1 : L.filter (fun l' => n l' ≤ ahi l) = insert l (L.filter (fun l' => n l' ≤ alo l)) := by
      ext l'
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hl', h⟩
        by_cases he : l' = l
        · exact Or.inl he
        · right
          refine ⟨hl', ?_⟩
          rcases hfar l hl l' hl' (Ne.symm he) with h' | h' <;> omega
      · rintro (rfl | ⟨hl', h⟩)
        · exact ⟨hl, h2⟩
        · exact ⟨hl', by omega⟩
    rw [hS1, hL1, Finset.sum_insert hnot] at e1
    linear_combination e1 - e2
  have hIfacts : ∀ l ∈ L, 2 ^ (l + j) ≤ ∑ b ∈ I l, 2 ^ b ∧
      (∑ b ∈ I l, 2 ^ b = 2 ^ (l + j) → I l = {l + j} ∧ m (l + j) = n l) := by
    intro l hl
    have hR := congrArg toR (hIsum l hl)
    simp only [map_sum, map_mul, map_intCast, toR_lamZ_pow, hcb, hcb'] at hR
    push_cast at hR
    have hN' : (N : ℝ) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ (l + j) * lam ^ ((n l : ℕ) : ℤ) =
        ∑ b ∈ I l, (2 : ℝ) ^ b * lam ^ ((m b : ℕ) : ℤ) := by
      simp only [zpow_natCast]
      apply mul_left_cancel₀ hN'
      rw [Finset.mul_sum]
      simp only [mul_assoc] at hR ⊢
      exact hR.symm
    have hne : (I l).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty, zpow_natCast] at h2
      have : (0 : ℝ) < 2 ^ (l + j) * lam ^ n l := mul_pos (by positivity) (lam_pow_pos _)
      linarith
    obtain ⟨-, hge, heq⟩ := two_adic_lemma (l + j) (n l) (I l) hne (fun x => (m x : ℤ)) h2
    refine ⟨hge, fun h => ?_⟩
    obtain ⟨h1, h2⟩ := heq.1 h
    exact ⟨h1, by exact_mod_cast h2⟩
  -- Assembly.
  set J := S.filter (fun x => m x ≤ 0 + q0 * W) with hJ
  have hdisjI : (L : Set ℕ).PairwiseDisjoint I := by
    intro l hl l' hl' hne
    have hl1 := Finset.mem_coe.1 hl
    have hl1' := Finset.mem_coe.1 hl'
    refine Finset.disjoint_left.2 fun x hx hx' => ?_
    rw [hmemI] at hx hx'
    obtain ⟨a1, a2, a3, a4, a5⟩ := hpos l hl1
    obtain ⟨b1, b2, b3, b4, b5⟩ := hpos l' hl1'
    rcases hfar l hl1 l' hl1' hne with h | h <;> omega
  have hdisjJ : Disjoint J (L.biUnion I) := by
    refine (Finset.disjoint_biUnion_right _ _ _).2 fun l hl => Finset.disjoint_left.2 fun x hx hx' => ?_
    rw [hmemI] at hx'
    rw [hJ, Finset.mem_filter] at hx
    obtain ⟨a1, a2, a3, a4, a5⟩ := hpos l hl
    omega
  have hsub : J ∪ L.biUnion I ⊆ S :=
    Finset.union_subset (Finset.filter_subset _ _)
      (Finset.biUnion_subset.2 fun l _ x hx => ((hmemI l x).1 hx).1)
  have h2j : 2 ^ j * ∑ l ∈ L, 2 ^ l = ∑ l ∈ L, 2 ^ (l + j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [pow_add, mul_comm]
  have hge' : ∑ l ∈ L, 2 ^ (l + j) ≤ ∑ l ∈ L, ∑ b ∈ I l, 2 ^ b :=
    Finset.sum_le_sum fun l hl => (hIfacts l hl).1
  have hunion : ∑ b ∈ J ∪ L.biUnion I, 2 ^ b =
      ∑ b ∈ J, 2 ^ b + ∑ l ∈ L, ∑ b ∈ I l, 2 ^ b := by
    rw [Finset.sum_union hdisjJ, Finset.sum_biUnion hdisjI]
  have hle : ∑ b ∈ J ∪ L.biUnion I, 2 ^ b ≤ ∑ b ∈ S, 2 ^ b := Finset.sum_le_sum_of_subset hsub
  refine ⟨J, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · simpa only [hcb, Int.cast_natCast] using hlow0
  · rw [h2j]
    omega
  · intro heqS b hb hbJ
    rw [h2j] at heqS
    have hX : ∑ l ∈ L, ∑ b ∈ I l, 2 ^ b = ∑ l ∈ L, 2 ^ (l + j) := by omega
    have hY : ∑ b ∈ J ∪ L.biUnion I, 2 ^ b = ∑ b ∈ S, 2 ^ b := by omega
    have hbU : b ∈ J ∪ L.biUnion I := by
      by_contra hbU
      have hsd := Finset.sum_sdiff hsub (f := fun b => 2 ^ b)
      have hb' : b ∈ S \ (J ∪ L.biUnion I) := Finset.mem_sdiff.2 ⟨hb, hbU⟩
      have := Finset.single_le_sum (f := fun b => 2 ^ b) (fun _ _ => Nat.zero_le _) hb'
      have hp : 0 < 2 ^ b := pow_pos (by norm_num) b
      omega
    rcases Finset.mem_union.1 hbU with h | h
    · exact absurd h hbJ
    · obtain ⟨l, hl, hbl⟩ := Finset.mem_biUnion.1 h
      have heach := (Finset.sum_eq_sum_iff_of_le (fun l hl => (hIfacts l hl).1)).1 hX.symm l hl
      obtain ⟨h1, h2⟩ := (hIfacts l hl).2 heach.symm
      rw [h1, Finset.mem_singleton] at hbl
      exact ⟨l, hl, hbl, by rw [hbl]; exact h2⟩

end Singularity.T5TestTwoBlock
