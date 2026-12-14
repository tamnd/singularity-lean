/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# The chain of value groups of quadratic transforms

Target T8, milestone S16, issue #686. This file proves the arithmetic core of Theorem 2.3 ((MON) in dimension 2) of the research note "(MON): monomialization of the rank 1 coarsening by monoidal transforms" (`plans/research-mon.md`). The result goes into Section 12.18 of the handbook (Volume 9). The numbers here are the numbers of the note.

## The setting

Let `(A, m)` be a regular local ring of dimension 2, and let `d` be a valuation of rank 1 that dominates `A`, with a finitely generated value group `G = dK` of rational rank 2. Let `A = A_0 ⊆ A_1 ⊆ ...` be the quadratic transforms along `d`, with the regular systems of parameters `(x_i, y_i)` of the proof of Theorem 2.3. Put `a_i = d(x_i)`, `b_i = d(y_i)` and `ε_i = min(a_i, b_i)`. Lemma 2.1 gives the rule `IsQuadraticStep`: after the swap, the smaller value stays (`a_{i+1} = ε_i`), and if `a_i ≠ b_i`, then the other value becomes `max - min`.

The proof of Theorem 2.3 takes `0 ≠ h ∈ A` and puts `h_{i+1} = h_i / x_i^{r_i}` with `r_i = ord_{m_i}(h_i)`. Then `c_i = d(h_i) = d(h) - Σ_{j < i} r_j ε_j` is at least `0`, because `h_i ∈ A_i`, and `r_i ≥ 1` if `c_i > 0`, because then `h_i ∈ m_i`. The set `S = d(A ∖ 0)` generates `G`. The hypothesis `hdesc` of `exists_independent` is this fact for each `c ∈ S`.

## Main definitions

* `Singularity.GammaChain.IsQuadraticStep a b a' b'`: the values `(a', b')` of the parameters after one quadratic transform, from the values `(a, b)` before it.

## Main results

* `Singularity.GammaChain.span_le_of_isQuadraticStep`: `Γ_i ⊆ Γ_{i+1}` for the groups `Γ_i = ℤ a_i + ℤ b_i`.
* `Singularity.GammaChain.false_of_nsmul_le`: the Archimedean argument. In an Archimedean ordered group, the partial sums `Σ_{j < i} r_j ε_j` with `r_j ≥ 1` and `p ε_j ≥ g > 0` for large `j` are not bounded.
* `Singularity.GammaChain.exists_independent`: the arithmetic core of Theorem 2.3. Some pair `a_N, b_N` is independent over `ℤ`. Then Lemma 2.2 of the note gives (H_d) for `A_N`.

## The check of the note

The proof of Theorem 2.3 is correct. The formal proof follows it with one change in the order of the steps. The note uses that a subgroup of rank 1 of `G ≅ ℤ^2` is `ℤ g`, and that each positive element of `ℤ g` is at least `g`. Here the stable group `Γ_∞ = ℤ a + ℤ b` has a relation `p a = q b` with `p > 0`, so `p x ∈ ℤ b` for each `x ∈ Γ_∞`, and `p ε_j ≥ b` for large `j`. This is the same discreteness, without the structure of subgroups of `ℤ^2`. The finite generation of `G` is used only to make the chain `Γ_i` stable, as Remark 1 after Theorem 2.3 says. The hypothesis "rational rank 2" enters as two elements of `G` that are independent over `ℤ`.

## References

* The research note `plans/research-mon.md`, Lemma 2.1, Theorem 2.3 and Section 5.2.
* The handbook, Volume 9, Section 12.18.
-/

namespace Singularity.GammaChain

open Finset

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- **One quadratic transform on the values of the parameters** (Lemma 2.1 of the note and the algorithm of Theorem 2.3). The values before the step are `a = d(x_i)` and `b = d(y_i)`. After the swap, the parameter of smaller value stays, so `a' = min a b`. If `a ≠ b`, then the other parameter is `y_i / x_i` (Lemma 2.1 (5)), so `b' = max a b - min a b`. If `a = b`, then `b'` is the value of `f(y_i / x_i)`, and it is not known. -/
def IsQuadraticStep (a b a' b' : G) : Prop :=
  a' = min a b ∧ (a ≠ b → b' = max a b - min a b)

omit [IsOrderedAddMonoid G] in
/-- **`Γ_i ⊆ Γ_{i+1}`** (the proof of Theorem 2.3 of the note). -/
theorem span_le_of_isQuadraticStep {a b a' b' : G} (h : IsQuadraticStep a b a' b') :
    Submodule.span ℤ {a, b} ≤ Submodule.span ℤ {a', b'} := by
  obtain ⟨h1, h2⟩ := h
  have hmin : min a b ∈ Submodule.span ℤ {a', b'} :=
    h1 ▸ Submodule.subset_span (Set.mem_insert _ _)
  have hmax : max a b ∈ Submodule.span ℤ {a', b'} := by
    by_cases hab : a = b
    · rw [hab, max_self]
      rw [hab, min_self] at hmin
      exact hmin
    · have : max a b = b' + min a b := by rw [h2 hab]; abel
      rw [this]
      exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)) hmin
  rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab] at hmin
    rw [max_eq_right hab] at hmax
    exact ⟨hmin, hmax⟩
  · rw [min_eq_right hab] at hmin
    rw [max_eq_left hab] at hmax
    exact ⟨hmax, hmin⟩

/-- **The Archimedean argument of the proof of Theorem 2.3 of the note.** Let `G` be Archimedean, `g > 0`, `p ∈ ℕ`, and let `r_j ≥ 1` and `g ≤ p ε_j` for all `j ≥ i₀`. Then the partial sums `Σ_{j < i} r_j ε_j` are not bounded above. In the note `p = 1`, `g` is the generator of `Γ_∞`, and the bound is `d(h)`. -/
theorem false_of_nsmul_le [Archimedean G] {g c : G} (hg : 0 < g) {ε : ℕ → G} {r : ℕ → ℕ}
    {p i₀ : ℕ} (hr : ∀ j, i₀ ≤ j → 1 ≤ r j) (hp : ∀ j, i₀ ≤ j → g ≤ p • ε j)
    (hc : ∀ i, ∑ j ∈ range i, r j • ε j ≤ c) : False := by
  set P : ℕ → G := fun i => ∑ j ∈ range i, r j • ε j with hP
  -- each step from `i₀` on adds at least `g` to `p • P i`
  have hstep : ∀ k, p • P i₀ + k • g ≤ p • P (i₀ + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hj : g ≤ p • (r (i₀ + k) • ε (i₀ + k)) := by
        rw [smul_comm]
        have h0 : 0 ≤ p • ε (i₀ + k) := hg.le.trans (hp _ (by omega))
        calc g ≤ p • ε (i₀ + k) := hp _ (by omega)
          _ = 1 • (p • ε (i₀ + k)) := (one_nsmul _).symm
          _ ≤ r (i₀ + k) • (p • ε (i₀ + k)) := nsmul_le_nsmul_left h0 (hr _ (by omega))
      have hs : P (i₀ + (k + 1)) = P (i₀ + k) + r (i₀ + k) • ε (i₀ + k) := by
        simp only [hP, ← add_assoc, sum_range_succ]
      rw [hs, smul_add, succ_nsmul, ← add_assoc]
      exact add_le_add ih hj
  obtain ⟨n, hn⟩ := Archimedean.arch (p • c - p • P i₀) hg
  have h1 := hstep (n + 1)
  have h2 : p • P (i₀ + (n + 1)) ≤ p • c := nsmul_le_nsmul_right (hc _) p
  rw [succ_nsmul] at h1
  have : p • c - p • P i₀ < (n + 1) • g := by
    rw [succ_nsmul]
    exact lt_of_le_of_lt hn (lt_add_of_pos_right _ hg)
  rw [succ_nsmul] at this
  have h3 := h1.trans h2
  have h4 : p • P i₀ + (n • g + g) ≤ p • c := h3
  have h5 : n • g + g ≤ p • c - p • P i₀ := by
    rw [le_sub_iff_add_le, add_comm]
    exact h4
  exact absurd (h5.trans_lt this) (lt_irrefl _)

/-- A relation `p a = q b` with `p > 0` from a relation over `ℤ` that is not trivial, for positive `a` and `b`. -/
theorem exists_relation {a b : G} (hb : 0 < b) {m n : ℤ} (hmn : m • a + n • b = 0)
    (hne : ¬(m = 0 ∧ n = 0)) : ∃ p : ℕ, p ≠ 0 ∧ ∃ q : ℤ, (p : ℤ) • a = q • b := by
  by_cases hm : m = 0
  · exfalso
    have hn : n ≠ 0 := fun h => hne ⟨hm, h⟩
    rw [hm, zero_smul, zero_add] at hmn
    rcases lt_or_gt_of_ne hn with hn | hn
    · have : 0 < (-n) • b := zsmul_pos hb (by omega)
      rw [neg_smul, hmn, neg_zero] at this
      exact lt_irrefl _ this
    · have : 0 < n • b := zsmul_pos hb hn
      rw [hmn] at this
      exact lt_irrefl _ this
  · refine ⟨m.natAbs, by omega, ?_⟩
    rcases le_or_gt 0 m with h | h
    · refine ⟨-n, ?_⟩
      rw [Int.natCast_natAbs, abs_of_nonneg h, neg_smul, eq_neg_iff_add_eq_zero]
      exact hmn
    · refine ⟨n, ?_⟩
      rw [Int.natCast_natAbs, abs_of_neg h, neg_smul, neg_eq_iff_eq_neg, ← sub_eq_zero,
        sub_neg_eq_add]
      exact hmn

omit [LinearOrder G] [IsOrderedAddMonoid G] in
/-- Under a relation `p a = q b`, each `x ∈ ℤ a + ℤ b` has `p x ∈ ℤ b`. -/
theorem exists_zsmul_eq_of_mem_span {a b x : G} {p : ℕ} {q : ℤ} (hpq : (p : ℤ) • a = q • b)
    (hx : x ∈ Submodule.span ℤ {a, b}) : ∃ k : ℤ, (p : ℤ) • x = k • b := by
  obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.mp hx
  refine ⟨s * q + t * p, ?_⟩
  rw [smul_add, smul_comm (p : ℤ) s, hpq, smul_comm (p : ℤ) t, smul_smul, smul_smul, ← add_smul]

/-- In an ordered group, `k b > 0` with `b > 0` gives `k b ≥ b`. -/
theorem le_of_zsmul_pos {b : G} (hb : 0 < b) {k : ℤ} (hk : 0 < k • b) : b ≤ k • b := by
  have hk1 : 1 ≤ k := by
    by_contra h
    push Not at h
    have : k • b ≤ 0 := by
      have : 0 ≤ (-k) • b := zsmul_nonneg hb.le (by omega)
      rw [neg_smul] at this
      exact neg_nonneg.mp this
    exact absurd hk (not_lt.mpr this)
  obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' := ⟨k.toNat, by omega⟩
  rw [natCast_zsmul]
  rw [natCast_zsmul] at hk
  calc b = 1 • b := (one_nsmul b).symm
    _ ≤ k' • b := nsmul_le_nsmul_left hb.le (by omega)

/-- **The arithmetic core of Theorem 2.3 of the note.** Let `G` be an Archimedean ordered group (the value group of a valuation of rank 1) that is finitely generated and has two elements `u, v` that are independent over `ℤ` (rational rank at least 2). Let `a_i, b_i > 0` be the values of the parameters along the quadratic transforms (`IsQuadraticStep`), and put `ε_i = min(a_i, b_i)`. Let `S ⊆ G` generate `G` (the value semigroup `d(A ∖ 0)`), and let each `c ∈ S` have the descent of the proof: there are `r_j ∈ ℕ` such that `c - Σ_{j < i} r_j ε_j ≥ 0`, and `r_i ≥ 1` when it is `> 0`. Then for some `N`, the values `a_N` and `b_N` are independent over `ℤ`. -/
theorem exists_independent [Archimedean G] [Module.Finite ℤ G] {a b : ℕ → G}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hstep : ∀ i, IsQuadraticStep (a i) (b i) (a (i + 1)) (b (i + 1)))
    (hrank : ∃ u v : G, ∀ m n : ℤ, m • u + n • v = 0 → m = 0 ∧ n = 0)
    {S : Set G} (hS : Submodule.span ℤ S = ⊤)
    (hdesc : ∀ c ∈ S, ∃ r : ℕ → ℕ, ∀ i,
      0 ≤ c - ∑ j ∈ range i, r j • min (a j) (b j) ∧
        (0 < c - ∑ j ∈ range i, r j • min (a j) (b j) → 1 ≤ r i)) :
    ∃ N, ∀ m n : ℤ, m • a N + n • b N = 0 → m = 0 ∧ n = 0 := by
  by_contra hcon
  push Not at hcon
  set Γ : ℕ → Submodule ℤ G := fun i => Submodule.span ℤ {a i, b i} with hΓ
  have hmono : Monotone Γ := monotone_nat_of_le_succ fun i => span_le_of_isQuadraticStep (hstep i)
  -- the chain is stable, because `G` is noetherian over `ℤ`
  obtain ⟨i₀, hi₀⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨Γ, hmono⟩
  have hstab : ∀ i, i₀ ≤ i → Γ i = Γ i₀ := fun i hi => (hi₀ i hi).symm
  have hle : ∀ j, Γ j ≤ Γ i₀ := by
    intro j
    rcases le_total j i₀ with h | h
    · exact hmono h
    · exact (hstab j h).le
  -- a relation `p a = q b` in the stable group
  obtain ⟨m, n, hmn, hne⟩ := hcon i₀
  obtain ⟨p, hp, q, hpq⟩ := exists_relation (hb i₀) hmn (fun h => hne h.1 h.2 |>.elim)
  -- the stable group is not `G`
  have hmemε : ∀ j, min (a j) (b j) ∈ Γ i₀ := by
    intro j
    apply hle j
    rcases min_choice (a j) (b j) with h | h <;> rw [h]
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  have hntop : ¬ (⊤ : Submodule ℤ G) ≤ Γ i₀ := by
    intro htop
    obtain ⟨u, v, huv⟩ := hrank
    obtain ⟨k₁, hk₁⟩ := exists_zsmul_eq_of_mem_span hpq (htop Submodule.mem_top : u ∈ Γ i₀)
    obtain ⟨k₂, hk₂⟩ := exists_zsmul_eq_of_mem_span hpq (htop Submodule.mem_top : v ∈ Γ i₀)
    have h0 := huv (k₂ * p) (-(k₁ * p)) (by
      rw [mul_smul, hk₁, neg_smul, mul_smul, hk₂, smul_smul, smul_smul, mul_comm k₂ k₁,
        add_neg_cancel])
    have hk₁0 : k₁ = 0 := by
      have := h0.2
      rcases mul_eq_zero.mp (neg_eq_zero.mp this) with h | h
      · exact h
      · exact absurd (by exact_mod_cast h) hp
    have h1 := huv p 0 (by rw [hk₁, hk₁0, zero_smul, zero_smul, add_zero])
    exact hp (by exact_mod_cast h1.1)
  have hS' : ¬ S ⊆ Γ i₀ := fun h => hntop (hS ▸ Submodule.span_le.mpr h)
  obtain ⟨c, hcS, hcΓ⟩ := Set.not_subset.mp hS'
  obtain ⟨r, hr⟩ := hdesc c hcS
  -- the partial sums lie in the stable group, so `c` minus them is positive
  have hsum : ∀ i, ∑ j ∈ range i, r j • min (a j) (b j) ∈ Γ i₀ := fun i =>
    Submodule.sum_mem _ fun j _ => Submodule.smul_of_tower_mem _ _ (hmemε j)
  have hpos : ∀ i, 0 < c - ∑ j ∈ range i, r j • min (a j) (b j) := by
    intro i
    refine lt_of_le_of_ne (hr i).1 fun h => hcΓ ?_
    have : c = ∑ j ∈ range i, r j • min (a j) (b j) := by
      rw [eq_comm, sub_eq_zero] at h
      exact h
    rw [this]
    exact hsum i
  -- the Archimedean argument with `g = b i₀`
  refine false_of_nsmul_le (hb i₀) (p := p) (i₀ := i₀) (ε := fun j => min (a j) (b j))
    (r := r) (c := c) (fun j _ => (hr j).2 (hpos j)) ?_ fun i => (sub_pos.mp (hpos i)).le
  intro j _
  obtain ⟨k, hk⟩ := exists_zsmul_eq_of_mem_span hpq (hmemε j)
  have hεpos : 0 < min (a j) (b j) := lt_min (ha j) (hb j)
  have hppos : 0 < p • min (a j) (b j) := nsmul_pos hεpos hp
  rw [← natCast_zsmul, hk] at hppos ⊢
  exact le_of_zsmul_pos (hb i₀) hppos

end Singularity.GammaChain
