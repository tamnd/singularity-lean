/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5TestTwoGeneric

/-!
# Target T5, Part T5-R: the reduction to a finite negative part (Corollary 9.31.3)

This module is part of Target T5 (issue #678). It proves the open statement `NegPartReduction` of
`Singularity.Valuation.T5TestTwoRemoval`, and so Corollary 9.31.3 (`RemovalLemmaPoly`) and
Theorem 9.31.6 (`RemovalLemmaStatement`) of the handbook, for `k` algebraically closed of
characteristic `2` and `Δ` of odd index.

The proof follows Section 9.23 and Theorem 9.31.2 of the handbook, in this form.

1. An element `c ∈ K_Δ[Y]` is `∑_{s ≤ d} p_s Y^s` with `p_s ∈ K_Δ` (`exists_poly_form`).
2. With `Y = Ŷ + Ψ_M`, where `Ŷ` is a finite sum, `c = ∑_{t ≤ d} q_t Ψ_M^t` with `q_t ∈ K_Δ`. The
   terms of the `q_t` with positive exponents give a remainder of value at least `0` if `M` is large,
   so `c = ∑_{t ≤ d} E_t Ψ_M^t + o` with each `E_t` a finite sum of terms `u^h`, `h ≤ 0`, and
   `ν(o) ≥ 0`.
3. A term `a u^{2y} Ψ_M^{2s}` is `φ(√a u^y Ψ_M^s) - √a u^y Ψ_M^s` (`reduce_loop`). From the top
   level down, this removes all terms `u^h Ψ_M^t` with `t` even and `h ∈ 2Δ`.
4. The reduced expansion lies in `φ(H_Δ)`, so all `E_t` with `t ≥ 1` vanish, by
   `Singularity.T5TestTwoGeneric.eq_zero_of_reduced` (Lemma 9.22.14, Lemma 9.22.15 and
   Theorem 9.31.2). What remains is a finite sum `E_0` plus `o`, which has a finite negative part.

## Main results

* `negPartReduction`: `NegPartReduction k Δ` for `Δ` of odd index.
* `negPartReductionStatement`: the statement `NegPartReductionStatement`.
* `removalLemmaPoly`: Corollary 9.31.3 for `Δ` of odd index.
* `removalLemmaStatement`: Theorem 9.31.6 for all `Δ` of odd index (`RemovalLemmaStatement`).
-/

namespace Singularity.T5TestTwoReduction

open Set HahnSeries Pointwise
open Singularity.T5TestTwoExponents Singularity.T5TestTwoHahn Singularity.T5TestTwoRemoval
  Singularity.T5TestTwoGeneric

section Hahn

variable {k : Type*} [Field k]

/-! ### Finite sums of terms -/

/-- The finite sum `∑_{x ∈ S} v(x) u^x` over a finite set `S`. -/
noncomputable def fset (S : Set ℝ) (hS : S.Finite) (v : ℝ → k) : HahnSeries ℝ k :=
  ∑ x ∈ hS.toFinset, single x (v x)

theorem coeff_fset_of_mem {S : Set ℝ} (hS : S.Finite) (v : ℝ → k) {g : ℝ} (hg : g ∈ S) :
    (fset S hS v).coeff g = v g := by
  rw [fset, coeff_sum, Finset.sum_eq_single g (fun x _ hx => coeff_single_of_ne (Ne.symm hx))
    (fun h => absurd (hS.mem_toFinset.2 hg) h), coeff_single_same]

theorem coeff_fset_of_not_mem {S : Set ℝ} (hS : S.Finite) (v : ℝ → k) {g : ℝ} (hg : g ∉ S) :
    (fset S hS v).coeff g = 0 := by
  rw [fset, coeff_sum]
  refine Finset.sum_eq_zero fun x hx => coeff_single_of_ne ?_
  rintro rfl
  exact hg (hS.mem_toFinset.1 hx)

theorem support_fset_subset {S : Set ℝ} (hS : S.Finite) (v : ℝ → k) : (fset S hS v).support ⊆ S :=
  fun _ hg => by_contra fun h => hg (coeff_fset_of_not_mem hS v h)

/-- A finite sum of terms `u^h` with `h ∈ Δ` and `h ≤ 0`. -/
def IsNegFin (Δ : AddSubgroup ℝ) (f : HahnSeries ℝ k) : Prop :=
  f.support.Finite ∧ f.support ⊆ Δ ∧ f.support ⊆ Iic 0

theorem IsNegFin.sub {Δ : AddSubgroup ℝ} {f g : HahnSeries ℝ k} (hf : IsNegFin Δ f)
    (hg : IsNegFin Δ g) : IsNegFin Δ (f - g) :=
  ⟨(hf.1.union hg.1).subset (support_sub_subset f g),
    (support_sub_subset f g).trans (Set.union_subset hf.2.1 hg.2.1),
    (support_sub_subset f g).trans (Set.union_subset hf.2.2 hg.2.2)⟩

theorem IsNegFin.mem_KD {Δ : AddSubgroup ℝ} {f : HahnSeries ℝ k} (hf : IsNegFin Δ f) :
    f ∈ KD k Δ :=
  mem_KD_of_finite hf.1 hf.2.1

/-! ### Square roots and the halving of terms -/

variable (k) in
/-- A square root in `k`. -/
noncomputable def sqrtK [IsAlgClosed k] (a : k) : k :=
  (IsAlgClosed.exists_pow_nat_eq a (by norm_num : 0 < 2)).choose

theorem sqrtK_sq [IsAlgClosed k] (a : k) : sqrtK k a ^ 2 = a :=
  (IsAlgClosed.exists_pow_nat_eq a (by norm_num : 0 < 2)).choose_spec

variable (Δ : AddSubgroup ℝ) in
/-- The terms of `f` with exponents in `2Δ`. -/
noncomputable def evenPart (f : HahnSeries ℝ k) (hf : f.support.Finite) : HahnSeries ℝ k :=
  fset (f.support ∩ (two Δ : Set ℝ)) (hf.inter_of_left _) f.coeff

variable (Δ : AddSubgroup ℝ) in
/-- The square root of `evenPart Δ f`: the sum of the terms `√a u^y` for the terms `a u^{2y}` of `f`
with `2y ∈ 2Δ`. -/
noncomputable def halfPart [IsAlgClosed k] (f : HahnSeries ℝ k) (hf : f.support.Finite) :
    HahnSeries ℝ k :=
  fset ((fun x => x / 2) '' (f.support ∩ (two Δ : Set ℝ))) ((hf.inter_of_left _).image _)
    fun y => sqrtK k (f.coeff (2 * y))

theorem coeff_sub_evenPart {Δ : AddSubgroup ℝ} {f : HahnSeries ℝ k} (hf : f.support.Finite)
    {g : ℝ} (hg : g ∈ two Δ) : (f - evenPart Δ f hf).coeff g = 0 := by
  rw [coeff_sub, evenPart]
  by_cases hs : g ∈ f.support
  · rw [coeff_fset_of_mem (hf.inter_of_left (two Δ : Set ℝ)) _ ⟨hs, hg⟩, sub_self]
  · rw [coeff_fset_of_not_mem (hf.inter_of_left (two Δ : Set ℝ)) _ fun h => hs h.1,
      not_not.1 ((mem_support _ _).not.1 hs), sub_zero]

theorem sq_halfPart [CharP k 2] [IsAlgClosed k] {Δ : AddSubgroup ℝ} (f : HahnSeries ℝ k)
    (hf : f.support.Finite) : halfPart Δ f hf ^ 2 = evenPart Δ f hf := by
  ext g
  rw [coeff_sq, halfPart, evenPart]
  by_cases hg : g ∈ f.support ∩ (two Δ : Set ℝ)
  · have hm : g / 2 ∈ (fun x : ℝ => x / 2) '' (f.support ∩ (two Δ : Set ℝ)) := ⟨g, hg, rfl⟩
    rw [coeff_fset_of_mem _ _ hm, coeff_fset_of_mem _ _ hg]
    beta_reduce
    rw [show 2 * (g / 2) = g by ring, sqrtK_sq]
  · have hm : g / 2 ∉ (fun x : ℝ => x / 2) '' (f.support ∩ (two Δ : Set ℝ)) := by
      rintro ⟨x, hx, hxg⟩
      have : x = g := by linarith
      exact hg (this ▸ hx)
    rw [coeff_fset_of_not_mem _ _ hg, coeff_fset_of_not_mem _ _ hm, zero_pow two_ne_zero]

theorem isNegFin_evenPart {Δ : AddSubgroup ℝ} {f : HahnSeries ℝ k} (hf : IsNegFin Δ f) :
    IsNegFin Δ (evenPart Δ f hf.1) := by
  have h : (evenPart Δ f hf.1).support ⊆ f.support :=
    (support_fset_subset _ _).trans Set.inter_subset_left
  exact ⟨hf.1.subset h, h.trans hf.2.1, h.trans hf.2.2⟩

theorem isNegFin_halfPart [IsAlgClosed k] {Δ : AddSubgroup ℝ} {f : HahnSeries ℝ k}
    (hf : IsNegFin Δ f) : IsNegFin Δ (halfPart Δ f hf.1) := by
  have h := support_fset_subset (k := k) ((hf.1.inter_of_left (two Δ : Set ℝ)).image
    fun x => x / 2) fun y => sqrtK k (f.coeff (2 * y))
  refine ⟨((hf.1.inter_of_left _).image _).subset h, fun g hg => ?_, fun g hg => ?_⟩
  · obtain ⟨x, ⟨-, hx2⟩, rfl⟩ := h hg
    obtain ⟨y, hy, rfl⟩ := mem_two.1 hx2
    show 2 * y / 2 ∈ (Δ : Set ℝ)
    rw [show 2 * y / 2 = y by ring]
    exact hy
  · obtain ⟨x, ⟨hxs, -⟩, rfl⟩ := h hg
    have : x ≤ 0 := hf.2.2 hxs
    show x / 2 ≤ 0
    linarith

/-! ### The tail `Ψ_M` and the head `Y - Ψ_M` -/

theorem support_Y_sub_Psi (M : ℕ) :
    (Y k - Psi k M).support ⊆ (fun n : ℕ => -lam ^ (n + 1)) '' Iio M := by
  intro g hg
  rw [mem_support, coeff_sub, coeff_Y] at hg
  by_cases hy : g ∈ ySupp
  · obtain ⟨n, rfl⟩ := hy
    by_cases hn : n < M
    · exact ⟨n, hn, rfl⟩
    · exfalso
      apply hg
      beta_reduce
      have hm : -lam ^ (n + 1) ∈ ySupp := ⟨n, rfl⟩
      rw [Set.indicator_of_mem hm,
        coeff_Psi_of_mem (mem_psiSupp.2 ⟨n + 1, by omega, rfl⟩)]
      exact sub_self _
  · exfalso
    apply hg
    rw [Set.indicator_of_notMem hy, coeff_Psi_of_not_mem fun h => hy (psiSupp_subset_ySupp M h)]
    exact sub_zero _

theorem support_Y_sub_Psi_subset_ySupp (M : ℕ) : (Y k - Psi k M).support ⊆ ySupp := by
  intro g hg
  obtain ⟨n, -, rfl⟩ := support_Y_sub_Psi M hg
  exact ⟨n, rfl⟩

theorem Y_sub_Psi_mem_KD {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ) (M : ℕ) :
    Y k - Psi k M ∈ KD k Δ :=
  mem_KD_of_finite (((Set.finite_Iio M).image _).subset (support_Y_sub_Psi M)) fun _ hg =>
    hΔ (ySupp_subset_gamma0 (support_Y_sub_Psi_subset_ySupp M hg))

theorem Psi_mem_BD {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ) (M : ℕ) : Psi k M ∈ BD k Δ := by
  have h : Psi k M = Y k - (Y k - Psi k M) := by ring
  rw [h]
  exact sub_mem (Y_mem_BD Δ) (KD_le_BD Δ (Y_sub_Psi_mem_KD hΔ M))

theorem support_Psi_subset (M : ℕ) : (Psi k M).support ⊆ Ici (-lam ^ (M + 1)) := by
  intro g hg
  by_cases h : g ∈ psiSupp M
  · obtain ⟨m, hm, rfl⟩ := mem_psiSupp.1 h
    exact neg_le_neg (lam_pow_le_lam_pow (Nat.succ_le_of_lt hm))
  · exact absurd (coeff_Psi_of_not_mem h) hg

/-! ### The reduction loop -/

/-- **The reduction loop (Section 9.23, case (b) of Proposition 9.23.25).** Let `E_t` be finite sums
of terms `u^h` with `h ∈ Δ` and `h ≤ 0`, and let all terms of the `E_t` with `T < t ≤ d` have `t`
odd or `h ∉ 2Δ`. Then there are `E'_t` of the same kind, with this property for all `1 ≤ t ≤ d`,
and `b ∈ B_Δ` with `∑ E_t Ψ_M^t = ∑ E'_t Ψ_M^t + φ(b)`. Each step uses
`a u^{2y} Ψ_M^{2s} = φ(√a u^y Ψ_M^s) - √a u^y Ψ_M^s`. -/
theorem reduce_loop [CharP k 2] [IsAlgClosed k] {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ)
    (d M : ℕ) : ∀ T ≤ d, ∀ E : ℕ → HahnSeries ℝ k, (∀ t, IsNegFin Δ (E t)) →
      (∀ t, T < t → t ≤ d → ∀ h ∈ (E t).support, Odd t ∨ h ∉ two Δ) →
      ∃ E' : ℕ → HahnSeries ℝ k, ∃ b ∈ BD k Δ, (∀ t, IsNegFin Δ (E' t)) ∧
        (∀ t, 1 ≤ t → t ≤ d → ∀ h ∈ (E' t).support, Odd t ∨ h ∉ two Δ) ∧
        expVal k E d M = expVal k E' d M + phi b := by
  intro T
  induction T with
  | zero =>
    intro _ E hE hred
    exact ⟨E, 0, zero_mem _, hE, fun t ht1 htd => hred t (by omega) htd, by simp [phi]⟩
  | succ T ih =>
    intro hT E hE hred
    rcases Nat.even_or_odd (T + 1) with ⟨s, hs⟩ | hodd
    · -- The level `T + 1 = 2s` is even.
      have hsq := sq_halfPart (Δ := Δ) (E (T + 1)) (hE (T + 1)).1
      have hevN := isNegFin_evenPart (hE (T + 1))
      have hhpN := isNegFin_halfPart (hE (T + 1))
      have hc : ∀ g ∈ two Δ, (E (T + 1) - evenPart Δ (E (T + 1)) (hE (T + 1)).1).coeff g = 0 :=
        fun g hg => coeff_sub_evenPart (hE (T + 1)).1 hg
      generalize evenPart Δ (E (T + 1)) (hE (T + 1)).1 = ev at hsq hevN hc
      generalize halfPart Δ (E (T + 1)) (hE (T + 1)).1 = hp at hsq hhpN
      obtain ⟨E1, hE1⟩ : ∃ E1 : ℕ → HahnSeries ℝ k, ∀ t, E1 t =
          if t = T + 1 then E (T + 1) - ev else if t = s then E s - hp else E t :=
        ⟨fun t => if t = T + 1 then E (T + 1) - ev else if t = s then E s - hp else E t,
          fun t => rfl⟩
      have hsT : s ≠ T + 1 := by omega
      have hE1N : ∀ t, IsNegFin Δ (E1 t) := by
        intro t
        rw [hE1]
        split_ifs
        · exact (hE (T + 1)).sub hevN
        · exact (hE s).sub hhpN
        · exact hE t
      have hred1 : ∀ t, T < t → t ≤ d → ∀ h ∈ (E1 t).support, Odd t ∨ h ∉ two Δ := by
        intro t ht htd h hh
        rcases (show t = T + 1 ∨ T + 1 < t by omega) with rfl | ht'
        · right
          intro h2
          rw [hE1, if_pos rfl] at hh
          exact hh (hc h h2)
        · rw [hE1, if_neg (show t ≠ T + 1 by omega), if_neg (show t ≠ s by omega)] at hh
          exact hred t ht' htd h hh
      obtain ⟨E', b', hb', hE'N, hred', hexp'⟩ := ih (by omega) E1 hE1N hred1
      set b := hp * Psi k M ^ s with hb
      have hbB : b ∈ BD k Δ :=
        mul_mem (KD_le_BD Δ hhpN.mem_KD) (pow_mem (Psi_mem_BD hΔ M) s)
      have hphi : phi b = ev * Psi k M ^ (T + 1) + hp * Psi k M ^ s := by
        rw [phi, hb, mul_pow, hsq, ← pow_mul, mul_two, hs]
      have hterm : ∀ t, E t * Psi k M ^ t = E1 t * Psi k M ^ t +
          (if t = T + 1 then ev * Psi k M ^ (T + 1) else if t = s then hp * Psi k M ^ s else 0) := by
        intro t
        rw [hE1]
        split_ifs with h1 h2
        · subst h1
          ring
        · subst h2
          ring
        · ring
      have hexp : expVal k E d M = expVal k E1 d M + phi b := by
        rw [expVal, expVal, Finset.sum_congr rfl fun t _ => hterm t, Finset.sum_add_distrib, hphi]
        congr 1
        rw [Finset.sum_eq_add_of_mem (T + 1) s (Finset.mem_range.2 (by omega))
          (Finset.mem_range.2 (by omega)) hsT.symm]
        · simp [hsT]
        · intro t _ ht
          simp [ht.1, ht.2]
      exact ⟨E', b' + b, add_mem hb' hbB, hE'N, hred', by rw [hexp, hexp', phi_add]; ring⟩
    · -- The level `T + 1` is odd.
      refine ih (by omega) E hE fun t ht htd h hh => ?_
      rcases (show t = T + 1 ∨ T + 1 < t by omega) with rfl | ht'
      · exact Or.inl hodd
      · exact hred t ht' htd h hh

/-! ### The polynomial form and the expansion in `Ψ_M` -/

/-- An element of `K_Δ[Y]` is a polynomial `∑_{s ≤ d} p_s Y^s` with coefficients `p_s ∈ K_Δ`. -/
theorem exists_poly_form {Δ : AddSubgroup ℝ} {c : HahnSeries ℝ k} (hc : c ∈ polyD k Δ) :
    ∃ (d : ℕ) (p : ℕ → HahnSeries ℝ k), (∀ s, p s ∈ KD k Δ) ∧
      c = ∑ s ∈ Finset.range (d + 1), p s * Y k ^ s := by
  have hle : polyD k Δ ≤ (Polynomial.eval₂RingHom (KD k Δ).subtype (Y k)).range := by
    rw [polyD, Subring.closure_le]
    rintro x (rfl | hx)
    · exact RingHom.mem_range.2 ⟨Polynomial.X, by simp⟩
    · exact RingHom.mem_range.2 ⟨Polynomial.C ⟨x, hx⟩, by simp⟩
  obtain ⟨q, rfl⟩ := RingHom.mem_range.1 (hle hc)
  refine ⟨q.natDegree, fun s => (q.coeff s : HahnSeries ℝ k), fun s => (q.coeff s).2, ?_⟩
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
  rfl

/-! ### Corollary 9.31.3 -/

/-- **The reduction to a finite negative part.** For `k` algebraically closed of characteristic `2`
and `Δ` of odd index, each `c ∈ K_Δ[Y] ∩ φ(H_Δ)` has a finite negative part after the subtraction
of some `φ(b)` with `b ∈ B_Δ`. This is the reduction loop of Section 9.23 together with
Theorem 9.31.2. -/
theorem negPartReduction [CharP k 2] [IsAlgClosed k] {Δ : AddSubgroup ℝ} (hΔ : IsOddIndex Δ) :
    NegPartReduction k Δ := by
  intro c hc hcφ
  obtain ⟨d, p, hpK, hcp⟩ := exists_poly_form hc
  -- The choice of `M`.
  set X : Set ℝ := ⋃ s ∈ Finset.range (d + 1), ⋃ e ∈ Finset.range (d + 1),
    (p s).support + sumPow ySupp e with hXdef
  have hX : X.IsPWO := by
    refine (Finset.isPWO_bUnion _).2 fun s _ => (Finset.isPWO_bUnion _).2 fun e _ => ?_
    exact (p s).isPWO_support.add (isPWO_sumPow isPWO_ySupp e)
  obtain ⟨ε, hε, hεX⟩ := exists_pos_lower (hX.mono Set.inter_subset_left) Set.inter_subset_right
  obtain ⟨M, hM⟩ := exists_lam_pow_lt (show 0 < ε / (d + 1) by positivity)
  have hMd : (d : ℝ) * lam ^ (M + 1) < ε := by
    have h1 := hM (M + 1) (by omega)
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith [lam_pow_pos (M + 1)]
  -- The expansion `c = ∑_{t ≤ d} q_t Ψ_M^t`.
  obtain ⟨q, hq⟩ : ∃ q : ℕ → HahnSeries ℝ k, ∀ t, q t =
      ∑ s ∈ Finset.range (d + 1), s.choose t • (p s * (Y k - Psi k M) ^ (s - t)) :=
    ⟨fun t => ∑ s ∈ Finset.range (d + 1), s.choose t • (p s * (Y k - Psi k M) ^ (s - t)),
      fun t => rfl⟩
  have hqK : ∀ t, q t ∈ KD k Δ := fun t => by
    rw [hq]
    exact sum_mem fun s _ => nsmul_mem (mul_mem (hpK s) (pow_mem (Y_sub_Psi_mem_KD hΔ.1 M) _)) _
  have hqX : ∀ t, (q t).support ⊆ X := by
    intro t g hg
    rw [mem_support, hq, coeff_sum] at hg
    obtain ⟨s, hs, hgs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
    have hgs' : g ∈ (p s * (Y k - Psi k M) ^ (s - t)).support :=
      (mem_support _ _).2 fun h0 => hgs (by
        simp only [coeff_nsmul, Pi.smul_apply, h0, smul_zero])
    have hsd := Finset.mem_range.1 hs
    refine Set.mem_iUnion₂.2 ⟨s, hs, Set.mem_iUnion₂.2 ⟨s - t, Finset.mem_range.2 (by omega), ?_⟩⟩
    exact Set.add_subset_add le_rfl ((support_pow_subset _ _).trans
      (sumPow_mono (support_Y_sub_Psi_subset_ySupp M) _)) (support_mul_subset hgs')
  have hcq : c = expVal k q d M := by
    rw [hcp, expVal]
    have hY : Y k = Psi k M + (Y k - Psi k M) := by ring
    calc ∑ s ∈ Finset.range (d + 1), p s * Y k ^ s
        = ∑ s ∈ Finset.range (d + 1), ∑ t ∈ Finset.range (d + 1), p s * (Psi k M ^ t *
            (Y k - Psi k M) ^ (s - t) * ((s.choose t : ℕ) : HahnSeries ℝ k)) := by
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [Finset.mem_range] at hs
          conv_lhs => rw [hY, add_pow, Finset.mul_sum]
          refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun t _ ht => ?_
          rw [Finset.mem_range, not_lt] at ht
          rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, mul_zero]
      _ = ∑ t ∈ Finset.range (d + 1), q t * Psi k M ^ t := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [nsmul_eq_mul]
          ring
  -- The truncation `E_t` of `q_t` to the exponents `h ≤ 0`.
  have hfinNeg : ∀ t, ((q t).support ∩ Iic 0).Finite := fun t =>
    (isLocFin_support_of_mem_KD (hqK t) 1).subset fun x hx =>
      ⟨hx.1, lt_of_le_of_lt (show x ≤ 0 from hx.2) one_pos⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ → HahnSeries ℝ k, ∀ t,
      E t = fset ((q t).support ∩ Iic 0) (hfinNeg t) (q t).coeff :=
    ⟨fun t => fset ((q t).support ∩ Iic 0) (hfinNeg t) (q t).coeff, fun t => rfl⟩
  have hEN : ∀ t, IsNegFin Δ (E t) := by
    intro t
    have h : (E t).support ⊆ (q t).support ∩ Iic 0 := by
      rw [hE]
      exact support_fset_subset _ _
    exact ⟨(hfinNeg t).subset h, fun g hg => mem_HD.1 (KD_le_HD Δ (hqK t)) (h hg).1,
      fun g hg => (h hg).2⟩
  -- The remainder `o = c - ∑ E_t Ψ_M^t` has value at least `0`.
  have hco : ∀ g < 0, (c - expVal k E d M).coeff g = 0 := by
    intro g hg
    rw [hcq, expVal, expVal, ← Finset.sum_sub_distrib, coeff_sum]
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [← sub_mul]
    by_contra hne
    obtain ⟨a, ha, b, hb, rfl⟩ := support_mul_subset ((mem_support _ _).2 hne)
    have ha' : 0 < a ∧ a ∈ (q t).support := by
      rw [mem_support, coeff_sub, hE] at ha
      by_cases ha0 : a ≤ 0
      · exfalso
        by_cases hs : a ∈ (q t).support
        · rw [coeff_fset_of_mem (hfinNeg t) _ ⟨hs, ha0⟩, sub_self] at ha
          exact ha rfl
        · rw [coeff_fset_of_not_mem (hfinNeg t) _ fun h => hs h.1, sub_zero] at ha
          exact hs ha
      · rw [coeff_fset_of_not_mem (hfinNeg t) _ fun h => ha0 h.2, sub_zero] at ha
        exact ⟨lt_of_not_ge ha0, ha⟩
    have hεa : ε ≤ a := hεX ⟨hqX t ha'.2, ha'.1⟩
    have hb' : (t : ℝ) * -lam ^ (M + 1) ≤ b :=
      sumPow_subset_Ici (support_Psi_subset M) t (support_pow_subset _ t hb)
    have htd : (t : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
    have h1 : (t : ℝ) * lam ^ (M + 1) ≤ d * lam ^ (M + 1) :=
      mul_le_mul_of_nonneg_right htd (lam_pow_pos _).le
    have hg' : a + b < 0 := hg
    linarith
  have ho : 0 ≤ (c - expVal k E d M).orderTop := orderTop_nonneg_of_coeff hco
  -- The reduction loop.
  obtain ⟨E', b, hb, hE'N, hred', hexp⟩ := reduce_loop hΔ.1 d M d le_rfl E hEN
    fun t ht htd => absurd htd (by omega)
  -- The reduced expansion lies in `φ(H_Δ)`, so it is `E'_0`.
  obtain ⟨x, hx, hxc⟩ := hcφ
  have hEH : expVal k E d M ∈ HD k Δ := by
    rw [expVal]
    exact sum_mem fun t _ => mul_mem (KD_le_HD Δ (hEN t).mem_KD)
      (pow_mem (BD_le_HD hΔ.1 (Psi_mem_BD hΔ.1 M)) t)
  have hoH : c - expVal k E d M ∈ HD k Δ :=
    sub_mem (BD_le_HD hΔ.1 (mem_BD_of_mem_polyD hc)) hEH
  obtain ⟨z, hz, hzo⟩ := exists_phi_eq_of_orderTop_nonneg hoH ho
  have hE'φ : expVal k E' d M ∈ phi '' (HD k Δ : Set (HahnSeries ℝ k)) := by
    refine ⟨x - b - z, sub_mem (sub_mem hx (BD_le_HD hΔ.1 hb)) hz, ?_⟩
    rw [phi_sub, phi_sub, hxc, hzo, hexp]
    ring
  have hzero := eq_zero_of_reduced hΔ E' (fun t => (hE'N t).1) (fun t => (hE'N t).2.1)
    (fun t h hh => (hE'N t).2.2 hh) d M hred' hE'φ
  have hval : expVal k E' d M = E' 0 := by
    rw [expVal, Finset.sum_eq_single 0]
    · rw [pow_zero, mul_one]
    · intro t ht h0
      rw [hzero t (by omega) (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)), zero_mul]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.succ_pos d)) h
  refine ⟨b, hb, ?_⟩
  have hcb : c - phi b = (c - expVal k E d M) + E' 0 := by
    rw [← hval, hexp]
    ring
  rw [hcb]
  refine (hE'N 0).1.subset ?_
  rintro g ⟨hg, hg0⟩
  rw [mem_support, coeff_add, hco g hg0, zero_add] at hg
  exact hg

/-- **Corollary 9.31.3.** For `k` algebraically closed of characteristic `2` and `Δ` of odd index,
each `c ∈ K_Δ[Y] ∩ φ(H_Δ)` lies in `φ(B_Δ) + O_{B_Δ}`. -/
theorem removalLemmaPoly [CharP k 2] [IsAlgClosed k] {Δ : AddSubgroup ℝ} (hΔ : IsOddIndex Δ) :
    RemovalLemmaPoly k Δ :=
  removalLemmaPoly_of_negPartReduction hΔ (negPartReduction hΔ)

end Hahn

/-- **The reduction to a finite negative part, for all `k` and `Δ`.** -/
theorem negPartReductionStatement : NegPartReductionStatement := by
  intro k _ _ _ Δ hΔ
  exact negPartReduction hΔ

/-- **Theorem 9.31.6 (the removal lemma on `B_Δ`).** For `k` algebraically closed of characteristic
`2` and each `Δ` of odd index, `φ(H_Δ) ∩ B_Δ = φ(B_Δ) + O_{B_Δ}`. -/
theorem removalLemmaStatement : RemovalLemmaStatement :=
  removalLemmaStatement_of_negPartReduction negPartReductionStatement

end Singularity.T5TestTwoReduction
