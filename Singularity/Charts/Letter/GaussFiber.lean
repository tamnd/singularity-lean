/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.PushClauses
import Singularity.Charts.Proof.GaussNear
import Singularity.Charts.Proof.MoveLetter

/-!
# Gauss tuples along moves, and the size of twist fibers

A move of a point by an isometric family needs a Gauss tuple over the point that is moved. This
file gives two sources of such tuples, and bounds the points of a twist fiber.

## Main results

* `Charts.isGaussTuple_fieldRange_of_hasSameLeadingTerms`: a Gauss tuple over `ψ₁(K)` is a Gauss
  tuple of the same radii over `ψ₂(K)` when `ψ₂` has the leading terms of `ψ₁`.
* `Charts.absVal_eval₂_eq_gaussNorm_of_hasSameLeadingTerms`: the same, for a tuple of radius `1`
  over an isometric `k`-embedding, in terms of the Gauss norm.
* `Charts.Bridge.IsometricFamily.absVal_eval₂_eq_gaussNorm_of_moves`: a Gauss tuple `a` of
  radius `1` over `K` is one over every point that a family over `(K, a)` moves some point to.
* `Charts.Letter.IsLetterCharacterBound.absVal_le_one_of_twist_eq_zero`: for `1 < p`, every zero
  `(s₀, s')` of a bounded top-normalized twist system with `|s₀| ≤ 1` has `|s'| ≤ 1`.

## Proof outline

For the first result, write `p^ψ₂(a) - p^ψ₁(a)` as the sum of the terms
`(ψ₂(p_d) - ψ₁(p_d)) a^d`. A term with `|a^d| = 0` vanishes, and every other term is smaller
than `|ψ₁(p_d)| |a^d| ≤ |p^ψ₁(a)|`, so `|p^ψ₂(a)| = |p^ψ₁(a)|`. For the bound on a twist zero,
let `|s'_m| = M > 1` be the largest entry. By the top normalization the `m`-th twist polynomial is
`s'_m ^ (p ^ D)` plus terms of absolute value at most `1` or at most `M ^ (p ^ d)` with `d < D`,
all smaller than `M ^ (p ^ D)`, so it does not vanish.

This is part of the R1 route for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPolynomial

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)}

/-- **Gauss tuples and embeddings with the same leading terms.** Let `ψ₁, ψ₂ : K → Ω` be
`k`-embeddings with `|ψ₂ x - ψ₁ x| < |ψ₁ x|` for every non-zero `x ∈ K`. A Gauss tuple of radii
`c` over `ψ₁(K)` is a Gauss tuple of radii `c` over `ψ₂(K)`. -/
theorem isGaussTuple_fieldRange_of_hasSameLeadingTerms {ι : Type*}
    {ψ₁ ψ₂ : K →ₐ[k] HahnSeries ℝ κ} {a : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0}
    (h : IsGaussTuple ψ₁.fieldRange a c)
    (hs : HasSameLeadingTerms K (ψ₁ : K →+* HahnSeries ℝ κ) ψ₂) :
    IsGaussTuple ψ₂.fieldRange a c := by
  classical
  have hG := (isGaussTuple_fieldRange_iff ψ₁ a c).1 h
  refine (isGaussTuple_fieldRange_iff ψ₂ a c).2 fun p => ?_
  have hval : ∀ x : K, absVal (ψ₂ x) = absVal (ψ₁ x) := hs.absVal_eq
  have hS₂ : (p.support.sup fun d => absVal (ψ₂ (p.coeff d)) * d.prod fun i e => c i ^ e) =
      p.support.sup fun d => absVal (ψ₁ (p.coeff d)) * d.prod fun i e => c i ^ e :=
    Finset.sup_congr rfl fun d _ => by rw [hval]
  rw [hS₂, ← hG p]
  set S := absVal (MvPolynomial.eval₂ (ψ₁ : K →+* HahnSeries ℝ κ) a p)
  have key : MvPolynomial.eval₂ (ψ₂ : K →+* HahnSeries ℝ κ) a p -
      MvPolynomial.eval₂ (ψ₁ : K →+* HahnSeries ℝ κ) a p = ∑ d ∈ p.support,
        ((ψ₂ : K →+* HahnSeries ℝ κ) (p.coeff d) - (ψ₁ : K →+* HahnSeries ℝ κ) (p.coeff d)) *
          ∏ i ∈ d.support, a i ^ d i := by
    rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => (sub_mul _ _ _).symm
  -- Every term vanishes or is smaller than `S`.
  have hterm : ∀ d ∈ p.support, absVal (((ψ₂ : K →+* HahnSeries ℝ κ) (p.coeff d) -
      (ψ₁ : K →+* HahnSeries ℝ κ) (p.coeff d)) * ∏ i ∈ d.support, a i ^ d i) = 0 ∨
        absVal (((ψ₂ : K →+* HahnSeries ℝ κ) (p.coeff d) -
          (ψ₁ : K →+* HahnSeries ℝ κ) (p.coeff d)) * ∏ i ∈ d.support, a i ^ d i) < S := by
    intro d hd
    have hprod : (∏ i ∈ d.support, absVal (a i ^ d i)) = d.prod fun i e => c i ^ e :=
      Finset.prod_congr rfl fun i _ => by rw [map_pow, h.absVal_eq i]
    rw [map_mul, map_prod, hprod]
    rcases eq_or_ne (d.prod fun i e => c i ^ e) 0 with h0 | h0
    · exact Or.inl (by rw [h0, mul_zero])
    refine Or.inr ((mul_lt_mul_of_pos_right (hs _ (MvPolynomial.mem_support_iff.1 hd))
      (pos_iff_ne_zero.2 h0)).trans_le ((Finset.le_sup
        (f := fun d => absVal (ψ₁ (p.coeff d)) * d.prod fun i e => c i ^ e) hd).trans_eq ?_))
    exact (hG p).symm
  rcases eq_or_ne S 0 with h0 | h0
  · have hle := Valuation.map_sum_le absVal (s := p.support) (g := 0) fun d hd =>
      (hterm d hd).elim le_of_eq fun hlt => (hlt.trans_eq h0).le
    rw [← key, nonpos_iff_eq_zero, Valuation.zero_iff, sub_eq_zero] at hle
    rw [hle]
  · refine Valuation.map_eq_of_sub_lt absVal ?_
    rw [key]
    exact Valuation.map_sum_lt absVal h0 fun d hd =>
      (hterm d hd).elim (fun he => he ▸ pos_iff_ne_zero.2 h0) id

/-- **Gauss tuples of radius `1` and embeddings with the same leading terms.** If `a` is a Gauss
tuple of radius `1` over the isometric `k`-embedding `P : K → Ω`, that is
`|R^P(a)| = ‖R‖_1` for every polynomial `R` over `K`, and `P'` has the leading terms of `P`, then
`a` is a Gauss tuple of radius `1` over `P'`. -/
theorem absVal_eval₂_eq_gaussNorm_of_hasSameLeadingTerms {N : ℕ}
    {P P' : K →ₐ[k] HahnSeries ℝ κ} (hP : IsIsometricEmbedding (P : K →+* HahnSeries ℝ κ))
    (h : HasSameLeadingTerms K (P : K →+* HahnSeries ℝ κ) P') {a : Fin N → HahnSeries ℝ κ}
    (ha : ∀ R : MvPolynomial (Fin N) K,
      absVal (MvPolynomial.eval₂ (P : K →+* HahnSeries ℝ κ) a R) = gaussNorm R 1)
    (R : MvPolynomial (Fin N) K) :
    absVal (MvPolynomial.eval₂ (P' : K →+* HahnSeries ℝ κ) a R) = gaussNorm R 1 := by
  have conv : ∀ ψ : K →ₐ[k] HahnSeries ℝ κ, IsIsometricEmbedding (ψ : K →+* HahnSeries ℝ κ) →
      ((∀ R : MvPolynomial (Fin N) K,
        absVal (MvPolynomial.eval₂ (ψ : K →+* HahnSeries ℝ κ) a R) = gaussNorm R 1) ↔
          IsGaussTuple ψ.fieldRange a 1) := fun ψ hψ => by
    rw [isGaussTuple_fieldRange_iff]
    refine forall_congr' fun R => ?_
    have hsup : (R.support.sup fun d => absVal (ψ (R.coeff d)) *
        d.prod fun i e => (1 : Fin N → ℝ≥0) i ^ e) = gaussNorm R 1 :=
      Finset.sup_congr rfl fun d _ =>
        congrArg (· * d.prod fun i e => (1 : Fin N → ℝ≥0) i ^ e) (hψ (R.coeff d))
    rw [hsup]
  have hP' : IsIsometricEmbedding (P' : K →+* HahnSeries ℝ κ) := fun f =>
    (h.absVal_eq f).trans (hP f)
  exact (conv P' hP').2 (isGaussTuple_fieldRange_of_hasSameLeadingTerms ((conv P hP).1 ha) h) R

namespace Bridge.IsometricFamily

variable {N : ℕ} {a : Fin N → HahnSeries ℝ κ} (Φ : IsometricFamily K a)

/-- The automorphism of an isometric family keeps the absolute value in both directions. -/
theorem isIsometric_flow (b : Bool) : IsIsometric (Φ.flow b) := by
  cases b
  · intro x
    rw [← Φ.isIsometric ((Φ.flow false) x)]
    exact congrArg absVal (Φ.g.apply_symm_apply x)
  · exact Φ.isIsometric

/-- The automorphism of an isometric family fixes each `a_i` in both directions. -/
theorem flow_param (b : Bool) (i : Fin N) : Φ.flow b (a i) = a i := by
  cases b
  · exact Φ.g.symm_apply_eq.2 (Φ.map_param i).symm
  · exact Φ.map_param i

/-- **Gauss tuples at a moved point.** If `a` is a Gauss tuple of radius `1` over `K` and the
family moves some point `P` by `a` to `Q`, then `a` is a Gauss tuple of radius `1` over `Q`:
`R^Q(a)` is the image of `R(a)` under the isometric automorphism `j ∘ g` of `Ω`. -/
theorem absVal_eval₂_eq_gaussNorm_of_moves (ha : IsGaussTuple K a 1) {b : Bool}
    {P Q : K →ₐ[k] HahnSeries ℝ κ} (h : Φ.Moves b a P Q) (R : MvPolynomial (Fin N) K) :
    absVal (MvPolynomial.eval₂ (Q : K →+* HahnSeries ℝ κ) a R) = gaussNorm R 1 := by
  obtain ⟨j, hj, -, hja, hQ⟩ := h
  have e := map_aeval_eq_eval₂ (j := (Φ.flow b).trans j) (P := (Q : K →+* HahnSeries ℝ κ))
    (a := a) (a' := a) (fun f => ?_) (fun i => ?_) R
  · rw [← e, RingEquiv.trans_apply, hj, Φ.isIsometric_flow b]
    exact ha R
  · have hf := hQ f f.2
    beta_reduce at hf
    rw [ofAmbient_coe] at hf
    exact hf.symm
  · rw [RingEquiv.trans_apply, Φ.flow_param b i, hja]

end Bridge.IsometricFamily

namespace Letter

variable {N : ℕ} {a : Fin N → HahnSeries ℝ κ} {e : ℕ}

/-- **Twist zeros lie in the closed unit polydisc.** For `1 < p` and a bounded top-normalized
coefficient family `c`, if the twist system of `c` vanishes at `(s₀, s')` with `|s₀ i| ≤ 1` for
every `i`, then `|s' i| ≤ 1` for every `i`. -/
theorem IsLetterCharacterBound.absVal_le_one_of_twist_eq_zero {p D : ℕ} (hp : 1 < p)
    {c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → HahnSeries ℝ κ}
    (hc : IsLetterCharacterBound K a D c) {s₀ s' : Fin e → HahnSeries ℝ κ}
    (hs₀ : ∀ i, absVal (s₀ i) ≤ 1) (h : ∀ i, eval (Sum.elim s₀ s') (twistPoly p c i) = 0)
    (i : Fin e) : absVal (s' i) ≤ 1 := by
  classical
  by_contra hlt
  push_neg at hlt
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun j => absVal (s' j))
    ⟨i, Finset.mem_univ _⟩
  set M := absVal (s' m) with hMdef
  have hM : 1 < M := hlt.trans_le (hm i (Finset.mem_univ _))
  have hq : 1 < M ^ p ^ D := one_lt_pow₀ hM (pow_pos (zero_lt_one.trans hp) D).ne'
  -- Every term other than `s'_m ^ (p ^ D)` is smaller than `M ^ (p ^ D)`.
  have hsmall : ∀ j d, (j, d) ≠ (Sum.inr m, Fin.last D) →
      absVal (c m j d * Sum.elim s₀ s' j ^ p ^ (d : ℕ)) < M ^ p ^ D := by
    intro j d hjd
    rw [map_mul, map_pow]
    have hc1 := (hc.1 m j d).2
    by_cases hd : d = Fin.last D
    · subst hd
      rcases j with j | j
      · calc absVal (c m (Sum.inl j) (Fin.last D)) * absVal (s₀ j) ^ p ^ ((Fin.last D : ℕ))
            ≤ 1 * 1 ^ p ^ ((Fin.last D : ℕ)) :=
              mul_le_mul' hc1 (pow_le_pow_left₀ zero_le (hs₀ j) _)
          _ < M ^ p ^ D := by rw [one_pow, one_mul]; exact hq
      · have hjm : m ≠ j := fun hj => hjd (by rw [hj])
        rw [hc.2.1, if_neg hjm, map_zero, zero_mul]
        exact zero_lt_one.trans hq
    · have hz : absVal (Sum.elim s₀ s' j) ≤ M := by
        rcases j with j | j
        · exact (hs₀ j).trans hM.le
        · exact hm j (Finset.mem_univ _)
      calc absVal (c m j d) * absVal (Sum.elim s₀ s' j) ^ p ^ (d : ℕ)
          ≤ 1 * M ^ p ^ (d : ℕ) := mul_le_mul' hc1 (pow_le_pow_left₀ zero_le hz _)
        _ < M ^ p ^ D := by
          rw [one_mul]
          exact pow_lt_pow_right₀ hM (Nat.pow_lt_pow_right hp (Fin.val_lt_last hd))
  have key := h m
  simp only [twistPoly, map_sum, map_mul, map_pow, eval_C, eval_X] at key
  have e₁ := Finset.add_sum_erase Finset.univ
    (fun j => ∑ d, c m j d * Sum.elim s₀ s' j ^ p ^ (d : ℕ)) (Finset.mem_univ (Sum.inr m))
  have e₂ := Finset.add_sum_erase Finset.univ
    (fun d => c m (Sum.inr m) d * Sum.elim s₀ s' (Sum.inr m) ^ p ^ (d : ℕ))
    (Finset.mem_univ (Fin.last D))
  beta_reduce at e₁ e₂
  rw [← e₁, ← e₂, hc.2.1, if_pos rfl, one_mul, Sum.elim_inr, Fin.val_last, add_assoc] at key
  have hrest : absVal ((∑ d ∈ Finset.univ.erase (Fin.last D),
      c m (Sum.inr m) d * s' m ^ p ^ (d : ℕ)) + ∑ j ∈ Finset.univ.erase (Sum.inr m),
      ∑ d, c m j d * Sum.elim s₀ s' j ^ p ^ (d : ℕ)) < M ^ p ^ D := Valuation.map_add_lt absVal
    (Valuation.map_sum_lt absVal (zero_lt_one.trans hq).ne' fun d hd =>
      hsmall (Sum.inr m) d fun he => Finset.ne_of_mem_erase hd (Prod.mk.inj he).2)
    (Valuation.map_sum_lt absVal (zero_lt_one.trans hq).ne' fun j hj =>
      Valuation.map_sum_lt absVal (zero_lt_one.trans hq).ne' fun d _ =>
        hsmall j d fun he => Finset.ne_of_mem_erase hj (Prod.mk.inj he).1)
  have hlead : absVal (s' m ^ p ^ D) = M ^ p ^ D := map_pow _ _ _
  have hsum := Valuation.map_add_eq_of_lt_left absVal (hrest.trans_eq hlead.symm)
  rw [key, map_zero, hlead] at hsum
  exact (zero_lt_one.trans hq).ne hsum

end Letter

end Singularity.Charts
