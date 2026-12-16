/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.MoveLetter

/-!
# Strict normalization from a graded action

An action `Θ` on the points of `L` is graded when it moves every non-zero value by less than its
absolute value: `|Θ P s f - P f| < |P f|` for `s` in the closed unit polydisc. This file shows
that then every letter `g` that maps `L` into the henselization of `L(a)`, for a Gauss tuple `a`
of radius `1`, strictly normalizes the action: if `g` moves `P` to `P₁` and `Θ P s'` to `P'`,
then `P'` is strictly near `Θ P₁ s` on `L`. The twist system plays no role.

## Main results

* `Charts.Bridge.absVal_sub_lt_of_mem_henselization`: two isometric automorphisms `j, j'` of
  `Ω` that fix `a` and satisfy `|j' f - j f| < |f|` on `L` satisfy the same strict bound on the
  henselization of `L(a)`.
* `Charts.Bridge.normal_of_sameGraded`: strict normalization, for every parameter pair.

## The choices

The bound on `L(a)` goes through polynomials: `j' R(a) - j R(a)` is the sum of the terms
`(j' c_d - j c_d) a^d`, each of absolute value `|j' c_d - j c_d| < |c_d| ≤ |R(a)|` by the Gauss
property. Products and inverses keep the strict bound, which gives the quotients, and an element
of the henselization is a limit of elements of `L(a)`, which gives the rest. The hypothesis that
`g` maps `L` into the henselization of `L(a)` cannot be dropped: a letter that moves a residue
transcendental over `L(a)` can move a value by its full size.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace Bridge

/-- A product of two elements, each moved by less than its absolute value by the pair of
isometries `j, j'`, is moved by less than its absolute value. -/
theorem absVal_sub_lt_mul {j j' : Ω ≃+* Ω} (hj : IsIsometric j) (hj' : IsIsometric j') {x y : Ω}
    (hx : absVal (j' x - j x) < absVal x) (hy : absVal (j' y - j y) < absVal y) :
    absVal (j' (x * y) - j (x * y)) < absVal (x * y) := by
  have hx0 : 0 < absVal x := zero_le.trans_lt hx
  have hy0 : 0 < absVal y := zero_le.trans_lt hy
  have e : j' (x * y) - j (x * y) = (j' x - j x) * j' y + j x * (j' y - j y) := by
    rw [map_mul, map_mul]
    ring
  rw [e, (absVal (κ := κ)).map_mul x y]
  refine (absVal (κ := κ)).map_add_lt ?_ ?_
  · rw [(absVal (κ := κ)).map_mul, hj' y]
    exact mul_lt_mul_of_pos_right hx hy0
  · rw [(absVal (κ := κ)).map_mul, hj x]
    exact mul_lt_mul_of_pos_left hy hx0

/-- The inverse of an element moved by less than its absolute value by the pair of isometries
`j, j'` is moved by less than its absolute value. -/
theorem absVal_sub_lt_inv {j j' : Ω ≃+* Ω} (hj : IsIsometric j) (hj' : IsIsometric j') {x : Ω}
    (hx : absVal (j' x - j x) < absVal x) :
    absVal (j' x⁻¹ - j x⁻¹) < absVal x⁻¹ := by
  have hx0 : 0 < absVal x := zero_le.trans_lt hx
  have hxne : x ≠ 0 := (absVal (κ := κ)).pos_iff.1 hx0
  have hjx : j x ≠ 0 := (map_ne_zero j).2 hxne
  have hj'x : j' x ≠ 0 := (map_ne_zero j').2 hxne
  rw [map_inv₀ j' x, map_inv₀ j x, inv_sub_inv hj'x hjx, map_div₀ (absVal (κ := κ)),
    (absVal (κ := κ)).map_mul, hj x, hj' x, (absVal (κ := κ)).map_sub_swap,
    map_inv₀ (absVal (κ := κ)) x, div_lt_iff₀ (mul_pos hx0 hx0), ← mul_assoc,
    inv_mul_cancel₀ hx0.ne', one_mul]
  exact hx

/-- For a Gauss tuple `a` of radius `1` over `L` and isometries `j, j'` that fix `a` and move
every non-zero element of `L` by less than its absolute value, a non-zero value `R(a)` of a
polynomial over `L` is moved by less than its absolute value. -/
theorem absVal_sub_lt_aeval {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}
    {j j' : Ω ≃+* Ω} (hja : ∀ i, j (a i) = a i) (hj'a : ∀ i, j' (a i) = a i)
    (ha : IsGaussTuple L a fun _ => 1)
    (hL : ∀ f : L, f ≠ 0 → absVal (j' f - j f) < absVal (f : Ω))
    {R : MvPolynomial (Fin N) L} (hR : MvPolynomial.aeval a R ≠ 0) :
    absVal (j' (MvPolynomial.aeval a R) - j (MvPolynomial.aeval a R)) <
      absVal (MvPolynomial.aeval a R) := by
  classical
  have hsum : ∀ i : Ω ≃+* Ω, (∀ l, i (a l) = a l) → i (MvPolynomial.aeval a R) =
      ∑ d ∈ R.support, i (R.coeff d : Ω) * ∏ l ∈ d.support, a l ^ d l := by
    intro i hi
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_mul, map_prod]
    simp only [map_pow, hi, IntermediateField.algebraMap_apply]
  have hgauss := ha R
  simp only [Finsupp.prod, one_pow, Finset.prod_const_one, mul_one] at hgauss
  have hpos : 0 < absVal (MvPolynomial.aeval a R) := (absVal (κ := κ)).pos_iff.2 hR
  have ha1 : ∀ l, absVal (a l) = 1 := fun l => ha.absVal_eq l
  rw [hsum j' hj'a, hsum j hja, ← Finset.sum_sub_distrib]
  refine (absVal (κ := κ)).map_sum_lt hpos.ne' fun d hd => ?_
  rw [← sub_mul, (absVal (κ := κ)).map_mul, map_prod]
  simp only [map_pow, ha1, one_pow, Finset.prod_const_one, mul_one]
  refine (hL _ (MvPolynomial.mem_support_iff.1 hd)).trans_le ?_
  rw [hgauss]
  exact Finset.le_sup (f := fun d => absVal (R.coeff d : Ω)) hd

/-- **The strict bound on the henselization.** For a Gauss tuple `a` of radius `1` over `L`
and isometries `j, j'` that fix `a` and move every non-zero element of `L` by less than its
absolute value, every non-zero element of the henselization of `L(a)` is moved by less than its
absolute value. -/
theorem absVal_sub_lt_of_mem_henselization {L : IntermediateField k Ω} {N : ℕ}
    {a : Fin N → Ω} {j j' : Ω ≃+* Ω} (hj : IsIsometric j) (hj' : IsIsometric j')
    (hja : ∀ i, j (a i) = a i) (hj'a : ∀ i, j' (a i) = a i) (ha : IsGaussTuple L a fun _ => 1)
    (hL : ∀ f : L, f ≠ 0 → absVal (j' f - j f) < absVal (f : Ω)) {y : Ω}
    (hy : y ∈ henselization (adjoinTuple L a)) (hy0 : y ≠ 0) :
    absVal (j' y - j y) < absVal y := by
  have hK : ∀ x ∈ adjoinTuple L a, x ≠ 0 → absVal (j' x - j x) < absVal x := by
    intro x hx hx0
    obtain ⟨R, S, rfl⟩ := exists_aeval_div_of_mem_adjoinTuple hx
    have hS : MvPolynomial.aeval a S ≠ 0 := fun h => hx0 (by rw [h, div_zero])
    have hR : MvPolynomial.aeval a R ≠ 0 := fun h => hx0 (by rw [h, zero_div])
    rw [div_eq_mul_inv]
    exact absVal_sub_lt_mul hj hj' (absVal_sub_lt_aeval hja hj'a ha hL hR)
      (absVal_sub_lt_inv hj hj' (absVal_sub_lt_aeval hja hj'a ha hL hS))
  have hpos : 0 < absVal y := (absVal (κ := κ)).pos_iff.2 hy0
  obtain ⟨c, hc, hlt⟩ := hy.2 _ hpos
  have hcy : absVal c = absVal y := by
    have h := (absVal (κ := κ)).map_sub_eq_of_lt_left hlt
    rwa [sub_sub_cancel] at h
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hcy
    exact hpos.ne' hcy.symm
  have e : j' y - j y = (j' c - j c) + (j' (y - c) - j (y - c)) := by
    rw [map_sub, map_sub]
    ring
  rw [e]
  refine (absVal (κ := κ)).map_add_lt ?_ ?_
  · rw [← hcy]
    exact hK c hc hc0
  · refine ((absVal (κ := κ)).map_sub _ _).trans_lt ?_
    rw [hj, hj', max_self]
    exact hlt

/-- **Strict normalization, for every parameter pair.** Suppose that (i) every letter maps `L`
into the henselization of `L(a)`, (ii) `a` is a Gauss tuple of radius `1` over `L`, and (iii) the
action `Θ` moves every non-zero value by less than its absolute value on the closed unit
polydisc. Let `g` be a letter and `z = (s, s')` a point of the closed unit polydisc. If `g` moves
`P` to `P₁` and `Θ P s'` to `P'`, then `P'` is strictly near `Θ P₁ s` on `L`. -/
theorem normal_of_sameGraded {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {e : ℕ}
    {Θ : (L →+* Ω) → (Fin e → Ω) → (L →+* Ω)} {letters : Set (Ω ≃+* Ω)}
    (hlet : ∀ g ∈ letters, ∀ f : L, g f ∈ henselization (adjoinTuple L a))
    (ha : IsGaussTuple L a fun _ => 1)
    (hsg : ∀ P s, (∀ i, absVal (s i) ≤ 1) → ∀ f : L, P f ≠ 0 →
      absVal (Θ P s f - P f) < absVal (P f)) :
    ∀ g ∈ letters, ∀ z : Fin e ⊕ Fin e → Ω, (∀ i, absVal (z i) ≤ 1) →
      ∀ P P₁ P' : L →+* Ω, LetterMoves L a g P P₁ →
        LetterMoves L a g (Θ P (z ∘ Sum.inr)) P' →
        ∀ f : L, Θ P₁ (z ∘ Sum.inl) f ≠ 0 →
          absVal (P' f - Θ P₁ (z ∘ Sum.inl) f) < absVal (Θ P₁ (z ∘ Sum.inl) f) := by
  intro g hg z hz P P₁ P' h₁ h' f hf
  obtain ⟨j, hj, hjL, hja, hjg⟩ := h₁
  obtain ⟨j', hj', hj'L, hj'a, hj'g⟩ := h'
  have hL : ∀ x : L, x ≠ 0 → absVal (j' x - j x) < absVal (x : Ω) := by
    intro x hx
    have hPx : absVal (P x) = absVal (x : Ω) := by
      rw [← pointFun_coe P x, ← hjL x x.2, hj]
    rw [hjL x x.2, hj'L x x.2, pointFun_coe, pointFun_coe, ← hPx]
    exact hsg P _ (fun i => hz (Sum.inr i)) x ((map_ne_zero P).2 hx)
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hf (map_zero _)
  have hgf0 : g f ≠ 0 := (map_ne_zero g).2 fun h => hf0 (Subtype.ext h)
  have h4 := absVal_sub_lt_of_mem_henselization hj hj' hja hj'a ha hL (hlet g hg f) hgf0
  have e₁ : P₁ f = j (g f) := by rw [← pointFun_coe P₁ f, hjg f f.2]
  have e₂ : P' f = j' (g f) := by rw [← pointFun_coe P' f, hj'g f f.2]
  have h4' : absVal (P' f - P₁ f) < absVal (P₁ f) := by
    rw [e₁, e₂, hj]
    exact h4
  have h5 := hsg P₁ _ (fun i => hz (Sum.inl i)) f ((map_ne_zero P₁).2 hf0)
  have hB : absVal (Θ P₁ (z ∘ Sum.inl) f) = absVal (P₁ f) := by
    have h := (absVal (κ := κ)).map_add_eq_of_lt_right h5
    rwa [sub_add_cancel] at h
  rw [hB, show P' f - Θ P₁ (z ∘ Sum.inl) f = (P' f - P₁ f) - (Θ P₁ (z ∘ Sum.inl) f - P₁ f) by ring]
  exact (absVal (κ := κ)).map_sub_lt h4' h5

end Bridge

end Singularity.Charts
