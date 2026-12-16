/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.Refinement
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic
import Singularity.Monomialization.OneVariable.ResolvingChart

/-!
# One model suffices for resolving charts

Part of the fourth claim after Statement 16.5.6 of Volume 10 of the handbook. The charts up and
down of the outside case end with a descent along a Hensel root (Proposition 13.3.4(b)), which
gives monomial denominators over an affine model `A₀` of `K = l(U)` that contains the
coefficients of the Hensel polynomial. A resolving chart for `(l, U, ψ; A, Ψ)` asks for monomial
denominators over `A[U]` instead, for an arbitrary affine model `A` of `l`.

This file closes that gap as Lemma 13.2.5 does for LM. Write the generators of `A₀` as `p / q`
with `p, q ∈ A[U]`. A chart for `Ψ` together with the generators of `A[U]` and the non-zero `p`
and `q` is refined by Proposition 13.2.2(b) (`exists_toricRefinement`) so that all of them are
adapted monomials. Then `A[U]` lies in its ring, and Lemma 13.2.1(a)
(`hasMonomialDenominators_trans`) moves the monomial denominators from `A₀` to `A[U]`. The
refinement keeps the monomials `ψ(U)` and `U`, and a monomial `β` with `g / β` in the ring, since
the ring only grows.

## Main results

* `exists_isResolvingChart_of_oneModel`: if for every finite `Ψ ⊆ K^×` some monomial chart of
  `K` with monomial denominators over `A₀` makes `Ψ`, `ψ(U)`, `U` (when `|U| < 1`) and some `β`
  with `|β| < ε` and `g / β ∈ R_C` monomials, then for every affine model `A` of `l` and every
  finite `Ψ ⊆ l^×` there are a resolving chart `C` for `(l, U, ψ; A, Ψ)` and such a `β`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Lemma 13.2.5 of Volume 10 for the resolving charts of Definition 15.2.1, with the monomial
`β` of Statement 16.5.6: let `|U| ≤ 1`, let `A₀` be an affine model of `K = l(U)`, and assume
that for every finite `Ψ ⊆ K^×` there are a monomial chart `C` of `K` with monomial denominators
over `A₀` in which every element of `Ψ`, `ψ(U)` and, when `|U| < 1`, `U` are monomials, and a
monomial `β` of `C` with `|β| < ε` and `g / β ∈ R_C`. Then for every affine model `A` of `l` and
every finite `Ψ ⊆ l^×` there are a resolving chart `C` for `(l, U, ψ; A, Ψ)` and a monomial `β`
of `C` with `|β| < ε` and `g / β ∈ R_C`. The chart is a toric refinement of a given one. -/
theorem exists_isResolvingChart_of_oneModel {l : IntermediateField k (HahnSeries ℝ κ)}
    {U : HahnSeries ℝ κ} (hU1 : absVal U ≤ 1) {ψ : l[X]} {A₀ : Subalgebra k (HahnSeries ℝ κ)}
    (hA₀ : IsAffineModelIn (adjoinOne l U) A₀) {g : HahnSeries ℝ κ} {ε : ℝ≥0}
    (h : ∀ Ψ : Finset (HahnSeries ℝ κ), (∀ f ∈ Ψ, f ∈ adjoinOne l U ∧ f ≠ 0) →
      ∃ (C : Chart k κ) (β : HahnSeries ℝ κ), IsMonomialChart (adjoinOne l U) C ∧
        HasMonomialDenominators C A₀ ∧ (∀ f ∈ Ψ, IsMonomial C f) ∧
        IsMonomial C (aeval U ψ) ∧ (absVal U < 1 → IsMonomial C U) ∧
        IsMonomial C β ∧ absVal β < ε ∧ g / β ∈ C.ring)
    {A : Subalgebra k (HahnSeries ℝ κ)} (hA : IsAffineModelIn l A)
    {Ψ : Finset (HahnSeries ℝ κ)} (hΨ : ∀ f ∈ Ψ, f ∈ l ∧ f ≠ 0) :
    ∃ (C : Chart k κ) (β : HahnSeries ℝ κ), IsResolvingChart l U ψ A Ψ C ∧
      IsMonomial C β ∧ absVal β < ε ∧ g / β ∈ C.ring := by
  classical
  have hlU := le_adjoinOne l U
  have hB : IsAffineModelIn (adjoinOne l U)
      (Algebra.adjoin k (insert U (A : Set (HahnSeries ℝ κ)))) :=
    isAffineModelIn_adjoin_insert hA hU1
  set B := Algebra.adjoin k (insert U (A : Set (HahnSeries ℝ κ))) with hBdef
  -- Step 1: generators of `A[U]` and of `A₀`, and the generators of `A₀` as fractions over
  -- `A[U]`.
  obtain ⟨sB, hsB⟩ := hB.1
  obtain ⟨s₀, hs₀⟩ := hA₀.1
  have hsB' : (sB : Set (HahnSeries ℝ κ)) ⊆ B := hsB ▸ Algebra.subset_adjoin
  have hs₀' : (s₀ : Set (HahnSeries ℝ κ)) ⊆ A₀ := hs₀ ▸ Algebra.subset_adjoin
  have hpq : ∀ x : s₀, ∃ p ∈ B, ∃ q ∈ B, q ≠ 0 ∧ (x : HahnSeries ℝ κ) = p / q :=
    fun x => hB.2.2.1 x (hA₀.2.1 (hs₀' x.2))
  choose p hp q hq hq0 hpq using hpq
  let Ψ' : Finset (HahnSeries ℝ κ) :=
    (Ψ ∪ sB ∪ Finset.univ.image p ∪ Finset.univ.image q).filter (· ≠ 0)
  have hΨ' : ∀ f ∈ Ψ', f ∈ adjoinOne l U ∧ f ≠ 0 := by
    intro f hf
    simp only [Ψ', Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hf
    refine ⟨?_, hf.2⟩
    rcases hf.1 with ((h1 | h1) | ⟨x, rfl⟩) | ⟨x, rfl⟩
    · exact hlU (hΨ f h1).1
    · exact hB.2.1 (hsB' h1)
    · exact hB.2.1 (hp x)
    · exact hB.2.1 (hq x)
  -- Step 2: a chart for `Ψ'`, refined so that `Ψ'`, `ψ(U)`, `β` and, when `|U| < 1`, `U` are
  -- adapted monomials.
  obtain ⟨C, β, hC, hCA₀, hCΨ, hψ, hU, hβ, hβε, hgβ⟩ := h Ψ' hΨ'
  obtain ⟨T, hT, hTU⟩ : ∃ T : Finset (HahnSeries ℝ κ), (∀ f ∈ T, IsMonomial C f) ∧
      (absVal U < 1 → U ∈ T) := by
    by_cases hU' : absVal U < 1
    · exact ⟨{U}, by simpa using hU hU', fun _ => Finset.mem_singleton_self _⟩
    · exact ⟨∅, by simp, fun h => absurd h hU'⟩
  obtain ⟨b, hC', hR, -, -, -, hmd, had, -⟩ := exists_toricRefinement hC
    (Ψ' ∪ insert (aeval U ψ) (insert β T)) fun f hf => by
      simp only [Finset.mem_union, Finset.mem_insert] at hf
      rcases hf with hf | rfl | rfl | hf
      · exact hCΨ f hf
      · exact hψ
      · exact hβ
      · exact hT f hf
  have hz := hC'.z_ne_zero
  have hadΨ' : ∀ f ∈ Ψ', IsAdapted (toricChart C b) f := fun f hf =>
    had f (Finset.mem_union_left _ hf)
  -- Step 3: `A[U]` lies in the refined ring.
  have hBR : B ≤ (toricChart C b).ring := by
    rw [← hsB]
    refine Algebra.adjoin_le fun a ha => ?_
    by_cases ha0 : a = 0
    · rw [ha0]
      exact zero_mem _
    · exact (hadΨ' a (by simp [Ψ', Finset.mem_coe.1 ha, ha0])).2.1 (hB.2.2.2 a (hsB' ha))
  -- Step 4: the product `Q` of the denominators clears every element of `A₀` into `A[U]`.
  let Q := ∏ x, q x
  have hQ : IsMonomial (toricChart C b) Q :=
    isMonomial_prod hz _ fun x _ => (hadΨ' _ (by simp [Ψ', hq0 x])).1
  have hQB : Q ∈ B := prod_mem fun x _ => hq x
  have hD : ∀ d ∈ A₀, ∃ D : ℕ, Q ^ D * d ∈ B := by
    intro d hd
    rw [← hs₀] at hd
    induction hd using Algebra.adjoin_induction with
    | mem y hy =>
      refine ⟨1, ?_⟩
      obtain ⟨x, rfl⟩ : ∃ x : s₀, (x : HahnSeries ℝ κ) = y := ⟨⟨y, hy⟩, rfl⟩
      have hQx : Q = q x * ∏ x' ∈ Finset.univ.erase x, q x' :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ _)).symm
      have hx' : Q ^ 1 * x = (∏ x' ∈ Finset.univ.erase x, q x') * p x := by
        rw [pow_one, hQx, hpq x]
        field_simp [hq0 x]
      rw [hx']
      exact mul_mem (prod_mem fun x _ => hq x) (hp _)
    | algebraMap c => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨D₁, h₁⟩ := hx
      obtain ⟨D₂, h₂⟩ := hy
      refine ⟨D₁ + D₂, ?_⟩
      rw [show Q ^ (D₁ + D₂) * (x + y) = Q ^ D₂ * (Q ^ D₁ * x) + Q ^ D₁ * (Q ^ D₂ * y) by ring]
      exact add_mem (mul_mem (pow_mem hQB _) h₁) (mul_mem (pow_mem hQB _) h₂)
    | mul x y _ _ hx hy =>
      obtain ⟨D₁, h₁⟩ := hx
      obtain ⟨D₂, h₂⟩ := hy
      refine ⟨D₁ + D₂, ?_⟩
      rw [show Q ^ (D₁ + D₂) * (x * y) = (Q ^ D₁ * x) * (Q ^ D₂ * y) by ring]
      exact mul_mem h₁ h₂
  -- Step 5: the refined chart is a resolving chart, with the same `β`.
  refine ⟨toricChart C b, β, ⟨hC', ?_, fun f hf => hadΨ' f (by simp [Ψ', hf, (hΨ f hf).2]),
    (had _ (by simp)).1, fun hU' => ⟨U, (had U (by simp [hTU hU'])).1, rfl, ?_⟩⟩,
    (had β (by simp)).1, hβε, hR hgβ⟩
  · refine hasMonomialDenominators_trans (A := B.toSubring) hz (fun x hx => hBR hx)
      (hmd A₀.toSubring hCA₀) fun d hd => ?_
    obtain ⟨D, hDd⟩ := hD d hd
    exact ⟨Q ^ D, pow_mem hQB D, isMonomial_pow hz hQ D, by rwa [mul_comm]⟩
  · by_cases hU0 : U = 0
    · rw [hU0, div_zero]
      exact zero_mem _
    · rw [div_self hU0]
      exact one_mem _

end Singularity.Monomialization
