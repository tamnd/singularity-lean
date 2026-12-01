/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.LinearSwap
import Singularity.Valuation.T1HenselInvariance

/-!
# The henselian coordinate swap

This file proves the swap step of Target T1 of the milestone S10 (kernel 14 of the Lean plan, Section 11 of the audit of the transcript). Let `K` be a field, let `t` be an element of a valued field `(Ω, w)` and let `f ∈ K[X]`. Write `f_j` for the `j`-th Hasse derivative `Polynomial.hasseDeriv j f`. The hypothesis of strict linear dominance (the dominant index set of `f` at `t` is `{1}`) is

`w(f_j(t)) * ρ^(j - 1) < w(f_1(t))` for each `2 ≤ j ≤ deg f`,

together with an element `a ∈ K` with `w(t - a) ≤ ρ`. In additive notation, `ρ` is the value `λ` of the transcript, and the hypothesis is `β_j + (j - 1) λ > β_1` for `j ≥ 2`, with `v(t - a) ≥ λ`. Under this hypothesis, the henselization of `K(f(t))` contains `t`. So `K(t)^h = K(f(t))^h`, and if `P(θ) = f(t)` for some `P ∈ K[X]`, then `K(θ)^h` is the henselization of `K(t)^h(θ)`.

## Main definitions

* `Singularity.IsHenselianIn w E`: the intermediate field `E` of `Ω/K` is henselian for `w`, that is, the valuation ring of the restriction of `w` to `E` is a henselian local ring.
* `Singularity.IsHenselizationIn w F H`: the intermediate field `H` is a henselization of `F` in `Ω`. It contains `F`, it is henselian, and it is contained in each henselian intermediate field that contains `F`.

## Main results

* `Singularity.lt_valuation_sub_of_eval_eq`: no other root near the root. Let `g ∈ Ω[X]`, `t' ≠ t` with `g(t') = g(t)`, `g_1(t) ≠ 0` and strict linear dominance with `ρ`. Then `ρ < w(t' - t)`.
* `Singularity.isSeparable_of_aeval_eq_algebraMap`: if `g(t) ∈ E` and `g'(t) ≠ 0`, then `t` is separable over `E`.
* `Singularity.mem_range_of_dominantIndex_one`: the swap over a henselian field `E`. If `g ∈ E[X]`, `g(t) ∈ E`, the minimal polynomial of `t` over `E` splits in `Ω`, strict linear dominance holds and `w(t - a) ≤ ρ` for some `a ∈ E`, then `t ∈ E`.
* `Singularity.mem_of_isHenselianIn_of_dominantIndex_one`: the same for `Ω` algebraically closed, `f ∈ K[X]`, `a ∈ K` and a henselian intermediate field `E` of `Ω/K` with `f(t) ∈ E`.
* `Singularity.henselization_eq_of_dominantIndex_one`: the henselizations of `K(f(t))` and of `K(t)` are equal.
* `Singularity.isHenselizationIn_sup_of_dominantIndex_one`: if `P(θ) = f(t)` with `P ∈ K[X]`, and `N` is the henselization of `K(t)`, then the henselization of `K(θ)` is the henselization of `N(θ)`. If `N(θ)` is henselian, then it is the henselization of `K(θ)` (`Singularity.eq_of_isHenselianIn_sup_of_dominantIndex_one`).
* `Singularity.eq_of_isHenselianIn_sup_of_artinSchreier`: the Artin-Schreier case `θ^p - θ = f(t)`.

## The proof

Let `E` be a henselian field with `f(t) ∈ E`. Let `t'` be a conjugate of `t` over `E` with `t' ≠ t`. Then `f(t') = f(t)`. Put `z = t' - t`. The Taylor identity `Singularity.eval_sub_eval_sub_mul_eq_sum_Ico` gives `-f_1(t) z = ∑_{j ≥ 2} f_j(t) z^j`. If `w(z) ≤ ρ`, then each term on the right has value `w(f_j(t)) w(z)^(j - 1) w(z) ≤ w(f_j(t)) ρ^(j - 1) w(z) < w(f_1(t) z)`, which is not possible. So `ρ < w(t' - t)`. This is `Singularity.lt_valuation_sub_of_eval_eq`.

The root `t` of `f(X) - f(t)` is simple, so `t` is separable over `E`. Suppose `t ∉ E`. Then `t` has a conjugate `t' ≠ t` over `E`. Over the henselian field `E`, conjugate elements have the same values (`Singularity.valuation_aeval_eq_of_isConjRoot`), so `w(t' - a) = w(t - a) ≤ ρ`. Then `w(t' - t) ≤ max (w(t' - a), w(t - a)) ≤ ρ`. This is a contradiction. This is the argument of Krasner's lemma for the element `a` of `E`.

The statements on henselizations follow from the minimality of the henselization. The field `K(f(t))` is in `K(t)`, so `K(f(t))^h ⊆ K(t)^h`. The field `K(f(t))^h` is henselian and contains `f(t)`, so it contains `t` and `K(t)^h`. If `P(θ) = f(t)`, then `f(t) ∈ K(θ)`, so `K(θ)^h` contains `t` and `K(t)^h`.

## The choices

The henselization is not constructed in this file. `Singularity.IsHenselizationIn` states its universal property inside a fixed field `Ω`, as a hypothesis on a given intermediate field. If `Ω` is algebraically closed, the henselization of `F` in `Ω` in the usual sense (the decomposition field of `w` over `F` in the separable closure) has this property. This fact is proved in `Singularity.Valuation.T1Henselization`.

The henselian property is the property `HenselianLocalRing` of Mathlib for the valuation ring. The field `Ω` is algebraically closed in the statements on henselizations, so that each minimal polynomial splits in `Ω`. The element `t` need not be algebraic over `K`: in the setting of Target T1 it is transcendental over `K`. It is algebraic over `K(f(t))` because `f'(t) ≠ 0`.

The linear swap `t' = a + (f(t) - f(a)) / f_1(a)` of `Singularity.Valuation.LinearSwap` is a second route to the same result. It is not used here.

## What is not proved

* The henselization (input I1 of the Lean plan) is not constructed here. It is constructed in `Singularity.Valuation.T1Henselization`.
* That an algebraic extension of a henselian field is henselian is not proved here. So `Singularity.eq_of_isHenselianIn_sup_of_dominantIndex_one` has the hypothesis that `N(θ)` is henselian. `Singularity.sup_eq_of_dominantIndex_one` in `Singularity.Valuation.T1HenselExtension` removes it.
* Strict linear dominance (the theorem DI of the transcript) is a hypothesis here. Its proof is Level 2 of the Lean plan.
* Target T1 of the milestone S10 is not proved. Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* The transcript of Target T1, Section 11 (the henselian coordinate swap).
* The handbook, Volume 9, Lemma 4.5.10 and Lemma 4.2.32.
-/

namespace Singularity

open Polynomial IntermediateField Finset

section Roots

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)

/-- **No other root near a root with a dominant linear term.** Let `g ∈ L[X]` and `t' ≠ t` with `g(t') = g(t)` and `g_1(t) ≠ 0`. If `v(g_j(t)) * ρ^(j - 1) < v(g_1(t))` for each `2 ≤ j ≤ deg g`, then `ρ < v(t' - t)`. -/
theorem lt_valuation_sub_of_eval_eq (g : L[X]) {t t' : L} (h : g.eval t' = g.eval t)
    (hne : t' ≠ t) (hB : (hasseDeriv 1 g).eval t ≠ 0) {ρ : Γ₀}
    (hdom : ∀ j ∈ Icc 2 g.natDegree,
      v ((hasseDeriv j g).eval t) * ρ ^ (j - 1) < v ((hasseDeriv 1 g).eval t)) :
    ρ < v (t' - t) := by
  by_contra hle
  push Not at hle
  have hT := eval_sub_eval_sub_mul_eq_sum_Ico g t t'
  rw [h, sub_self, zero_sub] at hT
  set z := t' - t with hz_def
  have hz : z ≠ 0 := sub_ne_zero.2 hne
  have hvz : 0 < v z := zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 hz)
  have hM : v ((hasseDeriv 1 g).eval t * z) ≠ 0 :=
    (Valuation.ne_zero_iff v).2 (mul_ne_zero hB hz)
  have hlt : v (∑ j ∈ Ico 2 (g.natDegree + 1), (hasseDeriv j g).eval t * z ^ j) <
      v ((hasseDeriv 1 g).eval t * z) := by
    refine v.map_sum_lt hM fun j hj => ?_
    have hj' : j ∈ Icc 2 g.natDegree := by rwa [Ico_add_one_right_eq_Icc] at hj
    have hj0 : j ≠ 0 := by have := (mem_Icc.1 hj').1; omega
    rw [map_mul, map_mul, map_pow, ← pow_sub_one_mul hj0, ← mul_assoc]
    calc v ((hasseDeriv j g).eval t) * v z ^ (j - 1) * v z
        ≤ v ((hasseDeriv j g).eval t) * ρ ^ (j - 1) * v z := by gcongr
      _ < v ((hasseDeriv 1 g).eval t) * v z := mul_lt_mul_of_pos_right (hdom j hj') hvz
  rw [← hT, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt

end Roots

section Swap

variable {E Ω Γ₀ : Type*} [Field E] [Field Ω] [Algebra E Ω] [LinearOrderedCommGroupWithZero Γ₀]

/-- **A simple root is separable.** Let `g ∈ E[X]` and `t ∈ Ω` with `g(t) ∈ E` and `g'(t) ≠ 0`. Then `t` is separable over `E`. The minimal polynomial `m` of `t` divides `g - g(t)`, so `m'(t) ≠ 0`. -/
theorem isSeparable_of_aeval_eq_algebraMap (g : E[X]) {t : Ω} {c : E}
    (hc : aeval t g = algebraMap E Ω c) (hB : aeval t (derivative g) ≠ 0) : IsSeparable E t := by
  set G := g - C c with hG
  have hGt : aeval t G = 0 := by rw [hG, map_sub, aeval_C, hc, sub_self]
  have hdG : derivative G = derivative g := by rw [hG, derivative_sub, derivative_C, sub_zero]
  have hG0 : G ≠ 0 := by
    intro h0
    apply hB
    rw [← hdG, h0, derivative_zero, map_zero]
  have hint : IsIntegral E t := (isAlgebraic_iff_isIntegral).1 ⟨G, hG0, hGt⟩
  obtain ⟨q, hq⟩ := minpoly.dvd E t hGt
  have hd : aeval t (derivative (minpoly E t)) ≠ 0 := by
    intro h0
    apply hB
    rw [← hdG, hq, derivative_mul, map_add, map_mul, map_mul, h0, minpoly.aeval, zero_mul,
      zero_mul, add_zero]
  exact (separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 fun h0 =>
    hd (by rw [h0, map_zero])

/-- **The swap over a henselian field.** Let `w` be a valuation of `Ω` and let `E` be a subfield whose valuation ring is henselian. Let `g ∈ E[X]` and `t ∈ Ω` with `g(t) ∈ E` and `g_1(t) ≠ 0`, such that the minimal polynomial of `t` over `E` splits in `Ω`. Assume `w(g_j(t)) * ρ^(j - 1) < w(g_1(t))` for each `2 ≤ j ≤ deg g`, and `w(t - a) ≤ ρ` for some `a ∈ E`. Then `t ∈ E`. -/
theorem mem_range_of_dominantIndex_one (w : Valuation Ω Γ₀)
    [HenselianLocalRing (w.valuationSubring.comap (algebraMap E Ω))] (g : E[X]) {t : Ω} {c : E}
    (hc : aeval t g = algebraMap E Ω c) (hB : aeval t (hasseDeriv 1 g) ≠ 0)
    (hsp : ((minpoly E t).map (algebraMap E Ω)).Splits) {ρ : Γ₀}
    (hdom : ∀ j ∈ Icc 2 g.natDegree,
      w (aeval t (hasseDeriv j g)) * ρ ^ (j - 1) < w (aeval t (hasseDeriv 1 g)))
    {a : E} (ha : w (t - algebraMap E Ω a) ≤ ρ) : t ∈ Set.range (algebraMap E Ω) := by
  have hsep : IsSeparable E t :=
    isSeparable_of_aeval_eq_algebraMap g hc (by rwa [hasseDeriv_one'] at hB)
  by_contra hnot
  have hbot : t ∉ (⊥ : Subalgebra E Ω) := fun hmem => hnot (Algebra.mem_bot.1 hmem)
  obtain ⟨t', hne, hconj⟩ := (notMem_iff_exists_ne_and_isConjRoot hsep hsp).1 hbot
  -- The conjugate `t'` is also a root of `g - g(t)`.
  have hg' : aeval t' g = aeval t g := by
    have h0 : aeval t (g - C c) = 0 := by rw [map_sub, aeval_C, hc, sub_self]
    obtain ⟨q, hq⟩ := minpoly.dvd E t h0
    have h1 : aeval t' (g - C c) = 0 := by rw [hq, map_mul, hconj.aeval_eq_zero, zero_mul]
    rw [map_sub, aeval_C, sub_eq_zero] at h1
    rw [h1, hc]
  -- So `t'` is far from `t`.
  set G := g.map (algebraMap E Ω) with hG
  have hGj : ∀ j, (hasseDeriv j G).eval t = aeval t (hasseDeriv j g) := fun j => by
    rw [hG, hasseDeriv_map, eval_map_algebraMap]
  have hdeg : G.natDegree = g.natDegree := natDegree_map _
  have hfar : ρ < w (t' - t) := by
    refine lt_valuation_sub_of_eval_eq w G ?_ (Ne.symm hne) (by rwa [hGj]) ?_
    · rw [hG, eval_map_algebraMap, eval_map_algebraMap, hg']
    · rw [hdeg]
      intro j hj
      rw [hGj, hGj]
      exact hdom j hj
  -- But `t'` is as near to `a` as `t`.
  have hval : w (t' - algebraMap E Ω a) = w (t - algebraMap E Ω a) := by
    have := valuation_aeval_eq_of_isConjRoot w hsep hsp hconj (X - C a)
    simpa only [map_sub, aeval_X, aeval_C] using this
  have hnear : w (t' - t) ≤ ρ := by
    have e : t' - t = (t' - algebraMap E Ω a) - (t - algebraMap E Ω a) := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le (hval.le.trans ha) ha)
  exact absurd hfar (not_lt.2 hnear)

end Swap

section Henselization

variable {K Ω Γ₀ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ₀]

/-- The intermediate field `E` of `Ω/K` is henselian for the valuation `w` of `Ω`: the valuation ring of the restriction of `w` to `E` is a henselian local ring. -/
def IsHenselianIn (w : Valuation Ω Γ₀) (E : IntermediateField K Ω) : Prop :=
  HenselianLocalRing (w.valuationSubring.comap (algebraMap E Ω))

/-- The intermediate field `H` of `Ω/K` is a henselization of the intermediate field `F` for the valuation `w` of `Ω`. The field `H` contains `F`, it is henselian, and it is contained in each henselian intermediate field that contains `F`. This is the universal property of the henselization inside `Ω`. The henselization is constructed in `Singularity.Valuation.T1Henselization`, and `Singularity.isHenselizationIn_henselization` proves this property for it. -/
structure IsHenselizationIn (w : Valuation Ω Γ₀) (F H : IntermediateField K Ω) : Prop where
  /-- The henselization contains the field. -/
  le : F ≤ H
  /-- The henselization is henselian. -/
  isHenselianIn : IsHenselianIn w H
  /-- The henselization is contained in each henselian field that contains the field. -/
  le_of_isHenselianIn : ∀ E : IntermediateField K Ω, IsHenselianIn w E → F ≤ E → H ≤ E

namespace IsHenselizationIn

variable {w : Valuation Ω Γ₀} {F F' H H' : IntermediateField K Ω}

/-- Two henselizations of the same field are equal. -/
theorem unique (h : IsHenselizationIn w F H) (h' : IsHenselizationIn w F H') : H = H' :=
  le_antisymm (h.le_of_isHenselianIn H' h'.isHenselianIn h'.le)
    (h'.le_of_isHenselianIn H h.isHenselianIn h.le)

/-- The henselization is monotone. -/
theorem mono (hF : F ≤ F') (h : IsHenselizationIn w F H) (h' : IsHenselizationIn w F' H') :
    H ≤ H' :=
  h.le_of_isHenselianIn H' h'.isHenselianIn (hF.trans h'.le)

/-- A henselian field is its own henselization. -/
theorem of_isHenselianIn (hF : IsHenselianIn w F) : IsHenselizationIn w F F :=
  ⟨le_rfl, hF, fun _ _ h => h⟩

/-- The henselization of a henselian field is the field. -/
theorem eq_of_isHenselianIn (h : IsHenselizationIn w F H) (hF : IsHenselianIn w F) : H = F :=
  h.unique (of_isHenselianIn hF)

end IsHenselizationIn

/-- The value `p(x)` of a polynomial `p ∈ K[X]` is in `K(x)`. -/
theorem aeval_mem_adjoin_simple (p : K[X]) (x : Ω) : aeval x p ∈ K⟮x⟯ := by
  have e : aeval x p = algebraMap K⟮x⟯ Ω (aeval (AdjoinSimple.gen K x) p) := by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  rw [e]
  exact SetLike.coe_mem _

variable [IsAlgClosed Ω]

/-- **The swap in a henselian intermediate field.** Let `Ω` be algebraically closed with a valuation `w`, let `f ∈ K[X]` and `t ∈ Ω` with `f_1(t) ≠ 0`. Assume strict linear dominance `w(f_j(t)) * ρ^(j - 1) < w(f_1(t))` for each `2 ≤ j ≤ deg f`, and `w(t - a) ≤ ρ` for some `a ∈ K`. If `E` is a henselian intermediate field of `Ω/K` with `f(t) ∈ E`, then `t ∈ E`. -/
theorem mem_of_isHenselianIn_of_dominantIndex_one (w : Valuation Ω Γ₀) (f : K[X]) {t : Ω}
    (hB : aeval t (hasseDeriv 1 f) ≠ 0) {ρ : Γ₀}
    (hdom : ∀ j ∈ Icc 2 f.natDegree,
      w (aeval t (hasseDeriv j f)) * ρ ^ (j - 1) < w (aeval t (hasseDeriv 1 f)))
    {a : K} (ha : w (t - algebraMap K Ω a) ≤ ρ) {E : IntermediateField K Ω}
    (hE : IsHenselianIn w E) (hfE : aeval t f ∈ E) : t ∈ E := by
  have : HenselianLocalRing (w.valuationSubring.comap (algebraMap E Ω)) := hE
  set g := f.map (algebraMap K E) with hg_def
  have hg : ∀ j, aeval t (hasseDeriv j g) = aeval t (hasseDeriv j f) := fun j => by
    rw [hg_def, hasseDeriv_map, aeval_map_algebraMap]
  have hdeg : g.natDegree = f.natDegree := natDegree_map _
  obtain ⟨b, hb⟩ := mem_range_of_dominantIndex_one w g (c := ⟨_, hfE⟩)
    (by rw [hg_def, aeval_map_algebraMap]; rfl) (by rwa [hg]) (IsAlgClosed.splits _) (ρ := ρ)
    (by rw [hdeg]; intro j hj; rw [hg, hg]; exact hdom j hj)
    (a := algebraMap K E a) (by rwa [← IsScalarTower.algebraMap_apply])
  rw [← hb]
  exact b.2

/-- **`K(t)^h = K(f(t))^h`.** Under strict linear dominance as in `Singularity.mem_of_isHenselianIn_of_dominantIndex_one`, a henselization of `K(f(t))` in `Ω` is a henselization of `K(t)`. -/
theorem henselization_eq_of_dominantIndex_one (w : Valuation Ω Γ₀) (f : K[X]) {t : Ω}
    (hB : aeval t (hasseDeriv 1 f) ≠ 0) {ρ : Γ₀}
    (hdom : ∀ j ∈ Icc 2 f.natDegree,
      w (aeval t (hasseDeriv j f)) * ρ ^ (j - 1) < w (aeval t (hasseDeriv 1 f)))
    {a : K} (ha : w (t - algebraMap K Ω a) ≤ ρ) {H H' : IntermediateField K Ω}
    (h : IsHenselizationIn w K⟮aeval t f⟯ H) (h' : IsHenselizationIn w K⟮t⟯ H') : H = H' := by
  have htH : t ∈ H := mem_of_isHenselianIn_of_dominantIndex_one w f hB hdom ha h.isHenselianIn
    (h.le (mem_adjoin_simple_self K _))
  refine le_antisymm ?_ ?_
  · refine h.le_of_isHenselianIn H' h'.isHenselianIn ?_
    rw [adjoin_simple_le_iff]
    exact h'.le (aeval_mem_adjoin_simple f t)
  · exact h'.le_of_isHenselianIn H h.isHenselianIn (adjoin_simple_le_iff.2 htH)

/-- **The new generator.** Let `P, f ∈ K[X]` and `t, θ ∈ Ω` with `P(θ) = f(t)`, under strict linear dominance as in `Singularity.mem_of_isHenselianIn_of_dominantIndex_one`. Let `N` be a henselization of `K(t)` and `H` a henselization of `K(θ)`. Then `H` is a henselization of `N(θ)`. -/
theorem isHenselizationIn_sup_of_dominantIndex_one (w : Valuation Ω Γ₀) (f P : K[X]) {t θ : Ω}
    (hθ : aeval θ P = aeval t f) (hB : aeval t (hasseDeriv 1 f) ≠ 0) {ρ : Γ₀}
    (hdom : ∀ j ∈ Icc 2 f.natDegree,
      w (aeval t (hasseDeriv j f)) * ρ ^ (j - 1) < w (aeval t (hasseDeriv 1 f)))
    {a : K} (ha : w (t - algebraMap K Ω a) ≤ ρ) {N H : IntermediateField K Ω}
    (hN : IsHenselizationIn w K⟮t⟯ N) (hH : IsHenselizationIn w K⟮θ⟯ H) :
    IsHenselizationIn w (N ⊔ K⟮θ⟯) H := by
  have htH : t ∈ H := by
    refine mem_of_isHenselianIn_of_dominantIndex_one w f hB hdom ha hH.isHenselianIn ?_
    rw [← hθ]
    exact hH.le (aeval_mem_adjoin_simple P θ)
  have hNH : N ≤ H := hN.le_of_isHenselianIn H hH.isHenselianIn (adjoin_simple_le_iff.2 htH)
  exact ⟨sup_le hNH hH.le, hH.isHenselianIn,
    fun E hE hle => hH.le_of_isHenselianIn E hE (le_sup_right.trans hle)⟩

/-- **The swap.** Under the hypotheses of `Singularity.isHenselizationIn_sup_of_dominantIndex_one`, if `N(θ)` is henselian, then `N(θ)` is the henselization of `K(θ)`. In the notation of the transcript, `N(θ) = K(θ)^h`. -/
theorem eq_of_isHenselianIn_sup_of_dominantIndex_one (w : Valuation Ω Γ₀) (f P : K[X])
    {t θ : Ω} (hθ : aeval θ P = aeval t f) (hB : aeval t (hasseDeriv 1 f) ≠ 0) {ρ : Γ₀}
    (hdom : ∀ j ∈ Icc 2 f.natDegree,
      w (aeval t (hasseDeriv j f)) * ρ ^ (j - 1) < w (aeval t (hasseDeriv 1 f)))
    {a : K} (ha : w (t - algebraMap K Ω a) ≤ ρ) {N H : IntermediateField K Ω}
    (hN : IsHenselizationIn w K⟮t⟯ N) (hH : IsHenselizationIn w K⟮θ⟯ H)
    (hNθ : IsHenselianIn w (N ⊔ K⟮θ⟯)) : N ⊔ K⟮θ⟯ = H :=
  ((isHenselizationIn_sup_of_dominantIndex_one w f P hθ hB hdom ha hN hH).eq_of_isHenselianIn
    hNθ).symm

/-- **The Artin-Schreier swap.** Let `θ^p - θ = f(t)`, under strict linear dominance as in `Singularity.mem_of_isHenselianIn_of_dominantIndex_one`. Let `N` be a henselization of `K(t)` and `H` a henselization of `K(θ)`. If `N(θ)` is henselian, then `N(θ) = H`. -/
theorem eq_of_isHenselianIn_sup_of_artinSchreier (w : Valuation Ω Γ₀) (f : K[X]) (p : ℕ)
    {t θ : Ω} (hθ : θ ^ p - θ = aeval t f) (hB : aeval t (hasseDeriv 1 f) ≠ 0) {ρ : Γ₀}
    (hdom : ∀ j ∈ Icc 2 f.natDegree,
      w (aeval t (hasseDeriv j f)) * ρ ^ (j - 1) < w (aeval t (hasseDeriv 1 f)))
    {a : K} (ha : w (t - algebraMap K Ω a) ≤ ρ) {N H : IntermediateField K Ω}
    (hN : IsHenselizationIn w K⟮t⟯ N) (hH : IsHenselizationIn w K⟮θ⟯ H)
    (hNθ : IsHenselianIn w (N ⊔ K⟮θ⟯)) : N ⊔ K⟮θ⟯ = H :=
  eq_of_isHenselianIn_sup_of_dominantIndex_one w f (X ^ p - X) (by simpa using hθ) hB hdom ha
    hN hH hNθ

end Henselization

end Singularity
