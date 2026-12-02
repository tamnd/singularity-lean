/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Polynomial.SeparableDegree
import Singularity.Valuation.T1SwapHensel

/-!
# Algebraic extensions of henselian fields

This file proves that an algebraic extension of a henselian valued field is henselian, inside an algebraically closed valued field `(Ω, w)`. This is part of Level 3 of the Lean plan for Target T1 of the milestone S10. It removes the hypothesis "`N(θ)` is henselian" from the henselian coordinate swap of `Singularity.Valuation.T1SwapHensel`.

## Main results

* `Singularity.valuation_eq_of_isConjRoot_of_henselian`: over a henselian field `E`, conjugate elements have the same value. The elements need not be separable over `E`.
* `Singularity.henselianLocalRing_of_valuation_lt_one`: Hensel's lemma from the invariance of the valuation. Let `E` be a subfield of `Ω`. If for each `x` separable over `E`, each conjugate `x'` of `x` over `E` and each `c ∈ E`, `w(x - c) < 1` implies `w(x' - c) < 1`, then the valuation ring of `E` is henselian.
* `Singularity.henselianLocalRing_of_isAlgebraic`: if `F/E` is algebraic and the valuation ring of `E` is henselian, then the valuation ring of `F` is henselian.
* `Singularity.isHenselianIn_sup_adjoin`: if `N` is henselian and `θ` is algebraic over `N`, then `N(θ)` is henselian.
* `Singularity.sup_eq_of_dominantIndex_one` and `Singularity.sup_eq_of_artinSchreier`: the swap `N(θ) = K(θ)^h` of `Singularity.Valuation.T1SwapHensel`, without the hypothesis that `N(θ)` is henselian.

## The proof

Let `F/E` be algebraic, with `E` henselian. We use the criterion `Singularity.henselianLocalRing_of_valuation_lt_one` for `F`. Let `x` be separable over `F`, let `x'` be a conjugate of `x` over `F` and let `c ∈ F`. Then `x - c` and `x' - c` are conjugate over `F`, so they are conjugate over `E`. The element `x - c` is integral over `E`, so `w(x' - c) = w(x - c)` by `Singularity.valuation_eq_of_isConjRoot_of_henselian`.

The criterion itself is proved as follows. Let `g` be a monic polynomial over the valuation ring `A` of `E`, and let `a₀ ∈ A` with `w(g(a₀)) < 1` and `w(g'(a₀)) = 1`. In `Ω`, `g(a₀)` is the product of the elements `a₀ - α` over the roots `α` of `g`. So there is a root `α` with `w(α - a₀) < 1`. Then `w(g'(α)) = 1`, so `α` is a simple root and `α` is separable over `E`. Suppose that `α ∉ E`. Then `α` has a conjugate `α' ≠ α` over `E`, and `w(α' - a₀) < 1` by the hypothesis. Put `z = α' - α`. Then `w(z) < 1`, and the Taylor expansion `0 = g(α + z) = g'(α) z + k z^2` with `k` in the valuation ring of `Ω` gives `w(g'(α)) ≤ w(z) < 1`. This is a contradiction. So `α ∈ E`, and `α` is the root that Hensel's lemma asks for.

For an element `x` that is not separable over `E`, a power `x^(q^n)` is separable, where `q` is the characteristic exponent. Conjugates of `x` give conjugates of `x^(q^n)`, and `w(x'^(q^n)) = w(x^(q^n))` gives `w(x') = w(x)`.

## What is not proved

* Strict linear dominance (the theorem DI of the transcript) is a hypothesis of the swap theorems. Its proof is Level 2 of the Lean plan.
* Target T1 of the milestone S10 is not proved. Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* The transcript of Target T1, Section 11 (the henselian coordinate swap).
* O. Endler, *Valuation theory*, Section 17.
* A. J. Engler and A. Prestel, *Valued fields*, Section 4.1.
-/

namespace Singularity

open Polynomial IntermediateField IsLocalRing

section Conjugates

variable {E Ω : Type*} [Field E] [Field Ω] [Algebra E Ω]

/-- **Conjugates have the same value.** Let `Ω` be algebraically closed, let `W` be a valuation subring of `Ω` and let `E` be a subfield of `Ω` such that `W ∩ E` is a henselian local ring. If `x` is integral over `E` and `x'` is a conjugate of `x` over `E`, then `w(x') = w(x)`. The element `x` need not be separable: a power `x^(q^n)` is separable, and the theorem for separable elements (`Singularity.valuation_aeval_eq_of_isConjRoot`) applies to it. -/
theorem valuation_eq_of_isConjRoot_of_henselian [IsAlgClosed Ω] (W : ValuationSubring Ω)
    [HenselianLocalRing (W.comap (algebraMap E Ω))] {x x' : Ω} (hx : IsIntegral E x)
    (h : IsConjRoot E x x') : W.valuation x' = W.valuation x := by
  obtain ⟨q, hq⟩ := ExpChar.exists E
  obtain ⟨g, hgs, n, hgn⟩ := (minpoly.irreducible hx).hasSeparableContraction q
  set y := x ^ q ^ n with hy
  set y' := x' ^ q ^ n with hy'
  have hgy : aeval y g = 0 := by rw [← expand_aeval, hgn, minpoly.aeval]
  have hyi : IsIntegral E y := isAlgebraic_iff_isIntegral.1 ⟨g, hgs.ne_zero, hgy⟩
  have hys : IsSeparable E y := hgs.of_dvd (minpoly.dvd E y hgy)
  have hconj : IsConjRoot E y y' := by
    refine isConjRoot_of_aeval_eq_zero hyi ?_
    have h0 : aeval x (expand E (q ^ n) (minpoly E y)) = 0 := by
      rw [expand_aeval, minpoly.aeval]
    obtain ⟨r, hr⟩ := minpoly.dvd E x h0
    rw [hy', ← expand_aeval, hr, map_mul, h.aeval_eq_zero, zero_mul]
  have : HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap E Ω)) := by
    rw [ValuationSubring.valuationSubring_valuation]
    infer_instance
  have key := valuation_aeval_eq_of_isConjRoot W.valuation hys (IsAlgClosed.splits _) hconj X
  simp only [aeval_X, hy, hy', map_pow] at key
  exact pow_left_injective (expChar_pow_pos E q n).ne' key

end Conjugates

section Hensel

variable {E Ω : Type*} [Field E] [Field Ω] [Algebra E Ω]

/-- **Hensel's lemma from the invariance of the valuation.** Let `Ω` be algebraically closed, let `W` be a valuation subring of `Ω` and let `E` be a subfield of `Ω`. Suppose that for each `x` separable over `E`, each conjugate `x'` of `x` over `E` and each `c ∈ E`, `w(x - c) < 1` implies `w(x' - c) < 1`. Then `W ∩ E` is a henselian local ring. -/
theorem henselianLocalRing_of_valuation_lt_one [IsAlgClosed Ω] (W : ValuationSubring Ω)
    (h : ∀ x x' : Ω, IsSeparable E x → IsConjRoot E x x' → ∀ c : E,
      W.valuation (x - algebraMap E Ω c) < 1 → W.valuation (x' - algebraMap E Ω c) < 1) :
    HenselianLocalRing (W.comap (algebraMap E Ω)) :=
  { (inferInstance : IsLocalRing (W.comap (algebraMap E Ω))) with
    is_henselian := by
      intro g hg a₀ h₁ h₂
      set φ : W.comap (algebraMap E Ω) →+* Ω :=
        (algebraMap E Ω).comp (algebraMap (W.comap (algebraMap E Ω)) E) with hφ
      have hφW : ∀ a : W.comap (algebraMap E Ω), φ a ∈ W := fun a => a.2
      have hlt : ∀ a : W.comap (algebraMap E Ω),
          a ∈ maximalIdeal (W.comap (algebraMap E Ω)) ↔ W.valuation (φ a) < 1 := fun a => by
        rw [ValuationSubring.valuation_lt_one_iff, valuation_comap_lt_one_iff]
        rfl
      have heq : ∀ a : W.comap (algebraMap E Ω), IsUnit a ↔ W.valuation (φ a) = 1 := fun a => by
        rw [ValuationSubring.valuation_eq_one_iff, valuation_comap_eq_one_iff]
        rfl
      set G := g.map φ with hG
      have hGev : ∀ (P : (W.comap (algebraMap E Ω))[X]) (a : W.comap (algebraMap E Ω)),
          (P.map φ).eval (φ a) = φ (P.eval a) := fun P a => by
        rw [eval_map, eval₂_at_apply]
      have hGc : ∀ i, G.coeff i ∈ W := fun i => by rw [hG, coeff_map]; exact hφW _
      have hdGc : ∀ i, (derivative G).coeff i ∈ W := fun i => by
        rw [coeff_derivative]
        exact mul_mem (hGc _) (add_mem (natCast_mem W i) (one_mem W))
      have hGm : G.Monic := hg.map φ
      -- A root `α` of `G` near `a₀`.
      obtain ⟨α, hαr, hαlt⟩ : ∃ α ∈ G.roots, W.valuation (φ a₀ - α) < 1 := by
        by_contra hcon
        push Not at hcon
        have h1 : 1 ≤ W.valuation (G.eval (φ a₀)) := by
          rw [(IsAlgClosed.splits G).eval_eq_prod_roots_of_monic hGm, map_multiset_prod]
          refine Multiset.one_le_prod_of_one_le fun x hx => ?_
          obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
          obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hy
          exact hcon β hβ
        rw [hG, hGev] at h1
        exact absurd h1 (not_le.2 ((hlt _).1 h₁))
      have hα0 : G.eval α = 0 := (isRoot_of_mem_roots hαr)
      have hαW : α ∈ W := by
        have e : α = φ a₀ - (φ a₀ - α) := by ring
        rw [e]
        exact sub_mem (hφW a₀) ((W.valuation_le_one_iff _).1 hαlt.le)
      -- The derivative of `G` at `α` is a unit.
      have hd₀ : W.valuation ((derivative G).eval (φ a₀)) = 1 := by
        rw [hG, derivative_map, hGev, ← heq]
        exact h₂
      have hdα : W.valuation ((derivative G).eval α) = 1 := by
        have hsmall : W.valuation ((derivative G).eval α - (derivative G).eval (φ a₀)) <
            W.valuation ((derivative G).eval (φ a₀)) := by
          rw [hd₀]
          refine (valuation_eval_sub_eval_le_of_coeff_mem W _ hdGc hαW (hφW a₀)).trans_lt ?_
          rwa [Valuation.map_sub_swap]
        have e : (derivative G).eval α =
            (derivative G).eval (φ a₀) + ((derivative G).eval α - (derivative G).eval (φ a₀)) := by
          ring
        rw [e, Valuation.map_add_eq_of_lt_left _ hsmall, hd₀]
      -- The root `α` is separable over `E`.
      set gE := g.map (algebraMap (W.comap (algebraMap E Ω)) E) with hgE
      have hgEv : ∀ x : Ω, aeval x gE = G.eval x := fun x => by
        rw [aeval_def, hgE, eval₂_map, hG, eval_map]
      have hgEd : ∀ x : Ω, aeval x (derivative gE) = (derivative G).eval x := fun x => by
        rw [aeval_def, hgE, derivative_map, eval₂_map, hG, derivative_map, eval_map]
      have hsep : IsSeparable E α := by
        refine isSeparable_of_aeval_eq_algebraMap gE (c := 0) (by rw [hgEv, map_zero, hα0]) ?_
        rw [hgEd]
        intro h0
        rw [h0, map_zero] at hdα
        exact zero_ne_one hdα
      -- The root `α` is in `E`.
      have hαE : α ∈ Set.range (algebraMap E Ω) := by
        by_contra hnot
        have hbot : α ∉ (⊥ : Subalgebra E Ω) := fun hmem => hnot (Algebra.mem_bot.1 hmem)
        obtain ⟨α', hne, hconj⟩ :=
          (notMem_iff_exists_ne_and_isConjRoot hsep (IsAlgClosed.splits _)).1 hbot
        have hα'lt : W.valuation (α' - φ a₀) < 1 :=
          h α α' hsep hconj (a₀ : E) (by rw [Valuation.map_sub_swap]; exact hαlt)
        have hα'0 : G.eval α' = 0 := by
          obtain ⟨r, hr⟩ := minpoly.dvd E α (by rw [hgEv]; exact hα0)
          rw [← hgEv, hr, map_mul, hconj.aeval_eq_zero, zero_mul]
        set z := α' - α with hz
        have hzlt : W.valuation z < 1 := by
          have e : z = (α' - φ a₀) - (α - φ a₀) := by rw [hz]; ring
          rw [e]
          refine (Valuation.map_sub _ _ _).trans_lt (max_lt hα'lt ?_)
          rwa [Valuation.map_sub_swap]
        have hzW : z ∈ W := (W.valuation_le_one_iff _).1 hzlt.le
        have hz0 : z ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
        -- The Taylor expansion of `G` at `α` gives `G'(α) z ∈ z^2 W`.
        obtain ⟨GW, hGW⟩ := (mem_lifts (f := algebraMap W Ω) G).1
          ((lifts_iff_coeff_lifts G).2 fun n => ⟨⟨_, hGc n⟩, rfl⟩)
        have ev : ∀ (P : W[X]) (c : W),
            algebraMap W Ω (P.eval c) = (P.map (algebraMap W Ω)).eval (algebraMap W Ω c) :=
          fun P c => by rw [eval_map, eval₂_at_apply]
        obtain ⟨k, hk⟩ := binomExpansion GW ⟨α, hαW⟩ ⟨z, hzW⟩
        have hk' := congrArg (algebraMap W Ω) hk
        simp only [map_add, map_mul, map_pow, ev] at hk'
        rw [← derivative_map, hGW] at hk'
        have hα1 : algebraMap W Ω ⟨α, hαW⟩ = α := rfl
        have hz1 : algebraMap W Ω ⟨z, hzW⟩ = z := rfl
        rw [hα1, hz1] at hk'
        have hα' : α + z = α' := by rw [hz]; ring
        rw [hα', hα'0, hα0, zero_add] at hk'
        have hkz : (derivative G).eval α = -(algebraMap W Ω k * z) := by
          apply mul_right_cancel₀ hz0
          linear_combination -hk'
        have hle : W.valuation ((derivative G).eval α) < 1 := by
          rw [hkz, Valuation.map_neg, map_mul]
          exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 k.2)).trans_lt hzlt
        rw [hdα] at hle
        exact lt_irrefl _ hle
      obtain ⟨e, he⟩ := hαE
      have heA : e ∈ (W.comap (algebraMap E Ω)) := by
        rw [ValuationSubring.mem_comap, he]
        exact hαW
      refine ⟨⟨e, heA⟩, ?_, ?_⟩
      · have h0 : φ (g.eval ⟨e, heA⟩) = 0 := by
          rw [← hGev, ← hG]
          change G.eval (algebraMap E Ω e) = 0
          rw [he, hα0]
        have h0' : ((g.eval ⟨e, heA⟩ : W.comap (algebraMap E Ω)) : E) = 0 :=
          (map_eq_zero_iff _ (algebraMap E Ω).injective).1 h0
        exact Subtype.ext h0'
      · rw [hlt, map_sub]
        change W.valuation (algebraMap E Ω e - φ a₀) < 1
        rw [he, Valuation.map_sub_swap]
        exact hαlt }

end Hensel

section Extension

variable {E F Ω : Type*} [Field E] [Field F] [Field Ω] [Algebra E F] [Algebra F Ω] [Algebra E Ω]
  [IsScalarTower E F Ω]

/-- **An algebraic extension of a henselian field is henselian.** Let `Ω` be algebraically closed, let `W` be a valuation subring of `Ω` and let `F/E` be an algebraic extension of subfields of `Ω`. If `W ∩ E` is a henselian local ring, then `W ∩ F` is a henselian local ring. -/
theorem henselianLocalRing_of_isAlgebraic [IsAlgClosed Ω] (W : ValuationSubring Ω)
    [Algebra.IsAlgebraic E F] [HenselianLocalRing (W.comap (algebraMap E Ω))] :
    HenselianLocalRing (W.comap (algebraMap F Ω)) := by
  refine henselianLocalRing_of_valuation_lt_one W fun x x' hx h c hc => ?_
  have hxE : IsIntegral E x := isIntegral_trans x hx.isIntegral
  have hcE : IsIntegral E (algebraMap F Ω c) := (Algebra.IsIntegral.isIntegral c).algebraMap
  have hi : IsIntegral E (x - algebraMap F Ω c) := hxE.sub hcE
  have h' : IsConjRoot E (x - algebraMap F Ω c) (x' - algebraMap F Ω c) :=
    (h.sub_algebraMap c).of_isScalarTower hi
  rwa [valuation_eq_of_isConjRoot_of_henselian W hi h']

end Extension

section IntermediateField

variable {K Ω Γ₀ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ₀]

/-- Let `N` be a henselian intermediate field of `Ω/K` and let `L` be an algebraic extension of `N` in `Ω`. Then `L` is henselian. -/
theorem isHenselianIn_restrictScalars_of_isAlgebraic [IsAlgClosed Ω] (w : Valuation Ω Γ₀)
    {N : IntermediateField K Ω} (hN : IsHenselianIn w N) (L : IntermediateField N Ω)
    [Algebra.IsAlgebraic N L] : IsHenselianIn w (L.restrictScalars K) := by
  have : HenselianLocalRing (w.valuationSubring.comap (algebraMap N Ω)) := hN
  exact henselianLocalRing_of_isAlgebraic (E := N) (F := L) w.valuationSubring

/-- Let `N` be a henselian intermediate field of `Ω/K` and let `θ ∈ Ω` be algebraic over `N`. Then `N(θ) = N ⊔ K(θ)` is henselian. -/
theorem isHenselianIn_sup_adjoin [IsAlgClosed Ω] (w : Valuation Ω Γ₀)
    {N : IntermediateField K Ω} (hN : IsHenselianIn w N) {θ : Ω} (hθ : IsAlgebraic N θ) :
    IsHenselianIn w (N ⊔ K⟮θ⟯) := by
  have : FiniteDimensional N N⟮θ⟯ := adjoin.finiteDimensional hθ.isIntegral
  rw [← restrictScalars_adjoin_eq_sup]
  exact isHenselianIn_restrictScalars_of_isAlgebraic w hN _

end IntermediateField

section Swap

variable {K Ω Γ₀ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ₀]

/-- If `P ∈ K[X]` is not constant and `P(θ)` is in the intermediate field `N`, then `θ` is algebraic over `N`. -/
theorem isAlgebraic_of_aeval_eq_mem {N : IntermediateField K Ω} (P : K[X])
    (hP : 0 < P.natDegree) {θ c : Ω} (hc : c ∈ N) (hθ : aeval θ P = c) : IsAlgebraic N θ := by
  refine ⟨P.map (algebraMap K N) - C ⟨c, hc⟩, ?_, ?_⟩
  · apply ne_zero_of_natDegree_gt (n := 0)
    rwa [natDegree_sub_C, natDegree_map]
  · rw [map_sub, aeval_C, aeval_map_algebraMap, hθ]
    exact sub_self c

/-- The degree of the Artin-Schreier polynomial `X^p - X` is `p` for `p ≥ 2`. -/
theorem natDegree_X_pow_sub_X {p : ℕ} (hp : 2 ≤ p) : (X ^ p - X : K[X]).natDegree = p := by
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X, natDegree_X_pow]; omega),
    natDegree_X_pow]

variable [IsAlgClosed Ω]

/-- Let `N` be a henselization of `K(t)`. If `P ∈ K[X]` is not constant and `P(θ) = f(t)` with `f ∈ K[X]`, then `N(θ)` is henselian. -/
theorem isHenselianIn_sup_of_aeval_eq (w : Valuation Ω Γ₀) (f P : K[X]) (hP : 0 < P.natDegree)
    {t θ : Ω} (hθ : aeval θ P = aeval t f) {N : IntermediateField K Ω}
    (hN : IsHenselizationIn w K⟮t⟯ N) : IsHenselianIn w (N ⊔ K⟮θ⟯) :=
  isHenselianIn_sup_adjoin w hN.isHenselianIn
    (isAlgebraic_of_aeval_eq_mem P hP (hN.le (aeval_mem_adjoin_simple f t)) hθ)

/-- **The swap without the henselian hypothesis.** Let `P, f ∈ K[X]` with `P` not constant, and let `t, θ ∈ Ω` with `P(θ) = f(t)`, under strict linear dominance as in `Singularity.mem_of_isHenselianIn_of_dominantIndex_one`. Let `N` be a henselization of `K(t)` and `H` a henselization of `K(θ)`. Then `N(θ) = H`. This is `Singularity.eq_of_isHenselianIn_sup_of_dominantIndex_one` without the hypothesis that `N(θ)` is henselian. -/
theorem sup_eq_of_dominantIndex_one (w : Valuation Ω Γ₀) (f P : K[X]) (hP : 0 < P.natDegree)
    {t θ : Ω} (hθ : aeval θ P = aeval t f) (hB : aeval t (hasseDeriv 1 f) ≠ 0) {ρ : Γ₀}
    (hdom : ∀ j ∈ Finset.Icc 2 f.natDegree,
      w (aeval t (hasseDeriv j f)) * ρ ^ (j - 1) < w (aeval t (hasseDeriv 1 f)))
    {a : K} (ha : w (t - algebraMap K Ω a) ≤ ρ) {N H : IntermediateField K Ω}
    (hN : IsHenselizationIn w K⟮t⟯ N) (hH : IsHenselizationIn w K⟮θ⟯ H) : N ⊔ K⟮θ⟯ = H :=
  eq_of_isHenselianIn_sup_of_dominantIndex_one w f P hθ hB hdom ha hN hH
    (isHenselianIn_sup_of_aeval_eq w f P hP hθ hN)

/-- **The Artin-Schreier swap without the henselian hypothesis.** Let `p ≥ 2` and `θ^p - θ = f(t)`, under strict linear dominance as in `Singularity.mem_of_isHenselianIn_of_dominantIndex_one`. Let `N` be a henselization of `K(t)` and `H` a henselization of `K(θ)`. Then `N(θ) = H`. -/
theorem sup_eq_of_artinSchreier (w : Valuation Ω Γ₀) (f : K[X]) {p : ℕ} (hp : 2 ≤ p)
    {t θ : Ω} (hθ : θ ^ p - θ = aeval t f) (hB : aeval t (hasseDeriv 1 f) ≠ 0) {ρ : Γ₀}
    (hdom : ∀ j ∈ Finset.Icc 2 f.natDegree,
      w (aeval t (hasseDeriv j f)) * ρ ^ (j - 1) < w (aeval t (hasseDeriv 1 f)))
    {a : K} (ha : w (t - algebraMap K Ω a) ≤ ρ) {N H : IntermediateField K Ω}
    (hN : IsHenselizationIn w K⟮t⟯ N) (hH : IsHenselizationIn w K⟮θ⟯ H) : N ⊔ K⟮θ⟯ = H :=
  sup_eq_of_dominantIndex_one w f (X ^ p - X) (by rw [natDegree_X_pow_sub_X hp]; omega)
    (by simpa using hθ) hB hdom ha hN hH

end Swap

end Singularity
