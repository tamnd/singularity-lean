/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T9ApproximationType
import Singularity.Valuation.T5ExchangeStep
import Singularity.Valuation.T5Assembly
import Singularity.Valuation.T5Perturb

/-!
# The swap lemma and the symmetric exchange

This file is part of the Lean plan of Target T5 of the milestone HR3 (milestone S13, issue #678). It proves the valuation theoretic core of Volume 9, Section 9.61, of the handbook: the swap lemma (Lemma 9.61.1, parts 1 to 3), Theorem 9.61.3 (data with a Hahn tail), Theorem 9.61.10 (the symmetric exchange, parts 1 to 5) and Corollary 9.61.12, part 4. It also proves Lemma 9.6.1, parts 1 and 2, of the handbook (the criterion for a transcendental approximation type), and the invariance of this criterion under a Moebius transformation (Lemma 9.4.7).

Let `k ⊆ Ω` be fields, with `Ω` algebraically closed, and let `W` be a valuation subring of `Ω`. The valuations are multiplicative, so a smaller value means that two elements are nearer. For an intermediate field `K₀` of `Ω/k` and `b ∈ Ω`, `genField K₀ b` is the field `K₀(b)` (`Singularity.T5ExchangeStep.genField`). The element `t` is dense over `E` if it is a limit of elements of `E` (`Singularity.IsValuationLimit`). The element `t` is good over `E` (`Singularity.T5Assembly.IsGoodOver`) if it is dense over `E` or of transcendental approximation type over `E` (`Singularity.T5Bridge.HasTranscendentalApproximationType`). A generalized Hahn datum gives `Y` and `z` with `v(z) < 1`, the field `B = K₀(Y)`, `t₁ = φ(Y)`, `t₂ = Y + z` and `ζ = φ(z)`, where `φ(X) = X ^ p - X` in characteristic `p`.

## The proof

1. **Lemma 9.6.1.** We say that `t` has the algebraic point condition over `E` (`AlgebraicPointCondition`) if for each `a` algebraic over `E` there is `c ∈ E` with `v(t - c) < v(t - a)`. In additive notation, `ν(t - a) < dist(t, E)`. If the condition holds, then the approximation type of `t` over `E` is transcendental: for `f ∈ E[X]`, take `c₀ ∈ E` nearer to `t` than each root of `f`. On the ball of `c₀`, `v(f(c)) = v(f(t))` (`hasTranscendentalApproximationType_of_apc`). This direction does not use the rank. If the value group is archimedean, the converse holds by box B2 (`apc_of_hasTranscendentalApproximationType`).
2. **Moebius transformations** (Lemma 9.4.7). The condition is kept by `t ↦ t + e`, by `t ↦ e t` with `e ≠ 0`, and by `t ↦ t⁻¹`. So it is kept by each Moebius transformation over `E` (`apc_mobius`).
3. **Density and algebraic extensions.** Let `E ≤ H`, let `H` be algebraic over `E`, and let `E` be dense in `H`. Then `t` is dense over `E` if and only if `t` is dense over `H`, and the condition over `E` is the condition over `H`. So `t` is good over `E` if and only if `t` is good over `H` (`isGoodOver_iff_of_dense`).
4. **The swap lemma** (Lemma 9.61.1). Put `C = K₀(ζ)` and `D = K₀(z)`. The element `z` is a root of `X ^ p - X - ζ`, so `D` is algebraic over `C`. By induction, `z - c = z ^ (p ^ n)` for some `c ∈ C`, so `z` is a limit of elements of `C`, if the value group is archimedean. So `t₂` is good over `C` if and only if `t₂` is good over `D` if and only if `Y = t₂ - z` is good over `D` (`swap`).
5. **Theorem 9.61.3.** If `z = b + x'` with `x'` dense over `K₀`, then an element is dense over `K₀(z)` if and only if it is dense over `K₀(b)`. So if `Y` is dense over `K₀(b)`, then `Y` is good over `K₀(z)`, and `t₂` is good over `K₀(ζ)` (`hahnTail`).
6. **Theorem 9.61.10.** Let `z = b + w` and `Y = β(Q(b))`, with an additive polynomial `Q` over `K₀` and a Moebius transformation `β` over `K₀`.
   - Part 1: `Q(b) = β⁻¹(Y) ∈ B`, so `b` is algebraic over `B` (`isAlgebraic_of_mobius`).
   - Part 2: the isometric transport (Lemma 9.8.3, part 2), with `s = z` and `a = b + c`, sends each `e` algebraic over `K₀(z)` to an `e'` algebraic over `K₀(b)`, so over `B`, with `v(w - e) = v(w - e')`. The condition (W) gives `c ∈ K₀` with `v(w - c) < v(w - e)` (`exists_lt_of_transport`).
   - Part 3: let `f` be algebraic over `K₀(z)`. Choose a root `ρ₀` of `Q(X) - f` nearest to `w`. The roots of `Q(X) - f` are the elements `ρ₀ + κ` for the roots `κ` of `Q`. For `c ∈ K₀` nearer to `w` than `ρ₀`, each factor of `Q(w) - Q(c) = Q(w - c)` is at most the factor of `Q(w) - f = Q(w - ρ₀)` for the same `κ`, and the factor for `κ = 0` is less (`exists_lt_aeval_of_additive`).
   - Part 4: `Y = β(Q(z) - Q(w))`, and step 2 gives the claim for `Y` (`apc_of_symmetricExchange`).
   - Part 5: the swap lemma (`symmetricExchange_isGoodOver`).
7. **Corollary 9.61.12, part 4.** The polynomial `Q = X ^ (p ^ n)` is additive. The condition (b) of Theorem 9.37.12 and `Λ* < d` give the condition (E) (`powExchange_isGoodOver`).

## Main results

* `hasTranscendentalApproximationType_iff_apc` and `isGoodOver_iff`: Lemma 9.6.1, parts 1 and 2.
* `apc_mobius`: Lemma 9.4.7 in the form of the algebraic point condition.
* `isGoodOver_iff_of_dense`: a good element over `E` is good over a dense algebraic extension, and the converse.
* `genField_genField_pow_sub_eq`, `isAlgebraic_genField_pow_sub_iff`, `forall_isValuationLimit_genField_pow_sub`, `swap` and `transcendental_swap_iff`: the swap lemma, Lemma 9.61.1, parts 1 to 3.
* `isValuationLimit_genField_iff_of_sub` and `hahnTail`: Theorem 9.61.3, part 1, and the good pairs of part 3.
* `isAlgebraic_of_mobius`, `exists_lt_of_transport`, `exists_lt_aeval_of_additive` and `symmetricExchange`: Theorem 9.61.10, parts 1 to 4.
* `symmetricExchange_isGoodOver`: Theorem 9.61.10, part 5, the good pairs `(z, Y)` and `(ζ, t₂)`.
* `powExchange_isGoodOver`: Corollary 9.61.12, part 4.

## The hypotheses

* `IsometricTransport` is Lemma 9.8.3, part 2, of the handbook in the form used here, from [EP 3.2.15]. Let `K ≤ N`, and let `a` be nearer to `s` than each element algebraic over `N`. Then each `e` algebraic over `K(s)` has an `e'` algebraic over `K(a)` at the same distance from each element algebraic over `N`. The proof needs an isometric isomorphism between the algebraic closures of `N^ac(s)` and `N^ac(a)`, so the conjugacy of the extensions of a valuation to a normal extension. This is not in Mathlib. Theorem 9.61.10, part 2, and the results after it take the statement as a hypothesis.
* The rank one condition is the hypothesis `harch`: for `v(e) < 1` and `y ≠ 0` there is `n` with `v(e) ^ n < v(y)`. The swap lemma uses it to make `z` a limit of elements of `K₀(ζ)`.

## What is not proved

* The file does not compute the distance `φ_Q(d)` of Theorem 9.61.10, part 3. It proves only the criterion of Lemma 9.6.1 for `Q(w)`, which gives the transcendental type.
* The statements on the cells, on `τ` and on property M (Lemma 9.61.1, parts 4 and 5, Theorem 9.61.3, part 2, and the cell claims of Theorem 9.61.10, part 5) are not formalized. The file gives the good elements over the fields `K₀(z)` and `K₀(ζ)` inside `Ω`, and the transcendence. The data of the Hahn field `𝕄_Γ` are not formalized.
* Target T5 is not proved here.

## References

* The handbook, Volume 9, Section 9.61 (the swap lemma), Lemma 9.61.1, Theorem 9.61.3, Theorem 9.61.10, Remark 9.61.11 and Corollary 9.61.12, and Lemma 9.4.7, Lemma 9.6.1 and Lemma 9.8.3.
* The plan of Target T5 (issue #678).
-/

open Polynomial IntermediateField

namespace Singularity

namespace T5SwapLemma

open T5Bridge T5Assembly T5ExchangeStep

/-! ### A product of values -/

section Values

/-- **A strict inequality of products.** Let `f ≤ g` on a multiset `S`, let `g` be positive on `S`, and let `f i₀ < g i₀` for some `i₀ ∈ S`. Then the product of `f` over `S` is less than the product of `g`. -/
theorem prod_lt_prod_of_mem {Γ₀ ι : Type*} [LinearOrderedCommGroupWithZero Γ₀] {S : Multiset ι}
    {f g : ι → Γ₀} {i₀ : ι} (hi₀ : i₀ ∈ S) (hlt : f i₀ < g i₀) (hle : ∀ i ∈ S, f i ≤ g i)
    (hpos : ∀ i ∈ S, 0 < g i) : (S.map f).prod < (S.map g).prod := by
  classical
  rw [← Multiset.cons_erase hi₀, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons,
    Multiset.prod_cons]
  have hle' : ((S.erase i₀).map f).prod ≤ ((S.erase i₀).map g).prod :=
    Multiset.prod_map_le_prod_map f g fun i hi => hle i (Multiset.mem_of_mem_erase hi)
  have hpos' : 0 < ((S.erase i₀).map g).prod := by
    refine zero_lt_iff.2 (Multiset.prod_ne_zero fun h0 => ?_)
    obtain ⟨i, hi, hgi⟩ := Multiset.mem_map.1 h0
    exact (hpos i (Multiset.mem_of_mem_erase hi)).ne' hgi
  calc f i₀ * ((S.erase i₀).map f).prod ≤ f i₀ * ((S.erase i₀).map g).prod :=
        mul_le_mul_right hle' _
    _ < g i₀ * ((S.erase i₀).map g).prod := mul_lt_mul_of_pos_right hlt hpos'

/-- `n ≤ p ^ n` for `p ≥ 2`. -/
theorem le_pow_self_of_two_le {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : n ≤ p ^ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith

end Values

/-! ### The algebraic point condition (Lemma 9.6.1) -/

section Criterion

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}
  {E H K₀ : IntermediateField k Ω} {t : Ω}

/-- **The algebraic point condition.** For each `a` algebraic over `E` there is `c ∈ E` with `v(t - c) < v(t - a)`. In additive notation, `ν(t - a) < dist(t, E)` for each `a ∈ E^ac`. This is the criterion of Volume 9, Lemma 9.6.1, part 2. -/
def AlgebraicPointCondition (W : ValuationSubring Ω) (E : IntermediateField k Ω) (t : Ω) : Prop :=
  ∀ a : Ω, IsAlgebraic E a → ∃ c ∈ E, W.valuation (t - c) < W.valuation (t - a)

/-- An element of `E` is algebraic over `E`. -/
theorem isAlgebraic_of_mem {e : Ω} (he : e ∈ E) : IsAlgebraic E e :=
  isAlgebraic_algebraMap (⟨e, he⟩ : E)

/-- An element with the algebraic point condition is transcendental. -/
theorem transcendental_of_apc (h : AlgebraicPointCondition W E t) : Transcendental E t := by
  intro ht
  obtain ⟨c, -, hc⟩ := h t ht
  rw [sub_self, map_zero] at hc
  exact not_lt_zero hc

/-- With the algebraic point condition, no element of `E` is nearest to `t`. -/
theorem exists_lt_of_apc (h : AlgebraicPointCondition W E t) (c₀ : E) :
    ∃ c : E, W.valuation (t - (c : Ω)) < W.valuation (t - (c₀ : Ω)) := by
  obtain ⟨c, hc, hlt⟩ := h c₀ (isAlgebraic_of_mem c₀.2)
  exact ⟨⟨c, hc⟩, hlt⟩

/-- Two points nearer than two given points. -/
theorem exists_lt_two (h : AlgebraicPointCondition W E t) {a₁ a₂ : Ω} (h₁ : IsAlgebraic E a₁)
    (h₂ : IsAlgebraic E a₂) : ∃ c ∈ E, W.valuation (t - c) < W.valuation (t - a₁) ∧
      W.valuation (t - c) < W.valuation (t - a₂) := by
  obtain ⟨c₁, hc₁, l₁⟩ := h a₁ h₁
  obtain ⟨c₂, hc₂, l₂⟩ := h a₂ h₂
  rcases le_total (W.valuation (t - c₁)) (W.valuation (t - c₂)) with hle | hle
  · exact ⟨c₁, hc₁, l₁, hle.trans_lt l₂⟩
  · exact ⟨c₂, hc₂, hle.trans_lt l₁, l₂⟩

/-- **The value of a polynomial near `s`.** Let `Ω` be algebraically closed, and let `c` be nearer to `s` than each root of `P`. Then `v(P(c)) = v(P(s))`. -/
theorem valuation_eval_eq [IsAlgClosed Ω] (P : Polynomial Ω) {s c : Ω}
    (h : ∀ β ∈ P.roots, W.valuation (s - c) < W.valuation (s - β)) :
    W.valuation (P.eval c) = W.valuation (P.eval s) := by
  rw [T5Perturb.eval_eq_prod_roots P c, T5Perturb.eval_eq_prod_roots P s, map_mul, map_mul,
    map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  refine congrArg (W.valuation P.leadingCoeff * ·)
    (congrArg Multiset.prod (Multiset.map_congr rfl fun β hβ => ?_))
  simp only [Function.comp_apply]
  rw [show c - β = (s - β) - (s - c) by ring]
  exact Valuation.map_sub_eq_of_lt_left _ (h β hβ)

/-- **The criterion gives a transcendental type** (Volume 9, Lemma 9.6.1, part 2, the direction "if"). Let `Ω` be algebraically closed. If `t` has the algebraic point condition over `E`, then the approximation type of `t` over `E` is transcendental. Let `f ∈ E[X]`, and take `d ∈ E` nearer to `t` than each root of `f`. For `c` in the ball of `d`, `v(f(c)) = v(f(t))`. This does not use the rank. -/
theorem hasTranscendentalApproximationType_of_apc [IsAlgClosed Ω]
    (h : AlgebraicPointCondition W E t) : HasTranscendentalApproximationType W E t := by
  refine ⟨exists_lt_of_apc h, ?_⟩
  rintro ⟨-, f, hf⟩
  by_cases hf0 : f = 0
  · obtain ⟨c, c', -, -, hne⟩ := hf 0
    simp [hf0] at hne
  set P : Polynomial Ω := f.map (algebraMap E Ω) with hP
  have hP0 : P ≠ 0 := Polynomial.map_ne_zero hf0
  have hroots : ∀ β ∈ P.roots, ∃ d ∈ E, W.valuation (t - d) < W.valuation (t - β) := by
    intro β hβ
    refine h β ⟨f, hf0, ?_⟩
    rw [aeval_def, eval₂_eq_eval_map]
    exact (mem_roots hP0).1 hβ
  obtain ⟨d, hd, hdlt⟩ := T5ExactDistance.exists_forall_valuation_sub_lt P.roots hroots
  have hball : ∀ c : E, W.valuation (t - (c : Ω)) ≤ W.valuation (t - d) →
      W.valuation ((f.eval c : E) : Ω) = W.valuation (P.eval t) := by
    intro c hc
    have hev : P.eval (algebraMap E Ω c) = algebraMap E Ω (f.eval c) := by
      rw [hP, eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval]
    change W.valuation (algebraMap E Ω (f.eval c)) = _
    rw [← hev]
    exact valuation_eval_eq P fun β hβ => lt_of_le_of_lt hc (hdlt β hβ)
  obtain ⟨c, c', hc, hc', hne⟩ := hf ⟨d, hd⟩
  exact hne ((hball c hc).trans (hball c' hc').symm)

/-- **A transcendental type gives the criterion** (Volume 9, Lemma 9.6.1, part 2, the direction "only if"). Let the value group be archimedean. If the approximation type of `t` over `E` is transcendental, then `t` has the algebraic point condition over `E`. Box B2 gives a pseudo Cauchy sequence of transcendental type with the limit `t`. -/
theorem apc_of_hasTranscendentalApproximationType [MulArchimedean W.ValueGroup]
    (h : HasTranscendentalApproximationType W E t) : AlgebraicPointCondition W E t := by
  obtain ⟨c, hcs, hlim, -, -, htt⟩ := T5Bridge.exists_isTranscendentalType h
  exact T5ExactDistance.forall_exists_valuation_sub_lt_of_isTranscendentalPseudoLimit
    ⟨hcs, hlim, htt⟩

/-- **Lemma 9.6.1, part 2.** Let `Ω` be algebraically closed and let the value group be archimedean. The approximation type of `t` over `E` is transcendental if and only if `t` has the algebraic point condition over `E`. -/
theorem hasTranscendentalApproximationType_iff_apc [IsAlgClosed Ω] [MulArchimedean W.ValueGroup] :
    HasTranscendentalApproximationType W E t ↔ AlgebraicPointCondition W E t :=
  ⟨apc_of_hasTranscendentalApproximationType, hasTranscendentalApproximationType_of_apc⟩

/-- **An infinite distance is density.** The distance of `t` from `E` is infinite if and only if `t` is a limit of elements of `E`. -/
theorem not_hasFiniteDistance_iff : ¬ HasFiniteDistance W E t ↔ IsValuationLimit E W t := by
  constructor
  · intro h y hy
    by_contra hc
    exact h ⟨y, hy, fun c hc' => not_lt.1 fun hlt => hc ⟨⟨c, hc'⟩, hlt⟩⟩
  · rintro h ⟨y, hy, hle⟩
    obtain ⟨c, hc⟩ := h y hy
    exact not_lt.2 (hle c c.2) hc

/-- **Lemma 9.6.1.** Let `Ω` be algebraically closed and let the value group be archimedean. The element `t` is good over `E` if and only if `t` is dense over `E` or has the algebraic point condition over `E`. -/
theorem isGoodOver_iff [IsAlgClosed Ω] [MulArchimedean W.ValueGroup] :
    IsGoodOver W E t ↔ IsValuationLimit E W t ∨ AlgebraicPointCondition W E t := by
  rw [IsGoodOver, not_hasFiniteDistance_iff, hasTranscendentalApproximationType_iff_apc]

end Criterion

/-! ### Moebius transformations (Lemma 9.4.7) -/

section Moebius

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}
  {E : IntermediateField k Ω} {t : Ω}

/-- The condition is kept by the translation `t ↦ t + e` with `e ∈ E`. -/
theorem apc_add {e : Ω} (he : e ∈ E) (h : AlgebraicPointCondition W E t) :
    AlgebraicPointCondition W E (t + e) := by
  intro a ha
  obtain ⟨c, hc, hlt⟩ := h (a - e) (ha.sub (isAlgebraic_of_mem he))
  refine ⟨c + e, add_mem hc he, ?_⟩
  rw [show t + e - (c + e) = t - c by ring, show t + e - a = t - (a - e) by ring]
  exact hlt

/-- The condition is kept by the map `t ↦ e t` with `e ∈ E` and `e ≠ 0`. -/
theorem apc_mul {e : Ω} (he : e ∈ E) (he0 : e ≠ 0) (h : AlgebraicPointCondition W E t) :
    AlgebraicPointCondition W E (e * t) := by
  intro a ha
  obtain ⟨c, hc, hlt⟩ := h (e⁻¹ * a) ((isAlgebraic_of_mem (inv_mem he)).mul ha)
  refine ⟨e * c, mul_mem he hc, ?_⟩
  rw [show e * t - e * c = e * (t - c) by ring,
    show e * t - a = e * (t - e⁻¹ * a) by rw [mul_sub, mul_inv_cancel_left₀ he0], map_mul, map_mul]
  exact mul_lt_mul_of_pos_left hlt (valuation_pos_of_ne_zero W he0)

/-- The condition is kept by the map `t ↦ t⁻¹`. Let `a ≠ 0` be algebraic over `E`, and put `b = a⁻¹`. Take `c ∈ E` nearer to `t` than `b` and than `0`. Then `v(c) = v(t)`, and `v(t⁻¹ - c⁻¹) = v(t - c) / v(t) ^ 2`. A comparison of the two cases `v(b) ≤ v(t)` and `v(t) < v(b)` gives `v(t⁻¹ - c⁻¹) < v(t⁻¹ - b⁻¹)`. -/
theorem apc_inv (h : AlgebraicPointCondition W E t) : AlgebraicPointCondition W E t⁻¹ := by
  have ht0 : t ≠ 0 := fun h0 => transcendental_of_apc h (h0 ▸ isAlgebraic_zero)
  have hT : 0 < W.valuation t := valuation_pos_of_ne_zero W ht0
  have hvc : ∀ c, W.valuation (t - c) < W.valuation t → W.valuation c = W.valuation t := by
    intro c hc
    have := Valuation.map_sub_eq_of_lt_left W.valuation hc
    rwa [sub_sub_cancel] at this
  have hc0 : ∀ c, W.valuation (t - c) < W.valuation t → c ≠ 0 := by
    intro c hc h0
    rw [h0, sub_zero] at hc
    exact lt_irrefl _ hc
  have key : ∀ c, W.valuation (t - c) < W.valuation t →
      W.valuation (t⁻¹ - c⁻¹) = W.valuation (t - c) / (W.valuation t * W.valuation t) := by
    intro c hc
    rw [inv_sub_inv ht0 (hc0 c hc), map_div₀, map_mul, Valuation.map_sub_swap _ c t, hvc c hc]
  intro a ha
  rcases eq_or_ne a 0 with rfl | ha0
  · obtain ⟨c, hc, hlt⟩ := h 0 isAlgebraic_zero
    rw [sub_zero] at hlt
    refine ⟨c⁻¹, inv_mem hc, ?_⟩
    rw [key c hlt, sub_zero, map_inv₀, div_lt_iff₀ (mul_pos hT hT),
      inv_mul_cancel_left₀ hT.ne']
    exact hlt
  · obtain ⟨b, rfl⟩ : ∃ b, a = b⁻¹ := ⟨a⁻¹, (inv_inv a).symm⟩
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact ha0 inv_zero
    have hb : IsAlgebraic E b := IsAlgebraic.inv_iff.1 ha
    have hB : 0 < W.valuation b := valuation_pos_of_ne_zero W hb0
    obtain ⟨c, hc, hcb, hct⟩ := exists_lt_two h hb isAlgebraic_zero
    rw [sub_zero] at hct
    refine ⟨c⁻¹, inv_mem hc, ?_⟩
    rw [key c hct, inv_sub_inv ht0 hb0, map_div₀, map_mul, Valuation.map_sub_swap _ b t,
      div_lt_div_iff₀ (mul_pos hT hT) (mul_pos hT hB)]
    rcases le_or_gt (W.valuation b) (W.valuation t) with hBT | hTB
    · calc W.valuation (t - c) * (W.valuation t * W.valuation b)
          ≤ W.valuation (t - c) * (W.valuation t * W.valuation t) :=
            mul_le_mul_right (mul_le_mul_right hBT _) _
        _ < W.valuation (t - b) * (W.valuation t * W.valuation t) :=
            mul_lt_mul_of_pos_right hcb (mul_pos hT hT)
    · have hD : W.valuation (t - b) = W.valuation b := Valuation.map_sub_eq_of_lt_right _ hTB
      rw [hD]
      calc W.valuation (t - c) * (W.valuation t * W.valuation b)
          < W.valuation t * (W.valuation t * W.valuation b) :=
            mul_lt_mul_of_pos_right hct (mul_pos hT hB)
        _ = W.valuation b * (W.valuation t * W.valuation t) := by
            rw [mul_comm (W.valuation b), mul_assoc]

/-- **Lemma 9.4.7** (in the form of the algebraic point condition). Let `α, α', γ, γ' ∈ E` with `α γ' - α' γ ≠ 0`. If `t` has the algebraic point condition over `E`, then so has `(α t + α') / (γ t + γ')`. For `γ = 0` the map is affine. For `γ ≠ 0` it is `α / γ + ((α' γ - α γ') / γ) (γ t + γ')⁻¹`. -/
theorem apc_mobius {α α' γ γ' : Ω} (hα : α ∈ E) (hα' : α' ∈ E) (hγ : γ ∈ E) (hγ' : γ' ∈ E)
    (hdet : α * γ' - α' * γ ≠ 0) (h : AlgebraicPointCondition W E t) :
    AlgebraicPointCondition W E ((α * t + α') / (γ * t + γ')) := by
  rcases eq_or_ne γ 0 with hγ0 | hγ0
  · have hγ'0 : γ' ≠ 0 := by
      rintro rfl
      apply hdet
      rw [hγ0]
      ring
    have hα0 : α ≠ 0 := by
      rintro rfl
      apply hdet
      rw [hγ0]
      ring
    have heq : (α * t + α') / (γ * t + γ') = γ'⁻¹ * α * t + γ'⁻¹ * α' := by
      rw [hγ0, zero_mul, zero_add, div_eq_inv_mul, mul_add, mul_assoc]
    rw [heq]
    exact apc_add (mul_mem (inv_mem hγ') hα')
      (apc_mul (mul_mem (inv_mem hγ') hα) (mul_ne_zero (inv_ne_zero hγ'0) hα0) h)
  · have hs : γ * t + γ' ≠ 0 := by
      intro hs
      have ht : t = γ⁻¹ * -γ' := by
        rw [← eq_neg_of_add_eq_zero_left hs, inv_mul_cancel_left₀ hγ0]
      exact transcendental_of_apc h
        (ht ▸ isAlgebraic_of_mem (mul_mem (inv_mem hγ) (neg_mem hγ')))
    have he0 : (α' * γ - α * γ') / γ ≠ 0 := by
      refine div_ne_zero (fun h0 => hdet ?_) hγ0
      linear_combination -h0
    have heq : (α * t + α') / (γ * t + γ') =
        (α' * γ - α * γ') / γ * (γ * t + γ')⁻¹ + α / γ := by
      rw [div_eq_iff hs, add_mul, mul_assoc, inv_mul_cancel₀ hs, mul_one, div_mul_eq_mul_div,
        ← add_div, eq_div_iff hγ0]
      ring
    rw [heq]
    exact apc_add (div_mem hα hγ)
      (apc_mul (div_mem (sub_mem (mul_mem hα' hγ) (mul_mem hα hγ')) hγ) he0
        (apc_inv (apc_add hγ' (apc_mul hγ hγ0 h))))

end Moebius

/-! ### Dense algebraic extensions -/

section Dense

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}
  {E H K₀ : IntermediateField k Ω} {t : Ω}

/-- An element of `E` is a limit of elements of `E`. -/
theorem isValuationLimit_of_mem {z : Ω} (hz : z ∈ E) : IsValuationLimit E W z :=
  isValuationLimit_algebraMap W (⟨z, hz⟩ : E)

/-- A limit of elements of `E` is a limit of elements of a larger field. -/
theorem isValuationLimit_mono (hEH : E ≤ H) {z : Ω} (h : IsValuationLimit E W z) :
    IsValuationLimit H W z := by
  intro y hy
  obtain ⟨c, hc⟩ := h y hy
  exact ⟨⟨c, hEH c.2⟩, hc⟩

/-- **Transitivity of density.** If each element of `H` is a limit of elements of `E`, then each limit of elements of `H` is a limit of elements of `E`. -/
theorem isValuationLimit_trans (hd : ∀ z ∈ H, IsValuationLimit E W z)
    (h : IsValuationLimit H W t) : IsValuationLimit E W t := by
  intro y hy
  obtain ⟨z, hz⟩ := h y hy
  obtain ⟨c, hc⟩ := hd z z.2 y hy
  refine ⟨c, ?_⟩
  have : t - algebraMap E Ω c = (t - algebraMap H Ω z) + ((z : Ω) - algebraMap E Ω c) := by
    change t - algebraMap E Ω c = (t - (z : Ω)) + ((z : Ω) - algebraMap E Ω c)
    ring
  rw [this]
  exact Valuation.map_add_lt _ hz hc

/-- An element algebraic over `E` is algebraic over a larger field. -/
theorem isAlgebraic_of_le (hEH : E ≤ H) {a : Ω} (ha : IsAlgebraic E a) : IsAlgebraic H a := by
  let : Algebra E H := (IntermediateField.inclusion hEH).toRingHom.toAlgebra
  have : IsScalarTower E H Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact IsAlgebraic.extendScalars (R := E) (S := H) (algebraMap E H).injective ha

/-- Let `E ≤ H` with `H` algebraic over `E`. An element algebraic over `H` is algebraic over `E`. -/
theorem isAlgebraic_of_forall (hEH : E ≤ H) (hD : ∀ d ∈ H, IsAlgebraic E d) {a : Ω}
    (ha : IsAlgebraic H a) : IsAlgebraic E a := by
  let : Algebra E H := (IntermediateField.inclusion hEH).toRingHom.toAlgebra
  have : IsScalarTower E H Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic E H := ⟨fun d =>
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom E H Ω) (algebraMap H Ω).injective).1
      (hD d d.2)⟩
  exact IsAlgebraic.restrictScalars (R := E) ha

/-- If `K₀` is algebraic over `E` and `z` is algebraic over `E`, then `K₀(z)` is algebraic over `E`. -/
theorem forall_isAlgebraic_genField (hK : ∀ c ∈ K₀, IsAlgebraic E c) {z : Ω}
    (hz : IsAlgebraic E z) : ∀ d ∈ genField K₀ z, IsAlgebraic E d := by
  intro d hd
  have hle : genField K₀ z ≤ (algebraicClosure E Ω).restrictScalars k :=
    genField_le (fun c hc => (IntermediateField.mem_restrictScalars k).2
        (mem_algebraicClosure_iff.2 (hK c hc)))
      ((IntermediateField.mem_restrictScalars k).2 (mem_algebraicClosure_iff.2 hz))
  exact mem_algebraicClosure_iff.1 ((IntermediateField.mem_restrictScalars k).1 (hle hd))

/-- If each element of `K₀` and `z` are limits of elements of `E`, then each element of `K₀(z)` is a limit of elements of `E`. -/
theorem forall_isValuationLimit_genField (hK : ∀ c ∈ K₀, IsValuationLimit E W c) {z : Ω}
    (hz : IsValuationLimit E W z) : ∀ d ∈ genField K₀ z, IsValuationLimit E W d := by
  intro d hd
  have hle : genField K₀ z ≤ (valuationClosure E W).restrictScalars k :=
    genField_le (fun c hc => (IntermediateField.mem_restrictScalars k).2
        (mem_valuationClosure.2 (hK c hc)))
      ((IntermediateField.mem_restrictScalars k).2 (mem_valuationClosure.2 hz))
  exact mem_valuationClosure.1 ((IntermediateField.mem_restrictScalars k).1 (hle hd))

/-- **The criterion over a dense algebraic extension.** Let `E ≤ H`, let `H` be algebraic over `E`, and let `E` be dense in `H`. Then `t` has the algebraic point condition over `E` if and only if it has it over `H`. -/
theorem apc_iff_of_dense (hEH : E ≤ H) (hD : ∀ d ∈ H, IsAlgebraic E d)
    (hL : ∀ d ∈ H, IsValuationLimit E W d) :
    AlgebraicPointCondition W E t ↔ AlgebraicPointCondition W H t := by
  constructor
  · intro h a ha
    obtain ⟨c, hc, hlt⟩ := h a (isAlgebraic_of_forall hEH hD ha)
    exact ⟨c, hEH hc, hlt⟩
  · intro h a ha
    obtain ⟨c, hc, hlt⟩ := h a (isAlgebraic_of_le hEH ha)
    have htc : t ≠ c := fun htc => transcendental_of_apc h (htc ▸ isAlgebraic_of_mem hc)
    obtain ⟨c', hc'⟩ := T9ApproximationType.exists_valuation_sub_eq (hL c hc) htc
    exact ⟨c', c'.2, hc'.trans_lt hlt⟩

/-- Density over `E` and over a larger field `H` in which `E` is dense are the same. -/
theorem isValuationLimit_iff_of_dense (hEH : E ≤ H) (hL : ∀ d ∈ H, IsValuationLimit E W d) :
    IsValuationLimit E W t ↔ IsValuationLimit H W t :=
  ⟨isValuationLimit_mono hEH, isValuationLimit_trans hL⟩

/-- **Good elements over a dense algebraic extension.** Let `Ω` be algebraically closed and let the value group be archimedean. Let `E ≤ H`, let `H` be algebraic over `E`, and let `E` be dense in `H`. Then `t` is good over `E` if and only if `t` is good over `H`. -/
theorem isGoodOver_iff_of_dense [IsAlgClosed Ω] [MulArchimedean W.ValueGroup] (hEH : E ≤ H)
    (hD : ∀ d ∈ H, IsAlgebraic E d) (hL : ∀ d ∈ H, IsValuationLimit E W d) :
    IsGoodOver W E t ↔ IsGoodOver W H t := by
  rw [isGoodOver_iff, isGoodOver_iff, isValuationLimit_iff_of_dense hEH hL,
    apc_iff_of_dense hEH hD hL]

/-- The condition is not changed by a translation by `e ∈ E`. -/
theorem apc_add_iff {e : Ω} (he : e ∈ E) :
    AlgebraicPointCondition W E (t + e) ↔ AlgebraicPointCondition W E t :=
  ⟨fun h => by simpa using apc_add (neg_mem he) h, apc_add he⟩

/-- Density is not changed by a translation by `e ∈ E`. -/
theorem isValuationLimit_add_iff {e : Ω} (he : e ∈ E) :
    IsValuationLimit E W (t + e) ↔ IsValuationLimit E W t :=
  ⟨fun h => by simpa using h.add (isValuationLimit_of_mem (W := W) (neg_mem he)),
    fun h => h.add (isValuationLimit_of_mem he)⟩

/-- Transcendence is not changed by a translation by `e ∈ E`. -/
theorem transcendental_add_iff {e : Ω} (he : e ∈ E) :
    Transcendental E (t + e) ↔ Transcendental E t :=
  not_congr ⟨fun h => by simpa using h.sub (isAlgebraic_of_mem he),
    fun h => h.add (isAlgebraic_of_mem he)⟩

/-- **Good elements under a translation.** Let `Ω` be algebraically closed and let the value group be archimedean. For `e ∈ E`, `t + e` is good over `E` if and only if `t` is good over `E`. -/
theorem isGoodOver_add_iff [IsAlgClosed Ω] [MulArchimedean W.ValueGroup] {e : Ω} (he : e ∈ E) :
    IsGoodOver W E (t + e) ↔ IsGoodOver W E t := by
  rw [isGoodOver_iff, isGoodOver_iff, isValuationLimit_add_iff he, apc_add_iff he]

end Dense

/-! ### The swap lemma (Lemma 9.61.1) -/

section Swap

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}
  {p : ℕ} [hp : Fact p.Prime] [CharP Ω p] (K₀ : IntermediateField k Ω) {z : Ω}

/-- **Part 1.** `φ(Y + z) = φ(Y) + φ(z)` for `φ(X) = X ^ p - X`. -/
theorem phi_add (Y z : Ω) : (Y + z) ^ p - (Y + z) = (Y ^ p - Y) + (z ^ p - z) := by
  rw [add_pow_char]
  ring

/-- **Part 1.** The flat field `K₀(t₁, t₂)` is `K₀(ζ, t₂)`, with `t₁ = φ(Y)`, `t₂ = Y + z` and `ζ = φ(z)`. -/
theorem genField_genField_pow_sub_eq (Y z : Ω) :
    genField (genField K₀ (z ^ p - z)) (Y + z) = genField (genField K₀ (Y ^ p - Y)) (Y + z) := by
  have h₁ : Y ^ p - Y = (Y + z) ^ p - (Y + z) - (z ^ p - z) := by
    rw [phi_add (p := p) Y z]
    ring
  have h₂ : z ^ p - z = (Y + z) ^ p - (Y + z) - (Y ^ p - Y) := by
    rw [phi_add (p := p) Y z]
    ring
  apply le_antisymm
  · refine genField_le (genField_le ((le_genField K₀ (Y ^ p - Y)).trans
      (le_genField _ (Y + z))) ?_) (mem_genField_self _ (Y + z))
    rw [h₂]
    exact sub_mem (sub_mem (pow_mem (mem_genField_self _ (Y + z)) p)
      (mem_genField_self _ (Y + z)))
      (le_genField (genField K₀ (Y ^ p - Y)) (Y + z) (mem_genField_self K₀ (Y ^ p - Y)))
  · refine genField_le (genField_le ((le_genField K₀ (z ^ p - z)).trans
      (le_genField _ (Y + z))) ?_) (mem_genField_self _ (Y + z))
    rw [h₁]
    exact sub_mem (sub_mem (pow_mem (mem_genField_self _ (Y + z)) p)
      (mem_genField_self _ (Y + z)))
      (le_genField (genField K₀ (z ^ p - z)) (Y + z) (mem_genField_self K₀ (z ^ p - z)))

/-- `K₀(ζ) ≤ K₀(z)`. -/
theorem genField_pow_sub_le (z : Ω) : genField K₀ (z ^ p - z) ≤ genField K₀ z :=
  genField_le (le_genField K₀ z)
    (sub_mem (pow_mem (mem_genField_self K₀ z) p) (mem_genField_self K₀ z))

/-- **Part 1.** The element `z` is a root of `X ^ p - X - ζ`, so it is algebraic over `K₀(ζ)`. -/
theorem isAlgebraic_genField_pow_sub (z : Ω) : IsAlgebraic (genField K₀ (z ^ p - z)) z := by
  refine ⟨X ^ p - (X + C (⟨z ^ p - z, mem_genField_self K₀ _⟩ : genField K₀ (z ^ p - z))),
    (monic_X_pow_sub ?_).ne_zero, ?_⟩
  · rw [degree_X_add_C]
    exact_mod_cast hp.out.one_lt
  · simp only [map_sub, map_add, map_pow, aeval_X, aeval_C]
    change z ^ p - (z + (z ^ p - z)) = 0
    ring

/-- **Part 2.** The field `K₀(z)` is algebraic over `K₀(ζ)`. -/
theorem forall_isAlgebraic_genField_pow_sub (z : Ω) :
    ∀ d ∈ genField K₀ z, IsAlgebraic (genField K₀ (z ^ p - z)) d :=
  forall_isAlgebraic_genField (fun _ hc => isAlgebraic_of_mem (le_genField K₀ _ hc))
    (isAlgebraic_genField_pow_sub K₀ z)

/-- **Part 2.** The fields `K₀(ζ) ≤ K₀(z)` have the same algebraic closure. -/
theorem isAlgebraic_genField_pow_sub_iff {a : Ω} :
    IsAlgebraic (genField K₀ (z ^ p - z)) a ↔ IsAlgebraic (genField K₀ z) a :=
  ⟨isAlgebraic_of_le (genField_pow_sub_le K₀ z),
    isAlgebraic_of_forall (genField_pow_sub_le K₀ z) (forall_isAlgebraic_genField_pow_sub K₀ z)⟩

/-- For each `n` there is `c ∈ K₀(ζ)` with `z - c = z ^ (p ^ n)`. -/
theorem exists_sub_eq_pow (z : Ω) (n : ℕ) :
    ∃ c ∈ genField K₀ (z ^ p - z), z - c = z ^ p ^ n := by
  induction n with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc, hzc⟩ := ih
    refine ⟨c ^ p - (z ^ p - z), sub_mem (pow_mem hc p) (mem_genField_self K₀ _), ?_⟩
    rw [pow_succ, pow_mul, ← hzc, sub_pow_char]
    ring

/-- **Part 2.** Let the value group be archimedean and let `v(z) < 1`. Then `z` is a limit of elements of `K₀(ζ)`: the elements `z - z ^ (p ^ n)` lie in `K₀(ζ)`. -/
theorem isValuationLimit_genField_pow_sub
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (hz : W.valuation z < 1) : IsValuationLimit (genField K₀ (z ^ p - z)) W z := by
  intro y hy
  obtain ⟨n, hn⟩ := harch z y hz hy
  obtain ⟨c, hc, hzc⟩ := exists_sub_eq_pow (p := p) K₀ z n
  refine ⟨⟨c, hc⟩, ?_⟩
  change W.valuation (z - c) < W.valuation y
  rw [hzc, map_pow]
  exact (pow_le_pow_right_of_le_one' hz.le (le_pow_self_of_two_le hp.out.two_le n)).trans_lt hn

/-- **Part 2.** Let the value group be archimedean and let `v(z) < 1`. Then `K₀(ζ)` is dense in `K₀(z)`. -/
theorem forall_isValuationLimit_genField_pow_sub
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (hz : W.valuation z < 1) : ∀ d ∈ genField K₀ z, IsValuationLimit (genField K₀ (z ^ p - z)) W d :=
  forall_isValuationLimit_genField (fun _ hc => isValuationLimit_of_mem (le_genField K₀ _ hc))
    (isValuationLimit_genField_pow_sub K₀ harch hz)

/-- **The swap lemma** (Volume 9, Lemma 9.61.1, part 3). Let `Ω` be algebraically closed, let the value group be archimedean, and let `v(z) < 1`. Then (i) `t₂ = Y + z` is good over `K₀(ζ)` if and only if (ii) `t₂` is good over `K₀(z)`, and (ii) holds if and only if (iii) `Y` is good over `K₀(z)`. -/
theorem swap [IsAlgClosed Ω]
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (hz : W.valuation z < 1) (Y : Ω) :
    (IsGoodOver W (genField K₀ (z ^ p - z)) (Y + z) ↔ IsGoodOver W (genField K₀ z) (Y + z)) ∧
      (IsGoodOver W (genField K₀ z) (Y + z) ↔ IsGoodOver W (genField K₀ z) Y) := by
  haveI := T9ApproximationType.mulArchimedean_of_forall_pow_lt harch
  exact ⟨isGoodOver_iff_of_dense (genField_pow_sub_le K₀ z)
      (forall_isAlgebraic_genField_pow_sub K₀ z) (forall_isValuationLimit_genField_pow_sub K₀ harch hz),
    isGoodOver_add_iff (mem_genField_self K₀ z)⟩

/-- **The swap lemma, the good elements** (Lemma 9.61.1, part 3, (i) if and only if (iii)). -/
theorem swap_iff [IsAlgClosed Ω]
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (hz : W.valuation z < 1) (Y : Ω) :
    IsGoodOver W (genField K₀ (z ^ p - z)) (Y + z) ↔ IsGoodOver W (genField K₀ z) Y :=
  (swap K₀ harch hz Y).1.trans (swap K₀ harch hz Y).2

/-- **The swap lemma, the transcendence.** `t₂ = Y + z` is transcendental over `K₀(ζ)` if and only if `Y` is transcendental over `K₀(z)`. -/
theorem transcendental_swap_iff (Y : Ω) :
    Transcendental (genField K₀ (z ^ p - z)) (Y + z) ↔ Transcendental (genField K₀ z) Y :=
  (not_congr (isAlgebraic_genField_pow_sub_iff K₀)).trans
    (transcendental_add_iff (mem_genField_self K₀ z))

end Swap

/-! ### Theorem 9.61.3 (data with a Hahn tail) -/

section HahnTail

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}
  (K₀ : IntermediateField k Ω)

/-- **Theorem 9.61.3, part 1.** Let `x'` be dense over `K₀`. Then an element is dense over `K₀(b + x')` if and only if it is dense over `K₀(b)`: the two fields have the same closure. -/
theorem isValuationLimit_genField_iff_of_sub {b x' : Ω} (hx' : IsValuationLimit K₀ W x') {d : Ω} :
    IsValuationLimit (genField K₀ (b + x')) W d ↔ IsValuationLimit (genField K₀ b) W d := by
  have hx'b : IsValuationLimit (genField K₀ b) W x' := isValuationLimit_mono (le_genField K₀ b) hx'
  have hx'z : IsValuationLimit (genField K₀ (b + x')) W x' :=
    isValuationLimit_mono (le_genField K₀ (b + x')) hx'
  have h₁ : ∀ e ∈ genField K₀ (b + x'), IsValuationLimit (genField K₀ b) W e :=
    forall_isValuationLimit_genField (fun _ hc => isValuationLimit_of_mem (le_genField K₀ b hc))
      ((isValuationLimit_of_mem (mem_genField_self K₀ b)).add hx'b)
  have h₂ : ∀ e ∈ genField K₀ b, IsValuationLimit (genField K₀ (b + x')) W e := by
    refine forall_isValuationLimit_genField
      (fun _ hc => isValuationLimit_of_mem (le_genField K₀ (b + x') hc)) ?_
    have h := (isValuationLimit_of_mem (W := W) (mem_genField_self K₀ (b + x'))).add
      ((isValuationLimit_of_mem (neg_mem (one_mem _))).mul hx'z)
    rwa [show b + x' + -1 * x' = b by ring] at h
  exact ⟨isValuationLimit_trans h₁, isValuationLimit_trans h₂⟩

/-- **Theorem 9.61.3** (data with a Hahn tail). Let `Ω` be algebraically closed, let the value group be archimedean, let `z = b + x'` with `v(z) < 1`, let `x'` be dense over `K₀`, and let `Y` be dense over `K₀(b)`.
1. `Y` is dense over `K₀(z)` (part 1).
2. The distance of `Y` from the algebraic closure of `K₀(z)` is infinite, that is, `Y ∈ cl(z)` (the bound `τ ≤ 1` of part 2).
3. `Y` is good over `K₀(z)`, and `t₂ = Y + z` is good over `K₀(ζ)` (the good elements of part 3). -/
theorem hahnTail {p : ℕ} [Fact p.Prime] [CharP Ω p] [IsAlgClosed Ω]
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {b x' z Y : Ω} (hzb : z = b + x') (hz : W.valuation z < 1) (hx' : IsValuationLimit K₀ W x')
    (hY : IsValuationLimit (genField K₀ b) W Y) :
    IsValuationLimit (genField K₀ z) W Y ∧ ¬ HasFiniteAlgebraicDistance W (genField K₀ z) Y ∧
      IsGoodOver W (genField K₀ z) Y ∧ IsGoodOver W (genField K₀ (z ^ p - z)) (Y + z) := by
  have h1 : IsValuationLimit (genField K₀ z) W Y := by
    rw [hzb]
    exact (isValuationLimit_genField_iff_of_sub K₀ hx').2 hY
  have h3 : IsGoodOver W (genField K₀ z) Y := Or.inl (not_hasFiniteDistance_iff.2 h1)
  refine ⟨h1, ?_, h3, (swap_iff K₀ harch hz Y).2 h3⟩
  rintro ⟨y, hy, hle⟩
  obtain ⟨c, hc⟩ := h1 y hy
  exact not_lt.2 (hle c (isAlgebraic_of_mem c.2)) hc

end HahnTail

/-! ### Theorem 9.61.10 (the symmetric exchange) -/

section Exchange

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}
  {E K₀ : IntermediateField k Ω}

variable (W k) in
/-- **The isometric transport** (Volume 9, Lemma 9.8.3, part 2, of the handbook, from [EP 3.2.15], in the form used in Theorem 9.61.10). Let `K ≤ N`, and let `a` be nearer to `s` than each element algebraic over `N`. Then for each `e` algebraic over `K(s)` there is `e'` algebraic over `K(a)` with `v(m - e) = v(m - e')` for each `m` algebraic over `N`. The map `e ↦ e'` is an isometric isomorphism from the algebraic closure of `N^ac(s)` onto that of `N^ac(a)`, which fixes `N^ac` and sends `s` to `a`. This is a named hypothesis: its proof needs the conjugacy of the extensions of a valuation to a normal extension, which is not in Mathlib. -/
def IsometricTransport : Prop :=
  ∀ K N : IntermediateField k Ω, K ≤ N → ∀ s a : Ω,
    (∀ m : Ω, IsAlgebraic N m → W.valuation (s - a) < W.valuation (s - m)) →
    ∀ e : Ω, IsAlgebraic (genField K s) e →
      ∃ e' : Ω, IsAlgebraic (genField K a) e' ∧
        ∀ m : Ω, IsAlgebraic N m → W.valuation (m - e) = W.valuation (m - e')

/-- The value `Q(x)` of a polynomial `Q` over `K₀` at `x ∈ E` is in `E`, if `K₀ ≤ E`. -/
theorem aeval_mem (hK : K₀ ≤ E) (Q : K₀[X]) {x : Ω} (hx : x ∈ E) : aeval x Q ∈ E := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hK (Q.coeff i).2) (pow_mem hx i)

/-- If `Q(r)` is algebraic over `E` for a polynomial `Q` over `K₀ ≤ E` of positive degree, then `r` is algebraic over `E`. -/
theorem isAlgebraic_of_isAlgebraic_aeval (hK : K₀ ≤ E) (Q : K₀[X]) (hQ : Q.natDegree ≠ 0) {r : Ω}
    (h : IsAlgebraic E (aeval r Q)) : IsAlgebraic E r := by
  let : Algebra K₀ E := (IntermediateField.inclusion hK).toRingHom.toAlgebra
  have : IsScalarTower K₀ E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hQ0 : Q ≠ 0 := fun h0 => hQ (by rw [h0, natDegree_zero])
  refine IsAlgebraic.of_aeval (Q.map (algebraMap K₀ E)) ?_ ?_ ?_
  · rwa [natDegree_map]
  · refine mem_nonZeroDivisors_of_ne_zero ?_
    rw [leadingCoeff_map]
    exact (_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hQ0)
  · rwa [aeval_map_algebraMap]

/-- **The inverse Moebius map.** Let `α, α', γ, γ' ∈ K₀` with `α γ' - α' γ ≠ 0`, let `Y` be transcendental over `K₀`, and let `Y = (α q + α') / (γ q + γ')`. Then `q ∈ K₀(Y)`. -/
theorem mem_genField_of_mobius {α α' γ γ' : Ω} (hα : α ∈ K₀) (hα' : α' ∈ K₀) (hγ : γ ∈ K₀)
    (hγ' : γ' ∈ K₀) (hdet : α * γ' - α' * γ ≠ 0) {q Y : Ω} (hYt : Transcendental K₀ Y)
    (hY : Y = (α * q + α') / (γ * q + γ')) : q ∈ genField K₀ Y := by
  have hden : γ * q + γ' ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hY
    exact hYt (hY ▸ isAlgebraic_zero)
  have hnum : γ * Y - α ≠ 0 := by
    intro h0
    rcases eq_or_ne γ 0 with hγ0 | hγ0
    · apply hdet
      have hα0 : α = 0 := by rw [hγ0, zero_mul, zero_sub, neg_eq_zero] at h0; exact h0
      rw [hα0, hγ0]
      ring
    · have hYa : Y = γ⁻¹ * α := by
        rw [← sub_eq_zero.1 h0, inv_mul_cancel_left₀ hγ0]
      exact hYt (hYa ▸ isAlgebraic_of_mem (mul_mem (inv_mem hγ) hα))
  have hYmul : Y * (γ * q + γ') = α * q + α' := by
    rw [hY, div_mul_cancel₀ _ hden]
  have hq : q = (α' - γ' * Y) / (γ * Y - α) := by
    rw [eq_div_iff hnum]
    linear_combination hYmul
  have hK := le_genField K₀ Y
  have hYB := mem_genField_self K₀ Y
  rw [hq]
  exact div_mem (sub_mem (hK hα') (mul_mem (hK hγ') hYB)) (sub_mem (mul_mem (hK hγ) hYB) (hK hα))

/-- **Theorem 9.61.10, part 1.** Let `Y = β(Q(b))` with a Moebius transformation `β` over `K₀` and a polynomial `Q` over `K₀` of positive degree, and let `Y` be transcendental over `K₀`. Then `b` is algebraic over `B = K₀(Y)`. -/
theorem isAlgebraic_of_mobius (Q : K₀[X]) (hQ : Q.natDegree ≠ 0) {α α' γ γ' : Ω} (hα : α ∈ K₀)
    (hα' : α' ∈ K₀) (hγ : γ ∈ K₀) (hγ' : γ' ∈ K₀) (hdet : α * γ' - α' * γ ≠ 0) {b Y : Ω}
    (hYt : Transcendental K₀ Y) (hY : Y = (α * aeval b Q + α') / (γ * aeval b Q + γ')) :
    IsAlgebraic (genField K₀ Y) b :=
  isAlgebraic_of_isAlgebraic_aeval (le_genField K₀ Y) Q hQ
    (isAlgebraic_of_mem (mem_genField_of_mobius hα hα' hγ hγ' hdet hYt hY))

/-- Let `K₀ ≤ B` and let `b'` be algebraic over `B`. Then each element algebraic over `K₀(b')` is algebraic over `B`. -/
theorem isAlgebraic_of_isAlgebraic_genField {B : IntermediateField k Ω} (hK : K₀ ≤ B) {b' : Ω}
    (hb : IsAlgebraic B b') {e : Ω} (he : IsAlgebraic (genField K₀ b') e) : IsAlgebraic B e := by
  have h1 : genField K₀ b' ≤ genField B b' :=
    genField_le (hK.trans (le_genField B b')) (mem_genField_self B b')
  exact isAlgebraic_of_forall (le_genField B b')
    (forall_isAlgebraic_genField (fun _ hc => isAlgebraic_of_mem hc) hb) (isAlgebraic_of_le h1 he)

/-- **Theorem 9.61.10, part 2.** Let `z = b + w`, let `b` be algebraic over `B = K₀(Y)`, and assume the isometric transport.
* (W): for each `a` algebraic over `B` there is `c ∈ K₀` with `v(w - c) < v(w - a)`.
* (E): there is `c ∈ K₀` with `v(w - c) < v(b - a)` for each `a` algebraic over `K₀(w)`.
Then for each `e` algebraic over `K₀(z)` there is `c ∈ K₀` with `v(w - c) < v(w - e)`. -/
theorem exists_lt_of_transport (hT : IsometricTransport k W) {b w z Y : Ω} (hz : z = b + w)
    (hb : IsAlgebraic (genField K₀ Y) b)
    (hW : ∀ a : Ω, IsAlgebraic (genField K₀ Y) a →
      ∃ c ∈ K₀, W.valuation (w - c) < W.valuation (w - a))
    (hE : ∃ c ∈ K₀, ∀ a : Ω, IsAlgebraic (genField K₀ w) a →
      W.valuation (w - c) < W.valuation (b - a)) :
    ∀ e : Ω, IsAlgebraic (genField K₀ z) e →
      ∃ c ∈ K₀, W.valuation (w - c) < W.valuation (w - e) := by
  obtain ⟨c₀, hc₀, hE⟩ := hE
  have hwm : IsAlgebraic (genField K₀ w) w := isAlgebraic_of_mem (mem_genField_self K₀ w)
  have hfar : ∀ m : Ω, IsAlgebraic (genField K₀ w) m →
      W.valuation (z - (b + c₀)) < W.valuation (z - m) := by
    intro m hm
    rw [hz, show b + w - (b + c₀) = w - c₀ by ring, show b + w - m = b - (m - w) by ring]
    exact hE _ (hm.sub hwm)
  intro e he
  obtain ⟨e', he', heq⟩ := hT K₀ (genField K₀ w) (le_genField K₀ w) z (b + c₀) hfar e he
  have hbc : IsAlgebraic (genField K₀ Y) (b + c₀) :=
    hb.add (isAlgebraic_of_mem (le_genField K₀ Y hc₀))
  obtain ⟨c, hc, hlt⟩ := hW e' (isAlgebraic_of_isAlgebraic_genField (le_genField K₀ Y) hbc he')
  exact ⟨c, hc, hlt.trans_eq (heq w hwm).symm⟩

/-- The condition with witnesses in `K₀ ≤ E` gives the algebraic point condition over `E`. -/
theorem apc_of_forall (hK : K₀ ≤ E) {t : Ω}
    (h : ∀ e : Ω, IsAlgebraic E e → ∃ c ∈ K₀, W.valuation (t - c) < W.valuation (t - e)) :
    AlgebraicPointCondition W E t := fun e he =>
  let ⟨c, hc, hlt⟩ := h e he
  ⟨c, hK hc, hlt⟩

/-- **Theorem 9.61.10, part 3.** Let `Ω` be algebraically closed, let `K₀ ≤ E`, and let `Q` be an additive polynomial over `K₀` of positive degree. Let each `e` algebraic over `E` have `c ∈ K₀` with `v(w - c) < v(w - e)`. Then each `f` algebraic over `E` has `c ∈ K₀` with `v(Q(w) - Q(c)) < v(Q(w) - f)`. Take a root `ρ₀` of `Q(X) - f` nearest to `w`, and `c ∈ K₀` nearer to `w` than `ρ₀`. Then `Q(w) - Q(c) = Q(w - c)` and `Q(w) - f = Q(w - ρ₀)`, and the factors of the two products over the roots `κ` of `Q` compare. -/
theorem exists_lt_aeval_of_additive [IsAlgClosed Ω] (hK : K₀ ≤ E) (Q : K₀[X])
    (hQ : Q.natDegree ≠ 0) (hadd : ∀ x y : Ω, aeval (x + y) Q = aeval x Q + aeval y Q) {w : Ω}
    (hw : ∀ e : Ω, IsAlgebraic E e → ∃ c ∈ K₀, W.valuation (w - c) < W.valuation (w - e)) :
    ∀ f : Ω, IsAlgebraic E f →
      ∃ c ∈ K₀, W.valuation (aeval w Q - aeval c Q) < W.valuation (aeval w Q - f) := by
  classical
  have hsub : ∀ x y : Ω, aeval (x - y) Q = aeval x Q - aeval y Q := fun x y => by
    rw [eq_sub_iff_add_eq, ← hadd, sub_add_cancel]
  set P : Polynomial Ω := Q.map (algebraMap K₀ Ω) with hP
  have hevP : ∀ x, P.eval x = aeval x Q := fun x => eval_map_algebraMap Q x
  have hQ0 : Q ≠ 0 := fun h0 => hQ (by rw [h0, natDegree_zero])
  have hP0 : P ≠ 0 := Polynomial.map_ne_zero hQ0
  have hPdeg : 0 < P.degree := by
    rw [hP, degree_map]
    exact natDegree_pos_iff_degree_pos.1 (Nat.pos_of_ne_zero hQ)
  have hwt : Transcendental E w := fun hwa => by
    obtain ⟨c, -, hc⟩ := hw w hwa
    rw [sub_self, map_zero] at hc
    exact not_lt_zero hc
  have hroot_alg : ∀ κ ∈ P.roots, IsAlgebraic E κ := by
    intro κ hκ
    have : IsAlgebraic K₀ κ := ⟨Q, hQ0, by rw [← hevP]; exact (mem_roots hP0).1 hκ⟩
    exact isAlgebraic_of_le hK this
  have h0root : (0 : Ω) ∈ P.roots := by
    rw [mem_roots hP0, IsRoot.def, hevP]
    have h := hadd 0 0
    rw [add_zero] at h
    linear_combination -h
  have hroot_add : ∀ κ₁ ∈ P.roots, ∀ κ₂ ∈ P.roots, κ₁ + κ₂ ∈ P.roots := by
    intro κ₁ h₁ κ₂ h₂
    rw [mem_roots hP0, IsRoot.def, hevP] at h₁ h₂ ⊢
    rw [hadd, h₁, h₂, add_zero]
  intro f hf
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root (P - C f) (by rw [degree_sub_C hPdeg]; exact hPdeg.ne')
  rw [IsRoot.def, eval_sub, eval_C, sub_eq_zero, hevP] at hρ
  obtain ⟨κ₀, hκ₀, hmin⟩ := P.roots.toFinset.exists_min_image
    (fun κ => W.valuation (w - (ρ + κ))) ⟨0, Multiset.mem_toFinset.2 h0root⟩
  have hκ₀' := Multiset.mem_toFinset.1 hκ₀
  have hκ0 : aeval κ₀ Q = 0 := by
    rw [← hevP]
    exact (mem_roots hP0).1 hκ₀'
  obtain ⟨ρ₀, hρ₀f, hρ₀min⟩ : ∃ ρ₀ : Ω, aeval ρ₀ Q = f ∧
      ∀ κ ∈ P.roots, W.valuation (w - ρ₀) ≤ W.valuation (w - ρ₀ - κ) := by
    refine ⟨ρ + κ₀, by rw [hadd, hρ, hκ0, add_zero], fun κ hκ => ?_⟩
    have := hmin (κ₀ + κ) (Multiset.mem_toFinset.2 (hroot_add _ hκ₀' _ hκ))
    rw [show w - (ρ + κ₀) - κ = w - (ρ + (κ₀ + κ)) by ring]
    exact this
  have hρ₀alg : IsAlgebraic E ρ₀ :=
    isAlgebraic_of_isAlgebraic_aeval hK Q hQ (by rw [hρ₀f]; exact hf)
  obtain ⟨c, hc, hlt⟩ := hw ρ₀ hρ₀alg
  refine ⟨c, hc, ?_⟩
  rw [← hρ₀f, ← hsub, ← hsub, ← hevP, ← hevP, T5Perturb.eval_eq_prod_roots P (w - c),
    T5Perturb.eval_eq_prod_roots P (w - ρ₀), map_mul, map_mul, map_multiset_prod,
    map_multiset_prod, Multiset.map_map, Multiset.map_map]
  refine mul_lt_mul_of_pos_left (prod_lt_prod_of_mem h0root ?_ ?_ ?_)
    (valuation_pos_of_ne_zero W (leadingCoeff_ne_zero.2 hP0))
  · simp only [Function.comp_apply, sub_zero]
    exact hlt
  · intro κ hκ
    simp only [Function.comp_apply]
    rcases le_or_gt (W.valuation κ) (W.valuation (w - ρ₀)) with hκv | hκv
    · exact (Valuation.map_sub _ _ _).trans
        ((max_le hlt.le hκv).trans (hρ₀min κ hκ))
    · rw [Valuation.map_sub_eq_of_lt_right _ hκv,
        Valuation.map_sub_eq_of_lt_right _ (hlt.trans hκv)]
  · intro κ hκ
    simp only [Function.comp_apply]
    refine valuation_pos_of_ne_zero W fun h0 => hwt ?_
    have hw' : w = ρ₀ + κ := by linear_combination h0
    rw [hw']
    exact hρ₀alg.add (hroot_alg κ hκ)

/-- **Theorem 9.61.10, part 3, the transcendental type.** Under the hypotheses of `exists_lt_aeval_of_additive`, `Q(w)` has the algebraic point condition over `E`. -/
theorem apc_aeval_of_additive [IsAlgClosed Ω] (hK : K₀ ≤ E) (Q : K₀[X]) (hQ : Q.natDegree ≠ 0)
    (hadd : ∀ x y : Ω, aeval (x + y) Q = aeval x Q + aeval y Q) {w : Ω}
    (hw : ∀ e : Ω, IsAlgebraic E e → ∃ c ∈ K₀, W.valuation (w - c) < W.valuation (w - e)) :
    AlgebraicPointCondition W E (aeval w Q) := fun f hf =>
  let ⟨c, hc, hlt⟩ := exists_lt_aeval_of_additive hK Q hQ hadd hw f hf
  ⟨aeval c Q, hK (aeval_mem le_rfl Q hc), hlt⟩

/-- **Theorem 9.61.10, part 4.** Let `z = b + w` and `Y = β(Q(b))`, and let `w` satisfy the conclusion of part 2. Then `Y = β(Q(z) - Q(w))` has the algebraic point condition over `K₀(z)`. -/
theorem apc_of_symmetricExchange [IsAlgClosed Ω] (Q : K₀[X]) (hQ : Q.natDegree ≠ 0)
    (hadd : ∀ x y : Ω, aeval (x + y) Q = aeval x Q + aeval y Q) {α α' γ γ' : Ω} (hα : α ∈ K₀)
    (hα' : α' ∈ K₀) (hγ : γ ∈ K₀) (hγ' : γ' ∈ K₀) (hdet : α * γ' - α' * γ ≠ 0) {b w z Y : Ω}
    (hz : z = b + w) (hY : Y = (α * aeval b Q + α') / (γ * aeval b Q + γ'))
    (hw : ∀ e : Ω, IsAlgebraic (genField K₀ z) e →
      ∃ c ∈ K₀, W.valuation (w - c) < W.valuation (w - e)) :
    AlgebraicPointCondition W (genField K₀ z) Y := by
  have hK := le_genField K₀ z
  have hQw := apc_aeval_of_additive hK Q hQ hadd hw
  have hb : aeval b Q = -1 * aeval w Q + aeval z Q := by
    have h := hadd b w
    rw [← hz] at h
    linear_combination -h
  rw [hY, hb]
  exact apc_mobius (hK hα) (hK hα') (hK hγ) (hK hγ') hdet
    (apc_add (aeval_mem hK Q (mem_genField_self K₀ z))
      (apc_mul (neg_mem (one_mem _)) (neg_ne_zero.2 one_ne_zero) hQw))

/-- **Theorem 9.61.10** (the symmetric exchange, parts 1 to 4). Let `Ω` be algebraically closed, and assume the isometric transport. Let `z = b + w`, let `Y = β(Q(b))` with an additive polynomial `Q` over `K₀` of positive degree and a Moebius transformation `β(X) = (α X + α') / (γ X + γ')` over `K₀`, and let `Y` be transcendental over `K₀`. Assume (W) and (E) as in `exists_lt_of_transport`.
1. `b` is algebraic over `B = K₀(Y)`, and each element algebraic over `K₀(b)` is algebraic over `B`.
2. `w` has transcendental approximation type over `K₀(z)`.
3. `Q(w)` has transcendental approximation type over `K₀(z)`.
4. `Y` has transcendental approximation type over `K₀(z)`. -/
theorem symmetricExchange [IsAlgClosed Ω] (hT : IsometricTransport k W) (Q : K₀[X])
    (hQ : Q.natDegree ≠ 0) (hadd : ∀ x y : Ω, aeval (x + y) Q = aeval x Q + aeval y Q)
    {α α' γ γ' : Ω} (hα : α ∈ K₀) (hα' : α' ∈ K₀) (hγ : γ ∈ K₀) (hγ' : γ' ∈ K₀)
    (hdet : α * γ' - α' * γ ≠ 0) {b w z Y : Ω} (hz : z = b + w)
    (hY : Y = (α * aeval b Q + α') / (γ * aeval b Q + γ')) (hYt : Transcendental K₀ Y)
    (hW : ∀ a : Ω, IsAlgebraic (genField K₀ Y) a →
      ∃ c ∈ K₀, W.valuation (w - c) < W.valuation (w - a))
    (hE : ∃ c ∈ K₀, ∀ a : Ω, IsAlgebraic (genField K₀ w) a →
      W.valuation (w - c) < W.valuation (b - a)) :
    (IsAlgebraic (genField K₀ Y) b ∧
        ∀ e : Ω, IsAlgebraic (genField K₀ b) e → IsAlgebraic (genField K₀ Y) e) ∧
      HasTranscendentalApproximationType W (genField K₀ z) w ∧
      HasTranscendentalApproximationType W (genField K₀ z) (aeval w Q) ∧
      HasTranscendentalApproximationType W (genField K₀ z) Y := by
  have hb := isAlgebraic_of_mobius Q hQ hα hα' hγ hγ' hdet hYt hY
  have hw := exists_lt_of_transport hT hz hb hW hE
  have hK := le_genField K₀ z
  exact ⟨⟨hb, fun e he => isAlgebraic_of_isAlgebraic_genField (le_genField K₀ Y) hb he⟩,
    hasTranscendentalApproximationType_of_apc (apc_of_forall hK hw),
    hasTranscendentalApproximationType_of_apc (apc_aeval_of_additive hK Q hQ hadd hw),
    hasTranscendentalApproximationType_of_apc
      (apc_of_symmetricExchange Q hQ hadd hα hα' hγ hγ' hdet hz hY hw)⟩

/-- **Theorem 9.61.10, part 5.** Under the hypotheses of `symmetricExchange`, let the value group be archimedean and let `v(z) < 1`. Then `(z, Y)` and `(ζ, t₂)` are good pairs: `Y` is transcendental and good over `K₀(z)`, and `t₂ = Y + z` is transcendental and good over `K₀(ζ)`. -/
theorem symmetricExchange_isGoodOver {p : ℕ} [Fact p.Prime] [CharP Ω p] [IsAlgClosed Ω]
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (hT : IsometricTransport k W) (Q : K₀[X])
    (hQ : Q.natDegree ≠ 0) (hadd : ∀ x y : Ω, aeval (x + y) Q = aeval x Q + aeval y Q)
    {α α' γ γ' : Ω} (hα : α ∈ K₀) (hα' : α' ∈ K₀) (hγ : γ ∈ K₀) (hγ' : γ' ∈ K₀)
    (hdet : α * γ' - α' * γ ≠ 0) {b w z Y : Ω} (hz : z = b + w) (hz1 : W.valuation z < 1)
    (hY : Y = (α * aeval b Q + α') / (γ * aeval b Q + γ')) (hYt : Transcendental K₀ Y)
    (hW : ∀ a : Ω, IsAlgebraic (genField K₀ Y) a →
      ∃ c ∈ K₀, W.valuation (w - c) < W.valuation (w - a))
    (hE : ∃ c ∈ K₀, ∀ a : Ω, IsAlgebraic (genField K₀ w) a →
      W.valuation (w - c) < W.valuation (b - a)) :
    (Transcendental (genField K₀ z) Y ∧ IsGoodOver W (genField K₀ z) Y) ∧
      (Transcendental (genField K₀ (z ^ p - z)) (Y + z) ∧
        IsGoodOver W (genField K₀ (z ^ p - z)) (Y + z)) := by
  have hb := isAlgebraic_of_mobius Q hQ hα hα' hγ hγ' hdet hYt hY
  have hw := exists_lt_of_transport hT hz hb hW hE
  have hY' := apc_of_symmetricExchange Q hQ hadd hα hα' hγ hγ' hdet hz hY hw
  have ht := transcendental_of_apc hY'
  have hg : IsGoodOver W (genField K₀ z) Y := Or.inr (hasTranscendentalApproximationType_of_apc hY')
  exact ⟨⟨ht, hg⟩, (transcendental_swap_iff (p := p) K₀ Y).2 ht, (swap_iff K₀ harch hz1 Y).2 hg⟩

/-- `X ^ (p ^ n)` is additive in characteristic `p`. -/
theorem aeval_X_pow_add {p : ℕ} [Fact p.Prime] [CharP Ω p] (n : ℕ) (x y : Ω) :
    aeval (x + y) (X ^ p ^ n : K₀[X]) = aeval x (X ^ p ^ n : K₀[X]) + aeval y (X ^ p ^ n : K₀[X]) := by
  simp only [map_pow, aeval_X]
  rw [add_pow_char_pow]

/-- **Corollary 9.61.12, part 4.** Let `Ω` be algebraically closed, let the value group be archimedean, and assume the isometric transport. Let `z = b + w` with `v(z) < 1`, and let `Y = β(b ^ (p ^ n))` be transcendental over `K₀`, with a Moebius transformation `β` over `K₀`. Assume (W), the condition (b) of Theorem 9.37.12 (each `a` algebraic over `K₀(w)` has `c ∈ K₀` with `v(b - c) < v(b - a)`) and `Λ* < d` (there is `c ∈ K₀` with `v(w - c) < v(b - c')` for each `c' ∈ K₀`). Then `(z, Y)` and `(ζ, t₂)` are good pairs. -/
theorem powExchange_isGoodOver {p : ℕ} [Fact p.Prime] [CharP Ω p] [IsAlgClosed Ω]
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (hT : IsometricTransport k W) (n : ℕ) {α α' γ γ' : Ω} (hα : α ∈ K₀) (hα' : α' ∈ K₀)
    (hγ : γ ∈ K₀) (hγ' : γ' ∈ K₀) (hdet : α * γ' - α' * γ ≠ 0) {b w z Y : Ω} (hz : z = b + w)
    (hz1 : W.valuation z < 1) (hY : Y = (α * b ^ p ^ n + α') / (γ * b ^ p ^ n + γ'))
    (hYt : Transcendental K₀ Y)
    (hW : ∀ a : Ω, IsAlgebraic (genField K₀ Y) a →
      ∃ c ∈ K₀, W.valuation (w - c) < W.valuation (w - a))
    (hb : ∀ a : Ω, IsAlgebraic (genField K₀ w) a →
      ∃ c ∈ K₀, W.valuation (b - c) < W.valuation (b - a))
    (hd : ∃ c ∈ K₀, ∀ c' ∈ K₀, W.valuation (w - c) < W.valuation (b - c')) :
    (Transcendental (genField K₀ z) Y ∧ IsGoodOver W (genField K₀ z) Y) ∧
      (Transcendental (genField K₀ (z ^ p - z)) (Y + z) ∧
        IsGoodOver W (genField K₀ (z ^ p - z)) (Y + z)) := by
  have hE : ∃ c ∈ K₀, ∀ a : Ω, IsAlgebraic (genField K₀ w) a →
      W.valuation (w - c) < W.valuation (b - a) := by
    obtain ⟨c, hc, hlt⟩ := hd
    refine ⟨c, hc, fun a ha => ?_⟩
    obtain ⟨c', hc', hlt'⟩ := hb a ha
    exact (hlt c' hc').trans hlt'
  have hQ : (X ^ p ^ n : K₀[X]).natDegree ≠ 0 := by
    rw [natDegree_X_pow]
    exact pow_ne_zero n (Fact.out : p.Prime).ne_zero
  have hY' : Y = (α * aeval b (X ^ p ^ n : K₀[X]) + α') / (γ * aeval b (X ^ p ^ n : K₀[X]) + γ') := by
    simp only [map_pow, aeval_X]
    exact hY
  exact symmetricExchange_isGoodOver harch hT _ hQ (aeval_X_pow_add (p := p) n) hα hα' hγ hγ' hdet
    hz hz1 hY' hYt hW hE

end Exchange

end T5SwapLemma

end Singularity
