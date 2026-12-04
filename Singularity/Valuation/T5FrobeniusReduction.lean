/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5SecondLevelType
import Singularity.Valuation.T1GradedSum
import Singularity.Valuation.T1HenselExtension

/-!
# The Frobenius reduction, the telescoping and the swap at the second level (Target T5, box H7)

This file is a step to Target T5 of the milestone HR3 (milestone S13, issue #678), box H7 of the plan: the Frobenius reduction, the telescoping and the swap at the second level. The values are in multiplicative notation: a smaller value means that the element is nearer to `0`.

Let `(x, t₁, t₂)` be the data of Part T5-R (`Singularity.IsRationalSecondLevel`). Let `Ω` be an algebraically closed field that is algebraic over `F`, with a valuation ring `W` over `V`. Let `N₁ = h(k(x, t₁))` and `N₂ = h(F)` be the henselizations in `Ω` (`Singularity.T5TameSecondLevel.henselOne` and `Singularity.T5TameSecondLevel.henselTwo`), and let `T` be the image of `t₂` in `Ω`. Let `℘(θ) = θ ^ p - θ`.

The assembly (`Singularity.T5Assembly`) has no separate statement for box H7. Box H7 is a part of `Singularity.T5Assembly.HenselianSkeleton`, the step from the boxes H1 to H8 to the statement T5-HR. This file proves the parts of box H7 that are true in the form of the plan, and it states the remaining part as a named proposition.

## Main results

1. **The swap at the second level** (Volume 9, Lemma 4.5.10, and Part 9, Proposition 9.6.10, part 2, of the handbook). Let `f ∈ N₁[X]` with `M(f) = {1}` at `T`: `f_1(T) ≠ 0`, `w(f_j(T)) ρ ^ (j - 1) < w(f_1(T))` for `2 ≤ j ≤ deg f`, and `w(T - a) ≤ ρ` for some `a ∈ N₁`. Then `N₂ = h(k(x, t₁, f(T)))` (`isHenselizationIn_henselTwo`). So `f(T)` is a generator of `N₂` with the partner `t₁` in the sense of Definition 9.28.26. If `℘(θ') = f(T)` and `θ' - θ ∈ N₂`, then `N₂(θ) = h(k(x, t₁, θ'))` (`isHenselizationIn_sup_of_dominant`). This is T5-HR for the step `N₂(θ)` (`exists_isHenselizationIn_of_dominant`). The forms with `Singularity.IsLinearlyDominant` are `isHenselizationIn_sup_of_isLinearlyDominant` and `exists_isHenselizationIn_of_isLinearlyDominant`.
2. **The generators of `N₂`** (Part 9, Theorem 9.28.27, (a) implies (b)). If `N = h(k(S, u, z))`, `℘(θ') = u` and `θ' - θ ∈ N`, then `N(θ) = h(k(S, θ', z))` (`isHenselizationIn_sup_of_isHenselizationIn`). It is the form of `Singularity.T5DominantCounterexample.sup_adjoin_eq_hen_of_eq_hen` with `Singularity.IsHenselizationIn`.
3. **The Frobenius base** (Volume 9, Section 4.3). For an intermediate field `N` and `q = p ^ e` the field `N^{1/q} = {u : u ^ q ∈ N}` is an intermediate field (`frobeniusBase`). It contains `N`, and it is algebraic over `N`.
4. **The Frobenius reduction and the telescoping over `N^{1/q}`** (Volume 9, Lemma 4.3.9 and Theorem 4.4.4, kernel 10). Let `t` be the limit of a pseudo Cauchy sequence `c` in `N` of transcendental type, and let `f ∈ N[X]` with `deg f < p ^ (e + 1)`. The Taylor coefficients of `f` at the centres `c n` have their iterated `p`-th roots in `N^{1/q}`. So, unless the class of `f` has a constant representative over `N^{1/q}`, there are `n` and `r ∈ N^{1/q}[X]` such that `f - ℘(r)` has `M = {1}` at the value `w(t - c (n + 1))` (`exists_isLinearlyDominant_frobeniusBase`). With `℘(θ) = f(t)`, the swap gives: each henselian field that contains `N^{1/q}` and `θ - r(t)` contains `t` (`mem_of_frobeniusReduction`). At the second level this holds for `N = N₁` and `t = T` if the approximation type of `t₂` over `k(x, t₁)` is transcendental (`mem_of_frobeniusReduction_secondLevel`).
5. **The open part.** `GeneratorStepSecondLevel p` is the statement (b) of Theorem 9.28.27 for each Artin-Schreier defect step over `N₂` at the second level. It gives T5-HR for each such step (`exists_isHenselizationIn_of_generatorStep`). The swap proves its conclusion for each step whose class has a representative `f(T)` with `f ∈ N₁[X]` and `M(f) = {1}` (`exists_generator_of_dominant`).

## What is not proved

* The descent from the Frobenius base `N₁^{1/q}` to `N₁` (Part 9, Question 9.6.18, the obstructions O0 to O4) is not proved. Item 4 gives the swap over `N₁^{1/q}` only. The plan uses box H6 (`Singularity.T5FrobeniusGrading.approximateFrobeniusGrading_holds`) only in this descent (Remark 9.6.15, the obstructions O2 and O3), so this file does not use box H6.
* The form of box H7 in the plan with the fixed pair `(t₁, t₂)` is false. That form needs a representative with `M(f) = {1}` over `N₁` for each defect step, and this is Question 9.6.11. Theorem 9.28.23 and Corollary 9.28.25 of Part 9 give a defect step of neither kind, so the answer to Question 9.6.11 is negative. `Singularity.T5DominantCounterexample.no_rep_second_kind_one` and `Singularity.T5DominantCounterexample.no_rep_second_kind_two` formalize this counterexample in an abstract form. For this reason the open part `GeneratorStepSecondLevel` is the widened question of Definition 9.28.26 in the form (b) of Theorem 9.28.27, with all pairs of generators of `N₂`. It is open.
* `GeneratorStepSecondLevel` is a statement on one Artin-Schreier step over `N₂`. The chains of steps (Corollary 9.28.30) and the purely inseparable part (box H8, Question 9.28.53) are not treated.
* Target T5 is not proved. Box H7 stays open.

## References

* The handbook, Volume 9, Lemma 4.3.9, Theorem 4.4.4 and Lemma 4.5.10.
* The handbook, Part 9, Section 9.6 (Proposition 9.6.10, Question 9.6.11, Remark 9.6.15 and Question 9.6.18) and Section 9.28 (Theorem 9.28.23, Corollary 9.28.25, Definition 9.28.26 and Theorem 9.28.27).
* The plan of Target T5 (issue #678), box H7.
-/

open Finset Polynomial IntermediateField

namespace Singularity

namespace T5FrobeniusReduction

universe u

open T5Assembly T5TameSecondLevel T5SecondLevelType T5HRPolynomial

/-! ### The point form of linear dominance -/

section Dominance

variable {K Ω Γ₀ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ₀]

/-- **From linear dominance to the point form.** Let `g ∈ K[X]` be strictly linearly dominant at `t` with the value `ℓ` (`Singularity.IsLinearlyDominant`: `w(g_j(t)) ℓ ^ j < w(g_1(t)) ℓ` for `j ≥ 2`). Then `g_1(t) ≠ 0` and `w(g_j(t)) ℓ ^ (j - 1) < w(g_1(t))` for `2 ≤ j ≤ deg g`. This is the hypothesis of the swap `Singularity.mem_of_isHenselianIn_of_dominantIndex_one` with `ρ = ℓ`. -/
theorem dominance_of_isLinearlyDominant (w : Valuation Ω Γ₀) {t : Ω} {ℓ : Γ₀} (g : K[X])
    (hdom : IsLinearlyDominant w t ℓ (g.map (algebraMap K Ω))) :
    aeval t (hasseDeriv 1 g) ≠ 0 ∧ ∀ j ∈ Icc 2 g.natDegree,
      w (aeval t (hasseDeriv j g)) * ℓ ^ (j - 1) < w (aeval t (hasseDeriv 1 g)) := by
  have hw : ∀ j, endpointWeight w t ℓ (g.map (algebraMap K Ω)) j =
      w (aeval t (hasseDeriv j g)) * ℓ ^ j := fun j => by
    rw [endpointWeight, hasseDeriv_map, eval_map_algebraMap]
  have hdom' : ∀ j, 2 ≤ j →
      w (aeval t (hasseDeriv j g)) * ℓ ^ (j - 1) < w (aeval t (hasseDeriv 1 g)) := by
    intro j hj
    have h := hdom j hj
    rw [hw, hw, pow_one] at h
    have he : ℓ ^ j = ℓ ^ (j - 1) * ℓ := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ j)]
    rw [he, ← mul_assoc] at h
    exact lt_of_mul_lt_mul_right' h
  refine ⟨fun h0 => ?_, fun j hj => hdom' j (Finset.mem_Icc.1 hj).1⟩
  have h := hdom' 2 le_rfl
  rw [h0, map_zero] at h
  exact not_lt_zero h

end Dominance

/-! ### The swap over an intermediate base -/

section Swap

variable {k Ω Γ₀ : Type*} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
  [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation Ω Γ₀)

omit [IsAlgClosed Ω] in
/-- **A value of a polynomial over a smaller field.** Let `N ⊆ E` be intermediate fields of `Ω/k`, let `f ∈ N[X]` and let `t ∈ E`. Then `f(t) ∈ E`. -/
theorem aeval_mem {N E : IntermediateField k Ω} (hNE : N ≤ E) (f : N[X]) {t : Ω} (ht : t ∈ E) :
    aeval t f ∈ E := by
  have h1 : aeval t f =
      algebraMap E Ω (aeval (⟨t, ht⟩ : E) (f.map (inclusion hNE).toRingHom)) := by
    rw [← aeval_algebraMap_apply]
    exact (T5SettingS.aeval_map_inclusion hNE f t).symm
  rw [h1]
  exact SetLike.coe_mem _

/-- **The swap over an intermediate base** (Volume 9, Lemma 4.5.10, of the handbook). Let `N ⊆ E` be intermediate fields of `Ω/k` with `E` henselian, and let `f ∈ N[X]` with `M(f) = {1}` at `t`: `f_1(t) ≠ 0`, `w(f_j(t)) ρ ^ (j - 1) < w(f_1(t))` for `2 ≤ j ≤ deg f`, and `w(t - a) ≤ ρ` for some `a ∈ N`. If `f(t) ∈ E`, then `t ∈ E`. This is `Singularity.mem_of_isHenselianIn_of_dominantIndex_one` for the base `N`, with `E` read as an intermediate field of `Ω/N`. -/
theorem mem_of_aeval_mem {N E : IntermediateField k Ω} (hNE : N ≤ E) (hE : IsHenselianIn w E)
    (f : N[X]) {t : Ω} (hB : aeval t (hasseDeriv 1 f) ≠ 0) {ρ : Γ₀}
    (hdom : ∀ j ∈ Icc 2 f.natDegree,
      w (aeval t (hasseDeriv j f)) * ρ ^ (j - 1) < w (aeval t (hasseDeriv 1 f)))
    {a : N} (ha : w (t - algebraMap N Ω a) ≤ ρ) (hfE : aeval t f ∈ E) : t ∈ E := by
  have hE' : IsHenselianIn w (extendScalars hNE) := hE
  exact mem_of_isHenselianIn_of_dominantIndex_one w f hB hdom ha hE' hfE

omit [IsAlgClosed Ω] in
/-- **A change of the Artin-Schreier generator.** Let `θ₀ - θ ∈ N`. Then `N(θ₀) = N(θ)`. -/
theorem sup_adjoin_eq_of_sub_mem {N : IntermediateField k Ω} {θ₀ θ : Ω} (h : θ₀ - θ ∈ N) :
    N ⊔ k⟮θ₀⟯ = N ⊔ k⟮θ⟯ := by
  have key : ∀ {a b : Ω}, a - b ∈ N → N ⊔ k⟮a⟯ ≤ N ⊔ k⟮b⟯ := by
    intro a b hab
    refine sup_le le_sup_left (adjoin_simple_le_iff.2 ?_)
    have h2 := add_mem ((le_sup_left : N ≤ N ⊔ k⟮b⟯) hab)
      ((le_sup_right : k⟮b⟯ ≤ N ⊔ k⟮b⟯) (mem_adjoin_simple_self k b))
    rwa [sub_add_cancel] at h2
  refine le_antisymm (key h) (key ?_)
  rw [← neg_sub]
  exact neg_mem h

/-- **A generator of the base gives a generator of the step** (Part 9, Theorem 9.28.27 of the handbook, (a) implies (b)). Let `p ≥ 2`, let `N` be a henselization of `k(S, u, z)`, let `θ' ^ p - θ' = u` and let `θ' - θ ∈ N`. Then `N(θ)` is a henselization of `k(S, θ', z)`. -/
theorem isHenselizationIn_sup_of_isHenselizationIn {p : ℕ} (hp : 2 ≤ p)
    {N : IntermediateField k Ω} {u z θ θ' : Ω} {S : Set Ω}
    (hN : IsHenselizationIn w (adjoin k (insert u (insert z S))) N) (hθ' : θ' ^ p - θ' = u)
    (hsub : θ' - θ ∈ N) :
    IsHenselizationIn w (adjoin k (insert θ' (insert z S))) (N ⊔ k⟮θ⟯) := by
  have huN : u ∈ N := hN.le (subset_adjoin k _ (Set.mem_insert _ _))
  have hzN : z ∈ N := hN.le (subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hSN : ∀ s ∈ S, s ∈ N := fun s hs =>
    hN.le (subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hs)))
  have hsub' : θ - θ' ∈ N := by
    rw [← neg_sub]
    exact neg_mem hsub
  rw [sup_adjoin_eq_of_sub_mem hsub']
  have halg : IsAlgebraic N θ' :=
    isAlgebraic_of_aeval_eq_mem (X ^ p - X : k[X]) (by rw [natDegree_X_pow_sub_X hp]; omega)
      huN (by rw [map_sub, map_pow, aeval_X, hθ'])
  refine ⟨?_, isHenselianIn_sup_adjoin w hN.isHenselianIn halg, fun E hE hAE => ?_⟩
  · rw [adjoin_le_iff]
    rintro s (hs | hs | hs)
    · rw [hs]
      exact (le_sup_right : k⟮θ'⟯ ≤ N ⊔ k⟮θ'⟯) (mem_adjoin_simple_self k θ')
    · rw [hs]
      exact (le_sup_left : N ≤ N ⊔ k⟮θ'⟯) hzN
    · exact (le_sup_left : N ≤ N ⊔ k⟮θ'⟯) (hSN s hs)
  · have hθ'E : θ' ∈ E := hAE (subset_adjoin k _ (Set.mem_insert _ _))
    have hzE : z ∈ E := hAE (subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    have hSE : ∀ s ∈ S, s ∈ E := fun s hs =>
      hAE (subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hs)))
    have huE : u ∈ E := by
      rw [← hθ']
      exact sub_mem (pow_mem hθ'E p) hθ'E
    refine sup_le (hN.le_of_isHenselianIn E hE ?_) (adjoin_simple_le_iff.2 hθ'E)
    rw [adjoin_le_iff]
    rintro s (hs | hs | hs)
    · rw [hs]
      exact huE
    · rw [hs]
      exact hzE
    · exact hSE s hs

end Swap

/-! ### The Frobenius base -/

section FrobeniusBase

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]

/-- **The Frobenius base** `N^{1/q}` with `q = p ^ e` (Volume 9, Section 4.3, of the handbook). It is the set of the `u ∈ Ω` with `u ^ q ∈ N`. In characteristic `p` the map `u ↦ u ^ q` is a ring homomorphism, so this set is an intermediate field of `Ω/k`. -/
def frobeniusBase (N : IntermediateField k Ω) (e : ℕ) : IntermediateField k Ω where
  carrier := {u | u ^ p ^ e ∈ N}
  mul_mem' {a b} ha hb := by
    show (a * b) ^ p ^ e ∈ N
    rw [mul_pow]
    exact mul_mem ha hb
  one_mem' := by
    show (1 : Ω) ^ p ^ e ∈ N
    rw [one_pow]
    exact N.one_mem
  add_mem' {a b} ha hb := by
    show (a + b) ^ p ^ e ∈ N
    rw [add_pow_char_pow]
    exact add_mem ha hb
  zero_mem' := by
    show (0 : Ω) ^ p ^ e ∈ N
    rw [zero_pow (pow_ne_zero e (Fact.out : p.Prime).ne_zero)]
    exact N.zero_mem
  algebraMap_mem' r := by
    show algebraMap k Ω r ^ p ^ e ∈ N
    rw [← map_pow]
    exact N.algebraMap_mem _
  inv_mem' a ha := by
    show a⁻¹ ^ p ^ e ∈ N
    rw [inv_pow]
    exact inv_mem ha

variable {p}

theorem mem_frobeniusBase {N : IntermediateField k Ω} {e : ℕ} {u : Ω} :
    u ∈ frobeniusBase p N e ↔ u ^ p ^ e ∈ N :=
  Iff.rfl

/-- The field `N` is in its Frobenius base `N^{1/q}`. -/
theorem le_frobeniusBase (N : IntermediateField k Ω) (e : ℕ) : N ≤ frobeniusBase p N e :=
  fun _ hu => pow_mem hu _

/-- Each element of the Frobenius base `N^{1/q}` is algebraic over `N`: it is a root of `X ^ q - u ^ q`. -/
theorem isAlgebraic_of_mem_frobeniusBase (N : IntermediateField k Ω) (e : ℕ) :
    ∀ z ∈ frobeniusBase p N e, IsAlgebraic N z := fun z hz =>
  isAlgebraic_of_aeval_eq_mem (X ^ p ^ e : k[X])
    (by rw [natDegree_X_pow]; exact pow_pos (Fact.out : p.Prime).pos e) hz
    (by rw [map_pow, aeval_X])

end FrobeniusBase

/-! ### The Frobenius reduction and the telescoping over the Frobenius base -/

section Reduction

variable {k Ω : Type*} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {W : ValuationSubring Ω}
  {p : ℕ} [Fact p.Prime] [CharP Ω p]

/-- **The Frobenius reduction with the Taylor coefficients in `N`** (Volume 9, Lemma 4.3.9 and kernel 10 of the Lean plan of Target T1, over `K = N^{1/q}`). Let `c` be a pseudo Cauchy sequence in `K = N^{1/q}` of transcendental type with the limit `t`, and let `f ∈ K[X]` with `deg f < p ^ (e + 1)`. Assume that the Taylor coefficients `f_j(c n)` are in `N`. Then their iterated `p`-th roots of the orders that the reduction needs are in `K`. So, if no `f - ℘(r)` with `r ∈ K[X]` is a constant, then there are `n` and `r ∈ K[X]` such that `f - ℘(r)` has `M = {1}` at the value `w(t - c (n + 1))`. -/
theorem exists_isLinearlyDominant_of_mem (N : IntermediateField k Ω) (e : ℕ)
    {c : ℕ → frobeniusBase p N e} {t : Ω} (hT : IsTranscendentalPseudoLimit W c t)
    (f : (frobeniusBase p N e)[X]) (hdeg : f.natDegree < p ^ (e + 1))
    (hval : ∀ n, ∀ j ∈ Icc 1 f.natDegree,
      (((hasseDeriv j f).eval (c n) : frobeniusBase p N e) : Ω) ∈ N)
    (hC : ∀ r : (frobeniusBase p N e)[X], ∀ b : frobeniusBase p N e, f - (r ^ p - r) ≠ C b) :
    ∃ n, ∃ r : (frobeniusBase p N e)[X], IsLinearlyDominant W.valuation t
      (W.valuation (t - algebraMap (frobeniusBase p N e) Ω (c (n + 1))))
      ((f - (r ^ p - r)).map (algebraMap (frobeniusBase p N e) Ω)) := by
  have : CharP (frobeniusBase p N e) p :=
    ((algebraMap (frobeniusBase p N e) Ω).charP_iff_charP p).mpr inferInstance
  have hp := (Fact.out : p.Prime)
  -- A `q`-th root in `K` of each Taylor coefficient at a centre.
  have hroot : ∀ n j, ∃ y : frobeniusBase p N e, j ∈ Icc 1 f.natDegree →
      (y : Ω) ^ p ^ e = (((hasseDeriv j f).eval (c n) : frobeniusBase p N e) : Ω) := by
    intro n j
    obtain ⟨y, hy⟩ :=
      IsAlgClosed.exists_pow_nat_eq (((hasseDeriv j f).eval (c n) : frobeniusBase p N e) : Ω)
      (pow_pos hp.pos e)
    by_cases hj : j ∈ Icc 1 f.natDegree
    · refine ⟨⟨y, ?_⟩, fun _ => hy⟩
      show y ^ p ^ e ∈ N
      rw [hy]
      exact hval n j hj
    · exact ⟨0, fun h => absurd h hj⟩
  choose y hy using hroot
  refine hT.exists_frobeniusReduction_of_seq (p := p) f (fun n j i => y n j ^ p ^ (e - i))
    (fun n j hj => ?_) (fun n j hj i hi => ?_) hC
  · apply Subtype.ext
    show ((y n j ^ p ^ (e - 0) : frobeniusBase p N e) : Ω) = _
    rw [Nat.sub_zero, SubmonoidClass.coe_pow, hy n j hj]
  · have hj0 : j ≠ 0 := by
      have := (Finset.mem_Icc.1 hj).1
      omega
    have hjd : j < p ^ (e + 1) := lt_of_le_of_lt (Finset.mem_Icc.1 hj).2 hdeg
    have hpj : p ^ j.factorization p < p ^ (e + 1) := lt_of_le_of_lt (Nat.ordProj_le p hj0) hjd
    have hfe : j.factorization p < e + 1 := (pow_lt_pow_iff_right₀ hp.one_lt).1 hpj
    show (y n j ^ p ^ (e - (i + 1))) ^ p = y n j ^ p ^ (e - i)
    rw [← pow_mul, ← pow_succ, show e - (i + 1) + 1 = e - i by omega]

/-- **The Frobenius reduction over `N^{1/q}`** (Volume 9, Lemma 4.3.9, the telescoping, with `q = p ^ e`). Let `c` be a pseudo Cauchy sequence in `N` of transcendental type with the limit `t`, and let `f ∈ N[X]` with `deg f < p ^ (e + 1)`. Let `K = N^{1/q}`. If no `f - ℘(r)` with `r ∈ K[X]` is a constant, then there are `n` and `r ∈ K[X]` such that `f - ℘(r)` has `M = {1}` at the value `w(t - c (n + 1))`. The sequence `c` stays of transcendental type in `K`, because `K` is algebraic over `N` (`Singularity.T5SecondLevelType.isTranscendentalPseudoLimit_inclusion`). -/
theorem exists_isLinearlyDominant_frobeniusBase (N : IntermediateField k Ω) (e : ℕ)
    {c : ℕ → N} {t : Ω} (hT : IsTranscendentalPseudoLimit W c t) (f : N[X])
    (hdeg : f.natDegree < p ^ (e + 1))
    (hC : ∀ r : (frobeniusBase p N e)[X], ∀ b : frobeniusBase p N e,
      f.map (inclusion (le_frobeniusBase N e)).toRingHom - (r ^ p - r) ≠ C b) :
    ∃ n, ∃ r : (frobeniusBase p N e)[X], IsLinearlyDominant W.valuation t
      (W.valuation (t - algebraMap N Ω (c (n + 1))))
      ((f.map (inclusion (le_frobeniusBase N e)).toRingHom - (r ^ p - r)).map
        (algebraMap (frobeniusBase p N e) Ω)) := by
  have hle : N ≤ frobeniusBase p N e := le_frobeniusBase N e
  have hT' := isTranscendentalPseudoLimit_inclusion hle (isAlgebraic_of_mem_frobeniusBase N e) hT
  refine exists_isLinearlyDominant_of_mem N e hT' _
    (by rw [natDegree_map]; exact hdeg) (fun n j _ => ?_) hC
  have h1 : (hasseDeriv j (f.map (inclusion hle).toRingHom)).eval
      ((inclusion hle).toRingHom (c n)) =
      (inclusion hle).toRingHom ((hasseDeriv j f).eval (c n)) := by
    rw [hasseDeriv_map, eval_map_apply]
  convert ((hasseDeriv j f).eval (c n)).2 using 1
  exact congrArg Subtype.val h1

/-- **The swap over the Frobenius base** (Volume 9, Lemma 4.3.9 and Lemma 4.5.10, with `q = p ^ e`). Let `c` be a pseudo Cauchy sequence in `N` of transcendental type with the limit `t`, let `f ∈ N[X]` with `deg f < p ^ (e + 1)`, and let `θ ^ p - θ = f(t)`. Let `K = N^{1/q}`. Then one of the two holds:

* the class of `f` has a constant representative over `K`: `f - ℘(r) = b` with `r ∈ K[X]` and `b ∈ K`;
* there is `r ∈ K[X]` such that each henselian intermediate field `E ⊇ K` with `θ - r(t) ∈ E` contains `t`.

In the second case `℘(θ - r(t)) = (f - ℘(r))(t)`, and `f - ℘(r)` has `M = {1}` at a value `w(t - a)` with `a ∈ K`. -/
theorem mem_of_frobeniusReduction (N : IntermediateField k Ω) (e : ℕ) {c : ℕ → N} {t θ : Ω}
    (hT : IsTranscendentalPseudoLimit W c t) (f : N[X]) (hdeg : f.natDegree < p ^ (e + 1))
    (hθ : θ ^ p - θ = aeval t f) :
    (∃ r : (frobeniusBase p N e)[X], ∃ b : frobeniusBase p N e,
        f.map (inclusion (le_frobeniusBase N e)).toRingHom - (r ^ p - r) = C b) ∨
      ∃ r : (frobeniusBase p N e)[X], ∀ E : IntermediateField k Ω, frobeniusBase p N e ≤ E →
        IsHenselianIn W.valuation E → θ - aeval t r ∈ E → t ∈ E := by
  by_cases hC : ∃ r : (frobeniusBase p N e)[X], ∃ b : frobeniusBase p N e,
      f.map (inclusion (le_frobeniusBase N e)).toRingHom - (r ^ p - r) = C b
  · exact Or.inl hC
  push Not at hC
  obtain ⟨n, r, hr⟩ := exists_isLinearlyDominant_frobeniusBase N e hT f hdeg hC
  refine Or.inr ⟨r, fun E hKE hE hθE => ?_⟩
  set g := f.map (inclusion (le_frobeniusBase N e)).toRingHom - (r ^ p - r) with hg_def
  obtain ⟨hB, hdom⟩ := dominance_of_isLinearlyDominant W.valuation g hr
  have hg : (θ - aeval t r) ^ p - (θ - aeval t r) = aeval t g := by
    rw [sub_pow_char, hg_def, map_sub, map_sub, map_pow, T5SettingS.aeval_map_inclusion, ← hθ]
    ring
  refine mem_of_aeval_mem W.valuation hKE hE g hB hdom
    (a := inclusion (le_frobeniusBase N e) (c (n + 1))) le_rfl ?_
  rw [← hg]
  exact sub_mem (pow_mem hθE p) hθE

end Reduction

/-! ### The swap at the second level -/

section SecondLevel

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [IsAlgClosed Ω]
  [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω] {V : ValuationSubring F}
  {W : ValuationSubring Ω} {m : ℕ} {x : Fin m → F} {t₁ t₂ : F}

omit [IsAlgClosed Ω] in
/-- **The field `F` is generated by `x`, `t₁` and `t₂`.** In the data of Part T5-R, an intermediate field of `Ω/k` that contains the images of `x`, `t₁` and `t₂` contains the image of `F`. -/
theorem fieldRange_le (h : IsRationalSecondLevel k V x t₁ t₂) {E : IntermediateField k Ω}
    (h₁ : algebraMap F Ω t₁ ∈ E) (hx : ∀ i, algebraMap F Ω (x i) ∈ E)
    (h₂ : algebraMap F Ω t₂ ∈ E) : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ E := by
  rw [AlgHom.fieldRange_eq_map, ← h.2.2.2.2.2.2, IntermediateField.adjoin_map, adjoin_le_iff]
  rintro _ ⟨z, hz, rfl⟩
  rcases hz with hz | hz | ⟨i, rfl⟩
  · rw [hz]
    exact h₂
  · rw [hz]
    exact h₁
  · exact hx i

/-- **The swap at the second level, the generator form** (Part 9, Proposition 9.6.10, part 2, and Theorem 9.28.27, item 1, of the handbook, for the pair `(t₁, t₂)`). In the data of Part T5-R, let `T` be the image of `t₂`, and let `f ∈ N₁[X]` with `M(f) = {1}` at `T`: `f_1(T) ≠ 0`, `w(f_j(T)) ρ ^ (j - 1) < w(f_1(T))` for `2 ≤ j ≤ deg f`, and `w(T - a) ≤ ρ` for some `a ∈ N₁`. Then `N₂` is the henselization of `k(x, t₁, f(T))`. So `f(T)` is a generator of `N₂` with the partner `t₁` (Definition 9.28.26). The proof is Krasner's argument: a henselian field that contains `k(x, t₁, f(T))` contains `N₁`, so it contains `T` by the swap, and then it contains `F` and `N₂`. -/
theorem isHenselizationIn_henselTwo (h : IsRationalSecondLevel k V x t₁ t₂)
    (f : (henselOne k Ω W x t₁)[X]) (hB : aeval (algebraMap F Ω t₂) (hasseDeriv 1 f) ≠ 0)
    {ρ : W.ValueGroup}
    (hdom : ∀ j ∈ Icc 2 f.natDegree, W.valuation (aeval (algebraMap F Ω t₂) (hasseDeriv j f)) *
      ρ ^ (j - 1) < W.valuation (aeval (algebraMap F Ω t₂) (hasseDeriv 1 f)))
    {a : henselOne k Ω W x t₁}
    (ha : W.valuation (algebraMap F Ω t₂ - algebraMap (henselOne k Ω W x t₁) Ω a) ≤ ρ) :
    IsHenselizationIn W.valuation
      (adjoin k (insert (aeval (algebraMap F Ω t₂) f)
        (insert (algebraMap F Ω t₁) (Set.range (algebraMap F Ω ∘ x)))))
      (henselTwo k F Ω W) := by
  have hN₂ := isHenselizationIn_henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange
  have hN₁ := isHenselizationIn_henselization W.valuation (baseIn k Ω x t₁)
  have hle : henselOne k Ω W x t₁ ≤ henselTwo k F Ω W := henselOne_le_henselTwo
  refine ⟨?_, hN₂.isHenselianIn, fun E hE hAE => ?_⟩
  · rw [adjoin_le_iff]
    rintro z (hz | hz | ⟨i, rfl⟩)
    · rw [hz]
      exact aeval_mem hle f (algebraMap_mem_henselTwo t₂)
    · rw [hz]
      exact algebraMap_mem_henselTwo t₁
    · exact algebraMap_mem_henselTwo (x i)
  · have hfE : aeval (algebraMap F Ω t₂) f ∈ E := hAE (subset_adjoin k _ (Set.mem_insert _ _))
    have h₁E : algebraMap F Ω t₁ ∈ E :=
      hAE (subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    have hxE : ∀ i, algebraMap F Ω (x i) ∈ E := fun i =>
      hAE (subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
    have hN₁E : henselOne k Ω W x t₁ ≤ E := by
      refine hN₁.le_of_isHenselianIn E hE ?_
      rw [baseIn_eq, adjoin_le_iff]
      rintro z (hz | ⟨i, rfl⟩)
      · rw [hz]
        exact h₁E
      · exact hxE i
    have hTE : algebraMap F Ω t₂ ∈ E := mem_of_aeval_mem W.valuation hN₁E hE f hB hdom ha hfE
    exact hN₂.le_of_isHenselianIn E hE (fieldRange_le h h₁E hxE hTE)

/-- **The swap at the second level** (Part 9, Proposition 9.6.10, part 2, of the handbook). In the data of Part T5-R, let `f ∈ N₁[X]` with `M(f) = {1}` at `T` as in `isHenselizationIn_henselTwo`, let `θ' ^ p - θ' = f(T)` with `p ≥ 2`, and let `θ' - θ ∈ N₂`. Then `N₂(θ)` is the henselization of `k(x, t₁, θ')`. -/
theorem isHenselizationIn_sup_of_dominant (h : IsRationalSecondLevel k V x t₁ t₂) {p : ℕ}
    (hp : 2 ≤ p) (f : (henselOne k Ω W x t₁)[X]) {θ θ' : Ω}
    (hθ' : θ' ^ p - θ' = aeval (algebraMap F Ω t₂) f) (hsub : θ' - θ ∈ henselTwo k F Ω W)
    (hB : aeval (algebraMap F Ω t₂) (hasseDeriv 1 f) ≠ 0) {ρ : W.ValueGroup}
    (hdom : ∀ j ∈ Icc 2 f.natDegree, W.valuation (aeval (algebraMap F Ω t₂) (hasseDeriv j f)) *
      ρ ^ (j - 1) < W.valuation (aeval (algebraMap F Ω t₂) (hasseDeriv 1 f)))
    {a : henselOne k Ω W x t₁}
    (ha : W.valuation (algebraMap F Ω t₂ - algebraMap (henselOne k Ω W x t₁) Ω a) ≤ ρ) :
    IsHenselizationIn W.valuation
      (adjoin k (insert θ' (insert (algebraMap F Ω t₁) (Set.range (algebraMap F Ω ∘ x)))))
      (henselTwo k F Ω W ⊔ k⟮θ⟯) :=
  isHenselizationIn_sup_of_isHenselizationIn W.valuation hp
    (isHenselizationIn_henselTwo h f hB hdom ha) hθ' hsub

/-- **T5-HR for a step with a dominant representative.** In the situation of `isHenselizationIn_sup_of_dominant`, let `L = N₂(θ)`. Then there are `t₁', t₂' ∈ L` such that `L` is the henselization of `k(x, t₁', t₂')`: take `t₁' = t₁` and `t₂' = θ'`. This is the conclusion of the statement T5-HR (`Singularity.T5Assembly.HenselianRationalSecondLevel`) for `L`. -/
theorem exists_isHenselizationIn_of_dominant (h : IsRationalSecondLevel k V x t₁ t₂) {p : ℕ}
    (hp : 2 ≤ p) (f : (henselOne k Ω W x t₁)[X]) {θ θ' : Ω}
    (hθ' : θ' ^ p - θ' = aeval (algebraMap F Ω t₂) f) (hsub : θ' - θ ∈ henselTwo k F Ω W)
    (hB : aeval (algebraMap F Ω t₂) (hasseDeriv 1 f) ≠ 0) {ρ : W.ValueGroup}
    (hdom : ∀ j ∈ Icc 2 f.natDegree, W.valuation (aeval (algebraMap F Ω t₂) (hasseDeriv j f)) *
      ρ ^ (j - 1) < W.valuation (aeval (algebraMap F Ω t₂) (hasseDeriv 1 f)))
    {a : henselOne k Ω W x t₁}
    (ha : W.valuation (algebraMap F Ω t₂ - algebraMap (henselOne k Ω W x t₁) Ω a) ≤ ρ) :
    ∃ t₁' ∈ henselTwo k F Ω W ⊔ k⟮θ⟯, ∃ t₂' ∈ henselTwo k F Ω W ⊔ k⟮θ⟯,
      IsHenselizationIn W.valuation
        (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x)))))
        (henselTwo k F Ω W ⊔ k⟮θ⟯) := by
  have hH := isHenselizationIn_sup_of_dominant h hp f hθ' hsub hB hdom ha
  refine ⟨algebraMap F Ω t₁, hH.le (subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))),
    θ', hH.le (subset_adjoin k _ (Set.mem_insert _ _)), hH⟩

/-- **The swap at the second level with linear dominance.** The form of `isHenselizationIn_sup_of_dominant` with `M(f) = {1}` stated as `Singularity.IsLinearlyDominant` at the value `w(T - a)` with `a ∈ N₁`. -/
theorem isHenselizationIn_sup_of_isLinearlyDominant (h : IsRationalSecondLevel k V x t₁ t₂)
    {p : ℕ} (hp : 2 ≤ p) (f : (henselOne k Ω W x t₁)[X]) {θ θ' : Ω}
    (hθ' : θ' ^ p - θ' = aeval (algebraMap F Ω t₂) f) (hsub : θ' - θ ∈ henselTwo k F Ω W)
    {a : henselOne k Ω W x t₁}
    (hdom : IsLinearlyDominant W.valuation (algebraMap F Ω t₂)
      (W.valuation (algebraMap F Ω t₂ - algebraMap (henselOne k Ω W x t₁) Ω a))
      (f.map (algebraMap (henselOne k Ω W x t₁) Ω))) :
    IsHenselizationIn W.valuation
      (adjoin k (insert θ' (insert (algebraMap F Ω t₁) (Set.range (algebraMap F Ω ∘ x)))))
      (henselTwo k F Ω W ⊔ k⟮θ⟯) := by
  obtain ⟨hB, hdom'⟩ := dominance_of_isLinearlyDominant W.valuation f hdom
  exact isHenselizationIn_sup_of_dominant h hp f hθ' hsub hB hdom' le_rfl

/-- **The Frobenius reduction at the second level** (Volume 9, Lemma 4.3.9 and Lemma 4.5.10, over the base `N₁^{1/q}` with `q = p ^ e`). In the data of Part T5-R with `ringKrullDim V = 1`, let the approximation type of `t₂` over `k(x, t₁)` be transcendental. Let `f ∈ N₁[X]` with `deg f < p ^ (e + 1)` and let `θ ^ p - θ = f(T)`. Then either the class of `f` has a constant representative over `K = N₁^{1/q}`, or there is `r ∈ K[X]` such that each henselian intermediate field `E ⊇ K` with `θ - r(T) ∈ E` contains `T`.

This is the swap of box H7 over the Frobenius base. The descent from `K` to `N₁` is Question 9.6.18 of Part 9. It is not proved. -/
theorem mem_of_frobeniusReduction_secondLevel {p : ℕ} [Fact p.Prime] [CharP Ω p]
    [Algebra.IsAlgebraic F Ω] (hW : W.comap (algebraMap F Ω) = V) (hV : ringKrullDim V = 1)
    (h : IsRationalSecondLevel k V x t₁ t₂)
    (hnot : ¬ IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂) (e : ℕ)
    (f : (henselOne k Ω W x t₁)[X]) (hdeg : f.natDegree < p ^ (e + 1)) {θ : Ω}
    (hθ : θ ^ p - θ = aeval (algebraMap F Ω t₂) f) :
    (∃ r : (frobeniusBase p (henselOne k Ω W x t₁) e)[X],
        ∃ b : frobeniusBase p (henselOne k Ω W x t₁) e,
        f.map (inclusion (le_frobeniusBase (henselOne k Ω W x t₁) e)).toRingHom - (r ^ p - r) =
          C b) ∨
      ∃ r : (frobeniusBase p (henselOne k Ω W x t₁) e)[X], ∀ E : IntermediateField k Ω,
        frobeniusBase p (henselOne k Ω W x t₁) e ≤ E → IsHenselianIn W.valuation E →
          θ - aeval (algebraMap F Ω t₂) r ∈ E → algebraMap F Ω t₂ ∈ E := by
  obtain ⟨c, hc⟩ := exists_isTranscendentalPseudoLimit_henselization hW hV h hnot
  exact mem_of_frobeniusReduction _ e hc f hdeg hθ

end SecondLevel

/-! ### The open part of box H7 -/

section Statement

/-- **The generator form of an Artin-Schreier step at the second level** (Part 9, Definition 9.28.26 and Theorem 9.28.27, (b), of the handbook, the widened question for one step). In the data of Part T5-R with `ringKrullDim V = 1` and `λ₁ < ∞`, let the approximation type of `t₂` over `k(x, t₁)` be transcendental. Let `θ ∉ N₂` with `θ ^ p - θ ∈ N₂`, and let `N₂(θ)/N₂` be immediate. Then there are `θ'` with `θ' - θ ∈ N₂` and `z ∈ N₂` such that `N₂(θ)` is the henselization of `k(x, z, θ')`.

This is the open part of box H7. The form of the plan with the fixed pair `(t₁, t₂)` asks for `z = t₁` and for a representative `f(T)` with `f ∈ N₁[X]` and `M(f) = {1}` (Question 9.6.11). That form is false by Theorem 9.28.23 and Corollary 9.28.25 of Part 9. The swap proves this statement for each step with such a representative (`exists_generator_of_dominant`). The Frobenius reduction proves the swap over `N₁^{1/q}` only (`mem_of_frobeniusReduction_secondLevel`), and the descent from `N₁^{1/q}` to `N₁` is Question 9.6.18. Box H6 (`Singularity.T5FrobeniusGrading.approximateFrobeniusGrading_holds`) enters only in this descent.

This is a definition of a proposition, not an axiom. It is open. -/
def GeneratorStepSecondLevel (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        HasFiniteDistance V (adjoin k (Set.range x)) t₁ →
        ¬ IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂ →
          ∀ θ : Ω, θ ^ p - θ ∈ henselTwo k F Ω W → θ ∉ henselTwo k F Ω W →
            IsImmediateOver W (henselTwo k F Ω W) (henselTwo k F Ω W ⊔ k⟮θ⟯) →
              ∃ θ' : Ω, θ' - θ ∈ henselTwo k F Ω W ∧ ∃ z ∈ henselTwo k F Ω W,
                IsHenselizationIn W.valuation
                  (adjoin k (insert θ' (insert z (Set.range (algebraMap F Ω ∘ x)))))
                  (henselTwo k F Ω W ⊔ k⟮θ⟯)

variable {p : ℕ}

/-- **The generator form gives T5-HR for each step.** Assume `GeneratorStepSecondLevel p`. In its situation, the field `L = N₂(θ)` has `t₁', t₂' ∈ L` such that `L` is the henselization of `k(x, t₁', t₂')`. This is the conclusion of the statement T5-HR (`Singularity.T5Assembly.HenselianRationalSecondLevel`) for `L`. -/
theorem exists_isHenselizationIn_of_generatorStep (hG : GeneratorStepSecondLevel.{u} p)
    (hp : p.Prime) {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F]
    [Algebra k F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω]
    [Algebra k Ω] [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω}
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F} {t₁ t₂ : F}
    (h : IsRationalSecondLevel k V x t₁ t₂) (hd : HasFiniteDistance V (adjoin k (Set.range x)) t₁)
    (hnot : ¬ IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂) {θ : Ω}
    (hg : θ ^ p - θ ∈ henselTwo k F Ω W) (hθ : θ ∉ henselTwo k F Ω W)
    (hI : IsImmediateOver W (henselTwo k F Ω W) (henselTwo k F Ω W ⊔ k⟮θ⟯)) :
    ∃ t₁' ∈ henselTwo k F Ω W ⊔ k⟮θ⟯, ∃ t₂' ∈ henselTwo k F Ω W ⊔ k⟮θ⟯,
      IsHenselizationIn W.valuation
        (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x)))))
        (henselTwo k F Ω W ⊔ k⟮θ⟯) := by
  obtain ⟨θ', -, z, -, hH⟩ := hG hp k F Ω V W hW hk hV m x t₁ t₂ h hd hnot θ hg hθ hI
  exact ⟨z, hH.le (subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))), θ',
    hH.le (subset_adjoin k _ (Set.mem_insert _ _)), hH⟩

/-- **The generator form for a step with a dominant representative** (Part 9, Theorem 9.28.27, item 1, for the pair `(t₁, t₂)`). In the data of Part T5-R, let the class of `θ ^ p - θ` over `N₂` contain `f(T)` with `f ∈ N₁[X]` and `M(f) = {1}` at `T`: there is `θ'` with `θ' - θ ∈ N₂` and `θ' ^ p - θ' = f(T)`. Then the conclusion of `GeneratorStepSecondLevel` holds for `θ`, with `z = t₁`. -/
theorem exists_generator_of_dominant {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω]
    [IsAlgClosed Ω] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω] {V : ValuationSubring F}
    {W : ValuationSubring Ω} {m : ℕ} {x : Fin m → F} {t₁ t₂ : F}
    (h : IsRationalSecondLevel k V x t₁ t₂) (hp : 2 ≤ p) (f : (henselOne k Ω W x t₁)[X])
    {θ θ' : Ω} (hθ' : θ' ^ p - θ' = aeval (algebraMap F Ω t₂) f)
    (hsub : θ' - θ ∈ henselTwo k F Ω W) {a : henselOne k Ω W x t₁}
    (hdom : IsLinearlyDominant W.valuation (algebraMap F Ω t₂)
      (W.valuation (algebraMap F Ω t₂ - algebraMap (henselOne k Ω W x t₁) Ω a))
      (f.map (algebraMap (henselOne k Ω W x t₁) Ω))) :
    ∃ θ' : Ω, θ' - θ ∈ henselTwo k F Ω W ∧ ∃ z ∈ henselTwo k F Ω W,
      IsHenselizationIn W.valuation
        (adjoin k (insert θ' (insert z (Set.range (algebraMap F Ω ∘ x)))))
        (henselTwo k F Ω W ⊔ k⟮θ⟯) :=
  ⟨θ', hsub, algebraMap F Ω t₁, algebraMap_mem_henselTwo t₁,
    isHenselizationIn_sup_of_isLinearlyDominant h hp f hθ' hsub hdom⟩

end Statement

end T5FrobeniusReduction

end Singularity
