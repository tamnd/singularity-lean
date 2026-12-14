/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Finite.Basic
import Singularity.Valuation.GradedPBasis
import Singularity.Valuation.KaplanskyAlgebraic
import Singularity.Valuation.T1HahnBase

/-!
# The approximation type H2 for the base field of Target T1

This file is part of the Lean proof of Target T1 (milestone S10). Level 4 of the Lean plan has two hypotheses on the base field `K = B^h` of `B = k(x)`. The first one (H1, `Singularity.HahnBaseEmbedding`) is proved in `Singularity.Valuation.T1HahnBase`. This file is about the second one (H2): the transcendental approximation type `Singularity.IsTranscendentalApproximationType`. It proves three parts of the elementary route to H2.

## Main results

* `Singularity.isTranscendentalApproximationType_of_bestApprox`: best approximations give H2. Let `(L, w)` be an immediate extension of `(K, v)` and let `θ ∈ L` be outside `K`. Let `Ω` be an algebraically closed field over `K` with a valuation `u` whose restriction to `K` is equivalent to `v`. If each element of `Ω` that is algebraic over `K` has a best approximation in `K`, then `θ` has a transcendental approximation type.
* `Singularity.isTranscendentalApproximationType_t1Base`: H2 for `K = t1Base k ε`, under the named hypothesis `Singularity.T1AlgebraicBestApproximation k ε` for `Ω = HahnClosure Γ' k`.
* `Singularity.t1AlgebraicBestApproximation_of_algebraicallyMaximal`: the hypothesis `Singularity.T1AlgebraicBestApproximation k ε` follows from the algebraic maximality of `K` in `Ω` (`Singularity.T1AlgebraicallyMaximal k ε`), by the theorem of Kaplansky in `Singularity.Valuation.KaplanskyAlgebraic`. So `Singularity.isTranscendentalApproximationType_t1Base_of_algebraicallyMaximal` gives H2 from algebraic maximality.
* `Singularity.t1_artinSchreier_mem_range`: `K = t1Base k ε` has no immediate Artin-Schreier extension. If `(L, w)` is an immediate extension and `ϑ ^ p - ϑ ∈ K`, then `ϑ ∈ K`.
* `Singularity.GradedPBasis.mem_range_of_pow_eq`: a field with a graded `p`-basis has no immediate purely inseparable extension. If `(L, w)` is an immediate extension and `y ^ p ∈ K`, then `y ∈ K`.

## The proofs

Best approximations. Let `d(a) = w(θ - a)`. For a root `α` with the best approximation `b`, take `a₀` with `d(a₀) < d(b)`. On the ball `d(a) ≤ d(a₀)` the value `v(a - b) = d(b)` does not change. Write `α - a = (α - b) - (a - b)`. If `u(α - b) ≠ u(a - b)`, the value `u(α - a)` is the larger one. If they are equal, then `u(α - a) ≤ u(α - b) ≤ u(α - a)`. So `u(α - a)` is constant on the ball. A polynomial splits over `Ω`, and the smallest of the balls of its roots works for all of them.

Artin-Schreier. Write `℘(y) = y ^ p - y`. Each `a ∈ K` is `℘(c) + a'` with `v(a') ≤ 1` or with `v(a')` not a `p`-th power of a value (`Singularity.t1_exists_artinSchreier_normalForm`). The proof is an induction on the weight of the finite negative support of the Hahn series of `a`. If the order `g` of `a` is `p t`, the step subtracts `℘(e' x ^ t)` with `e' ^ p` the leading coefficient. This removes the exponent `g` and adds at most the exponent `t`, which has a smaller weight. If `v(a') ≤ 1`, the Hensel lemma gives a root of `X ^ p - X - a'` in `K` (`Singularity.t1_exists_artinSchreier_root`), and two roots differ by an element of `𝔽_p`. If `v(a')` is not a `p`-th power, then in an immediate extension `w(ϑ - c) ^ p = v(a')` is a `p`-th power of a value, which is false.

## What is not proved

* `Singularity.T1AlgebraicBestApproximation k ε` is a hypothesis. It follows from the algebraic maximality of `K` (`Singularity.T1AlgebraicallyMaximal k ε`) by Kaplansky's theorem on pseudo Cauchy nets of algebraic type, which is proved in `Singularity.Valuation.KaplanskyAlgebraic`. The algebraic maximality is a hypothesis. It reduces to the two results above, over `K` and over its tame extensions `k(x ^ (1/n))^h`. This needs the uniqueness of the extension of a henselian valuation, the trace lemma for immediate extensions of degree prime to `p`, and the structure of tame extensions. None of these is in Lean here.
* The graded `p`-basis of `t1Base k ε` is a hypothesis of `Singularity.GradedPBasis.mem_range_of_pow_eq`.
* Target T1 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942).
* The handbook, Volume 5, Sections 4.7 and 4.9, and Volume 9, Chapter 4.
-/

open Polynomial

namespace Singularity

section BestApproximation

variable {K L Ω Γ₀ Γ₁ : Type*} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]

omit [Field K] [Algebra K Ω] in
/-- **Distances from a best approximation.** Let `u x ≤ u (x - y)`, `u x ≤ u (x - y')` and `u y = u y'`. Then `u (x - y) = u (x - y')`. -/
theorem valuation_sub_eq_of_le_of_eq (u : Valuation Ω Γ₁) {x y y' : Ω} (hy : u y = u y')
    (h : u x ≤ u (x - y)) (h' : u x ≤ u (x - y')) : u (x - y) = u (x - y') := by
  rcases lt_trichotomy (u x) (u y) with hlt | heq | hgt
  · rw [Valuation.map_sub_eq_of_lt_right _ hlt, Valuation.map_sub_eq_of_lt_right _ (hlt.trans_eq hy),
      hy]
  · have h1 : u (x - y) = u x :=
      le_antisymm ((Valuation.map_sub _ _ _).trans (by rw [← heq, max_self])) h
    have h2 : u (x - y') = u x :=
      le_antisymm ((Valuation.map_sub _ _ _).trans (by rw [← hy, ← heq, max_self])) h'
    rw [h1, h2]
  · rw [Valuation.map_sub_eq_of_lt_left _ hgt, Valuation.map_sub_eq_of_lt_left _ (hy.symm.trans_lt hgt)]

omit [Field Ω] [Algebra K Ω] in
/-- In an immediate extension, if `a` is nearer to `θ` than `b`, then `v (a - b) = w (θ - b)`. -/
theorem ImmediateOver.valuation_sub_eq_of_lt {v : Valuation K Γ₀} {w : Valuation L Γ₀}
    (hL : ImmediateOver v w) {θ : L} {a b : K}
    (h : w (θ - algebraMap K L a) < w (θ - algebraMap K L b)) :
    v (a - b) = w (θ - algebraMap K L b) := by
  rw [← hL.valuation_algebraMap, map_sub,
    show algebraMap K L a - algebraMap K L b = (θ - algebraMap K L b) - (θ - algebraMap K L a) by ring]
  exact Valuation.map_sub_eq_of_lt_left _ h

/-- **The distance to a root is constant on a ball.** Let `(L, w)` be an immediate extension of `(K, v)`, let `θ ∈ L` be outside `K`, and let `α ∈ Ω` have the best approximation `b ∈ K` for a valuation `u` of `Ω` whose restriction to `K` is equivalent to `v`. Then `u (a - α)` is the same for all `a` in some ball `w (θ - a) ≤ w (θ - a₀)`. -/
theorem exists_ball_valuation_sub_eq {v : Valuation K Γ₀} {w : Valuation L Γ₀}
    (u : Valuation Ω Γ₁) (hv : v.IsEquiv (u.comap (algebraMap K Ω))) (hL : ImmediateOver v w)
    {θ : L} (hθ : ∀ a : K, θ ≠ algebraMap K L a) {α : Ω} {b : K}
    (hb : ∀ a : K, u (α - algebraMap K Ω b) ≤ u (α - algebraMap K Ω a)) :
    ∃ a₀ : K, ∀ a a' : K, w (θ - algebraMap K L a) ≤ w (θ - algebraMap K L a₀) →
      w (θ - algebraMap K L a') ≤ w (θ - algebraMap K L a₀) →
        u (algebraMap K Ω a - α) = u (algebraMap K Ω a' - α) := by
  obtain ⟨a₀, h₀⟩ := hL.exists_valuation_sub_lt_of_forall_ne hθ b
  refine ⟨a₀, fun a a' ha ha' => ?_⟩
  have hab : v (a - b) = v (a' - b) := by
    rw [hL.valuation_sub_eq_of_lt (ha.trans_lt h₀), hL.valuation_sub_eq_of_lt (ha'.trans_lt h₀)]
  have hu : u (algebraMap K Ω a - algebraMap K Ω b) = u (algebraMap K Ω a' - algebraMap K Ω b) := by
    have h := (Valuation.IsEquiv.eq_iff hv).1 hab
    simpa only [Valuation.comap_apply, map_sub] using h
  have e : ∀ c : K, α - algebraMap K Ω c =
      (α - algebraMap K Ω b) - (algebraMap K Ω c - algebraMap K Ω b) := fun c => by ring
  rw [Valuation.map_sub_swap u _ α, Valuation.map_sub_swap u _ α, e a, e a']
  exact valuation_sub_eq_of_le_of_eq u hu (by rw [← e a]; exact hb a) (by rw [← e a']; exact hb a')

/-- **Best approximations give H2.** Let `(L, w)` be an immediate extension of `(K, v)` and let `θ ∈ L` be outside `K`. Let `Ω` be an algebraically closed field over `K` with a valuation `u` whose restriction to `K` is equivalent to `v`. Let each element of `Ω` that is algebraic over `K` have a best approximation in `K`. Then `θ` has a transcendental approximation type over `K`. -/
theorem isTranscendentalApproximationType_of_bestApprox [IsAlgClosed Ω]
    {v : Valuation K Γ₀} {w : Valuation L Γ₀} (u : Valuation Ω Γ₁)
    (hv : v.IsEquiv (u.comap (algebraMap K Ω))) (hL : ImmediateOver v w) {θ : L}
    (hθ : ∀ a : K, θ ≠ algebraMap K L a)
    (hbest : ∀ α : Ω, IsAlgebraic K α →
      ∃ b : K, ∀ a : K, u (α - algebraMap K Ω b) ≤ u (α - algebraMap K Ω a)) :
    IsTranscendentalApproximationType v w θ := by
  intro P
  by_cases hP : P = 0
  · exact ⟨0, fun a a' _ _ => by simp [hP]⟩
  have hprod : ∀ s : Multiset Ω, (∀ α ∈ s, IsAlgebraic K α) → ∃ a₀ : K, ∀ a a' : K,
      w (θ - algebraMap K L a) ≤ w (θ - algebraMap K L a₀) →
      w (θ - algebraMap K L a') ≤ w (θ - algebraMap K L a₀) →
        (s.map fun α => u (algebraMap K Ω a - α)).prod =
          (s.map fun α => u (algebraMap K Ω a' - α)).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => exact fun _ => ⟨0, fun _ _ _ _ => by simp⟩
    | cons α s ih =>
      intro hs
      obtain ⟨b, hb⟩ := hbest α (hs α (Multiset.mem_cons_self α s))
      obtain ⟨a₁, h₁⟩ := exists_ball_valuation_sub_eq u hv hL hθ hb
      obtain ⟨a₂, h₂⟩ := ih fun β hβ => hs β (Multiset.mem_cons_of_mem hβ)
      have key : ∀ a₀ : K, w (θ - algebraMap K L a₀) ≤ w (θ - algebraMap K L a₁) →
          w (θ - algebraMap K L a₀) ≤ w (θ - algebraMap K L a₂) → ∀ a a' : K,
          w (θ - algebraMap K L a) ≤ w (θ - algebraMap K L a₀) →
          w (θ - algebraMap K L a') ≤ w (θ - algebraMap K L a₀) →
            ((α ::ₘ s).map fun α => u (algebraMap K Ω a - α)).prod =
              ((α ::ₘ s).map fun α => u (algebraMap K Ω a' - α)).prod := by
        intro a₀ h01 h02 a a' ha ha'
        simp only [Multiset.map_cons, Multiset.prod_cons]
        rw [h₁ a a' (ha.trans h01) (ha'.trans h01), h₂ a a' (ha.trans h02) (ha'.trans h02)]
      rcases le_total (w (θ - algebraMap K L a₁)) (w (θ - algebraMap K L a₂)) with h | h
      · exact ⟨a₁, key a₁ le_rfl h⟩
      · exact ⟨a₂, key a₂ h le_rfl⟩
  have hval : ∀ a : K, u (algebraMap K Ω (P.eval a)) =
      u (P.map (algebraMap K Ω)).leadingCoeff *
        ((P.map (algebraMap K Ω)).roots.map fun α => u (algebraMap K Ω a - α)).prod := by
    intro a
    rw [← eval₂_hom, ← eval_map,
      (IsAlgClosed.splits (P.map (algebraMap K Ω))).eval_eq_prod_roots, map_mul,
      map_multiset_prod, Multiset.map_map]
    rfl
  have halg : ∀ α ∈ (P.map (algebraMap K Ω)).roots, IsAlgebraic K α := fun α hα =>
    ⟨P, hP, by
      rw [mem_roots_map_of_injective (algebraMap K Ω).injective hP] at hα
      rwa [aeval_def]⟩
  obtain ⟨a₀, h₀⟩ := hprod _ halg
  refine ⟨a₀, fun a a' ha ha' => (Valuation.IsEquiv.eq_iff hv).2 ?_⟩
  rw [Valuation.comap_apply, Valuation.comap_apply, hval, hval, h₀ a a' ha ha']

end BestApproximation

section PBasis

variable {K L Γ₀ ι : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ₀]
  [Fintype ι] {v : Valuation K Γ₀} {w : Valuation L Γ₀} {p : ℕ} [Fact p.Prime] {x : ι → K}

/-- **No immediate purely inseparable extension.** Let `K` have a graded `p`-basis, let `(L, w)` be an immediate extension of characteristic `p`, and let `y ^ p ∈ K`. Then `y ∈ K`. -/
theorem GradedPBasis.mem_range_of_pow_eq [CharP L p] (hB : GradedPBasis v p x)
    (hL : ImmediateOver v w) {y : L} {c : K} (hc : y ^ p = algebraMap K L c) :
    ∃ a : K, algebraMap K L a = y := by
  obtain ⟨a, ha⟩ := hB.exists_valuation_sub_pow_le hL y c
  rw [hc, sub_self, map_zero] at ha
  have h0 : w (y - algebraMap K L a) = 0 :=
    (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero).1 (le_antisymm ha zero_le)
  exact ⟨a, (sub_eq_zero.1 ((Valuation.zero_iff _).1 h0)).symm⟩

end PBasis

section Character

variable {Γ' Γ₀ : Type*} [AddCommGroup Γ'] [LinearOrder Γ'] [LinearOrderedCommGroupWithZero Γ₀]

/-- A character that reverses the order is injective. -/
theorem addChar_injective_of_le_iff (χ : AddChar Γ' Γ₀) (hχ : ∀ g g' : Γ', g ≤ g' ↔ χ g' ≤ χ g) :
    Function.Injective χ := fun g g' h =>
  le_antisymm ((hχ g g').2 h.ge) ((hχ g' g).2 h.le)

end Character

section T1

variable {σ k Γ' Γ₀ : Type*} [Field k] [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ']
  [LinearOrderedCommGroupWithZero Γ₀] [Fintype σ] [DecidableEq σ] [Archimedean Γ']

variable (k) in
/-- **Best approximations of algebraic elements for `K = B^h`.** Each element `α` of the algebraic closure `Ω` of `LF` that is algebraic over `K = t1Base k ε` has a best approximation `b ∈ K` for the valuation of `W`. This is the named hypothesis that gives H2 (`Singularity.isTranscendentalApproximationType_t1Base`). It holds if `K` is algebraically maximal, by Kaplansky's theorem on pseudo Cauchy nets of algebraic type. -/
def T1AlgebraicBestApproximation (ε : (σ → ℤ) ≃+ Γ') : Prop :=
  ∀ α : HahnClosure Γ' k, IsAlgebraic (t1Base k ε) α → ∃ b : t1Base k ε, ∀ a : t1Base k ε,
    (hahnClosureValuationSubring Γ' k).valuation (α - algebraMap (t1Base k ε) (HahnClosure Γ' k) b) ≤
      (hahnClosureValuationSubring Γ' k).valuation (α - algebraMap (t1Base k ε) (HahnClosure Γ' k) a)

variable (ε : (σ → ℤ) ≃+ Γ') (χ : AddChar Γ' Γ₀) (hχ : ∀ g g' : Γ', g ≤ g' ↔ χ g' ≤ χ g)

omit [Fintype σ] in
/-- The valuation of `K = B^h` is equivalent to the restriction of the valuation of `W`. -/
theorem t1Valuation_isEquiv :
    (t1Valuation k ε χ hχ).IsEquiv ((hahnClosureValuationSubring Γ' k).valuation.comap
      (algebraMap (t1Base k ε) (HahnClosure Γ' k))) := by
  rw [Valuation.isEquiv_iff_valuationSubring, valuationSubring_t1Valuation]
  ext y
  rw [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff, Valuation.comap_apply,
    ValuationSubring.valuation_le_one_iff]
  rfl

omit [Fintype σ] in
/-- **H2 for `K = B^h` from best approximations.** Let `(L, w)` be an immediate extension of `K = t1Base k ε` and let `θ ∈ L` be outside `K`. Under the hypothesis `Singularity.T1AlgebraicBestApproximation k ε`, the element `θ` has a transcendental approximation type over `K`. -/
theorem isTranscendentalApproximationType_t1Base (hBA : T1AlgebraicBestApproximation k ε)
    {L : Type*} [Field L] [Algebra (t1Base k ε) L] {w : Valuation L Γ₀}
    (hL : ImmediateOver (t1Valuation k ε χ hχ) w) {θ : L}
    (hθ : ∀ a : t1Base k ε, θ ≠ algebraMap (t1Base k ε) L a) :
    IsTranscendentalApproximationType (t1Valuation k ε χ hχ) w θ :=
  isTranscendentalApproximationType_of_bestApprox _ (t1Valuation_isEquiv ε χ hχ) hL hθ hBA

variable (k) in
/-- **Algebraic maximality of `K = B^h`.** Each intermediate field of `Ω | K` that is algebraic and immediate over `K = t1Base k ε` for the valuation of `W` is `K`. Here `Ω = HahnClosure Γ' k`. This is the named hypothesis that gives `Singularity.T1AlgebraicBestApproximation k ε` by the theorem of Kaplansky (`Singularity.t1AlgebraicBestApproximation_of_algebraicallyMaximal`). -/
def T1AlgebraicallyMaximal (ε : (σ → ℤ) ≃+ Γ') : Prop :=
  IsAlgebraicallyMaximalIn (t1Base k ε) (hahnClosureValuationSubring Γ' k).valuation

omit [Fintype σ] in
/-- **Best approximations from algebraic maximality** (D2). If `K = t1Base k ε` is algebraically maximal in `Ω = HahnClosure Γ' k`, then each element of `Ω` that is algebraic over `K` has a best approximation in `K`. -/
theorem t1AlgebraicBestApproximation_of_algebraicallyMaximal (hAM : T1AlgebraicallyMaximal k ε) :
    T1AlgebraicBestApproximation k ε := fun _ hα =>
  exists_bestApprox_of_isAlgebraicallyMaximalIn _ hAM hα

omit [Fintype σ] in
/-- **H2 for `K = B^h` from algebraic maximality.** Let `(L, w)` be an immediate extension of `K = t1Base k ε` and let `θ ∈ L` be outside `K`. If `K` is algebraically maximal in `Ω = HahnClosure Γ' k`, then `θ` has a transcendental approximation type over `K`. -/
theorem isTranscendentalApproximationType_t1Base_of_algebraicallyMaximal
    (hAM : T1AlgebraicallyMaximal k ε) {L : Type*} [Field L] [Algebra (t1Base k ε) L]
    {w : Valuation L Γ₀} (hL : ImmediateOver (t1Valuation k ε χ hχ) w) {θ : L}
    (hθ : ∀ a : t1Base k ε, θ ≠ algebraMap (t1Base k ε) L a) :
    IsTranscendentalApproximationType (t1Valuation k ε χ hχ) w θ :=
  isTranscendentalApproximationType_t1Base ε χ hχ
    (t1AlgebraicBestApproximation_of_algebraicallyMaximal ε hAM) hL hθ

omit [Fintype σ] in
/-- The value of a nonzero element of `K` is `χ` of the order of its Hahn series. -/
theorem t1Valuation_eq_order {y : t1Base k ε} (hy : y ≠ 0) :
    t1Valuation k ε χ hχ y = χ (hahnHenselizationEmbedding (rationalHahnLF k ε) y).order := by
  show charValue χ (hahnHenselizationEmbedding (rationalHahnLF k ε) y) = _
  exact charValue_of_ne χ
    ((map_ne_zero_iff _ (hahnHenselizationEmbedding (rationalHahnLF k ε)).injective).2 hy)

omit [Fintype σ] in
/-- The constant `c` of `K` has the Hahn series `c t ^ 0`. -/
theorem hahnHenselizationEmbedding_t1Coeff (c : k) :
    hahnHenselizationEmbedding (rationalHahnLF k ε) (t1Coeff k ε c) = HahnSeries.single 0 c := by
  rw [← HahnSeries.C_apply]
  exact (hahnHenselizationEmbedding_t1Of ε _).trans (rationalHahn_C _ _ c)

variable {p : ℕ} [hp : Fact p.Prime] [CharP k p] [IsAlgClosed k]

include hp in
/-- **The Artin-Schreier normal form.** Each `a ∈ K = t1Base k ε` is `c ^ p - c + a'` with `c, a' ∈ K`, where either `v(a') ≤ 1`, or `v(a')` is not the `p`-th power of a value. The proof is an induction on the weight of the finite negative support of the Hahn series of `a`. -/
theorem t1_exists_artinSchreier_normalForm (a : t1Base k ε) :
    ∃ c a' : t1Base k ε, a = c ^ p - c + a' ∧
      (t1Valuation k ε χ hχ a' ≤ 1 ∨
        ∀ b : t1Base k ε, t1Valuation k ε χ hχ a' ≠ t1Valuation k ε χ hχ b ^ p) := by
  classical
  have := charP_t1Base (k := k) ε p
  have hfin : ∀ y : t1Base k ε,
      {s : Γ' | s < 0 ∧ (hahnHenselizationEmbedding (rationalHahnLF k ε) y).coeff s ≠ 0}.Finite :=
    fun y => (hahnLocallyFinite_hahnHenselizationEmbedding _ y 0).subset fun s hs =>
      ⟨hs.2, Set.mem_Iic.2 hs.1.le⟩
  let N : Γ' → ℕ := fun s => ∑ i, ((ε.symm s) i).natAbs
  let μ : t1Base k ε → ℕ := fun y => ∑ s ∈ (hfin y).toFinset, N s
  have hNpos : ∀ s : Γ', s ≠ 0 → 0 < N s := by
    intro s hs
    have hs' : ε.symm s ≠ 0 := fun h => hs (by rw [← ε.apply_symm_apply s, h, map_zero])
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hs'
    exact (Int.natAbs_pos.2 hi).trans_le
      (Finset.single_le_sum (f := fun j => ((ε.symm s) j).natAbs) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i))
  have hNsmul : ∀ s : Γ', N (p • s) = p * N s := by
    intro s
    simp only [N, map_nsmul, Pi.smul_apply, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast,
      Finset.mul_sum]
  suffices H : ∀ n, ∀ a : t1Base k ε, μ a = n → ∃ c a' : t1Base k ε, a = c ^ p - c + a' ∧
      (t1Valuation k ε χ hχ a' ≤ 1 ∨
        ∀ b : t1Base k ε, t1Valuation k ε χ hχ a' ≠ t1Valuation k ε χ hχ b ^ p) from H _ a rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a ha
  by_cases hstop : t1Valuation k ε χ hχ a ≤ 1 ∨
      ∀ b : t1Base k ε, t1Valuation k ε χ hχ a ≠ t1Valuation k ε χ hχ b ^ p
  · exact ⟨0, a, by rw [zero_pow hp.out.ne_zero, sub_zero, zero_add], hstop⟩
  push Not at hstop
  obtain ⟨hv1, b, hb⟩ := hstop
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at hv1
    exact not_lt_of_ge (zero_le : (0 : Γ₀) ≤ 1) hv1
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow hp.out.ne_zero] at hb
    exact ha0 ((Valuation.zero_iff _).1 hb)
  have hψa : hahnHenselizationEmbedding (rationalHahnLF k ε) a ≠ 0 :=
    (map_ne_zero_iff _ (hahnHenselizationEmbedding (rationalHahnLF k ε)).injective).2 ha0
  set g := (hahnHenselizationEmbedding (rationalHahnLF k ε) a).order with hg_def
  set t := (hahnHenselizationEmbedding (rationalHahnLF k ε) b).order with ht_def
  have hgt : g = p • t := by
    apply addChar_injective_of_le_iff χ hχ
    rw [AddChar.map_nsmul_eq_pow, ← t1Valuation_eq_order ε χ hχ hb0,
      ← t1Valuation_eq_order ε χ hχ ha0, hb]
  have hg0 : g < 0 := by
    rw [← not_le, hχ 0 g, AddChar.map_zero_eq_one, ← t1Valuation_eq_order ε χ hχ ha0, not_le]
    exact hv1
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, smul_zero] at hgt
    exact hg0.ne hgt
  have hNlt : N t < N g := by
    rw [hgt, hNsmul]
    have h1 := hNpos t ht0
    have h2 := hp.out.two_le
    nlinarith
  have htg : t ≠ g := by
    intro h
    rw [h] at hNlt
    exact lt_irrefl _ hNlt
  set e := (hahnHenselizationEmbedding (rationalHahnLF k ε) a).coeff g with he_def
  have he : e ≠ 0 := fun h => hψa (HahnSeries.coeff_order_eq_zero.1 h)
  obtain ⟨e', he'⟩ := IsAlgClosed.exists_pow_nat_eq e hp.out.pos
  set c₁ := t1Coeff k ε e' * t1Monomial k ε (ε.symm t) with hc₁
  have hψc : hahnHenselizationEmbedding (rationalHahnLF k ε) c₁ = HahnSeries.single t e' := by
    rw [hc₁, hahnHenselizationEmbedding_t1_monomial, AddEquiv.apply_symm_apply]
  have hψcp : hahnHenselizationEmbedding (rationalHahnLF k ε) (c₁ ^ p) = HahnSeries.single g e := by
    have hc : c₁ ^ p = t1Coeff k ε e * t1Monomial k ε (p • ε.symm t) := by
      rw [hc₁, mul_pow, ← map_pow, he', AddChar.map_nsmul_eq_pow]
    rw [hc, hahnHenselizationEmbedding_t1_monomial, map_nsmul, AddEquiv.apply_symm_apply, ← hgt]
  set a₁ := a - (c₁ ^ p - c₁) with ha₁
  have hψa₁ : hahnHenselizationEmbedding (rationalHahnLF k ε) a₁ =
      hahnHenselizationEmbedding (rationalHahnLF k ε) a - HahnSeries.single g e +
        HahnSeries.single t e' := by
    rw [ha₁, map_sub, map_sub, hψcp, hψc]
    abel
  have hsub : (hfin a₁).toFinset ⊆ insert t ((hfin a).toFinset.erase g) := by
    intro s hs
    rw [Set.Finite.mem_toFinset] at hs
    obtain ⟨hs0, hsc⟩ := hs
    rw [Finset.mem_insert, Finset.mem_erase, Set.Finite.mem_toFinset]
    by_cases hst : s = t
    · exact Or.inl hst
    right
    rw [hψa₁, HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne hst,
      add_zero] at hsc
    by_cases hsg : s = g
    · rw [hsg, HahnSeries.coeff_single_same] at hsc
      exact (hsc (sub_self _)).elim
    · rw [HahnSeries.coeff_single_of_ne hsg, sub_zero] at hsc
      exact ⟨hsg, hs0, hsc⟩
  have hgmem : g ∈ (hfin a).toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨hg0, he⟩
  have hμ : μ a₁ < μ a := by
    calc μ a₁ ≤ ∑ s ∈ insert t ((hfin a).toFinset.erase g), N s := Finset.sum_le_sum_of_subset hsub
      _ ≤ N t + ∑ s ∈ (hfin a).toFinset.erase g, N s := by
        by_cases h : t ∈ (hfin a).toFinset.erase g
        · rw [Finset.insert_eq_of_mem h]
          exact Nat.le_add_left _ _
        · rw [Finset.sum_insert h]
      _ < N g + ∑ s ∈ (hfin a).toFinset.erase g, N s := Nat.add_lt_add_right hNlt _
      _ = μ a := Finset.add_sum_erase _ _ hgmem
  obtain ⟨c₂, a', h₂, hnf⟩ := ih (μ a₁) (hμ.trans_eq ha) a₁ rfl
  refine ⟨c₁ + c₂, a', ?_, hnf⟩
  rw [add_pow_char]
  rw [ha₁] at h₂
  linear_combination h₂

omit [Fintype σ] in
include hp in
/-- **The Hensel step.** If `v(a) ≤ 1`, then `X ^ p - X - a` has a root in `K = t1Base k ε`. -/
theorem t1_exists_artinSchreier_root {a : t1Base k ε} (ha : t1Valuation k ε χ hχ a ≤ 1) :
    ∃ r : t1Base k ε, r ^ p - r = a := by
  have := charP_t1Base (k := k) ε p
  have := henselianLocalRing_t1Valuation (k := k) ε χ hχ
  set e := (hahnHenselizationEmbedding (rationalHahnLF k ε) a).coeff 0 with he
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : k, r₀ ^ p - r₀ = e := by
    have hdeg : (X ^ p - (X + C e) : k[X]).degree = p := by
      rw [degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
      rw [degree_X_add_C]
      exact_mod_cast hp.out.one_lt
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ (by rw [hdeg]; exact_mod_cast hp.out.ne_zero)
    refine ⟨r, ?_⟩
    simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_add, eval_C] at hr
    linear_combination hr
  have hF : hahnHenselizationEmbedding (rationalHahnLF k ε) (a - t1Coeff k ε e) =
      hahnHenselizationEmbedding (rationalHahnLF k ε) a - HahnSeries.single 0 e := by
    rw [map_sub, hahnHenselizationEmbedding_t1Coeff]
  have hle : 0 ≤ (hahnHenselizationEmbedding (rationalHahnLF k ε) a).orderTop :=
    (charValuation_le_one_iff χ hχ _).1 ha
  have hz : ∀ s : Γ', s ≤ 0 →
      (hahnHenselizationEmbedding (rationalHahnLF k ε) (a - t1Coeff k ε e)).coeff s = 0 := by
    intro s hs
    rw [hF, HahnSeries.coeff_sub]
    rcases hs.lt_or_eq with hs | rfl
    · rw [HahnSeries.coeff_single_of_ne hs.ne, HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.2 hs).trans_le hle), sub_zero]
    · rw [HahnSeries.coeff_single_same, sub_self]
  have hm : t1Valuation k ε χ hχ (a - t1Coeff k ε e) < 1 := by
    rcases eq_or_ne (a - t1Coeff k ε e) 0 with h0 | h0
    · rw [h0, map_zero]
      exact zero_lt_one
    rw [t1Valuation_eq_order ε χ hχ h0]
    have hne : hahnHenselizationEmbedding (rationalHahnLF k ε) (a - t1Coeff k ε e) ≠ 0 :=
      (map_ne_zero_iff _ (hahnHenselizationEmbedding (rationalHahnLF k ε)).injective).2 h0
    have hpos : ¬ (hahnHenselizationEmbedding (rationalHahnLF k ε) (a - t1Coeff k ε e)).order ≤ 0 :=
      fun h => hne (HahnSeries.coeff_order_eq_zero.1 (hz _ h))
    rw [hχ, AddChar.map_zero_eq_one, not_le] at hpos
    exact hpos
  obtain ⟨y, hy⟩ := exists_pow_sub_self_eq_of_valuation_lt_one (t1Valuation k ε χ hχ) hm
  refine ⟨t1Coeff k ε r₀ + y, ?_⟩
  have hr₀' : t1Coeff k ε (r₀ ^ p) - t1Coeff k ε r₀ = t1Coeff k ε e := by
    rw [← map_sub, hr₀]
  rw [add_pow_char, ← map_pow]
  linear_combination hy + hr₀'

include hp in
/-- **No immediate Artin-Schreier extension of `K = B^h`.** Let `(L, w)` be an immediate extension of `K = t1Base k ε`, and let `ϑ ∈ L` with `ϑ ^ p - ϑ ∈ K`. Then `ϑ ∈ K`. -/
theorem t1_artinSchreier_mem_range {L : Type*} [Field L] [Algebra (t1Base k ε) L]
    {w : Valuation L Γ₀} (hL : ImmediateOver (t1Valuation k ε χ hχ) w) {ϑ : L} {a : t1Base k ε}
    (h : ϑ ^ p - ϑ = algebraMap (t1Base k ε) L a) :
    ∃ c : t1Base k ε, algebraMap (t1Base k ε) L c = ϑ := by
  have := charP_t1Base (k := k) ε p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap (t1Base k ε) L).injective p
  obtain ⟨c, a', rfl, hnf⟩ := t1_exists_artinSchreier_normalForm (p := p) ε χ hχ a
  have h' : (ϑ - algebraMap (t1Base k ε) L c) ^ p - (ϑ - algebraMap (t1Base k ε) L c) =
      algebraMap (t1Base k ε) L a' := by
    rw [sub_pow_char, ← map_pow]
    rw [map_add, map_sub] at h
    linear_combination h
  rcases le_or_gt (t1Valuation k ε χ hχ a') 1 with hle | hgt
  · obtain ⟨r, hr⟩ := t1_exists_artinSchreier_root (p := p) ε χ hχ hle
    have hr' : algebraMap (t1Base k ε) L r ^ p - algebraMap (t1Base k ε) L r =
        algebraMap (t1Base k ε) L a' := by
      rw [← map_pow, ← map_sub, hr]
    have h0 : (ϑ - algebraMap (t1Base k ε) L c - algebraMap (t1Base k ε) L r) ^ p =
        ϑ - algebraMap (t1Base k ε) L c - algebraMap (t1Base k ε) L r := by
      rw [sub_pow_char (ϑ - algebraMap (t1Base k ε) L c)]
      linear_combination h' - hr'
    have hbot := (Subfield.mem_bot_iff_pow_eq_self L p).2 h0
    obtain ⟨i, hi⟩ := RingHom.mem_fieldRange.1
      ((bot_le : (⊥ : Subfield L) ≤ (algebraMap (t1Base k ε) L).fieldRange) hbot)
    exact ⟨c + r + i, by rw [map_add, map_add, hi]; ring⟩
  · exfalso
    have hnp := hnf.resolve_left (not_le.2 hgt)
    have hw : w (algebraMap (t1Base k ε) L a') = t1Valuation k ε χ hχ a' :=
      hL.valuation_algebraMap a'
    have hy0 : ϑ - algebraMap (t1Base k ε) L c ≠ 0 := by
      intro h0
      rw [h0, zero_pow hp.out.ne_zero, sub_zero, eq_comm, map_eq_zero] at h'
      rw [h', map_zero] at hgt
      exact not_lt_of_ge (zero_le : (0 : Γ₀) ≤ 1) hgt
    have hw1 : 1 < w (ϑ - algebraMap (t1Base k ε) L c) := by
      by_contra hle
      push Not at hle
      have hle' : w ((ϑ - algebraMap (t1Base k ε) L c) ^ p - (ϑ - algebraMap (t1Base k ε) L c)) ≤ 1 :=
        (Valuation.map_sub _ _ _).trans (max_le (by rw [map_pow]; exact pow_le_one' hle _) hle)
      rw [h', hw] at hle'
      exact not_le.2 hgt hle'
    have hlt : w (ϑ - algebraMap (t1Base k ε) L c) < w ((ϑ - algebraMap (t1Base k ε) L c) ^ p) := by
      rw [map_pow]
      exact lt_self_pow₀ hw1 hp.out.one_lt
    obtain ⟨b, hb⟩ := hL.exists_valuation_eq _ hy0
    apply hnp b
    rw [← hw, ← h', Valuation.map_sub_eq_of_lt_left _ hlt, map_pow, hb]

end T1

end Singularity
