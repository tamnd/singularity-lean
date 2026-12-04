/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5Descent

/-!
# The second level exchange in one step for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). It proves box G7 of the plan of Target T5, the named statement `Singularity.T5Assembly.SecondLevelExchangeOneStep p`, for each `p`, with no hypothesis. If the first Krasner exchange of Setting S stops at `η` (`Singularity.T5Assembly.IsOneStepCase`), then the pair `(t₂, η)` is an exchange pair (`Singularity.T5Assembly.IsExchangePair`). With the descent of `Singularity.T5Descent`, this gives the property M of `F` in this case.

## The proof

Let `(x, t₁, t₂)` be the data of Part T5-R, let `ι : F → Ω` be the embedding, and let `N₂ = h(ι F)` be the henselization of `F` in `Ω`. Let `η` satisfy `IsOneStepCase`. Three of the five conditions of an exchange pair for `(t₂, η)` are conditions of `IsOneStepCase`: the element `η` is transcendental over `k(x, t₂)`, the element `η` is good over `k(x, t₂)` or `t₂ - η` is good over `k(x, η)`, and the distance of `η` from `k(x, t₂)^ac` is finite if `η ∉ ι F`. The two other conditions are proved here.

1. **The element `η` is in `N₂`** (box G3 of the plan, Volume 9, Theorem 3.59.14, part 1). This is Krasner's lemma over the henselian field `N₂` (`mem_of_krasner_of_isHenselianIn`). The element `η` is a root of a separable polynomial `g` over `k(x, t₁) ⊆ ι F ⊆ N₂`, so `η` is separable over `N₂`. Suppose that `η ∉ N₂`. Then `η` has a conjugate `η' ≠ η` over `N₂`, and `η'` is a root of `g`. The valuation ring of `N₂` is henselian, so conjugate elements over `N₂` have the same values (`Singularity.valuation_aeval_eq_of_isConjRoot`). For the polynomial `X - t₂` over `N₂` this gives `v(η' - t₂) = v(η - t₂)`. So `v(η' - η) ≤ max(v(η' - t₂), v(η - t₂)) = v(t₂ - η)`. The condition (K) gives `v(t₂ - η) < v(η' - η)`. This is a contradiction.
2. **The field `ι F` is in `k(x, t₂, η)^h`.** The data of Part T5-R give `F = k(x, t₁, t₂)`, and `IsOneStepCase` gives `ι t₁ ∈ k(x, η)`. So each generator of `ι F` is in `k(x, t₂, η)`, and `ι F ⊆ k(x, t₂, η) ⊆ k(x, t₂, η)^h` (`fieldRange_le_of_mem_adjoin`). This step needs no henselization.

## Main results

* `Singularity.T5OneStep.mem_of_krasner_of_isHenselianIn`: Krasner's lemma in an algebraically closed field `Ω` over a henselian intermediate field `E`. If `η` is a root of a separable polynomial `g` over a subfield of `E`, and `y ∈ E` is nearer to `η` than each other root of `g`, then `η ∈ E`.
* `Singularity.T5OneStep.fieldRange_le_of_mem_adjoin`: if `F = k(x, t₁, t₂)` and `ι t₁ ∈ k(x, η)`, then `ι F ⊆ k(x, t₂, η)`.
* `Singularity.T5OneStep.isExchangePair_of_isOneStepCase`: the pair `(t₂, η)` of `IsOneStepCase` is an exchange pair.
* `Singularity.T5OneStep.secondLevelExchangeOneStep_holds`: the statement `Singularity.T5Assembly.SecondLevelExchangeOneStep p` holds for each `p` (box G7).
* `Singularity.T5OneStep.hasPropertyM_of_oneStepCase_holds`: M(`F`) in the class where the first exchange stops, with no hypothesis.

## The choices

* The proof of `isExchangePair_of_isOneStepCase` uses only the condition `F = k(x, t₁, t₂)` of the data of Part T5-R. It does not use that the distance `λ₁` is finite, that the approximation type of `t₂` is algebraic, that `p` is prime, or that the valuation has rank one. These are hypotheses of `SecondLevelExchangeOneStep`, and the main theorem does not need them.
* Krasner's lemma is stated for an intermediate field `E` of `Ω/K` with the henselian property `Singularity.IsHenselianIn`, and not only for the henselization. The invariance of the valuation under the automorphisms comes from `Singularity.valuation_aeval_eq_of_isConjRoot`, which uses a finite Galois extension of `E` in `Ω`. So the proof needs no infinite Galois theory, and no hypothesis on the automorphisms of `Ω`.

## What is not proved

* The second level exchange (`Singularity.T5Assembly.SecondLevelExchange`, box G8) is not proved here. The class `IsOneStepCase` holds the conditions of the cases (a) and (b) of Section 3.5 of the plan as hypotheses: the transcendence of `η` over `k(x, t₂)`, the good element and the finite distance. The file does not prove that some `η` satisfies `IsOneStepCase`. So the case of algebraic type of Part T5-R and Target T5 are not proved here.
* Part T5-HR of Target T5 is not proved here.

## References

* Volume 9, Section 3.59 of the handbook (Definition 3.59.1, Setting S, and Theorem 3.59.14, part 1).
* The plan of Target T5 (issue #678): Section 3.5, the statement SLE, and the boxes G3, G7 and G8.
* O. Endler, *Valuation theory*, Section 17 (Krasner's lemma over a henselian field).
-/

universe u

namespace Singularity

namespace T5OneStep

open IntermediateField Polynomial

/-! ### Krasner's lemma over a henselian intermediate field -/

section Krasner

variable {K Ω Γ₀ : Type*} [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
  [LinearOrderedCommGroupWithZero Γ₀]

/-- **Krasner's lemma over a henselian intermediate field** (Volume 9, Theorem 3.59.14, part 1, box G3 of the plan of Target T5). Let `Ω` be algebraically closed with a valuation `w`, and let `E` be an intermediate field of `Ω/K` with a henselian valuation ring. Let `B ⊆ E`, let `g` be a separable polynomial over `B` with the root `η`, and let `y ∈ E` with `w(y - η) < w(η' - η)` for each other root `η'` of `g`. Then `η ∈ E`. -/
theorem mem_of_krasner_of_isHenselianIn (w : Valuation Ω Γ₀) {E B : IntermediateField K Ω}
    (hE : IsHenselianIn w E) (hBE : B ≤ E) {g : B[X]} (hg : g.Separable) {η y : Ω}
    (hη : aeval η g = 0) (hy : y ∈ E)
    (hK : ∀ η' : Ω, aeval η' g = 0 → η' ≠ η → w (y - η) < w (η' - η)) : η ∈ E := by
  classical
  have : HenselianLocalRing (w.valuationSubring.comap (algebraMap E Ω)) := hE
  -- The polynomial `g` as a polynomial over `E`.
  obtain ⟨gE, hgE⟩ : ∃ gE : E[X], gE.map (algebraMap E Ω) = g.map (algebraMap B Ω) := by
    have hc : ∀ n, (g.map (algebraMap B Ω)).coeff n ∈ E := fun n => by
      rw [coeff_map]
      exact hBE (g.coeff n).2
    have hl : g.map (algebraMap B Ω) ∈ Polynomial.lifts (algebraMap E Ω) :=
      (Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hc n⟩, rfl⟩
    exact (Polynomial.mem_lifts _).1 hl
  have haeval : ∀ z : Ω, aeval z gE = aeval z g := fun z => by
    rw [aeval_def, eval₂_eq_eval_map, hgE, ← eval₂_eq_eval_map, ← aeval_def]
  have hgEsep : gE.Separable := by
    have hm : (gE.map (algebraMap E Ω)).Separable := by
      rw [hgE]
      exact hg.map
    exact (Polynomial.separable_map _).1 hm
  have hηE : aeval η gE = 0 := by rw [haeval, hη]
  have hdvd : minpoly E η ∣ gE := minpoly.dvd E η hηE
  have hsep : IsSeparable E η := hgEsep.of_dvd hdvd
  -- If `η ∉ E`, then `η` has a conjugate `η' ≠ η` over `E`.
  by_contra hηE'
  have hbot : η ∉ (⊥ : Subalgebra E Ω) := by
    intro hmem
    obtain ⟨e, rfl⟩ := Algebra.mem_bot.1 hmem
    exact hηE' e.2
  obtain ⟨η', hne, hconj⟩ :=
    (notMem_iff_exists_ne_and_isConjRoot hsep (IsAlgClosed.splits _)).1 hbot
  -- The conjugate `η'` is a root of `g`.
  have hroot : aeval η' g = 0 := by
    rw [← haeval]
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, map_mul, hconj.aeval_eq_zero, zero_mul]
  have hlt := hK η' hroot (Ne.symm hne)
  -- Conjugate elements over the henselian field `E` have the same distance to `y ∈ E`.
  have hval : w (η' - y) = w (η - y) := by
    have h := valuation_aeval_eq_of_isConjRoot w hsep (IsAlgClosed.splits _) hconj
      (X - C ⟨y, hy⟩)
    simpa using h
  have hle : w (η' - η) ≤ w (y - η) := by
    have e : η' - η = (η' - y) - (η - y) := by ring
    calc w (η' - η) = w ((η' - y) - (η - y)) := by rw [e]
      _ ≤ max (w (η' - y)) (w (η - y)) := w.map_sub _ _
      _ = w (y - η) := by rw [hval, max_self, Valuation.map_sub_swap]
  exact lt_irrefl _ (lt_of_lt_of_le hlt hle)

end Krasner

/-! ### The exchange pair -/

section Exchange

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω]

/-- The field `k(x, u)` in `Ω` is in the image of `F`. -/
theorem baseIn_le_fieldRange {m : ℕ} (x : Fin m → F) (u : F) :
    T5Assembly.baseIn k Ω x u ≤ (IsScalarTower.toAlgHom k F Ω).fieldRange := by
  intro z hz
  obtain ⟨y, -, rfl⟩ := (IntermediateField.mem_map _).1 hz
  exact AlgHom.mem_fieldRange.2 ⟨y, rfl⟩

/-- The image of `u` is in `k(x, u)`. -/
theorem algebraMap_mem_baseIn {m : ℕ} (x : Fin m → F) (u : F) :
    algebraMap F Ω u ∈ T5Assembly.baseIn k Ω x u :=
  (IntermediateField.mem_map _).2 ⟨u, subset_adjoin k _ (Set.mem_insert u _), rfl⟩

/-- The image of `x i` is in `k(x, u)`. -/
theorem algebraMap_apply_mem_baseIn {m : ℕ} (x : Fin m → F) (u : F) (i : Fin m) :
    algebraMap F Ω (x i) ∈ T5Assembly.baseIn k Ω x u :=
  (IntermediateField.mem_map _).2 ⟨x i, subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩), rfl⟩

/-- **The field `F` is in `k(x, t₂, η)`.** If `F = k(x, t₁, t₂)` and `ι t₁ ∈ k(x, η)`, then `ι F ⊆ k(x, t₂, η)`. -/
theorem fieldRange_le_of_mem_adjoin {m : ℕ} {x : Fin m → F} {t₁ t₂ : F}
    (hF : adjoin k (insert t₂ (insert t₁ (Set.range x))) = ⊤) {η : Ω}
    (ht₁ : algebraMap F Ω t₁ ∈ adjoin k (insert η (Set.range (algebraMap F Ω ∘ x)))) :
    (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ T5Assembly.baseIn k Ω x t₂ ⊔ adjoin k {η} := by
  have hl : T5Assembly.baseIn k Ω x t₂ ≤ T5Assembly.baseIn k Ω x t₂ ⊔ adjoin k {η} := le_sup_left
  have hr : adjoin k {η} ≤ T5Assembly.baseIn k Ω x t₂ ⊔ adjoin k {η} := le_sup_right
  have hB : adjoin k (insert η (Set.range (algebraMap F Ω ∘ x))) ≤
      T5Assembly.baseIn k Ω x t₂ ⊔ adjoin k {η} := by
    rw [adjoin_le_iff]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact hr (mem_adjoin_simple_self k _)
    · exact hl (algebraMap_apply_mem_baseIn x t₂ i)
  rw [AlgHom.fieldRange_eq_map, ← hF, adjoin_map, adjoin_le_iff]
  rintro _ ⟨s, hs, rfl⟩
  rw [SetLike.mem_coe, IsScalarTower.toAlgHom_apply]
  rcases hs with hs | hs | ⟨i, rfl⟩
  · rw [hs]
    exact hl (algebraMap_mem_baseIn x t₂)
  · rw [hs]
    exact hB ht₁
  · exact hl (algebraMap_apply_mem_baseIn x t₂ i)

/-- **The pair `(t₂, η)` is an exchange pair** (box G7 of the plan of Target T5). Let `F = k(x, t₁, t₂)`, and let the first Krasner exchange stop at `η` (`Singularity.T5Assembly.IsOneStepCase`). Then `(t₂, η)` is an exchange pair. Krasner's lemma over the henselization of `F` gives that `η` is in the henselization of `F`. -/
theorem isExchangePair_of_isOneStepCase [IsAlgClosed Ω] (W : ValuationSubring Ω) {m : ℕ}
    {x : Fin m → F} {t₁ t₂ : F} (hF : adjoin k (insert t₂ (insert t₁ (Set.range x))) = ⊤)
    {η : Ω} (hη : T5Assembly.IsOneStepCase k W x t₁ t₂ η) :
    T5Assembly.IsExchangePair k W x t₂ η := by
  obtain ⟨⟨g, hg, hgη, hK⟩, ht₁, htr, hgood, hdist⟩ := hη
  have hH := isHenselizationIn_henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange
  refine ⟨?_, htr, ?_, hgood, hdist⟩
  · exact mem_of_krasner_of_isHenselianIn W.valuation hH.isHenselianIn
      ((baseIn_le_fieldRange x t₁).trans hH.le) hg hgη
      (y := algebraMap F Ω t₂) (hH.le (AlgHom.mem_fieldRange.2 ⟨t₂, rfl⟩)) hK
  · exact (fieldRange_le_of_mem_adjoin hF ht₁).trans
      (isHenselizationIn_henselization W.valuation _).le

end Exchange

/-! ### The main results -/

/-- **The second level exchange in one step holds** (box G7 of the plan of Target T5). For each `p`, the statement `Singularity.T5Assembly.SecondLevelExchangeOneStep p` holds: if the first Krasner exchange stops at `η`, then `(t₂, η)` is an exchange pair. -/
theorem secondLevelExchangeOneStep_holds (p : ℕ) : T5Assembly.SecondLevelExchangeOneStep.{u} p := by
  intro _ k F Ω _ _ _ _ _ _ _ _ _ _ _ V W _ _ _ m x t₁ t₂ hd _ _ η hη
  exact ⟨t₂, η, isExchangePair_of_isOneStepCase W hd.2.2.2.2.2.2 hη⟩

/-- **The property M in the class where the first exchange stops** (box G7 of the plan of Target T5, with no hypothesis). In the data of Part T5-R with `t₂` of algebraic type, if the first Krasner exchange stops at some `η` (`Singularity.T5Assembly.IsOneStepCase`), then `F` has the property M. -/
theorem hasPropertyM_of_oneStepCase_holds {p : ℕ} (hp : p.Prime) {k F Ω : Type u} [Field k]
    [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
    [Algebra.IsAlgebraic F Ω] [Algebra k Ω] [IsScalarTower k F Ω] {V : ValuationSubring F}
    {W : ValuationSubring Ω} (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F}
    {t₁ t₂ : F} (hd : IsRationalSecondLevel k V x t₁ t₂)
    (ha : IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂) {η : Ω}
    (hη : T5Assembly.IsOneStepCase k W x t₁ t₂ η) : HasPropertyM k V :=
  T5Descent.hasPropertyM_of_oneStepCase (secondLevelExchangeOneStep_holds p) hp hW hk hV hd ha hη

end T5OneStep

end Singularity
