/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5Transcendental
import Singularity.Valuation.T4PBasis

/-!
# The exchange of the levels of Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). It proves the named statement `Singularity.T5Assembly.ExchangeOfLevels p` (box C1 of the plan, Volume 9, Lemmas 3.57.1 and 3.57.3 of the handbook) for each `p`, with no hypothesis.

Let `(x, t₁, t₂)` be the data of Part T5-R (`Singularity.IsRationalSecondLevel`), let `K₀ = k(x)`, `E₁ = k(x, t₁)` and `E₂ = k(x, t₂)`. The closure of a subfield `E` of `F` is the field `Singularity.T1CompleteCase.limits V.valuation E` of the limits in `F` of elements of `E`. The values are in multiplicative notation.

## The proof

1. **The distance and the closure** (Volume 9, Lemma 3.57.1, part 4, and Lemma 3.57.3, part 1, for elements of `F`). The distance of `t` from `E` is infinite if and only if `t` is in the closure of `E` (`not_hasFiniteDistance_iff`). This is the definition of the closure.
2. **The first level.** Let the distance of `t₁` from `K₀` be infinite. Then `t₁` is in the closure of `K₀`. The closure is a field, so `E₁` is in the closure of `K₀` (`adjoin_insert_le_limits`).
3. **Density.** The closure of `E₂` contains the closure of `K₀` (`limits_mono`), so it contains `t₁`. It also contains `x` and `t₂`. It is a field, so it contains `k(x, t₁, t₂) = F`. Thus `E₂` is dense in `F`.
4. **The extension is immediate.** The extensions `E₁/K₀` and `F/E₁` are immediate, so `F/K₀` is immediate (`isImmediateOver_trans`), and so `E₂/K₀` is immediate (`isImmediateOver_mono`). For the residue field: let `z ∈ F` with `v z = 1`. There is `c ∈ E₁` with `v(z - c) < 1`. Then `v c = 1`, and there is `c' ∈ K₀` with `v(c - c') < 1`. So `v(z - c') < 1`.
5. Steps 3 and 4, with the independence of the values of `x`, are the data of Target T4 for `(x, t₂)` (`isCompleteOverFirstLevel_of_not_hasFiniteDistance`). This gives `ExchangeOfLevels p` (`exchangeOfLevels_holds`).

The proof does not use that `k` is algebraically closed, that `p` is prime or that `V` has rank one. It does not use the finite distance of `t₂` from `E₁` or the transcendence of `t₁` and `t₂`.

## Main results

* `Singularity.T5ExchangeOfLevels.not_hasFiniteDistance_iff`: the distance of `t` from `E` is infinite if and only if `t` is in the closure of `E`.
* `Singularity.T5ExchangeOfLevels.adjoin_insert_le_limits`: if the distance of `t` from `k(S)` is infinite, then `k(S, t)` is in the closure of `k(S)`.
* `Singularity.T5ExchangeOfLevels.limits_mono`, `Singularity.T5ExchangeOfLevels.isImmediateOver_trans` and `Singularity.T5ExchangeOfLevels.isImmediateOver_mono`: the closure is monotone, and immediate extensions form a tower.
* `Singularity.T5ExchangeOfLevels.isCompleteOverFirstLevel_of_not_hasFiniteDistance`: in the data of Part T5-R with `λ₁ = ∞`, the data of Target T4 hold for `(x, t₂)`.
* `Singularity.T5ExchangeOfLevels.exchangeOfLevels_holds`: the statement `Singularity.T5Assembly.ExchangeOfLevels p` holds for each `p`.
* `Singularity.T5ExchangeOfLevels.hasPropertyM_of_not_hasFiniteDistance`: in the data of Part T5-R with `λ₁ = ∞`, the field `F` has the property M (cell 1 of the plan), with no hypothesis.
* `Singularity.T5ExchangeOfLevels.propertyMSecondLevelAlgebraic_of_exchangeBase`: Corollaries P' and P'' and the second level exchange give Part T5-R in the case of algebraic type.

## What is not proved

* The file proves Lemmas 3.57.1 and 3.57.3 only in the form that box C1 uses. The closure is taken in `F` and not in a complete field `Ω`. The parts of Lemma 3.57.1 on henselizations (parts 1, 3 and the first claim of part 4) and parts 2 and 3 of Lemma 3.57.3 (the case `λ < ∞`) are not proved here.
* Corollaries P' and P'' (`Singularity.T5Assembly.ExchangeBasePropertyM`) and the second level exchange (`Singularity.T5Assembly.SecondLevelExchange`) are not proved. So the case of algebraic type of Part T5-R and Target T5 are not proved here.
* Part T5-HR of Target T5 is not proved here.

## References

* Volume 9, Section 3.57 of the handbook (Lemmas 3.57.1 and 3.57.3).
* Volume 9, Section 3.45 of the handbook (Definition 3.45.4, dense subfields).
-/

open IntermediateField

universe u

namespace Singularity

namespace T5ExchangeOfLevels

/-! ### Closures and immediate extensions -/

section Closure

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F}

/-- **The closure is monotone.** If `E ≤ E'`, then each limit of elements of `E` is a limit of elements of `E'`. -/
theorem limits_mono {E E' : IntermediateField k F} (h : E ≤ E') :
    T1CompleteCase.limits V.valuation E ≤ T1CompleteCase.limits V.valuation E' := by
  intro z hz
  refine T1CompleteCase.mem_limits_iff.2 fun γ hγ => ?_
  obtain ⟨c, hc, hlt⟩ := T1CompleteCase.mem_limits_iff.1 hz γ hγ
  exact ⟨c, h hc, hlt⟩

/-- **An infinite distance is a limit** (Volume 9, Lemma 3.57.1, part 4, and Lemma 3.57.3, part 1, of the handbook, for the closure in `F`). The distance of `t` from `E` is infinite if and only if `t` is a limit of elements of `E`. -/
theorem not_hasFiniteDistance_iff {E : IntermediateField k F} {t : F} :
    ¬ HasFiniteDistance V E t ↔ t ∈ T1CompleteCase.limits V.valuation E := by
  constructor
  · intro h
    refine T4PBasis.mem_limits_of_forall fun y hy => ?_
    by_contra hc
    exact h ⟨y, hy, fun c hcE => not_lt.1 fun hlt => hc ⟨c, hcE, hlt⟩⟩
  · rintro h ⟨y, hy, hle⟩
    obtain ⟨c, hc, hlt⟩ :=
      T1CompleteCase.mem_limits_iff.1 h (V.valuation y) ((Valuation.ne_zero_iff _).2 hy)
    exact (not_le.2 hlt) (hle c hc)

/-- **The first level is in the closure of the base** (Volume 9, Lemma 3.57.3, part 1, of the handbook). If the distance of `t` from `k(S)` is infinite, then `k(S, t)` is in the closure of `k(S)`. -/
theorem adjoin_insert_le_limits {S : Set F} {t : F} (h : ¬ HasFiniteDistance V (adjoin k S) t) :
    adjoin k (insert t S) ≤ T1CompleteCase.limits V.valuation (adjoin k S) := by
  rw [adjoin_le_iff]
  rintro z (rfl | hz)
  · exact not_hasFiniteDistance_iff.1 h
  · exact T1CompleteCase.le_limits _ _ (subset_adjoin k S hz)

/-- **A tower of immediate extensions.** If `E/K` and `L/E` are immediate, then `L/K` is immediate. For the residue field: let `z ∈ L` with `v z = 1`, and let `c ∈ E` with `v(z - c) < 1`. Then `v c = 1`, and there is `c' ∈ K` with `v(c - c') < 1`, so `v(z - c') < 1`. -/
theorem isImmediateOver_trans {K E L : IntermediateField k F} (h₁ : IsImmediateOver V K E)
    (h₂ : IsImmediateOver V E L) : IsImmediateOver V K L := by
  refine ⟨fun z hz => ?_, fun z hz hz1 => ?_⟩
  · obtain ⟨c, hc, hzc⟩ := h₂.1 z hz
    obtain ⟨c', hc', hcc⟩ := h₁.1 c hc
    exact ⟨c', hc', hzc.trans hcc⟩
  · obtain ⟨c, hc, hzc⟩ := h₂.2 z hz hz1
    have hc1 : V.valuation c = 1 :=
      (Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap, hz1])).trans hz1
    obtain ⟨c', hc', hcc⟩ := h₁.2 c hc hc1
    refine ⟨c', hc', ?_⟩
    have e : z - c' = (z - c) + (c - c') := by ring
    rw [e]
    exact Valuation.map_add_lt _ hzc hcc

/-- **A smaller immediate extension.** If `L/K` is immediate and `L' ≤ L`, then `L'/K` is immediate. -/
theorem isImmediateOver_mono {K L L' : IntermediateField k F} (h : IsImmediateOver V K L)
    (hle : L' ≤ L) : IsImmediateOver V K L' :=
  ⟨fun z hz => h.1 z (hle hz), fun z hz => h.2 z (hle hz)⟩

end Closure

/-! ### The exchange of the levels -/

section Exchange

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F}

/-- **The data of Target T4 for `(x, t₂)`** (box C1 of the plan of Target T5). In the data of Part T5-R, let the distance of `t₁` from `k(x)` be infinite. Then the values of `x` are independent, `k(x, t₂)` is immediate over `k(x)`, and `k(x, t₂)` is dense in `F`. The closure of `k(x, t₂)` is a field that contains `x`, `t₂` and `t₁`, so it is `F`. -/
theorem isCompleteOverFirstLevel_of_not_hasFiniteDistance {m : ℕ} {x : Fin m → F} {t₁ t₂ : F}
    (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : ¬ HasFiniteDistance V (adjoin k (Set.range x)) t₁) :
    IsCompleteOverFirstLevel k V x t₂ := by
  obtain ⟨hind, himm₁, -, himm₂, -, -, htop⟩ := hd
  have hK : adjoin k (Set.range x) ≤ adjoin k (insert t₂ (Set.range x)) :=
    adjoin.mono k _ _ (Set.subset_insert _ _)
  have hcl : (⊤ : IntermediateField k F) ≤
      T1CompleteCase.limits V.valuation (adjoin k (insert t₂ (Set.range x))) := by
    rw [← htop, adjoin_le_iff]
    rintro z (rfl | rfl | ⟨i, rfl⟩)
    · exact T1CompleteCase.le_limits _ _ (subset_adjoin k _ (Set.mem_insert _ _))
    · exact limits_mono hK (not_hasFiniteDistance_iff.1 hlam)
    · exact T1CompleteCase.le_limits _ _
        (subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_range_self i)))
  refine ⟨hind, isImmediateOver_mono (isImmediateOver_trans himm₁ himm₂) le_top, ?_⟩
  intro z y hy
  obtain ⟨c, hc, hlt⟩ := T1CompleteCase.mem_limits_iff.1 (hcl (IntermediateField.mem_top (x := z)))
    (V.valuation y) ((Valuation.ne_zero_iff _).2 hy)
  exact ⟨c, hc, hlt⟩

/-- **The exchange of the levels** (box C1 of the plan of Target T5, Volume 9, Lemmas 3.57.1 and 3.57.3 of the handbook). The statement `Singularity.T5Assembly.ExchangeOfLevels p` holds for each `p`. -/
theorem exchangeOfLevels_holds (p : ℕ) : T5Assembly.ExchangeOfLevels.{u} p := by
  intro _ k F _ _ _ _ _ V _ _ m x t₁ t₂ hd hlam
  exact isCompleteOverFirstLevel_of_not_hasFiniteDistance hd hlam

end Exchange

/-! ### Consequences for Target T5 -/

section Consequences

variable {p : ℕ}

/-- **The case `λ₁ = ∞`** (cell 1 of the plan of Target T5, Proposition 9.2.1 of Part 9 of the handbook). In the data of Part T5-R, if the distance of `t₁` from `k(x)` is infinite, then `F` has the property M. This is `Singularity.T5Transcendental.hasPropertyM_of_not_hasFiniteDistance` with `exchangeOfLevels_holds`. -/
theorem hasPropertyM_of_not_hasFiniteDistance (hp : p.Prime) {k F : Type u} [Field k]
    [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F] {V : ValuationSubring F}
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F}
    {t₁ t₂ : F} (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : ¬ HasFiniteDistance V (adjoin k (Set.range x)) t₁) : HasPropertyM k V :=
  T5Transcendental.hasPropertyM_of_not_hasFiniteDistance (exchangeOfLevels_holds p) hp hk hV hd
    hlam

/-- **The case of algebraic type from Corollaries P' and P''** (box A3 of the plan of Target T5 in a conditional form). Corollaries P' and P'' and the second level exchange give `Singularity.PropertyMSecondLevelAlgebraic p`. This is not a proof of the case of algebraic type: the two hypotheses are not proved.

vacuous: the hypothesis is false (handbook Theorem 9.71.8). -/
theorem propertyMSecondLevelAlgebraic_of_exchangeBase
    (hB : T5Assembly.ExchangeBasePropertyM.{u} p) (hE : T5Assembly.SecondLevelExchange.{u} p) :
    PropertyMSecondLevelAlgebraic.{u} p :=
  T5Transcendental.propertyMSecondLevelAlgebraic_of_remaining ⟨exchangeOfLevels_holds p, hB⟩ hE

end Consequences

end T5ExchangeOfLevels

end Singularity
