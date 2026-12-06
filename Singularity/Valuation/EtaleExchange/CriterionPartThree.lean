/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.EtaleExchange.Basic
import Singularity.Valuation.T5ClosureFormLeaves

/-!
# Theorem 9.11.3, part 3, for `F_ex`, from the étale exchange

This file is part of the Lean work on Target T5 (milestone S13, issue #678), Volume 9, Sections 9.10, 9.11 and 9.71 of the handbook. It reduces the named statement `CriterionPartThree` of `Singularity.T5ExchangeFailureHahn` (Theorem 9.11.3, part 3, for `F_ex`) to two smaller named statements: `CompletionDerivation` (Lemma 9.10.1, part 1) and `EtaleExchangeRoot` (Theorem 9.10.3, parts 1 and 2). The fact (F1) is `finiteOverClosedIsClosed_holds` of `Singularity.Valuation.T5ClosureFormLeaves`. The general results are in `Singularity.Valuation.EtaleExchange.Basic`.

As in `Singularity.T5ExchangeFailureHahn`, all fields are subfields of `𝕄 = HahnSeries ℝ k` with the valuation `ν = orderTop`, and `K₀ = k(x)` is `kx k`.

## Main results

* `Lu_eq_Lsub`: the field `L_u` of `Singularity.T5ExchangeFailureHahn` is the field `L_u` of `Singularity.T5EtaleExchange`, with `K = K₀`.
* `FexSetting.Fhat_eq_Lsub`: if (C) holds at `V ∈ F̂`, then `F̂ = L_V`.
* `FexSetting.exists_bound`: if (C) holds at `V ∈ F̂`, then `V ∉ cl(∅)`: there is a real `Λ` with `ν(V - a) ≤ Λ` for each `a` algebraic over `K₀`. The reason is that `t₁ ∈ F̂ = L_V` is far from the algebraic closure of `K₀` (`FexSetting.isFar`).
* `criterionPartThree_of`: the named statement `CriterionPartThree` from `CompletionDerivation` and `EtaleExchangeRoot`.
* `exchangeFailureFieldExists_of_etaleExchange`: `ExchangeFailureFieldExists p` for a prime `p` from five named statements: `CompletionDerivation`, `EtaleExchangeRoot`, `AlgebraicPartSeparable`, `AlgebraicPartLinearDisjoint` and `SecondLevelTowerDegree`.

## The proof

This is the proof of Theorem 9.11.3, part 3, in the handbook, for `F = F_ex`. Let (C) hold at `V ∈ F̂`.

1. `F ⊆ L_V ⊆ F̂`, so `F̂ = L_V`.
2. `V ∉ cl(∅)`, so Lemma 9.10.1, part 1, gives the derivation `∂` of `L_V` with `∂ K₀ = 0` and `∂ V = 1`.
3. `∂` kills `F̂^p(x)`. If `t₁` and `t₂` are in `F̂^p(x)`, then `∂` kills `F`, and so it kills `F̂ ∋ V` by continuity. This contradicts `∂ V = 1`. So some `tᵢ` is not in `F̂^p(x)`. The handbook uses Lemma 9.8.19 and part 1 here. The argument with continuity does not need them.
4. Let `u ∈ {t₁, t₂}` with `u ∉ F̂^p(x)`. By Lemma 9.10.1, part 2, `∂ u ≠ 0`. Theorem 9.10.3 with `ℓ = u` gives that `F̂ = L_V` is finite and separable over `L_u`.

## What is not proved

* Target T5 is not proved.
* This file does not prove the five named statements `CompletionDerivation` (Lemma 9.10.1, part 1), `EtaleExchangeRoot` (Theorem 9.10.3, parts 1 and 2), `AlgebraicPartSeparable` (Theorem 9.16.2, part 1), `AlgebraicPartLinearDisjoint` (Theorem 9.16.2, part 3, first claim) and `SecondLevelTowerDegree` (Theorem 9.71.9, part 2). Other files prove all five: `completionDerivation_holds` (`Singularity.Valuation.EtaleExchange.Derivation`), `etaleExchangeRoot_holds` (`Singularity.Valuation.EtaleExchange.Exchange`), `algebraicPartSeparable_holds` and `algebraicPartLinearDisjoint_holds` (`Singularity.Valuation.T5AlgebraicPart`) and `secondLevelTowerDegree_holds` (`Singularity.Valuation.T5SecondLevelDegree`). `Singularity.Valuation.EtaleExchange.ExchangeFailureHolds` puts them together.

## References

* The handbook, Volume 9, Section 6.1, Lemma 9.10.1, Theorem 9.10.3, Theorem 9.11.3, Theorem 9.16.2 and Theorem 9.71.9.
* The plan of Target T5 (issue #678).
-/

namespace Singularity

namespace T5ExchangeFailureHahn

open IntermediateField HahnSeries
open T5ExchangeFailure T5CoefficientCriterion T5HenselInClosure T5TestTwoHahn T5EtaleExchange

universe u

/-- The field `L_u = cl(K₀(u))` of `Singularity.T5ExchangeFailureHahn` is `Lsub K₀ u`. -/
theorem Lu_eq_Lsub {k : Type*} [Field k] (u : HahnSeries ℝ k) :
    Lu u = Lsub (kx k).toSubfield u := by
  unfold Lu Lsub
  congr 1
  apply le_antisymm
  · rw [adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | rfl | ⟨i, rfl⟩)
    · exact Subfield.subset_closure (Set.mem_insert_of_mem _ ((kx k).algebraMap_mem c))
    · exact Subfield.subset_closure (Set.mem_insert _ _)
    · exact Subfield.subset_closure (Set.mem_insert_of_mem _ (xM_mem_kx i))
  · rw [Subfield.closure_le]
    rintro _ (rfl | h)
    · exact subset_adjoin k _ (Set.mem_insert _ _)
    · exact (adjoin_le_iff.2 fun x hx => subset_adjoin k _ (Set.mem_insert_of_mem _ hx) :
        kx k ≤ adjoin k (insert u (Set.range (xM k)))) h

/-- An element algebraic over the subfield `K₀` is algebraic over the intermediate field `K₀`. -/
theorem isAlgebraic_kx {k : Type*} [Field k] {β : HahnSeries ℝ k}
    (h : IsAlgebraic (kx k).toSubfield β) : IsAlgebraic (kx k) β :=
  h

namespace FexSetting

variable {p : ℕ} {k : Type u} [Field k] (S : FexSetting p k)

theorem kx_le_F : kx k ≤ S.F :=
  adjoin_le_iff.2 fun _ hx => subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx))

/-- **(C) at `V` gives `F̂ = L_V`.** If `V ∈ F̂` and `F ⊆ L_V`, then `F̂ = L_V`. -/
theorem Fhat_eq_Lsub {V : HahnSeries ℝ k} (hV : V ∈ S.Fhat)
    (hC : ∀ a : S.F, (a : HahnSeries ℝ k) ∈ Lu V) : S.Fhat = Lsub (kx k).toSubfield V := by
  show closureField S.F.toSubfield = _
  refine le_antisymm (closureField_le (isClosedSub_Lsub _ _) fun a ha => ?_)
    (Lsub_le (isClosedSub_closureField _) (fun a ha => S.mem_Fhat_of_mem (S.kx_le_F ha)) hV)
  rw [← Lu_eq_Lsub]
  exact hC ⟨a, ha⟩

/-- **`V ∉ cl(∅)`.** If `F̂ = L_V`, then there is a real `Λ` with `ν(V - a) ≤ Λ` for each `a` algebraic over `K₀`. Otherwise `V` lies in the closure of the algebraic closure of `K₀`, so `t₁ ∈ L_V` lies in it too. This contradicts `FexSetting.isFar`. -/
theorem exists_bound [IsAlgClosed k] [CharP k p] {V : HahnSeries ℝ k} (hFhat : S.Fhat = Lsub (kx k).toSubfield V) :
    ∃ Λ : ℝ, ∀ a : HahnSeries ℝ k, IsAlgebraic (kx k).toSubfield a →
      (V - a).orderTop ≤ (Λ : WithTop ℝ) := by
  by_contra h
  push Not at h
  set A : Subfield (HahnSeries ℝ k) := (algebraicClosure (kx k) (HahnSeries ℝ k)).toSubfield
  have hVA : V ∈ closureField A := fun R => by
    obtain ⟨a, ha, hlt⟩ := h R
    exact ⟨a, mem_algebraicClosure_iff.2 (isAlgebraic_kx ha), hlt⟩
  have hK : (kx k).toSubfield ≤ closureField A := fun c hc =>
    le_closureField A (mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨c, hc⟩ : kx k)))
  have ht : S.t₁ ∈ closureField A := Lsub_le (isClosedSub_closureField A) hK hVA (by
    rw [← hFhat]
    exact S.t₁_mem_Fhat)
  obtain ⟨β, hβ, hlt⟩ := mem_closureField.1 ht 1
  exact lt_asymm hlt (S.isFar β (mem_algebraicClosure_iff.1 hβ))

end FexSetting

/-- **Theorem 9.11.3, part 3, for `F_ex`** (Volume 9 of the handbook), from Lemma 9.10.1, part 1 (`CompletionDerivation`), and Theorem 9.10.3, parts 1 and 2 (`EtaleExchangeRoot`). Lemma 9.10.1, part 2, and Theorem 9.10.3, part 3, are proved in `Singularity.Valuation.EtaleExchange.Basic`, and the fact (F1) is `finiteOverClosedIsClosed_holds`. -/
theorem criterionPartThree_of (hD : CompletionDerivation.{u}) (hE : EtaleExchangeRoot.{u})
    {p : ℕ} : CriterionPartThree.{u} p := by
  intro k _ _ _ _ S V hV hC
  classical
  have hF1 : FiniteOverClosedIsClosed.{u} := finiteOverClosedIsClosed_holds
  have : Fact p.Prime := ⟨S.toFexData.prime_of⟩
  have hp : p.Prime := Fact.out
  have : CharP (HahnSeries ℝ k) p :=
    charP_of_injective_algebraMap (algebraMap k (HahnSeries ℝ k)).injective p
  have hF1' : ∀ L : Subfield (HahnSeries ℝ k), IsClosedSub L →
      ∀ y : HahnSeries ℝ k, IsAlgebraic L y →
      IsClosedSub (adjoin L {y}).toSubfield := fun L hL y hy => hF1 k L hL y hy
  have hFhat := S.Fhat_eq_Lsub hV hC
  obtain ⟨Λ, hΛ⟩ := S.exists_bound hFhat
  obtain ⟨D, hDV⟩ := hD k (kx k).toSubfield V Λ hΛ
  -- The set `X = {x₁, x₂}`.
  set X : Finset (HahnSeries ℝ k) := Finset.univ.image (xM k) with hXdef
  have hXcoe : (X : Set (HahnSeries ℝ k)) = Set.range (xM k) := by
    rw [hXdef, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hpow : S.powAdjoin (Set.range (xM k)) = Subfield.closure
      ((fun y => y ^ p) '' (Lsub (kx k).toSubfield V : Set (HahnSeries ℝ k)) ∪ X) := by
    rw [FexSetting.powAdjoin, hFhat, hXcoe]
  have hker : S.powAdjoin (Set.range (xM k)) ≤ hDV.ker := by
    rw [hpow, Subfield.closure_le]
    rintro _ (⟨y, hy, rfl⟩ | hy)
    · exact hDV.mem_ker.2 ⟨pow_mem hy p, hDV.map_pow_char hy⟩
    · rw [hXcoe] at hy
      obtain ⟨i, rfl⟩ := hy
      exact hDV.le_ker (xM_mem_kx i)
  refine ⟨?_, fun u hu hnot => ?_⟩
  · -- Some `tᵢ` is not in `F̂^p(x)`.
    by_contra h
    push Not at h
    have hF : S.F.toSubfield ≤ hDV.ker := by
      rw [FexSetting.F, adjoin_toSubfield, Subfield.closure_le]
      rintro _ (⟨c, rfl⟩ | hg)
      · exact hDV.le_ker ((kx k).algebraMap_mem c)
      · rcases hg with rfl | rfl | ⟨i, rfl⟩
        · exact hker h.2
        · exact hker h.1
        · exact hDV.le_ker (xM_mem_kx i)
    have h0 := hDV.eq_zero_of_isInClosure hF (mem_Lsub_self _ V) hV
    rw [hDV.map_self] at h0
    exact one_ne_zero h0
  · -- `F̂` is finite and separable over `L_u`.
    have huF : u ∈ S.Fhat := by
      rcases hu with rfl | rfl
      · exact S.t₁_mem_Fhat
      · exact S.mem_Fhat_of_mem S.u₂.2
    have huL : u ∈ Lsub (kx k).toSubfield V := by
      rw [← hFhat]
      exact huF
    have hDu : D u ≠ 0 := by
      intro h0
      apply hnot
      rw [hpow]
      refine hDV.mem_powClosure_of_eq_zero hF1' X ?_ ?_ huL h0
      · rw [hXcoe]
        rintro _ ⟨i, rfl⟩
        exact xM_mem_kx i
      · show (adjoin k (Set.range (xM k))).toSubfield ≤ _
        rw [adjoin_toSubfield, Subfield.closure_le]
        rintro _ (⟨c, rfl⟩ | ⟨i, rfl⟩)
        · obtain ⟨d, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hp.pos
          exact Subfield.subset_closure (Or.inl ⟨algebraMap k (HahnSeries ℝ k) d,
            (kx k).algebraMap_mem d, (map_pow _ d p).symm⟩)
        · refine Subfield.subset_closure (Or.inr ?_)
          rw [hXcoe]
          exact ⟨i, rfl⟩
    have hπ : ∀ R : ℝ, ∃ π ∈ (kx k).toSubfield, π ≠ 0 ∧ (R : WithTop ℝ) ≤ π.orderTop := by
      intro R
      obtain ⟨N, hN⟩ := exists_nat_ge R
      have hx : (xM k 0 ^ N).orderTop = ((N * 1 : ℝ) : WithTop ℝ) :=
        orderTop_pow_of_eq (orderTop_single_one _) N
      refine ⟨xM k 0 ^ N, pow_mem (xM_mem_kx 0) N, fun h0 => ?_, ?_⟩
      · rw [h0, orderTop_zero] at hx
        exact WithTop.top_ne_coe hx
      · rw [hx, mul_one]
        exact_mod_cast hN
    obtain ⟨V', -, hVV', f, hfc, hf0, hf'⟩ := hE k (kx k).toSubfield V Λ D hπ hΛ hDV u huL hDu
    have hKu : (kx k).toSubfield ≤ Lu u := by
      rw [Lu_eq_Lsub]
      exact le_Lsub _ u
    have huu : u ∈ Lu u := by
      rw [Lu_eq_Lsub]
      exact mem_Lsub_self _ u
    have h := finite_separable_of_root hF1' (isClosedSub_closureField _) hKu huu hVV' hfc hf0 hf'
    rw [hFhat]
    exact h

/-- **The field `F_ex` exists**, from five named statements: `CompletionDerivation` (Lemma 9.10.1, part 1), `EtaleExchangeRoot` (Theorem 9.10.3, parts 1 and 2), `AlgebraicPartSeparable` (Theorem 9.16.2, part 1), `AlgebraicPartLinearDisjoint` (Theorem 9.16.2, part 3, first claim) and `SecondLevelTowerDegree` (Theorem 9.71.9, part 2). `CriterionPartThree` (Theorem 9.11.3, part 3) is not a hypothesis. -/
theorem exchangeFailureFieldExists_of_etaleExchange {p : ℕ} (hp : p.Prime)
    (hD : CompletionDerivation.{u}) (hE : EtaleExchangeRoot.{u})
    (hS : AlgebraicPartSeparable.{u} p) (hL : AlgebraicPartLinearDisjoint.{u} p)
    (hT : SecondLevelTowerDegree.{u} p) : ExchangeFailureFieldExists.{u} p :=
  exchangeFailureFieldExists_of_leaves hp (criterionPartThree_of hD hE) hS hL hT

end T5ExchangeFailureHahn

end Singularity
