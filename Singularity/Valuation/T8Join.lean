/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8Models

/-!
# The join of two models of Zariski

Target T8, box B4 of milestone S16 (#686). Target T8 is Conjecture 2.9.7 of Volume 9 of the handbook (`Singularity.T8Statements.PatchFour`). The models are the models of Zariski of `Singularity/Valuation/T8Statements.lean`: finite sets of affine charts of the function field `K`.

Let `X₁` and `X₂` be models with proper birational morphisms to a model `S`. The join of `X₁` and `X₂` over `S` is the closure of the image of `Spec K` in `X₁ ×_S X₂` (Volume 9, Section 2.9, Setup). This file constructs the join as a model of Zariski. Its charts are the composita `A₁ ⊔ A₂` of a chart `A₁` of `X₁` and a chart `A₂` of `X₂`. The file proves that the join is a model, that it dominates `X₁` and `X₂`, that it is proper and birational over `S`, `X₁` and `X₂`, and that each model that dominates `X₁` and `X₂` dominates the join.

## Main definitions

* `centerLocalSubalgebra V B`: the local ring of the chart `B` at the center of `V`, as a `k`-subalgebra of `K`.
* `join X₁ X₂`: the set of the composita `A₁ ⊔ A₂` with `A₁ ∈ X₁` and `A₂ ∈ X₂`.

## Main results

* `isAffineModel_sup`: the compositum of an affine model and a finitely generated subalgebra is an affine model.
* `isModel_join`: the join of two models is a model.
* `modelDominates_join_left`, `modelDominates_join_right`: the join dominates `X₁` and `X₂`.
* `hasCenterOn_join_iff`: a valuation has a center on the join if and only if it has a center on `X₁` and on `X₂`.
* `isProperBirational_join`: if `X₁` and `X₂` are proper and birational over `S`, then the join is proper and birational over `S`.
* `isProperBirational_join_left`, `isProperBirational_join_right`: the projections of the join to `X₁` and to `X₂` are proper and birational.
* `modelDominates_join_of_modelDominates`: the universal property. A model that dominates `X₁` and `X₂` dominates the join.
* `exists_join`: the join with all these properties, in the form of the conclusion of `Singularity.T8Statements.TwoModelsFour` without the condition on the regular centers.

## The choices

The join takes all the pairs of charts. No pair is left out, for these reasons.

* The chart `A₁ ⊔ A₂` is the image of `A₁ ⊗_k A₂` in `K`. So `Spec (A₁ ⊔ A₂)` is the closure of the image of `Spec K` in `Spec A₁ ×_k Spec A₂`. These open sets cover the closure of the image of `Spec K` in `X₁ ×_k X₂`, which is the join over `k`.
* The join over `S` is the same as the join over `k`. The model `S` is separated, so `X₁ ×_S X₂` is closed in `X₁ ×_k X₂`, and it contains the image of `Spec K`. So the two closures are the same. Thus `join X₁ X₂` does not depend on `S`, and `S` enters only in the properness (`isProperBirational_join`).
* The model is separated with no restriction on the pairs (`isModel_join`). If `V` contains `A₁ ⊔ A₂` and `A₁' ⊔ A₂'`, then `A₁` and `A₂` are contained in the local rings of `A₁'` and `A₂'` at the center of `V`, because `X₁` and `X₂` are separated. These local rings are contained in the local ring `R` of `A₁' ⊔ A₂'` at the center of `V`. Then `A₁ ⊔ A₂ ⊆ R`, because `R` is a `k`-subalgebra of `K` (`centerLocalSubalgebra`).
* A restriction to the pairs that are contained in a common valuation changes nothing: the trivial valuation `K` contains each pair.

The proofs of properness use the valuative criterion, which is the definition of `IsProperBirational`. A valuation `V` with a center on `S` contains a chart `A₁` of `X₁` and a chart `A₂` of `X₂`, so it contains `A₁ ⊔ A₂`.

## What is not proved

The join need not satisfy the condition on the regular centers of `TwoModelsFour`. Example 2.9.13 of Volume 9 gives a join of two regular surfaces that is not regular. This file does not treat the example.

## References

* The handbook, Volume 9, Section 2.9: the Setup (the join of two models over a third model), and the proof of Proposition 2.9.11.
* The handbook, Volume 3, Proposition 1.4.3 (the center of a valuation on a separated model is unique).
* [Har] R. Hartshorne, *Algebraic geometry*, Graduate Texts in Mathematics 52, 1977, Chapter II, Theorem 4.7 and Exercise 4.5.
-/

namespace Singularity.T8Join

open T8Statements T8Models

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-! ### The local ring at the center is a subalgebra -/

/-- The local ring of the chart `B` at the center of `V`, as a `k`-subalgebra of `K`. Its elements are the fractions `a / s` with `a` and `s` in `B` and `s` a unit of `V`. Sums and products of such fractions are again such fractions. -/
def centerLocalSubalgebra (V : ValuationSubring K) (B : Subalgebra k K) : Subalgebra k K where
  carrier := centerLocalRing V B
  mul_mem' := by
    rintro _ _ ⟨a, ha, s, hs, hs0, hsV, rfl⟩ ⟨b, hb, t, ht, ht0, htV, rfl⟩
    refine ⟨a * b, B.mul_mem ha hb, s * t, B.mul_mem hs ht, mul_ne_zero hs0 ht0, ?_, ?_⟩
    · rw [mul_inv]
      exact mul_mem hsV htV
    · rw [div_mul_div_comm]
  one_mem' := Monomialization.subset_centerLocalRing V B B.one_mem
  add_mem' := by
    rintro _ _ ⟨a, ha, s, hs, hs0, hsV, rfl⟩ ⟨b, hb, t, ht, ht0, htV, rfl⟩
    refine ⟨a * t + s * b, B.add_mem (B.mul_mem ha ht) (B.mul_mem hs hb), s * t,
      B.mul_mem hs ht, mul_ne_zero hs0 ht0, ?_, ?_⟩
    · rw [mul_inv]
      exact mul_mem hsV htV
    · rw [div_add_div _ _ hs0 ht0]
  zero_mem' := Monomialization.subset_centerLocalRing V B B.zero_mem
  algebraMap_mem' c := Monomialization.subset_centerLocalRing V B (B.algebraMap_mem c)

@[simp]
theorem coe_centerLocalSubalgebra (V : ValuationSubring K) (B : Subalgebra k K) :
    (centerLocalSubalgebra V B : Set K) = centerLocalRing V B :=
  rfl

/-- The local ring at the center grows with the chart. -/
theorem centerLocalRing_mono (V : ValuationSubring K) {B B' : Subalgebra k K} (h : B ≤ B') :
    centerLocalRing V B ⊆ centerLocalRing V B' := by
  rintro x ⟨a, ha, s, hs, hs0, hsV, rfl⟩
  exact ⟨a, h ha, s, h hs, hs0, hsV, rfl⟩

/-- If two charts are contained in the local ring of `B` at the center of `V`, then their compositum is also contained in it. -/
theorem sup_subset_centerLocalRing {V : ValuationSubring K} {A₁ A₂ B : Subalgebra k K}
    (h₁ : (A₁ : Set K) ⊆ centerLocalRing V B) (h₂ : (A₂ : Set K) ⊆ centerLocalRing V B) :
    ((A₁ ⊔ A₂ : Subalgebra k K) : Set K) ⊆ centerLocalRing V B := by
  have h : A₁ ⊔ A₂ ≤ centerLocalSubalgebra V B := sup_le h₁ h₂
  exact h

/-- If a valuation `V` contains two charts, then it contains their compositum. The ring `V` contains `k`, because it contains the first chart. -/
theorem sup_subset_valuationSubring {V : ValuationSubring K} {A₁ A₂ : Subalgebra k K}
    (h₁ : ∀ a : A₁, (a : K) ∈ V) (h₂ : ∀ a : A₂, (a : K) ∈ V) :
    ∀ a : (A₁ ⊔ A₂ : Subalgebra k K), (a : K) ∈ V := by
  let Vk : Subalgebra k K :=
    { V.toSubring with
      algebraMap_mem' := fun c => h₁ ⟨algebraMap k K c, A₁.algebraMap_mem c⟩ }
  have h : A₁ ⊔ A₂ ≤ Vk := sup_le (fun a ha => h₁ ⟨a, ha⟩) fun a ha => h₂ ⟨a, ha⟩
  exact fun a => h a.2

/-! ### The charts of the join -/

/-- The compositum of an affine model `A₁` and a finitely generated subalgebra `A₂` is an affine model. It is finitely generated, and its fraction field is `K` because it contains `A₁`. -/
theorem isAffineModel_sup {A₁ A₂ : Subalgebra k K} (h₁ : IsAffineModel A₁) (h₂ : A₂.FG) :
    IsAffineModel (A₁ ⊔ A₂) := by
  refine ⟨h₁.1.sup h₂, ?_⟩
  have : IsFractionRing A₁ K := h₁.2
  refine IsFractionRing.of_field (A₁ ⊔ A₂ : Subalgebra k K) K fun z => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A₁) z
  exact ⟨⟨a, le_sup_left (a := A₁) (b := A₂) a.2⟩, ⟨b, le_sup_left (a := A₁) (b := A₂) b.2⟩, rfl⟩

/-- The join of two sets of charts `X₁` and `X₂`: the set of the composita `A₁ ⊔ A₂` with `A₁ ∈ X₁` and `A₂ ∈ X₂`. For two models `X₁` and `X₂` over a model `S`, this is the join of `X₁` and `X₂` over `S`. The docstring of the file explains why all the pairs are taken. -/
def join (X₁ X₂ : Set (Subalgebra k K)) : Set (Subalgebra k K) :=
  Set.image2 (· ⊔ ·) X₁ X₂

theorem mem_join {X₁ X₂ : Set (Subalgebra k K)} {B : Subalgebra k K} :
    B ∈ join X₁ X₂ ↔ ∃ A₁ ∈ X₁, ∃ A₂ ∈ X₂, A₁ ⊔ A₂ = B :=
  Set.mem_image2

theorem sup_mem_join {X₁ X₂ : Set (Subalgebra k K)} {A₁ A₂ : Subalgebra k K} (h₁ : A₁ ∈ X₁)
    (h₂ : A₂ ∈ X₂) : A₁ ⊔ A₂ ∈ join X₁ X₂ :=
  Set.mem_image2_of_mem h₁ h₂

/-! ### The join is a model -/

/-- The join of two models is a model: it is not empty, it is finite, its charts are affine models, and it is separated. The docstring of the file gives the proof of separatedness. -/
theorem isModel_join {X₁ X₂ : Set (Subalgebra k K)} (hX₁ : IsModel k X₁) (hX₂ : IsModel k X₂) :
    IsModel k (join X₁ X₂) := by
  refine ⟨hX₁.1.image2 hX₂.1, hX₁.2.1.image2 _ hX₂.2.1, ?_, ?_⟩
  · rintro _ ⟨A₁, hA₁, A₂, hA₂, rfl⟩
    exact isAffineModel_sup (hX₁.2.2.1 A₁ hA₁) (hX₂.2.2.1 A₂ hA₂).1
  · rintro _ ⟨A₁, hA₁, A₂, hA₂, rfl⟩ _ ⟨A₁', hA₁', A₂', hA₂', rfl⟩ V hV hV'
    have hA₁V : ∀ a : A₁, (a : K) ∈ V := fun a => hV ⟨a, le_sup_left (a := A₁) (b := A₂) a.2⟩
    have hA₂V : ∀ a : A₂, (a : K) ∈ V := fun a => hV ⟨a, le_sup_right (a := A₁) (b := A₂) a.2⟩
    have hA₁'V : ∀ a : A₁', (a : K) ∈ V :=
      fun a => hV' ⟨a, le_sup_left (a := A₁') (b := A₂') a.2⟩
    have hA₂'V : ∀ a : A₂', (a : K) ∈ V :=
      fun a => hV' ⟨a, le_sup_right (a := A₁') (b := A₂') a.2⟩
    exact sup_subset_centerLocalRing
      ((hX₁.2.2.2 A₁ hA₁ A₁' hA₁' V hA₁V hA₁'V).trans (centerLocalRing_mono V le_sup_left))
      ((hX₂.2.2.2 A₂ hA₂ A₂' hA₂' V hA₂V hA₂'V).trans (centerLocalRing_mono V le_sup_right))

/-! ### The join dominates both models -/

/-- The join dominates `X₁`: the chart `A₁ ⊔ A₂` contains the chart `A₁`. This is the first projection. -/
theorem modelDominates_join_left (X₁ X₂ : Set (Subalgebra k K)) :
    ModelDominates (join X₁ X₂) X₁ := by
  rintro _ ⟨A₁, hA₁, A₂, hA₂, rfl⟩ V -
  exact ⟨A₁, hA₁, fun a ha =>
    Monomialization.subset_centerLocalRing V (A₁ ⊔ A₂) (le_sup_left (a := A₁) (b := A₂) ha)⟩

/-- The join dominates `X₂`: the chart `A₁ ⊔ A₂` contains the chart `A₂`. This is the second projection. -/
theorem modelDominates_join_right (X₁ X₂ : Set (Subalgebra k K)) :
    ModelDominates (join X₁ X₂) X₂ := by
  rintro _ ⟨A₁, hA₁, A₂, hA₂, rfl⟩ V -
  exact ⟨A₂, hA₂, fun a ha =>
    Monomialization.subset_centerLocalRing V (A₁ ⊔ A₂) (le_sup_right (a := A₁) (b := A₂) ha)⟩

/-- A valuation has a center on the join if and only if it has a center on `X₁` and a center on `X₂`. -/
theorem hasCenterOn_join_iff {X₁ X₂ : Set (Subalgebra k K)} {V : ValuationSubring K} :
    HasCenterOn V (join X₁ X₂) ↔ HasCenterOn V X₁ ∧ HasCenterOn V X₂ := by
  constructor
  · rintro ⟨_, ⟨A₁, hA₁, A₂, hA₂, rfl⟩, hV⟩
    exact ⟨⟨A₁, hA₁, fun a => hV ⟨a, le_sup_left (a := A₁) (b := A₂) a.2⟩⟩,
      ⟨A₂, hA₂, fun a => hV ⟨a, le_sup_right (a := A₁) (b := A₂) a.2⟩⟩⟩
  · rintro ⟨⟨A₁, hA₁, h₁⟩, ⟨A₂, hA₂, h₂⟩⟩
    exact ⟨A₁ ⊔ A₂, sup_mem_join hA₁ hA₂, sup_subset_valuationSubring h₁ h₂⟩

/-! ### Properness -/

/-- If `X₁` and `X₂` are proper and birational over `S`, then the join is proper and birational over `S`. It dominates `S` through `X₁`. A valuation with a center on `S` has a center on `X₁` and on `X₂`, so it has a center on the join. -/
theorem isProperBirational_join {S X₁ X₂ : Set (Subalgebra k K)} (h₁ : IsProperBirational X₁ S)
    (h₂ : IsProperBirational X₂ S) : IsProperBirational (join X₁ X₂) S :=
  ⟨modelDominates_trans (modelDominates_join_left X₁ X₂) h₁.1, fun V hV =>
    hasCenterOn_join_iff.2 ⟨h₁.2 V hV, h₂.2 V hV⟩⟩

/-- The first projection of the join is proper and birational if `X₂` is proper over `S` and `X₁` dominates `S`. A valuation with a center on `X₁` has a center on `S`, so it has a center on `X₂`. -/
theorem isProperBirational_join_left {S X₁ X₂ : Set (Subalgebra k K)} (h₁ : ModelDominates X₁ S)
    (h₂ : IsProperBirational X₂ S) : IsProperBirational (join X₁ X₂) X₁ :=
  ⟨modelDominates_join_left X₁ X₂, fun V hV =>
    hasCenterOn_join_iff.2 ⟨hV, h₂.2 V (hasCenterOn_of_modelDominates h₁ hV)⟩⟩

/-- The second projection of the join is proper and birational if `X₁` is proper over `S` and `X₂` dominates `S`. -/
theorem isProperBirational_join_right {S X₁ X₂ : Set (Subalgebra k K)}
    (h₁ : IsProperBirational X₁ S) (h₂ : ModelDominates X₂ S) :
    IsProperBirational (join X₁ X₂) X₂ :=
  ⟨modelDominates_join_right X₁ X₂, fun V hV =>
    hasCenterOn_join_iff.2 ⟨h₁.2 V (hasCenterOn_of_modelDominates h₂ hV), hV⟩⟩

/-! ### The universal property -/

/-- The universal property of the join. If a model `Y` dominates `X₁` and `X₂`, then `Y` dominates the join. For a chart `B` of `Y` and a valuation `V ⊇ B`, a chart `A₁` of `X₁` and a chart `A₂` of `X₂` are contained in the local ring of `B` at the center of `V`, and so `A₁ ⊔ A₂` is contained in it. -/
theorem modelDominates_join_of_modelDominates {Y X₁ X₂ : Set (Subalgebra k K)}
    (h₁ : ModelDominates Y X₁) (h₂ : ModelDominates Y X₂) : ModelDominates Y (join X₁ X₂) := by
  intro B hB V hBV
  obtain ⟨A₁, hA₁, hA₁B⟩ := h₁ B hB V hBV
  obtain ⟨A₂, hA₂, hA₂B⟩ := h₂ B hB V hBV
  exact ⟨A₁ ⊔ A₂, sup_mem_join hA₁ hA₂, sup_subset_centerLocalRing hA₁B hA₂B⟩

/-- **Box B4.** Let `X₁ → S` and `X₂ → S` be proper birational morphisms of models of `K/k`. Then there is a model `Y`, the join, with a proper birational morphism `Y → S`, that dominates `X₁` and `X₂`, such that the projections `Y → X₁` and `Y → X₂` are proper and birational, and such that each model that dominates `X₁` and `X₂` dominates `Y`. This is the conclusion of `Singularity.T8Statements.TwoModelsFour` without the condition on the regular centers. -/
theorem exists_join {S X₁ X₂ : Set (Subalgebra k K)} (hX₁ : IsModel k X₁) (hX₂ : IsModel k X₂)
    (h₁ : IsProperBirational X₁ S) (h₂ : IsProperBirational X₂ S) :
    ∃ Y : Set (Subalgebra k K), IsModel k Y ∧ IsProperBirational Y S ∧ ModelDominates Y X₁ ∧
      ModelDominates Y X₂ ∧ IsProperBirational Y X₁ ∧ IsProperBirational Y X₂ ∧
      ∀ Y' : Set (Subalgebra k K), ModelDominates Y' X₁ → ModelDominates Y' X₂ →
        ModelDominates Y' Y :=
  ⟨join X₁ X₂, isModel_join hX₁ hX₂, isProperBirational_join h₁ h₂,
    modelDominates_join_left X₁ X₂, modelDominates_join_right X₁ X₂,
    isProperBirational_join_left h₁.1 h₂, isProperBirational_join_right h₁ h₂.1,
    fun _ hY₁ hY₂ => modelDominates_join_of_modelDominates hY₁ hY₂⟩

end Singularity.T8Join
