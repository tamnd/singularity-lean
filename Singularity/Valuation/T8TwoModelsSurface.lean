/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8Bookkeeping
import Singularity.Valuation.T8FundamentalLocus

/-!
# The problem on two models in dimension 2

This file proves box D3 of Target T8 (milestone S16, issue #686). Target T8 is Conjecture 2.9.7 of Volume 9 of the handbook (`Singularity.T8Statements.PatchFour`). Box D3 is Exercise 5 of Section 2.9 of Volume 9: resolution of surfaces (Theorem 2.1.2 of Volume 4, the theorem of Lipman) gives the problem on two models in dimension 2, for each field.

The models are the models of Zariski of `Singularity/Valuation/T8Statements.lean`. The problem on two models in dimension `n` is `TwoModelsInDim p n`. For `n = 4` it is `Singularity.T8Statements.TwoModelsFour p`. Resolution in dimension `n` for the models of Zariski is `ModelResolutionInDim p n`. For `n = 4` it is `Singularity.T8Bookkeeping.ModelResolutionFour p`.

The library does not prove resolution of surfaces. Milestone S4 is the work on it. So this file states it as the named statement `ResolutionOfSurfaces`, and the results of box D3 take it as a hypothesis. It is a known theorem (Lipman 1978).

## Main definitions

* `ModelResolutionInDim p n`: each model of a function field of transcendence degree `n` over a field of characteristic `p` has a regular model that is proper and birational over it.
* `TwoModelsInDim p n`: the problem on two models in dimension `n` (Conjecture 2.9.9 of Volume 9 for `n = 4`).
* `ResolutionOfSurfaces`: resolution of surfaces for the models of Zariski, over each field. This is the theorem of Lipman. The library does not prove it.

## Main results

* `exists_twoModels_of_resolution_join`: the proof of box D3 for one function field. If the join of `X₁` and `X₂` has a resolution, then the problem on two models for `X₁` and `X₂` over `S` has a solution.
* `exists_isRegularModel_of_isCompleteModel`: the form with complete models. If the join of two complete models has a resolution, then a regular complete model dominates both models.
* `twoModelsInDim_of_modelResolutionInDim`: resolution in dimension `n` gives the problem on two models in dimension `n` (Proposition 2.9.11 of Volume 9, first part, in each dimension).
* `modelResolutionInDim_iff_twoModelsInDim`: the two statements are equivalent if local uniformization holds in dimension `n`.
* `exists_twoModels_of_resolutionOfSurfaces`: box D3. Let `K` be a function field of transcendence degree 2 over a field `k`. Then resolution of surfaces gives a solution of the problem on two models of `K/k`.
* `exists_isRegularModel_of_resolutionOfSurfaces`: box D3 for complete models. Two complete models of `K/k` are dominated by a regular complete model.
* `twoModelsTwo_of_resolutionOfSurfaces`: box D3 for each characteristic. Resolution of surfaces gives `TwoModelsInDim p 2` for each `p`.

## The proof

Let `X₁ → S` and `X₂ → S` be proper birational morphisms of models. The join `Γ` of `X₁` and `X₂` (box B4, `Singularity.T8Join.join`) is a model, it dominates `X₁` and `X₂`, and it is proper and birational over `S`. Resolution of surfaces gives a regular model `Y`, proper and birational over `Γ`. Then `Y` dominates `X₁` and `X₂`, and it is proper and birational over `S`. Each valuation with a regular center on `X₁` or on `X₂` has a center on `S`, so it has a center on `Y`, and this center is regular because `Y` is regular.

If `X₁` and `X₂` are complete, each valuation of `K/k` has a center on `X₁` and on `X₂`, so it has a center on `Γ` and on `Y`. So `Y` is complete.

## References

* [Lip78] J. Lipman, *Desingularization of two-dimensional schemes*, Annals of Mathematics 107, 1978.
* The handbook, Volume 4, Theorem 2.1.2.
* The handbook, Volume 9, Conjecture 2.9.9, Proposition 2.9.11 and Section 2.9, Exercise 5.
-/

universe u

namespace Singularity.T8TwoModelsSurface

open T8Statements T8Models T8Bookkeeping T8FundamentalLocus

/-! ### The statements in each dimension -/

/-- Resolution in dimension `n` for the models of Zariski. Let `k` be a field of characteristic `p`, and let `K` be a function field of transcendence degree `n` over `k`. Then each model of `K/k` has a regular model that is proper and birational over it. For `n = 4` this is `Singularity.T8Bookkeeping.ModelResolutionFour p` (`modelResolutionInDim_four_iff`). -/
def ModelResolutionInDim (p n : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [CharP k p] [Field K] [Algebra k K], IsFunctionField k K →
    Algebra.trdeg k K = n → ∀ M : Set (Subalgebra k K), IsModel k M →
      ∃ W : Set (Subalgebra k K), IsModel k W ∧ IsProperBirational W M ∧ IsRegularModel W

/-- The problem on two models in dimension `n`. Let `k` be a field of characteristic `p`, let `K` be a function field of transcendence degree `n` over `k`, and let `X₁ → S` and `X₂ → S` be proper birational morphisms of models of `K/k`. Then there is a model `Y` with a proper birational morphism `Y → S` that dominates `X₁` and `X₂`, such that each valuation with a regular center on `X₁` or on `X₂` has a regular center on `Y`. For `n = 4` this is Conjecture 2.9.9 of Volume 9, `Singularity.T8Statements.TwoModelsFour p` (`twoModelsInDim_four_iff`). -/
def TwoModelsInDim (p n : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [CharP k p] [Field K] [Algebra k K], IsFunctionField k K →
    Algebra.trdeg k K = n → ∀ S X₁ X₂ : Set (Subalgebra k K), IsModel k S → IsModel k X₁ →
      IsModel k X₂ → IsProperBirational X₁ S → IsProperBirational X₂ S →
        ∃ Y : Set (Subalgebra k K), IsModel k Y ∧ IsProperBirational Y S ∧ ModelDominates Y X₁ ∧
          ModelDominates Y X₂ ∧ ∀ V : ValuationSubring K,
            HasRegularCenterOn V X₁ ∨ HasRegularCenterOn V X₂ → HasRegularCenterOn V Y

/-- For `n = 4`, `ModelResolutionInDim p n` is `Singularity.T8Bookkeeping.ModelResolutionFour p`. -/
theorem modelResolutionInDim_four_iff {p : ℕ} :
    ModelResolutionInDim.{u} p 4 ↔ ModelResolutionFour.{u} p :=
  Iff.rfl

/-- For `n = 4`, `TwoModelsInDim p n` is `Singularity.T8Statements.TwoModelsFour p`. -/
theorem twoModelsInDim_four_iff {p : ℕ} : TwoModelsInDim.{u} p 4 ↔ TwoModelsFour.{u} p :=
  Iff.rfl

/-- **Resolution of surfaces** for the models of Zariski (Volume 4, Theorem 2.1.2 of the handbook). Let `k` be a field, and let `K` be a function field of transcendence degree 2 over `k`. Then each model of `K/k` has a regular model that is proper and birational over it. The field `k` can be any field: the statement holds for each characteristic `p`.

This is a known theorem of Lipman [Lip78]: each excellent reduced noetherian scheme of dimension 2 has a desingularization, a proper birational morphism from a regular scheme. A model of `K/k` is an integral separated scheme of finite type over `k`, so it is excellent. The library does not prove this theorem, and it does not prove the link from schemes to the models of Zariski. Milestone S4 is the work on resolution of surfaces. This is a definition of a proposition, not an axiom. -/
def ResolutionOfSurfaces : Prop :=
  ∀ p : ℕ, ModelResolutionInDim.{u} p 2

/-! ### The proof for one function field -/

section Model

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The proof of box D3 for one function field. Let `X₁ → S` and `X₂ → S` be proper birational morphisms of models. Assume that the join `Γ` of `X₁` and `X₂` has a resolution: a regular model `Y` that is proper and birational over `Γ`. Then `Y` is a solution of the problem on two models, and `Y` is regular. -/
theorem exists_twoModels_of_resolution_join {S X₁ X₂ : Set (Subalgebra k K)}
    (hX₁S : IsProperBirational X₁ S) (hX₂S : IsProperBirational X₂ S)
    (hres : ∃ Y : Set (Subalgebra k K), IsModel k Y ∧
      IsProperBirational Y (T8Join.join X₁ X₂) ∧ IsRegularModel Y) :
    ∃ Y : Set (Subalgebra k K), IsModel k Y ∧ IsRegularModel Y ∧ IsProperBirational Y S ∧
      ModelDominates Y X₁ ∧ ModelDominates Y X₂ ∧ ∀ V : ValuationSubring K,
        HasRegularCenterOn V X₁ ∨ HasRegularCenterOn V X₂ → HasRegularCenterOn V Y := by
  obtain ⟨Y, hY, hYΓ, hYreg⟩ := hres
  have hYS : IsProperBirational Y S :=
    isProperBirational_trans hYΓ (T8Join.isProperBirational_join hX₁S hX₂S)
  refine ⟨Y, hY, hYreg, hYS, modelDominates_trans hYΓ.1 (T8Join.modelDominates_join_left X₁ X₂),
    modelDominates_trans hYΓ.1 (T8Join.modelDominates_join_right X₁ X₂), fun V hV => ?_⟩
  refine hasRegularCenterOn_of_isRegularModel hYreg (hYS.2 V ?_)
  rcases hV with ⟨B, hB, hBV, -⟩ | ⟨B, hB, hBV, -⟩
  · exact hasCenterOn_of_modelDominates hX₁S.1 ⟨B, hB, hBV⟩
  · exact hasCenterOn_of_modelDominates hX₂S.1 ⟨B, hB, hBV⟩

/-- A complete model is proper and birational over each model that it dominates. -/
theorem isProperBirational_of_isCompleteModel {Y X : Set (Subalgebra k K)}
    (hY : IsCompleteModel k Y) (hYX : ModelDominates Y X) : IsProperBirational Y X :=
  ⟨hYX, fun _ hV => hY.2 _ (T8Compactness.algebraMap_mem_of_hasCenterOn hV)⟩

/-- The form of box D3 with complete models. Let `X₁` and `X₂` be complete models, and assume that their join `Γ` has a resolution: a regular model `Y` that is proper and birational over `Γ`. Then `Y` is a regular complete model, and it is proper and birational over `X₁` and over `X₂`. -/
theorem exists_isRegularModel_of_isCompleteModel {X₁ X₂ : Set (Subalgebra k K)}
    (hX₁ : IsCompleteModel k X₁) (hX₂ : IsCompleteModel k X₂)
    (hres : ∃ Y : Set (Subalgebra k K), IsModel k Y ∧
      IsProperBirational Y (T8Join.join X₁ X₂) ∧ IsRegularModel Y) :
    ∃ Y : Set (Subalgebra k K), IsCompleteModel k Y ∧ IsRegularModel Y ∧
      IsProperBirational Y X₁ ∧ IsProperBirational Y X₂ := by
  obtain ⟨Y, hY, hYΓ, hYreg⟩ := hres
  have hYc : IsCompleteModel k Y :=
    ⟨hY, fun V hV => hYΓ.2 V (T8Join.hasCenterOn_join_iff.2 ⟨hX₁.2 V hV, hX₂.2 V hV⟩)⟩
  exact ⟨Y, hYc, hYreg, isProperBirational_of_isCompleteModel hYc
    (modelDominates_trans hYΓ.1 (T8Join.modelDominates_join_left X₁ X₂)),
    isProperBirational_of_isCompleteModel hYc
      (modelDominates_trans hYΓ.1 (T8Join.modelDominates_join_right X₁ X₂))⟩

end Model

/-! ### Resolution and the problem on two models in each dimension -/

/-- Resolution in dimension `n` gives the problem on two models in dimension `n` (Proposition 2.9.11 of Volume 9, first part, in each dimension). Resolve the join of `X₁` and `X₂`. -/
theorem twoModelsInDim_of_modelResolutionInDim {p n : ℕ} (h : ModelResolutionInDim.{u} p n) :
    TwoModelsInDim.{u} p n := by
  intro k K _ _ _ _ hK htr S X₁ X₂ _ hX₁ hX₂ hX₁S hX₂S
  obtain ⟨Y, hY, -, hYS, h₁, h₂, hreg⟩ := exists_twoModels_of_resolution_join hX₁S hX₂S
    (h k K hK htr _ (T8Join.isModel_join hX₁ hX₂))
  exact ⟨Y, hY, hYS, h₁, h₂, hreg⟩

/-- If local uniformization holds in dimension `n`, then the problem on two models in dimension `n` gives resolution in dimension `n`. The proof is the induction of Theorem 12.4.3 of the handbook (`Singularity.T8Bookkeeping.exists_isRegularModel_of_twoModels`). -/
theorem modelResolutionInDim_of_twoModelsInDim {p n : ℕ}
    (hLU : LocalUniformizationInDim.{u} p n) (h : TwoModelsInDim.{u} p n) :
    ModelResolutionInDim.{u} p n := by
  intro k K _ _ _ _ hK htr M hM
  refine exists_isRegularModel_of_twoModels hM (fun V hV => ?_)
    fun X₁ X₂ hX₁ hX₂ hX₁M hX₂M => h k K hK htr M X₁ X₂ hM hX₁ hX₂ hX₁M hX₂M
  let _ : Algebra k V := ((algebraMap k K).codRestrict V.toSubring
    (T8Compactness.algebraMap_mem_of_hasCenterOn hV)).toAlgebra
  have _ : IsScalarTower k V K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hLU k K hK htr V

/-- If local uniformization holds in dimension `n`, then resolution in dimension `n` and the problem on two models in dimension `n` are equivalent (Proposition 2.9.11 of Volume 9, in each dimension). -/
theorem modelResolutionInDim_iff_twoModelsInDim {p n : ℕ}
    (hLU : LocalUniformizationInDim.{u} p n) :
    ModelResolutionInDim.{u} p n ↔ TwoModelsInDim.{u} p n :=
  ⟨twoModelsInDim_of_modelResolutionInDim, modelResolutionInDim_of_twoModelsInDim hLU⟩

/-! ### Box D3: dimension 2 -/

/-- **Box D3** (Volume 9, Section 2.9, Exercise 5). Let `k` be a field, and let `K` be a function field of transcendence degree 2 over `k`. Let `X₁ → S` and `X₂ → S` be proper birational morphisms of models of `K/k`. Then resolution of surfaces (the theorem of Lipman, `ResolutionOfSurfaces`) gives a model `Y` with a proper birational morphism `Y → S` that dominates `X₁` and `X₂`, such that each valuation with a regular center on `X₁` or on `X₂` has a regular center on `Y`. The model `Y` is regular. There is no hypothesis on `k`. -/
theorem exists_twoModels_of_resolutionOfSurfaces (h : ResolutionOfSurfaces.{u})
    {k K : Type u} [Field k] [Field K] [Algebra k K] (hK : IsFunctionField k K)
    (htr : Algebra.trdeg k K = 2) {S X₁ X₂ : Set (Subalgebra k K)} (hX₁ : IsModel k X₁)
    (hX₂ : IsModel k X₂) (hX₁S : IsProperBirational X₁ S) (hX₂S : IsProperBirational X₂ S) :
    ∃ Y : Set (Subalgebra k K), IsModel k Y ∧ IsRegularModel Y ∧ IsProperBirational Y S ∧
      ModelDominates Y X₁ ∧ ModelDominates Y X₂ ∧ ∀ V : ValuationSubring K,
        HasRegularCenterOn V X₁ ∨ HasRegularCenterOn V X₂ → HasRegularCenterOn V Y := by
  have _ : CharP k (ringChar k) := ringChar.charP k
  exact exists_twoModels_of_resolution_join hX₁S hX₂S
    (h (ringChar k) k K hK (by exact_mod_cast htr) _ (T8Join.isModel_join hX₁ hX₂))

/-- **Box D3** for complete models. Let `k` be a field, let `K` be a function field of transcendence degree 2 over `k`, and let `X₁` and `X₂` be complete models of `K/k`. Then resolution of surfaces (`ResolutionOfSurfaces`) gives a regular complete model `Y` of `K/k` that is proper and birational over `X₁` and over `X₂`. So `Y` dominates both models. There is no hypothesis on `k`. -/
theorem exists_isRegularModel_of_resolutionOfSurfaces (h : ResolutionOfSurfaces.{u})
    {k K : Type u} [Field k] [Field K] [Algebra k K] (hK : IsFunctionField k K)
    (htr : Algebra.trdeg k K = 2) {X₁ X₂ : Set (Subalgebra k K)} (hX₁ : IsCompleteModel k X₁)
    (hX₂ : IsCompleteModel k X₂) :
    ∃ Y : Set (Subalgebra k K), IsCompleteModel k Y ∧ IsRegularModel Y ∧
      IsProperBirational Y X₁ ∧ IsProperBirational Y X₂ := by
  have _ : CharP k (ringChar k) := ringChar.charP k
  exact exists_isRegularModel_of_isCompleteModel hX₁ hX₂
    (h (ringChar k) k K hK (by exact_mod_cast htr) _ (T8Join.isModel_join hX₁.1 hX₂.1))

/-- **Box D3** for each characteristic. Resolution of surfaces (`ResolutionOfSurfaces`, the theorem of Lipman) gives the problem on two models in dimension 2, `TwoModelsInDim p 2`, for each `p`. -/
theorem twoModelsTwo_of_resolutionOfSurfaces (h : ResolutionOfSurfaces.{u}) (p : ℕ) :
    TwoModelsInDim.{u} p 2 :=
  twoModelsInDim_of_modelResolutionInDim (h p)

end Singularity.T8TwoModelsSurface
