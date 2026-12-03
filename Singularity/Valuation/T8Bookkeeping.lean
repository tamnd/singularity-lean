/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8Compactness
import Singularity.Valuation.Uniformization.MonomialGroundField
import Singularity.Valuation.Chevalley
import Singularity.Statements.Main

/-!
# The problem on two models gives the patching statement

This file is Level 3 of the Lean work on Target T8, boxes C3, C4 and C6 of milestone S16 (#686). It proves that the problem on two models in dimension 4 gives the patching statement in dimension 4 (Volume 9, Proposition 2.9.10 of the handbook, and Theorem 12.4.3). It compares both statements with resolution in dimension 4 (Proposition 2.9.11), and it gives the case of characteristic 0 from the resolution of Hironaka (Remark 2.9.12).

## Main definitions

* `ModelResolutionFour p`: each model of a function field of transcendence degree 4 over a field of characteristic `p` has a regular model that is proper and birational over it. This is resolution in dimension 4 in the form with the models of Zariski.
* `ModelResolutionBridge`: resolution in dimension 4 for schemes (`Singularity.ResolutionInDim p 4`) gives resolution in dimension 4 for the models of Zariski.

## Main results

* `isRegularLocalRing_of_hasRegularCenterOn`: if a valuation `V` has a regular center on a model `M`, then the local ring of each chart of `M` at the center of `V` is regular.
* `isRegularModel_of_forall_hasRegularCenterOn`: a model is regular if each valuation with a center on it has a regular center on it.
* `exists_forall_hasRegularCenterOn_of_finset`: the induction of Theorem 12.4.3, Steps 2 to 5, over a finite family of models.
* `exists_isRegularModel_of_twoModels`: Proposition 2.9.10 in each dimension, with the problem on two models over `X` as the hypothesis.
* `patchFour_of_twoModelsFour`: box C3. `TwoModelsFour p` gives `PatchFour p` (Proposition 2.9.10).
* `twoModelsFour_of_modelResolutionFour`: box C4, first part. Resolution in dimension 4 gives `TwoModelsFour p` (Proposition 2.9.11).
* `modelResolutionFour_of_twoModelsFour`: box C4, second part. `TwoModelsFour p` gives resolution in dimension 4 if local uniformization holds in dimension 4.
* `modelResolutionFour_iff_twoModelsFour`: the two statements are equivalent if local uniformization holds in dimension 4.
* `charZero_of_resolutionInDim`: box C6. In characteristic 0, resolution in dimension 4 for schemes and the bridge give `ModelResolutionFour 0`, `TwoModelsFour 0`, `PatchFour 0` and `PatchFourEmbedded 0` (Remark 2.9.12).

## The choices

The proof of Proposition 2.9.10 follows Theorem 12.4.3 of the handbook. Box C1 (`Singularity.T8Compactness.exists_finset_isProperBirational_hasRegularCenterOn`) gives finitely many models `W_1, ..., W_m`, proper and birational over `X`, such that each valuation with a center on `X` has a regular center on some `W_i`. The induction starts with `Y_0 = X`. The problem on two models for `Y_{i-1}` and `W_i` over `X` gives `Y_i`, proper and birational over `X`, such that each valuation with a regular center on `Y_{i-1}` or on `W_i` has a regular center on `Y_i`. Then each valuation with a center on `Y_m` has a center on `X`, so it has a regular center on `Y_m`. Each point of a chart of `Y_m` is the center of a valuation (`Singularity.exists_valuationSubring_of_isPrime`), and the center of a valuation on a model is unique, so `Y_m` is regular.

The handbook states the induction with the problem on two models over `S = X`. The statement `TwoModelsFour p` gives it, because `Y_{i-1}` and `W_i` are models of the same function field. The regular locus of an affine model is open by box B6 (`Singularity.T8RegularLocus.isOpen_regularCenterSet`), which box C1 uses. So `patchFour_of_twoModelsFour` has no hypothesis other than `TwoModelsFour p`.

The join of box B4 is the closure of the graph of the birational map `X_1 ⇢ X_2` in `X_1 ×_S X_2`. With the models of Zariski it is `Singularity.T8Join.join`, the set of the composita `A_1 ⊔ A_2` of the charts. It is a model, it is proper and birational over `S`, and it dominates `X_1` and `X_2` (`Singularity.T8Join.isModel_join`, `Singularity.T8Join.isProperBirational_join`). So the first part of box C4 needs no hypothesis on the join.

Resolution in characteristic 0 (Hironaka) is `Singularity.resolutionInDim_charZero` in the package `base`, which this library does not import. That statement is for schemes. The link from schemes to the models of Zariski glues the charts of a model to an integral separated scheme of finite type over `k` and takes an affine cover of the resolution. This link is not in the library, so it is the named statement `ModelResolutionBridge`. The result of box C6 takes `Singularity.ResolutionInDim 0 4` and the bridge as hypotheses.

## References

* [Har] R. Hartshorne, *Algebraic geometry*, Graduate Texts in Mathematics 52, 1977.
* [Hir64] H. Hironaka, *Resolution of singularities of an algebraic variety over a field of characteristic zero*, Annals of Mathematics 79, 1964.
* [ZS60] O. Zariski and P. Samuel, *Commutative algebra, Volume II*, 1960.
* The handbook, Volume 3, Corollary 1.3.3 and Proposition 1.4.3.
* The handbook, Volume 9, Proposition 2.9.10, Proposition 2.9.11, Remark 2.9.12, Theorem 12.4.3 and Theorem 12.4.9.
-/

open IsLocalRing

universe u

namespace Singularity.T8Bookkeeping

open T8Statements T8Models T8Compactness

/-! ### Regular centers and regular models -/

section Regular

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- If a chart `A` is contained in `V`, then the subring `T_A` of `centerSubring` is the local ring `centerLocalRing V A` of `A` at the center of `V`. -/
theorem coe_centerSubring_eq_centerLocalRing {V : ValuationSubring K} {A : Subalgebra k K}
    (hAV : ∀ a : A, (a : K) ∈ V) :
    (centerSubring V A.toSubring : Set K) = centerLocalRing V A := by
  ext z
  constructor
  · rintro ⟨a, ha, c, hc, hc1, hz⟩
    have hc0 : c ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hc1
      exact zero_ne_one hc1
    refine ⟨a, ha, c, hc, hc0, (V.valuation_le_one_iff _).mp (le_of_eq ?_), eq_div_of_mul_eq hc0 hz⟩
    rw [map_inv₀, hc1, inv_one]
  · rintro ⟨a, ha, s, hs, hs0, hsV, rfl⟩
    have hle : V.valuation s ≤ 1 := (V.valuation_le_one_iff s).mpr (hAV ⟨s, hs⟩)
    have hpos : 0 < V.valuation s := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hs0)
    have hge : 1 ≤ V.valuation s := by
      rw [← inv_le_one₀ hpos, ← map_inv₀]
      exact (V.valuation_le_one_iff _).mpr hsV
    exact ⟨a, ha, s, hs, le_antisymm hle hge, div_mul_cancel₀ a hs0⟩

/-- Let `V` have a regular center on the model `M`, and let `A` be a chart of `M` with `A ⊆ V`. Then the local ring of `A` at the center of `V` is regular. The center does not depend on the chart (`Singularity.T8Models.centerLocalRing_eq_of_isModel`). -/
theorem isRegularLocalRing_of_hasRegularCenterOn {M : Set (Subalgebra k K)} (hM : IsModel k M)
    {V : ValuationSubring K} (h : HasRegularCenterOn V M) {A : Subalgebra k K} (hA : A ∈ M)
    (hAV : ∀ a : A, (a : K) ∈ V) :
    IsRegularLocalRing (Localization.AtPrime (valuationCenter V A hAV)) := by
  obtain ⟨B, hB, hBV, hreg⟩ := h
  rw [isRegularLocalRing_localization_iff] at hreg ⊢
  have heq : centerSubring V A.toSubring = centerSubring V B.toSubring := by
    refine SetLike.coe_injective ?_
    rw [coe_centerSubring_eq_centerLocalRing hAV, coe_centerSubring_eq_centerLocalRing hBV,
      centerLocalRing_eq_of_isModel hM hA hB hAV hBV]
  rwa [heq]

/-- Equal primes give the same local ring. -/
private theorem isRegularLocalRing_atPrime_of_eq {R : Type*} [CommRing R] {I J : Ideal R}
    [I.IsPrime] [J.IsPrime] (h : I = J) (hI : IsRegularLocalRing (Localization.AtPrime I)) :
    IsRegularLocalRing (Localization.AtPrime J) := by
  subst h
  exact hI

/-- A model `Y` is regular if each valuation with a center on `Y` has a regular center on `Y`. Each prime `P` of a chart `D` is the center of a valuation `V` (Volume 3, Corollary 1.3.3), and the local ring of `D` at the center of `V` is regular. -/
theorem isRegularModel_of_forall_hasRegularCenterOn {Y : Set (Subalgebra k K)} (hY : IsModel k Y)
    (h : ∀ V : ValuationSubring K, HasCenterOn V Y → HasRegularCenterOn V Y) :
    IsRegularModel Y := by
  intro D hD P
  obtain ⟨V, -, hDV, hP⟩ :=
    @exists_valuationSubring_of_isPrime K _ D.toSubring P.asIdeal P.isPrime
  have hDV' : ∀ a : D, (a : K) ∈ V := fun a => hDV a.2
  have heq : valuationCenter V D hDV' = P.asIdeal := by
    ext a
    rw [mem_valuationCenter_iff']
    exact (hP a).symm
  exact isRegularLocalRing_atPrime_of_eq heq
    (isRegularLocalRing_of_hasRegularCenterOn hY (h V ⟨D, hD, hDV'⟩) hD hDV')

end Regular

/-! ### Box C3: the induction on the finite cover -/

section Induction

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The induction of Theorem 12.4.3, Steps 2 to 5. Assume the problem on two models over `X`. Let `L` be a finite family of models, proper and birational over `X`. Then there is a model `Y`, proper and birational over `X`, such that each valuation with a regular center on a member of `L` has a regular center on `Y`. -/
theorem exists_forall_hasRegularCenterOn_of_finset {X : Set (Subalgebra k K)} (hX : IsModel k X)
    (hE : ∀ X₁ X₂ : Set (Subalgebra k K), IsModel k X₁ → IsModel k X₂ →
      IsProperBirational X₁ X → IsProperBirational X₂ X →
        ∃ Y : Set (Subalgebra k K), IsModel k Y ∧ IsProperBirational Y X ∧
          ModelDominates Y X₁ ∧ ModelDominates Y X₂ ∧ ∀ V : ValuationSubring K,
            HasRegularCenterOn V X₁ ∨ HasRegularCenterOn V X₂ → HasRegularCenterOn V Y)
    (L : Finset (Set (Subalgebra k K)))
    (hL : ∀ W ∈ L, IsModel k W ∧ IsProperBirational W X) :
    ∃ Y : Set (Subalgebra k K), IsModel k Y ∧ IsProperBirational Y X ∧
      ∀ W ∈ L, ∀ V : ValuationSubring K, HasRegularCenterOn V W → HasRegularCenterOn V Y := by
  classical
  induction L using Finset.induction_on with
  | empty => exact ⟨X, hX, isProperBirational_refl X, by simp⟩
  | insert W L _ ih =>
    obtain ⟨Y, hY, hYX, hYL⟩ := ih fun W' hW' => hL W' (Finset.mem_insert_of_mem hW')
    obtain ⟨hW, hWX⟩ := hL W (Finset.mem_insert_self W L)
    obtain ⟨Y', hY', hY'X, -, -, hY'reg⟩ := hE Y W hY hW hYX hWX
    refine ⟨Y', hY', hY'X, fun W' hW' V hV => ?_⟩
    rcases Finset.mem_insert.mp hW' with rfl | hW'
    · exact hY'reg V (Or.inr hV)
    · exact hY'reg V (Or.inl (hYL W' hW' V hV))

/-- Proposition 2.9.10 of Volume 9 in each dimension (Theorem 12.4.3). Let `X` be a model of `K/k`. Assume that each valuation with a center on `X` has local uniformization, and that the problem on two models over `X` has a solution. Then there is a regular model, proper and birational over `X`. -/
theorem exists_isRegularModel_of_twoModels {X : Set (Subalgebra k K)} (hX : IsModel k X)
    (hLU : ∀ V : ValuationSubring K, HasCenterOn V X → HasLocalUniformization k V)
    (hE : ∀ X₁ X₂ : Set (Subalgebra k K), IsModel k X₁ → IsModel k X₂ →
      IsProperBirational X₁ X → IsProperBirational X₂ X →
        ∃ Y : Set (Subalgebra k K), IsModel k Y ∧ IsProperBirational Y X ∧
          ModelDominates Y X₁ ∧ ModelDominates Y X₂ ∧ ∀ V : ValuationSubring K,
            HasRegularCenterOn V X₁ ∨ HasRegularCenterOn V X₂ → HasRegularCenterOn V Y) :
    ∃ W : Set (Subalgebra k K), IsModel k W ∧ IsProperBirational W X ∧ IsRegularModel W := by
  obtain ⟨L, hL, hLV⟩ := exists_finset_isProperBirational_hasRegularCenterOn hX hLU
  obtain ⟨Y, hY, hYX, hYL⟩ := exists_forall_hasRegularCenterOn_of_finset hX hE L hL
  refine ⟨Y, hY, hYX, isRegularModel_of_forall_hasRegularCenterOn hY fun V hV => ?_⟩
  obtain ⟨W, hW, hVW⟩ := hLV V (hasCenterOn_of_modelDominates hYX.1 hV)
  exact hYL W hW V hVW

/-- Box C3, Proposition 2.9.10 of Volume 9 (Theorem 12.4.3): the problem on two models in dimension 4 gives the patching statement in dimension 4. -/
theorem patchFour_of_twoModelsFour {p : ℕ} (h : TwoModelsFour.{u} p) : PatchFour.{u} p := by
  intro k K _ _ _ _ hK htr X hX hLU
  exact exists_isRegularModel_of_twoModels hX hLU fun X₁ X₂ hX₁ hX₂ hX₁X hX₂X => h k K hK htr X X₁ X₂ hX hX₁ hX₂ hX₁X hX₂X

/-- `TwoModelsFour p` gives the embedded form `PatchFourEmbedded p` too. -/
theorem patchFourEmbedded_of_twoModelsFour {p : ℕ} (h : TwoModelsFour.{u} p) :
    PatchFourEmbedded.{u} p :=
  patchFourEmbedded_of_patchFour (patchFour_of_twoModelsFour h)

end Induction

/-! ### Box C4: resolution in dimension 4 -/

/-- Resolution in dimension 4 for the models of Zariski. Let `k` be a field of characteristic `p`, and let `K` be a function field of transcendence degree 4 over `k`. Then each model of `K/k` has a regular model that is proper and birational over it. This is open for each prime `p`. -/
def ModelResolutionFour (p : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [CharP k p] [Field K] [Algebra k K], IsFunctionField k K →
    Algebra.trdeg k K = 4 → ∀ M : Set (Subalgebra k K), IsModel k M →
      ∃ W : Set (Subalgebra k K), IsModel k W ∧ IsProperBirational W M ∧ IsRegularModel W

/-- Box C4, first part (Proposition 2.9.11 of Volume 9). Resolution in dimension 4 gives the problem on two models in dimension 4. Resolve the join `Γ` of `X₁` and `X₂` (box B4). The join is proper over `S`, so the resolution `Y` is proper over `S`, and each valuation with a center on `S` has a regular center on `Y`. -/
theorem twoModelsFour_of_modelResolutionFour {p : ℕ} (h : ModelResolutionFour.{u} p) :
    TwoModelsFour.{u} p := by
  intro k K _ _ _ _ hK htr S X₁ X₂ _ hX₁ hX₂ hX₁S hX₂S
  obtain ⟨Y, hY, hYΓ, hYreg⟩ := h k K hK htr _ (T8Join.isModel_join hX₁ hX₂)
  have hYS : IsProperBirational Y S :=
    isProperBirational_trans hYΓ (T8Join.isProperBirational_join hX₁S hX₂S)
  refine ⟨Y, hY, hYS, modelDominates_trans hYΓ.1 (T8Join.modelDominates_join_left X₁ X₂),
    modelDominates_trans hYΓ.1 (T8Join.modelDominates_join_right X₁ X₂), fun V hV => ?_⟩
  refine hasRegularCenterOn_of_isRegularModel hYreg (hYS.2 V ?_)
  rcases hV with ⟨B, hB, hBV, -⟩ | ⟨B, hB, hBV, -⟩
  · exact hasCenterOn_of_modelDominates hX₁S.1 ⟨B, hB, hBV⟩
  · exact hasCenterOn_of_modelDominates hX₂S.1 ⟨B, hB, hBV⟩

/-- Resolution in dimension 4 gives the patching statement in dimension 4, with no hypothesis of local uniformization. -/
theorem patchFour_of_modelResolutionFour {p : ℕ} (h : ModelResolutionFour.{u} p) :
    PatchFour.{u} p :=
  fun k K _ _ _ _ hK htr M hM _ => h k K hK htr M hM

/-- The patching statement in dimension 4 gives resolution in dimension 4 if local uniformization holds in dimension 4. A valuation with a center on a model contains `k`, so it is a valuation of `K/k`. -/
theorem modelResolutionFour_of_patchFour {p : ℕ} (hLU : LocalUniformizationInDim.{u} p 4)
    (h : PatchFour.{u} p) : ModelResolutionFour.{u} p := by
  intro k K _ _ _ _ hK htr M hM
  refine h k K hK htr M hM fun V hV => ?_
  let _ : Algebra k V :=
    ((algebraMap k K).codRestrict V.toSubring (algebraMap_mem_of_hasCenterOn hV)).toAlgebra
  have _ : IsScalarTower k V K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hLU k K hK htr V

/-- Box C4, second part. If local uniformization holds in dimension 4, then the problem on two models in dimension 4 gives resolution in dimension 4. The proof uses box C3. -/
theorem modelResolutionFour_of_twoModelsFour {p : ℕ} (hLU : LocalUniformizationInDim.{u} p 4)
    (h : TwoModelsFour.{u} p) : ModelResolutionFour.{u} p :=
  modelResolutionFour_of_patchFour hLU (patchFour_of_twoModelsFour h)

/-- Box C4. If local uniformization holds in dimension 4, then resolution in dimension 4 and the problem on two models in dimension 4 are equivalent (Proposition 2.9.11 of Volume 9). -/
theorem modelResolutionFour_iff_twoModelsFour {p : ℕ}
    (hLU : LocalUniformizationInDim.{u} p 4) :
    ModelResolutionFour.{u} p ↔ TwoModelsFour.{u} p :=
  ⟨twoModelsFour_of_modelResolutionFour, modelResolutionFour_of_twoModelsFour hLU⟩

/-! ### Box C6: characteristic 0 -/

/-- The link from schemes to the models of Zariski in dimension 4, as a named statement: for each `p`, resolution of varieties of dimension at most 4 over fields of characteristic `p` (`Singularity.ResolutionInDim p 4`) gives `ModelResolutionFour p`. The charts of a model glue to an integral separated scheme of finite type over `k`, and an affine cover of a resolution gives a regular model. The library does not prove this link. -/
def ModelResolutionBridge : Prop :=
  ∀ p : ℕ, ResolutionInDim.{u} p 4 → ModelResolutionFour.{u} p

/-- Box C6 (Remark 2.9.12 of Volume 9). In characteristic 0, resolution in dimension 4 for schemes gives resolution in dimension 4 for the models of Zariski, the problem on two models and both forms of the patching statement. The hypotheses are `Singularity.ResolutionInDim 0 4` and the bridge `ModelResolutionBridge`. The first hypothesis is the theorem of Hironaka, `Singularity.resolutionInDim_charZero` in the package `base`. -/
theorem charZero_of_resolutionInDim (hres : ResolutionInDim.{u} 0 4)
    (hbridge : ModelResolutionBridge.{u}) :
    ModelResolutionFour.{u} 0 ∧ TwoModelsFour.{u} 0 ∧ PatchFour.{u} 0 ∧
      PatchFourEmbedded.{u} 0 := by
  have hM : ModelResolutionFour.{u} 0 := hbridge 0 hres
  have hP : PatchFour.{u} 0 := patchFour_of_modelResolutionFour hM
  exact ⟨hM, twoModelsFour_of_modelResolutionFour hM, hP, patchFourEmbedded_of_patchFour hP⟩

end Singularity.T8Bookkeeping
