/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8QPChartValues
import Singularity.Valuation.T8BridgeModel

/-!
# The local rings of a quasi-projective scheme over a model

This file is a part of the Lean work on Target T8. It is step B6 of the plan for the projective bridge (milestone S16, issue #686), the output side. Let `U` be a model of `K/k` and let `σ : W ⟶ X_U` be a universally closed map of integral schemes to the scheme of `U`, that is the identity in `K` on the stalks, such that `W` is quasi-projective over `k` (the output of the kernel K1, `WeakPrincipalizationFourQP`). Then the local rings of `W` at the centers of the valuations with a center on `U` are the local rings of the model `extendModel U T'` for a finite set `T' ⊆ K` with `1 ∈ T'`. This is the join of `U` with the projective closure of `Spec k[T']`.

## Main results

* `centerLocalRing_eq_of_localization`: a subring `L` of `K` that is dominated by `V` and is a localization of a chart `C ⊆ D ⊆ L` is the local ring of `D` at the center of `V`.
* `exists_extendModel_localRings`: the statement above. For each valuation `V` with a center on `U`, there is a point `w` of `W` such that `V` dominates the stalk of `W` at `w`, `V` has a center on `extendModel U T'`, and the local ring of each chart of `extendModel U T'` in `V` at the center of `V` is the stalk of `W` at `w`.

## The choices

The plan stated the result as `join(U, projModel T')`. The repository writes this join as `extendModel U T'` with `1 ∈ T'`, which is the form that B3 (`lemmaSix_model`) uses. The local rings are given at the centers of the valuations with a center on `U`, since only these enter the bridge. The plan asked for a lemma of Veronese type; the finite data of `Singularity.Algebra.GradedAway` replace it (see `Singularity/Valuation/T8QPChartValues.lean`).

## References

* The handbook, Volume 9, Section 12.7.
* [ZS60] O. Zariski and P. Samuel, *Commutative Algebra*, Volume II, Chapter VI, Section 17.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity.T8QPModelOutput

open T8Statements T8Models T8ModelSchemeData T8ModelSchemeSeparated T8TraceIdeal T8BridgeProper
  T8ModelSchemeCenter T8SchemeCharts T8BridgeModel T8Compactness T8QPChartValues

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- **A localization of a chart is the local ring at the center.** Let `L ⊆ V` be a subset of `K` that is closed under products, such that each `s ∈ L` with `s ≠ 0` and `s⁻¹ ∈ V` has `s⁻¹ ∈ L`. Let `C ≤ D` be subalgebras with `D ⊆ L`, such that each element of `L` is a fraction `a / b` with `a, b ∈ C`, `b ≠ 0` and `b⁻¹ ∈ L`. Then `L` is the local ring of `D` at the center of `V`. -/
theorem centerLocalRing_eq_of_localization {V : ValuationSubring K} {L : Set K}
    {C D : Subalgebra k K} (hDL : (D : Set K) ⊆ L) (hCD : C ≤ D) (hLV : ∀ z ∈ L, z ∈ V)
    (hmul : ∀ x ∈ L, ∀ y ∈ L, x * y ∈ L) (hinv : ∀ s ∈ L, s ≠ 0 → s⁻¹ ∈ V → s⁻¹ ∈ L)
    (hfrac : ∀ z ∈ L, ∃ a ∈ C, ∃ b ∈ C, b ≠ 0 ∧ b⁻¹ ∈ L ∧ z = a / b) :
    centerLocalRing V D = L := by
  ext z
  constructor
  · rintro ⟨a, ha, s, hs, hs0, hsV, rfl⟩
    rw [div_eq_mul_inv]
    exact hmul _ (hDL ha) _ (hinv s (hDL hs) hs0 hsV)
  · intro hz
    obtain ⟨a, ha, b, hb, hb0, hbL, rfl⟩ := hfrac z hz
    exact ⟨a, hCD ha, b, hCD hb, hb0, hLV _ hbL, rfl⟩

/-- **The output side of the projective bridge.** Let `U` be a model of `K/k`, and let `σ : W ⟶ X_U` be a universally closed map of integral schemes to the scheme of `U`, that is the identity in `K` on the stalks. Let `W` be quasi-projective over `k`, with the structure map `σ` followed by the structure map of `X_U`. Then there is a finite set `T' ⊆ K` with `1 ∈ T'` such that for each valuation `V` with a center on `U` there is a point `w` of `W` with these properties:
* `V` dominates the stalk of `W` at `w`;
* `V` has a center on the model `extendModel U T'`;
* for each chart `D` of `extendModel U T'` in `V`, the local ring of `D` at the center of `V` is the stalk of `W` at `w`.

The proof takes the chart `B ⊔ k[T' / t]` with `B ⊆ V` a chart of `U` and `t` from `exists_finset_localRings` at `w`. The stalk at `w` contains `B` (`exists_center_modelCenter`) and `k[T' / t]`, and it is a localization of `k[T' / t]`. -/
theorem exists_extendModel_localRings {M : Set (Subalgebra k K)} (hM : IsModel k M) (A₀ : M)
    {W : Scheme.{u}} [IsIntegral W] {eW : W.functionField ≃+* K} {σ : W ⟶ modelScheme hM}
    [UniversallyClosed σ]
    (hσ : IsKMap (stalkValue eW) (stalkValue (modelFunctionFieldEquiv hM A₀)) σ)
    (hqp : IsQuasiProjectiveOver k W (σ ≫ modelToSpec hM)) :
    ∃ T' : Finset K, (1 : K) ∈ T' ∧ ∀ V : ValuationSubring K, HasCenterOn V M →
      ∃ w : W, Dominates V (stalkValue eW w) ∧ HasCenterOn V (extendModel M T') ∧
        ∀ D ∈ extendModel M T', (∀ d : D, (d : K) ∈ V) →
          centerLocalRing V D = Set.range (stalkValue eW w) := by
  obtain ⟨A, _, _, 𝒜, _, i, hfin, himm, hcomp⟩ := hqp
  have hk : IsCompatible (i ≫ projStructureMap k 𝒜) eW := by
    rw [hcomp]
    exact isCompatible_comp_of_isKMap (isCompatible_modelToSpec hM A₀) hσ
  obtain ⟨T', h1, hT'⟩ := exists_finset_localRings hk
  refine ⟨T', h1, fun V hV => ?_⟩
  obtain ⟨B, hB, hBV⟩ := hV
  obtain ⟨w, -, hdom, hsub, -⟩ := exists_center_modelCenter hM A₀ hσ ⟨B, hB⟩ V hBV
  obtain ⟨t, ht, ht0, hCL, hfrac⟩ := hT' w
  set L := Set.range (stalkValue eW w)
  have hLV : ∀ z ∈ L, z ∈ V := by
    rintro _ ⟨y, rfl⟩
    exact hdom.1 y
  have hmul : ∀ x ∈ L, ∀ y ∈ L, x * y ∈ L := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a * b, map_mul _ a b⟩
  have hinv : ∀ s ∈ L, s ≠ 0 → s⁻¹ ∈ V → s⁻¹ ∈ L := by
    rintro _ ⟨y, rfl⟩ hs0 hsV
    by_cases hy : IsUnit y
    · obtain ⟨u, rfl⟩ := hy
      exact ⟨↑u⁻¹, (inv_eq_of_mul_eq_one_right (by rw [← map_mul, Units.mul_inv, map_one])).symm⟩
    · exfalso
      have hu : IsUnit (⟨stalkValue eW w y, hdom.1 y⟩ : V) :=
        IsUnit.of_mul_eq_one ⟨_, hsV⟩ (Subtype.ext (mul_inv_cancel₀ hs0))
      have h1 : V.valuation (stalkValue eW w y) = 1 := (V.valuation_eq_one_iff _).mp hu
      have h2 := hdom.2 y hy
      rw [h1] at h2
      exact lt_irrefl _ h2
  have hBL : (B : Set K) ⊆ L := fun b hb =>
    RingHom.mem_range.mp (hsub ⟨b, hb, 1, one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem V,
      (div_one b).symm⟩)
  let Ls : Subalgebra k K :=
    { (stalkValue eW w).range with
      algebraMap_mem' := fun c => hCL ((projectiveChart k T' t).algebraMap_mem c) }
  have hD₀L : ((B ⊔ projectiveChart k T' t : Subalgebra k K) : Set K) ⊆ L := by
    have hle : B ⊔ projectiveChart k T' t ≤ Ls := sup_le (fun b hb => hBL hb) (fun c hc => hCL hc)
    exact fun z hz => hle hz
  have hcenter : centerLocalRing V (B ⊔ projectiveChart k T' t) = L :=
    centerLocalRing_eq_of_localization hD₀L le_sup_right hLV hmul hinv hfrac
  have hD₀V : ∀ d : (B ⊔ projectiveChart k T' t : Subalgebra k K), (d : K) ∈ V :=
    fun d => hLV _ (hD₀L d.2)
  have hD₀ : B ⊔ projectiveChart k T' t ∈ extendModel M T' := ⟨B, hB, t, ht, ht0, rfl⟩
  refine ⟨w, hdom, ⟨_, hD₀, hD₀V⟩, fun D hD hDV => ?_⟩
  rw [centerLocalRing_eq_of_isModel (isModel_extendModel hM h1) hD hD₀ hDV hD₀V, hcenter]

end Singularity.T8QPModelOutput
