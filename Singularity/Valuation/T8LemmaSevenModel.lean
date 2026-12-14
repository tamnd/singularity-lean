/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8BridgeGlue
import Singularity.Valuation.T8NagataExtend
import Singularity.Valuation.T8BlowupModelScale

/-!
# Lemma 12.7.7 for models

This file is a part of the Lean work on Target T8. It proves step B4 of the plan for the projective bridge `Singularity.T8KernelsQP.WeakPrincipalizationProjBridge` of box S5b of milestone S16 (#686).

Lemma 12.7.7 of Volume 9 of the handbook says this. Let `V` be a Noetherian scheme, let `Ũ ⊆ V` be open, let `G` be closed in `Ũ` with closure `Ḡ` in `V`, and let `H ⊆ 𝒪_Ũ` be a coherent ideal with `V(H) ⊆ G`. Then `H` extends to a coherent ideal `H'` on `V` with `H'|_Ũ = H` and `H' = 𝒪_V` outside `Ḡ`. The handbook takes `H' = H^♯ + I_Ḡ^n`, where `H^♯` is the preimage of `j_* H`.

In the language of models, `X` is a model, `Ũ` is a model `U` with `HasLocalRingsIn U X`, and the ideal is an ideal sheaf `J` on `U` with `J D ⊆ D` for each chart `D`. The closed set `G` is the non-principal locus `N` of a finite set `F ⊆ K` on `U`, and `Ḡ` is its closure `Z` in `X` (`T8RemovalModel.IsInNonPrincipalClosure`). The hypothesis `V(J) ⊆ N` says that `1` is in the ideal of `J` at each center on `U` where `F` is principal.

## The proof

1. The open set `X \ Z` is the union of the basic open sets `D(s) = Spec C[1/s]`, for the charts `C` of `X` and the elements `s` of a finite set `S_C ⊆ C` (`T8BridgeGlue.exists_finset_basicOpen`). These charts have their local rings in `X` (`exists_complementCharts`). Here the file uses `C[1/s]` and not its normalization, so the charts of `X` need not be integrally closed.
2. The model `U ∪ X°` is an open submodel of `X`. On it, glue `J` on the charts of `U` with the unit ideal `{1}` on the other charts (`glueIdeal`). This is an ideal sheaf, because `V(J) ⊆ N ⊆ Z` (`isIdealSheaf_glueIdeal`).
3. Extend this ideal sheaf to `X` with Vojta, Lemma 1.2 (`T8Nagata.exists_extension_idealSheaf`). The extension `J'` has `J' C ⊆ C`, it is `J` at the centers on `U`, and it is the unit ideal at the centers on `X°`, that is, outside `Z`.

The file then compares the blowups. The blowup of `X` along `J'` is, over `U`, the blowup of `U` along `J` (`hasLocalRingsIn_blowupModel_of_spanAt_eq`), and outside `Z` it has the local rings of `X` (`centerLocalRing_blowupModel_eq_of_one_mem`).

## Main definitions

* `awayChart C s`: the chart `C[1/s]` of the basic open set `D(s)` of `Spec C`.
* `glueIdeal U J`: the ideal sheaf `J` on the charts of `U` and `{1}` on the other charts.

## Main results

* `exists_complementCharts`: the open set `X \ Z` as a finite set of charts with their local rings in `X`.
* `isInNonPrincipalClosure_of_not_isPrincipalAtCenter`: `N ⊆ Z`.
* `lemmaSeven_model_of_closure`: Lemma 12.7.7 for models, with the hypothesis `V(J) ∩ (Ũ \ Z) = ∅`.
* `lemmaSeven_model`: Lemma 12.7.7 for models, with the hypothesis `V(J) ⊆ N`.
* `hasLocalRingsIn_blowupModel_of_spanAt_eq`, `centerLocalRing_blowupModel_eq_of_spanAt_eq`: over `U`, the blowup of `X` along `J'` is the blowup of `U` along `J`.
* `centerLocalRing_blowupModel_eq_of_one_mem`: where `J'` is the unit ideal, the blowup of `X` along `J'` does not change `X`.
* `lemmaSeven_blowupModel`: the statement for the blowups that step B7 uses.

## The statement of the plan

The plan states the result as "`J̄ = ext(J) + I_Z^m` extends `J` to `X` with `V(J̄) ⊆ Z`". The file proves this statement, with one change in the construction. The file does not add a power of the ideal of `Z`. It extends the ideal sheaf from the open set `Ũ ∪ (X \ Z)`, with the unit ideal on `X \ Z`. The extension is then the unit ideal outside `Z` with no other term. So the lemmas `exists_pow_mul_mem` and `nonPrincipalIdeal` of the plan are not necessary, and `exists_complementModel` is replaced by `exists_complementCharts`, which does not need integrally closed charts. The statement `V(J̄) ⊆ Z` is the statement that `1` is in the ideal of `J̄` at each center on `X` outside `Z`. The equality `J̄|_Ũ = J` is the equality of the ideals at each center on `U`.

## References

* The handbook, Volume 9, Lemma 12.7.7 and Section 12.14.
* P. Vojta, *Nagata's embedding theorem*, arXiv 0706.1907, Lemma 1.2.
-/

open scoped Pointwise

universe u

namespace Singularity.T8LemmaSevenModel

open T8Statements T8Models T8Join T8Reductions T8FundamentalRoute T8Completion
  T8CompactnessIdeal T8Compactness T8RemovalModel T8Nagata T8BridgeGlue

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-! ### The open set `X \ Z` -/

section Complement

/-- The chart `C[1/s]` of the basic open set `D(s)` of `Spec C`. -/
def awayChart (C : Subalgebra k K) (s : K) : Subalgebra k K :=
  C ⊔ Algebra.adjoin k (({s⁻¹} : Finset K) : Set K)

/-- A valuation contains `C[1/s]` if and only if it contains `C` and `1/s`. -/
theorem forall_mem_awayChart_iff {C : Subalgebra k K} {s : K} {V : ValuationSubring K} :
    (∀ d : awayChart C s, (d : K) ∈ V) ↔ (∀ c : C, (c : K) ∈ V) ∧ s⁻¹ ∈ V := by
  constructor
  · intro h
    exact ⟨fun c => h ⟨c, Algebra.mem_sup_left c.2⟩,
      h ⟨s⁻¹, Algebra.mem_sup_right (Algebra.subset_adjoin (by simp))⟩⟩
  · rintro ⟨hC, hs⟩
    refine sup_subset_valuationSubring hC
      (forall_mem_adjoin (fun c => hC ⟨_, C.algebraMap_mem c⟩) fun y hy => ?_)
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hy
    rw [hy]
    exact hs

/-- Let `s ∈ C` be nonzero. If `V` contains `C[1/s]`, then `C[1/s]` and `C` have the same local ring at the center of `V`. So `D(s)` is an open set of `Spec C`. -/
theorem centerLocalRing_awayChart {C : Subalgebra k K} {s : K} (hs : s ∈ C) (hs0 : s ≠ 0)
    {V : ValuationSubring K} (hV : ∀ d : awayChart C s, (d : K) ∈ V) :
    centerLocalRing V (awayChart C s) = centerLocalRing V C := by
  have hI : ∀ y ∈ ({s⁻¹} : Finset K), y ≠ 0 ∧ y⁻¹ ∈ C := by
    intro y hy
    rw [Finset.mem_singleton.mp hy, inv_inv]
    exact ⟨inv_ne_zero hs0, hs⟩
  exact centerLocalRing_eq_of_le le_sup_left fun x hx =>
    sup_adjoin_le_centerLocalSubalgebra hI hV hx

/-- **The open set `X \ Z`.** Let `X` be a model, let `U` be a model with its local rings in `X`, and let `Z` be the closure in `X` of the non-principal locus of `F` on `U`. Then there is a finite set `X°` of affine models with these properties.
* `X°` has its local rings in `X`.
* No valuation that contains a chart of `X°` is in `Z`.
* Each valuation that contains a chart of `X` and is not in `Z` contains a chart of `X°`.

The charts are the charts `C[1/s]` of `T8BridgeGlue.exists_finset_basicOpen`. The charts of `X` need not be integrally closed. -/
theorem exists_complementCharts {U X : Set (Subalgebra k K)} {F : Finset K} (hX : IsModel k X)
    (hU : IsModel k U) (hUX : HasLocalRingsIn U X) :
    ∃ X₀ : Set (Subalgebra k K), X₀.Finite ∧ (∀ D ∈ X₀, IsAffineModel D) ∧
      HasLocalRingsIn X₀ X ∧
      (∀ V : ValuationSubring K, ∀ D ∈ X₀, (∀ d : D, (d : K) ∈ V) →
        ¬ IsInNonPrincipalClosure V U X F) ∧
      ∀ V : ValuationSubring K, ∀ C ∈ X, (∀ c : C, (c : K) ∈ V) →
        ¬ IsInNonPrincipalClosure V U X F → ∃ D ∈ X₀, ∀ d : D, (d : K) ∈ V := by
  classical
  choose! S hS hSiff using fun C (hC : C ∈ X) => exists_finset_basicOpen (F := F) hX hU hUX hC
  set X₀ : Set (Subalgebra k K) := ⋃ C ∈ X, ⋃ s ∈ S C, {awayChart C s} with hX₀
  have hmem : ∀ D, D ∈ X₀ ↔ ∃ C ∈ X, ∃ s ∈ S C, D = awayChart C s := by
    intro D
    simp only [hX₀, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
  refine ⟨X₀, ?_, ?_, ?_, ?_, ?_⟩
  · exact hX.2.1.biUnion fun C _ => (S C).finite_toSet.biUnion fun s _ => Set.finite_singleton _
  · intro D hD
    obtain ⟨C, hC, s, -, rfl⟩ := (hmem D).mp hD
    exact isAffineModel_sup (hX.2.2.1 C hC) (Subalgebra.fg_adjoin_finset _)
  · intro D hD V hDV
    obtain ⟨C, hC, s, hs, rfl⟩ := (hmem D).mp hD
    exact ⟨C, hC, (forall_mem_awayChart_iff.mp hDV).1,
      centerLocalRing_awayChart (hS C hC s hs).1 (hS C hC s hs).2 hDV⟩
  · intro V D hD hDV
    obtain ⟨C, hC, s, hs, rfl⟩ := (hmem D).mp hD
    obtain ⟨hCV, hsV⟩ := forall_mem_awayChart_iff.mp hDV
    exact (hSiff C hC V hCV).mpr ⟨s, hs, hsV⟩
  · intro V C hC hCV hn
    obtain ⟨s, hs, hsV⟩ := (hSiff C hC V hCV).mp hn
    exact ⟨awayChart C s, (hmem _).mpr ⟨C, hC, s, hs, rfl⟩,
      forall_mem_awayChart_iff.mpr ⟨hCV, hsV⟩⟩

/-- **`N ⊆ Z`.** If `F` is not principal at the center of `V` on a chart of `U`, then the center of `V` on `X` is in the closure `Z` of the non-principal locus. -/
theorem isInNonPrincipalClosure_of_not_isPrincipalAtCenter {U X : Set (Subalgebra k K)}
    {F : Finset K} (hUX : HasLocalRingsIn U X) {V : ValuationSubring K} {D : Subalgebra k K}
    (hD : D ∈ U) (hDV : ∀ d : D, (d : K) ∈ V) (hn : ¬ IsPrincipalAtCenter V D F) :
    IsInNonPrincipalClosure V U X F := by
  obtain ⟨C, hC, hCV, -⟩ := hUX D hD V hDV
  exact ⟨V, ⟨D, hD, hDV, hn⟩, C, hC, C, hC, hCV, hCV, fun _ h => h⟩

/-- A finite nonempty set of affine models with its local rings in a model is a model. Two of its charts have the same local ring as charts of `X`, and `X` is separated. -/
theorem isModel_of_hasLocalRingsIn {W X : Set (Subalgebra k K)} (hX : IsModel k X)
    (hne : W.Nonempty) (hfin : W.Finite) (haff : ∀ D ∈ W, IsAffineModel D)
    (hWX : HasLocalRingsIn W X) : IsModel k W := by
  refine ⟨hne, hfin, haff, fun D hD D' hD' V hDV hD'V => ?_⟩
  obtain ⟨C, hC, hCV, hDC⟩ := hWX D hD V hDV
  obtain ⟨C', hC', hC'V, hD'C'⟩ := hWX D' hD' V hD'V
  calc (D : Set K) ⊆ centerLocalRing V D := Monomialization.subset_centerLocalRing V D
    _ = centerLocalRing V C := hDC
    _ = centerLocalRing V C' := centerLocalRing_eq_of_isModel hX hC hC' hCV hC'V
    _ = centerLocalRing V D' := hD'C'.symm

end Complement

/-! ### The glued ideal sheaf -/

section Glue

open Classical in
/-- The ideal sheaf `J` on the charts of `U`, and the unit ideal `{1}` on the other charts. -/
noncomputable def glueIdeal (U : Set (Subalgebra k K)) (J : Subalgebra k K → Finset K) :
    Subalgebra k K → Finset K :=
  fun D => if D ∈ U then J D else {1}

theorem glueIdeal_of_mem {U : Set (Subalgebra k K)} {J : Subalgebra k K → Finset K}
    {D : Subalgebra k K} (h : D ∈ U) : glueIdeal U J D = J D := by
  simp [glueIdeal, h]

theorem glueIdeal_of_not_mem {U : Set (Subalgebra k K)} {J : Subalgebra k K → Finset K}
    {D : Subalgebra k K} (h : D ∉ U) : glueIdeal U J D = {1} := by
  simp [glueIdeal, h]

/-- **The glued ideal sheaf.** Let `U` and `X°` have their local rings in the model `X`, and let no valuation that contains a chart of `X°` be in `Z`. Let `J` be an ideal sheaf on `U` with `J D ⊆ D`, and let `J` be the unit ideal at each center on `U` outside `Z`. Then `J` on `U` and `{1}` on `X°` form an ideal sheaf on `U ∪ X°`, and its sets are in the charts.

Let `V` contain a chart `D` of `U` and a chart `E` of `X°`. Then `V` is not in `Z`. So `1` is in the ideal of `J D` at the center of `V`. Also `J D ⊆ D`, and `D` and `E` have the same local ring, so `J D` is in the ideal that `1` generates on `E`. -/
theorem isIdealSheaf_glueIdeal {U X X₀ : Set (Subalgebra k K)} {F : Finset K} (hX : IsModel k X)
    (hUX : HasLocalRingsIn U X) (hX₀X : HasLocalRingsIn X₀ X)
    (hX₀Z : ∀ V : ValuationSubring K, ∀ D ∈ X₀, (∀ d : D, (d : K) ∈ V) →
      ¬ IsInNonPrincipalClosure V U X F)
    {J : Subalgebra k K → Finset K} (hJ : IsIdealSheaf U J) (hJU : ∀ D ∈ U, (J D : Set K) ⊆ D)
    (hJZ : ∀ V : ValuationSubring K, ∀ D ∈ U, (∀ d : D, (d : K) ∈ V) →
      ¬ IsInNonPrincipalClosure V U X F → (1 : K) ∈ spanAt V D (J D)) :
    IsIdealSheaf (U ∪ X₀) (glueIdeal U J) ∧ ∀ D ∈ U ∪ X₀, (glueIdeal U J D : Set K) ⊆ D := by
  refine ⟨⟨fun D _ => ?_, fun V D hD D' hD' hDV hD'V g hg => ?_⟩, fun D _ x hx => ?_⟩
  · by_cases hDU : D ∈ U
    · rw [glueIdeal_of_mem hDU]
      exact hJ.1 D hDU
    · rw [glueIdeal_of_not_mem hDU]
      exact ⟨1, Finset.mem_singleton_self 1, one_ne_zero⟩
  · by_cases hDU : D ∈ U <;> by_cases hD'U : D' ∈ U
    · rw [glueIdeal_of_mem hDU] at hg
      rw [glueIdeal_of_mem hD'U]
      exact hJ.2 V D hDU D' hD'U hDV hD'V g hg
    · rw [glueIdeal_of_mem hDU] at hg
      rw [glueIdeal_of_not_mem hD'U]
      have hD'0 : D' ∈ X₀ := hD'.resolve_left hD'U
      obtain ⟨C, hC, hCV, hDC⟩ := hUX D hDU V hDV
      have hloc : centerLocalRing V D = centerLocalRing V D' :=
        hDC.trans (centerLocalRing_eq_of_hasLocalRingsIn hX hX₀X hC hD'0 hCV hD'V)
      have hgD' : g ∈ centerLocalRing V D' :=
        hloc ▸ Monomialization.subset_centerLocalRing V D (hJU D hDU hg)
      have h := mul_mem_spanAt hgD' (mem_spanAt_of_mem (Finset.mem_singleton_self (1 : K)))
      rwa [mul_one] at h
    · rw [glueIdeal_of_not_mem hDU, Finset.mem_singleton] at hg
      rw [glueIdeal_of_mem hD'U, hg]
      exact hJZ V D' hD'U hD'V (hX₀Z V D (hD.resolve_left hDU) hDV)
    · rw [glueIdeal_of_not_mem hDU] at hg
      rw [glueIdeal_of_not_mem hD'U]
      exact mem_spanAt_of_mem hg
  · by_cases hDU : D ∈ U
    · rw [glueIdeal_of_mem hDU] at hx
      exact hJU D hDU hx
    · rw [glueIdeal_of_not_mem hDU, Finset.coe_singleton, Set.mem_singleton_iff] at hx
      rw [hx]
      exact D.one_mem

end Glue

/-! ### Lemma 12.7.7 -/

section LemmaSeven

/-- **Lemma 12.7.7 for models, with the hypothesis outside `Z`.** Let `X` be a model, let `U` be a model with its local rings in `X`, and let `Z` be the closure in `X` of the non-principal locus of `F` on `U`. Let `J` be an ideal sheaf on `U` with `J D ⊆ D` for each chart `D`, and let `J` be the unit ideal at each center on `U` outside `Z`. Then there is an ideal sheaf `J'` on `X` with these properties.
1. `J' C ⊆ C` for each chart `C` of `X`.
2. `J'` extends `J`: at each center on `U`, `J'` and `J` generate the same ideal.
3. `V(J') ⊆ Z`: at each center on `X` outside `Z`, `J'` is the unit ideal.

Glue `J` with the unit ideal on the charts `X°` of `X \ Z` (`isIdealSheaf_glueIdeal`), and extend the result from `U ∪ X°` to `X` with Vojta, Lemma 1.2 (`T8Nagata.exists_extension_idealSheaf`). -/
theorem lemmaSeven_model_of_closure {U X : Set (Subalgebra k K)} {F : Finset K}
    (hX : IsModel k X) (hU : IsModel k U) (hUX : HasLocalRingsIn U X)
    {J : Subalgebra k K → Finset K} (hJ : IsIdealSheaf U J) (hJU : ∀ D ∈ U, (J D : Set K) ⊆ D)
    (hJZ : ∀ V : ValuationSubring K, ∀ D ∈ U, (∀ d : D, (d : K) ∈ V) →
      ¬ IsInNonPrincipalClosure V U X F → (1 : K) ∈ spanAt V D (J D)) :
    ∃ J' : Subalgebra k K → Finset K, (IsIdealSheaf X J' ∧ ∀ C ∈ X, (J' C : Set K) ⊆ C) ∧
      (∀ V : ValuationSubring K, ∀ C ∈ X, ∀ D ∈ U, (∀ c : C, (c : K) ∈ V) →
        (∀ d : D, (d : K) ∈ V) → spanAt V C (J' C) = spanAt V D (J D)) ∧
      ∀ V : ValuationSubring K, ¬ IsInNonPrincipalClosure V U X F → ∀ C ∈ X,
        (∀ c : C, (c : K) ∈ V) → (1 : K) ∈ spanAt V C (J' C) := by
  obtain ⟨X₀, hX₀f, hX₀a, hX₀X, hX₀Z, hX₀c⟩ := exists_complementCharts (F := F) hX hU hUX
  have hWX : HasLocalRingsIn (U ∪ X₀) X := by
    rintro D (hD | hD) V hDV
    · exact hUX D hD V hDV
    · exact hX₀X D hD V hDV
  have hW : IsModel k (U ∪ X₀) := by
    refine isModel_of_hasLocalRingsIn hX hU.1.inl (hU.2.1.union hX₀f) ?_ hWX
    rintro D (hD | hD)
    · exact hU.2.2.1 D hD
    · exact hX₀a D hD
  obtain ⟨hI, hIW⟩ := isIdealSheaf_glueIdeal hX hUX hX₀X hX₀Z hJ hJU hJZ
  obtain ⟨J', hJ', hJ'C, hJ'eq⟩ := exists_extension_idealSheaf hX hW hWX hI hIW
  refine ⟨J', ⟨hJ', hJ'C⟩, fun V C hC D hD hCV hDV => ?_, fun V hn C hC hCV => ?_⟩
  · rw [hJ'eq V C hC D (Or.inl hD) hCV hDV, glueIdeal_of_mem hD]
  · obtain ⟨D, hD, hDV⟩ := hX₀c V C hC hCV hn
    rw [hJ'eq V C hC D (Or.inr hD) hCV hDV]
    by_cases hDU : D ∈ U
    · rw [glueIdeal_of_mem hDU]
      exact hJZ V D hDU hDV hn
    · rw [glueIdeal_of_not_mem hDU]
      exact mem_spanAt_of_mem (Finset.mem_singleton_self 1)

/-- **Lemma 12.7.7 for models (step B4).** Let `X` be a model, let `U` be a model with its local rings in `X`, let `F ⊆ K` be finite, and let `Z` be the closure in `X` of the locus `N` in `U` where `F` is not principal. Let `J` be an ideal sheaf on `U` with `J D ⊆ D` for each chart `D`, and with `V(J) ⊆ N`: `J` is the unit ideal at each center on `U` where `F` is principal. Then there is an ideal sheaf `J'` on `X` with these properties.
1. `J' C ⊆ C` for each chart `C` of `X`.
2. `J'` extends `J`: at each center on `U`, `J'` and `J` generate the same ideal.
3. `V(J') ⊆ Z`: at each center on `X` outside `Z`, `J'` is the unit ideal.

This follows from `lemmaSeven_model_of_closure`, because `N ⊆ Z`. -/
theorem lemmaSeven_model {U X : Set (Subalgebra k K)} {F : Finset K} (hX : IsModel k X)
    (hU : IsModel k U) (hUX : HasLocalRingsIn U X) {J : Subalgebra k K → Finset K}
    (hJ : IsIdealSheaf U J) (hJU : ∀ D ∈ U, (J D : Set K) ⊆ D)
    (hJN : ∀ V : ValuationSubring K, ∀ D ∈ U, (∀ d : D, (d : K) ∈ V) →
      IsPrincipalAtCenter V D F → (1 : K) ∈ spanAt V D (J D)) :
    ∃ J' : Subalgebra k K → Finset K, (IsIdealSheaf X J' ∧ ∀ C ∈ X, (J' C : Set K) ⊆ C) ∧
      (∀ V : ValuationSubring K, ∀ C ∈ X, ∀ D ∈ U, (∀ c : C, (c : K) ∈ V) →
        (∀ d : D, (d : K) ∈ V) → spanAt V C (J' C) = spanAt V D (J D)) ∧
      ∀ V : ValuationSubring K, ¬ IsInNonPrincipalClosure V U X F → ∀ C ∈ X,
        (∀ c : C, (c : K) ∈ V) → (1 : K) ∈ spanAt V C (J' C) :=
  lemmaSeven_model_of_closure hX hU hUX hJ hJU fun V D hD hDV hn =>
    hJN V D hD hDV (by_contra fun h =>
      hn (isInNonPrincipalClosure_of_not_isPrincipalAtCenter hUX hD hDV h))

end LemmaSeven

/-! ### The blowups -/

section Blowup

/-- If two charts have the same local ring at the center of `V`, then this stays true when the same subalgebra `P` is adjoined to both. -/
theorem centerLocalRing_sup_eq {V : ValuationSubring K} {C D : Subalgebra k K}
    (h : centerLocalRing V C = centerLocalRing V D) (P : Subalgebra k K) :
    centerLocalRing V (C ⊔ P) = centerLocalRing V (D ⊔ P) := by
  have key : ∀ {C D : Subalgebra k K}, centerLocalRing V C ⊆ centerLocalRing V D →
      centerLocalRing V (C ⊔ P) ⊆ centerLocalRing V (D ⊔ P) := by
    intro C D h
    refine centerLocalRing_subset_of_subset (sup_subset_centerLocalRing ?_ ?_)
    · exact fun x hx =>
        centerLocalRing_mono V le_sup_left (h (Monomialization.subset_centerLocalRing V C hx))
    · exact fun x hx => Monomialization.subset_centerLocalRing V _ (Algebra.mem_sup_right hx)
  exact (key h.le).antisymm (key h.ge)

/-- **Over `U`, the blowup of `X` along `J'` is the blowup of `U` along `J`.** Let `U` have its local rings in `X`, let `J` be an ideal sheaf on `U`, and let `J'` be an ideal sheaf on `X` that generates the same ideal as `J` at each center on `U`. Then the blowup of `U` along `J` has its local rings in the blowup of `X` along `J'`.

Let `V` contain the chart `D ⊔ k[h/g : h ∈ J D]`, and let `C ⊆ V` be a chart of `X` with the local ring of `D`. Take `g' ∈ J' C` of minimal value. The two charts `D ⊔ k[h/g]` and `C ⊔ k[h/g]` have the same local ring. The sets `J D` and `J' C` generate the same ideal there, so step B2 (`T8BlowupModelScale.centerLocalRing_sup_projectiveChart_eq`) gives the same local ring for `C ⊔ k[h/g' : h ∈ J' C]`. -/
theorem hasLocalRingsIn_blowupModel_of_spanAt_eq {U X : Set (Subalgebra k K)}
    (hUX : HasLocalRingsIn U X) {J J' : Subalgebra k K → Finset K}
    (hJ' : ∀ C ∈ X, ∃ g ∈ J' C, g ≠ 0)
    (heq : ∀ V : ValuationSubring K, ∀ C ∈ X, ∀ D ∈ U, (∀ c : C, (c : K) ∈ V) →
      (∀ d : D, (d : K) ∈ V) → spanAt V C (J' C) = spanAt V D (J D)) :
    HasLocalRingsIn (blowupModel U J) (blowupModel X J') := by
  rintro _ ⟨D, hD, g, hg, hg0, rfl⟩ V hEV
  have hDV : ∀ d : D, (d : K) ∈ V := fun d => hEV ⟨d, Algebra.mem_sup_left d.2⟩
  have hmin : ∀ x ∈ J D, x / g ∈ V := fun x hx =>
    hEV ⟨x / g, Algebra.mem_sup_right (div_mem_projectiveChart hx g)⟩
  obtain ⟨C, hC, hCV, hDC⟩ := hUX D hD V hDV
  obtain ⟨g', hg', hg'0, hmin'⟩ := exists_div_mem_of_finset V (hJ' C hC)
  obtain ⟨hE'V, -, -⟩ := centerLocalRing_blowupModel (I := J') hCV hmin'
  refine ⟨_, ⟨C, hC, g', hg', hg'0, rfl⟩, hE'V, ?_⟩
  have hspan : spanAt V C (J' C) = (1 : K) • spanAt V C (J D) := by
    rw [one_smul, heq V C hC D hD hCV hDV]
    exact spanAt_congr hDC (J D)
  exact (centerLocalRing_sup_eq hDC _).trans
    (T8BlowupModelScale.centerLocalRing_sup_projectiveChart_eq hCV hg hg0 hmin hg' hg'0 hmin'
      one_ne_zero hspan)

/-- **Over `U`, the local rings of the two blowups are equal.** With the hypotheses of `hasLocalRingsIn_blowupModel_of_spanAt_eq`, let `X` be a model. If `V` contains a chart `E` of the blowup of `X` along `J'` and a chart `E'` of the blowup of `U` along `J`, then `E` and `E'` have the same local ring at the center of `V`. The blowup of `X` is a model, so it is separated. -/
theorem centerLocalRing_blowupModel_eq_of_spanAt_eq {U X : Set (Subalgebra k K)}
    (hX : IsModel k X) (hUX : HasLocalRingsIn U X) {J J' : Subalgebra k K → Finset K}
    (hJ' : IsIdealSheaf X J')
    (heq : ∀ V : ValuationSubring K, ∀ C ∈ X, ∀ D ∈ U, (∀ c : C, (c : K) ∈ V) →
      (∀ d : D, (d : K) ∈ V) → spanAt V C (J' C) = spanAt V D (J D))
    {V : ValuationSubring K} {E E' : Subalgebra k K} (hE : E ∈ blowupModel X J')
    (hE' : E' ∈ blowupModel U J) (hEV : ∀ e : E, (e : K) ∈ V) (hE'V : ∀ e : E', (e : K) ∈ V) :
    centerLocalRing V E = centerLocalRing V E' := by
  obtain ⟨E₁, hE₁, hE₁V, hE'E₁⟩ :=
    hasLocalRingsIn_blowupModel_of_spanAt_eq hUX hJ'.1 heq E' hE' V hE'V
  rw [hE'E₁]
  exact centerLocalRing_eq_of_isModel (isModel_blowupModel hX hJ') hE hE₁ hEV hE₁V

/-- **Where `J'` is the unit ideal, the blowup does not change `X`.** Let `J'` be an ideal sheaf on the model `X` with `J' C ⊆ C`, and let `V` contain a chart `C` of `X` with `1` in the ideal of `J' C` at the center of `V`. Then each chart `E` of the blowup of `X` along `J'` with `E ⊆ V` has the local ring of `C` at the center of `V`.

Take `g ∈ J' C` of minimal value. Then `1/g` is in `V`, because `1` is a combination of the elements `h` of `J' C` and `h/g ∈ V`. So `g` is a unit of the local ring of `C`, and the chart `C ⊔ k[h/g : h ∈ J' C]` is in this local ring. -/
theorem centerLocalRing_blowupModel_eq_of_one_mem {X : Set (Subalgebra k K)} (hX : IsModel k X)
    {J' : Subalgebra k K → Finset K} (hJ' : IsIdealSheaf X J')
    (hJ'C : ∀ C ∈ X, (J' C : Set K) ⊆ C) {V : ValuationSubring K} {C E : Subalgebra k K}
    (hC : C ∈ X) (hCV : ∀ c : C, (c : K) ∈ V) (h1 : (1 : K) ∈ spanAt V C (J' C))
    (hE : E ∈ blowupModel X J') (hEV : ∀ e : E, (e : K) ∈ V) :
    centerLocalRing V E = centerLocalRing V C := by
  obtain ⟨g, hg, hg0, hmin⟩ := exists_div_mem_of_finset V (hJ'.1 C hC)
  obtain ⟨hE₁V, -, hdiv⟩ := centerLocalRing_blowupModel (I := J') hCV hmin
  have hginv : g⁻¹ ∈ V := by
    have h := div_mem_centerLocalRing_of_mem_spanAt le_sup_left h1 hdiv
    rw [one_div] at h
    exact centerLocalRing_subset_valuationSubring hE₁V h
  have hgC : g⁻¹ ∈ centerLocalRing V C :=
    ⟨1, C.one_mem, g, hJ'C C hC hg, hg0, hginv, (one_div g).symm⟩
  have hsub : ((C ⊔ projectiveChart k (J' C) g : Subalgebra k K) : Set K) ⊆
      centerLocalRing V C := by
    refine sup_subset_centerLocalRing (Monomialization.subset_centerLocalRing V C) ?_
    have hle : projectiveChart k (J' C) g ≤ centerLocalSubalgebra V C := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨x, hx, rfl⟩
      have hx' : x * g⁻¹ ∈ centerLocalSubalgebra V C :=
        (centerLocalSubalgebra V C).mul_mem (Monomialization.subset_centerLocalRing V C (hJ'C C hC hx))
          hgC
      rwa [← div_eq_mul_inv] at hx'
    exact hle
  rw [centerLocalRing_eq_of_isModel (isModel_blowupModel hX hJ') hE ⟨C, hC, g, hg, hg0, rfl⟩
    hEV hE₁V]
  exact centerLocalRing_eq_of_le le_sup_left hsub

/-- **Lemma 12.7.7 for models, with the blowups (the form that step B7 uses).** Let `X` be a model, let `U` be a model with its local rings in `X`, and let `Z` be the closure in `X` of the non-principal locus `N` of `F` on `U`. Let `J` be an ideal sheaf on `U` with `J D ⊆ D` and `V(J) ⊆ N`. Then there is an ideal sheaf `J'` on `X` with `J' C ⊆ C` such that the blowup `X' = blowupModel X J'` has these properties.
1. `X'` is a model, and it is proper and birational over `X`.
2. Over `U`, `X'` is the blowup of `U` along `J`: at each valuation that contains a chart of each, the charts of the two blowups have the same local ring.
3. Outside `Z`, `X'` has the local rings of `X`. -/
theorem lemmaSeven_blowupModel {U X : Set (Subalgebra k K)} {F : Finset K} (hX : IsModel k X)
    (hU : IsModel k U) (hUX : HasLocalRingsIn U X) {J : Subalgebra k K → Finset K}
    (hJ : IsIdealSheaf U J) (hJU : ∀ D ∈ U, (J D : Set K) ⊆ D)
    (hJN : ∀ V : ValuationSubring K, ∀ D ∈ U, (∀ d : D, (d : K) ∈ V) →
      IsPrincipalAtCenter V D F → (1 : K) ∈ spanAt V D (J D)) :
    ∃ J' : Subalgebra k K → Finset K, (IsIdealSheaf X J' ∧ ∀ C ∈ X, (J' C : Set K) ⊆ C) ∧
      (IsModel k (blowupModel X J') ∧ IsProperBirational (blowupModel X J') X) ∧
      (∀ V : ValuationSubring K, ∀ E ∈ blowupModel X J', ∀ E' ∈ blowupModel U J,
        (∀ e : E, (e : K) ∈ V) → (∀ e : E', (e : K) ∈ V) →
          centerLocalRing V E = centerLocalRing V E') ∧
      ∀ V : ValuationSubring K, ¬ IsInNonPrincipalClosure V U X F → ∀ E ∈ blowupModel X J',
        ∀ C ∈ X, (∀ e : E, (e : K) ∈ V) → (∀ c : C, (c : K) ∈ V) →
          centerLocalRing V E = centerLocalRing V C := by
  obtain ⟨J', ⟨hJ', hJ'C⟩, heq, hone⟩ := lemmaSeven_model hX hU hUX hJ hJU hJN
  exact ⟨J', ⟨hJ', hJ'C⟩, ⟨isModel_blowupModel hX hJ', isProperBirational_blowupModel hJ'⟩,
    fun V E hE E' hE' hEV hE'V =>
      centerLocalRing_blowupModel_eq_of_spanAt_eq hX hUX hJ' heq hE hE' hEV hE'V,
    fun V hn E hE C hC hEV hCV =>
      centerLocalRing_blowupModel_eq_of_one_mem hX hJ' hJ'C hC hCV (hone V hn C hC hCV) hE hEV⟩

end Blowup

end Singularity.T8LemmaSevenModel
