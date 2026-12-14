/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8Join
import Singularity.Valuation.T8RegularLocus

/-!
# Compactness and the finite cover of a model

This file is Level 2 of the Lean work on Target T8, box C1 of milestone S16 (#686). Let `X` be a model of `K/k` in the sense of Zariski, and assume that each valuation of `K/k` with a center on `X` has local uniformization. Then finitely many affine models with a regular center cover the valuations with a center on `X`. Each of them contains a chart of `X`, and each of them is a chart of a model that is proper and birational over `X`. This is the first step of the proof of Proposition 2.9.10 of Volume 9 of the handbook, and the step from local uniformization to a finite cover in Theorem 12.4.3, Step 1.

## Main results

* `isCompact_setOf_forall_mem`: the valuations that contain a subalgebra `B` of `K` are a compact subset of the Zariski-Riemann space `ZR(K/k)`.
* `isCompact_setOf_hasCenterOn`: the valuations with a center on a finite set of charts are a compact subset of `ZR(K/k)` (Volume 3, Theorem 1.5.3, restricted to `X`).
* `exists_finset_regularCenter_of_isModel`: box C1. There are finitely many affine models `A_1, ..., A_m`, each of them over a chart of `X`, such that each valuation with a center on `X` has a regular center on some `Spec A_i`. Local uniformization is the only hypothesis.
* `isModel_extendModel`, `isProperBirational_extendModel`, `exists_isProperBirational_mem`: an affine model `A` over a chart of `X` is a chart of a model that is proper and birational over `X`.
* `exists_finset_isProperBirational_hasRegularCenterOn`: there are finitely many models `W_1, ..., W_m`, proper and birational over `X`, such that each valuation with a center on `X` has a regular center on some `W_i`. This is the input of the induction of Theorem 12.4.3.

## The choices

The compactness of `ZR(K/k)` is `Singularity.ZariskiRiemann.compactSpace`. The valuations that contain a chart `B` are the image of `ZR(K/B)` under the inclusion, which is continuous, so they are compact. A model has finitely many charts, so the valuations with a center on `X` are compact.

The proof needs the openness of the regular locus of an affine model (box B6). This is `Singularity.T8RegularLocus.isOpen_regularCenterSet`, with no hypothesis. The local ring at the center as a subalgebra, and the affine models that contain an affine model, are from `Singularity/Valuation/T8Join.lean` (box B4).

Let `A` be an affine model of `K/k` that contains a chart `B` of `X`. The handbook takes the closure of the graph of `Spec A ⇢ X` in `P × X`, where `P` is a projective closure of `Spec A`. This is the join of box B4 in a special case. Here the special case is proved with explicit charts, because the induction of Theorem 12.4.3 needs `A` itself as a chart. Let `A = k[s]` for a finite set `s`, and let `T = s ∪ {1}`. For `t ∈ T` with `t ≠ 0`, the chart of the projective closure is `k[x/t : x ∈ T]` (`projectiveChart`). The new model `extendModel X T` has the charts `B ⊔ k[x/t : x ∈ T]` for `B` a chart of `X` and `t ∈ T`, `t ≠ 0`. The chart for `t = 1` and the chart `B` of `X` is `A`. The model is separated, because `x/t = (x/u)/(t/u)`. It is proper over `X`: for a valuation `V` with a center on `X`, take `t ∈ T` with the largest value. Then `x/t ∈ V` for each `x ∈ T`.

## References

* [Har] R. Hartshorne, *Algebraic geometry*, Graduate Texts in Mathematics 52, 1977.
* [ZS60] O. Zariski and P. Samuel, *Commutative algebra, Volume II*, 1960.
* The handbook, Volume 3, Theorem 1.5.3 (the Zariski-Riemann space is quasi-compact) and Proposition 4.1.2.
* The handbook, Volume 9, Proposition 2.9.10, Theorem 12.3.9 and Theorem 12.4.3, Step 1.
-/

open IsLocalRing TopologicalSpace

namespace Singularity.T8Compactness

open T8Statements T8Models

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-! ### Compactness -/

section Compact

/-- The inclusion `ZR(K/B) → ZR(K/k)` for a `k`-subalgebra `B` of `K`. -/
def inclusion (B : Subalgebra k K) : ZariskiRiemann B K → ZariskiRiemann k K :=
  fun w => ZariskiRiemann.mk w.toValuationSubring fun c => w.algebraMap_mem (algebraMap k B c)

/-- The inclusion `ZR(K/B) → ZR(K/k)` is continuous: the inverse image of `U(F)` is `U(F)`. -/
theorem continuous_inclusion (B : Subalgebra k K) : Continuous (inclusion B) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨F, rfl⟩
  exact ZariskiRiemann.isOpen_basicOpen (A := B) F

/-- The valuations that contain a `k`-subalgebra `B` of `K` are a compact subset of `ZR(K/k)`. -/
theorem isCompact_setOf_forall_mem (B : Subalgebra k K) :
    IsCompact {w : ZariskiRiemann k K | ∀ b : B, (b : K) ∈ w.toValuationSubring} := by
  have h : {w : ZariskiRiemann k K | ∀ b : B, (b : K) ∈ w.toValuationSubring} =
      Set.range (inclusion B) := by
    ext w
    refine ⟨fun hw => ⟨ZariskiRiemann.mk w.toValuationSubring hw, rfl⟩, ?_⟩
    rintro ⟨w', rfl⟩ b
    exact w'.algebraMap_mem b
  rw [h]
  exact isCompact_range (continuous_inclusion B)

/-- The valuations with a center on a finite set `X` of charts are a compact subset of `ZR(K/k)`. This is the compactness of the Zariski-Riemann space (Volume 3, Theorem 1.5.3), restricted to `X`. -/
theorem isCompact_setOf_hasCenterOn {X : Set (Subalgebra k K)} (hX : X.Finite) :
    IsCompact {w : ZariskiRiemann k K | HasCenterOn w.toValuationSubring X} := by
  have h : {w : ZariskiRiemann k K | HasCenterOn w.toValuationSubring X} =
      ⋃ B ∈ X, {w : ZariskiRiemann k K | ∀ b : B, (b : K) ∈ w.toValuationSubring} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    rfl
  rw [h]
  exact hX.isCompact_biUnion fun B _ => isCompact_setOf_forall_mem B

end Compact

/-! ### Box C1: the finite cover by regular centers -/

section Cover

/-- A valuation with a center on a set of `k`-subalgebras contains the image of `k`. -/
theorem algebraMap_mem_of_hasCenterOn {X : Set (Subalgebra k K)} {V : ValuationSubring K}
    (hV : HasCenterOn V X) (c : k) : algebraMap k K c ∈ V := by
  obtain ⟨B, -, hBV⟩ := hV
  exact hBV (algebraMap k B c)

/-- Box C1 (Volume 9, Proposition 2.9.10, first step). Let `X` be a model of `K/k`. Assume that each valuation with a center on `X` has local uniformization. Then there are finitely many affine models `A_1, ..., A_m` of `K/k`, each of them over a chart of `X`, such that each valuation with a center on `X` has a regular center on some `Spec A_i`. -/
theorem exists_finset_regularCenter_of_isModel {X : Set (Subalgebra k K)} (hX : IsModel k X)
    (hLU : ∀ V : ValuationSubring K, HasCenterOn V X → HasLocalUniformization k V) :
    ∃ t : Finset (Subalgebra k K), (∀ A ∈ t, IsAffineModel A ∧ ∃ B ∈ X, B ≤ A) ∧
      ∀ V : ValuationSubring K, HasCenterOn V X →
        ∃ A ∈ t, ∃ h : ∀ a : A, (a : K) ∈ V,
          IsRegularLocalRing (Localization.AtPrime (valuationCenter V A h)) := by
  classical
  have hex : ∀ w : {w : ZariskiRiemann k K // HasCenterOn w.toValuationSubring X},
      ∃ A : Subalgebra k K, IsAffineModel A ∧ (∃ B ∈ X, B ≤ A) ∧
        w.1 ∈ regularCenterSet A := by
    rintro ⟨w, hw⟩
    obtain ⟨B, hB, hBw⟩ := id hw
    obtain ⟨s, hs⟩ := (hX.2.2.1 B hB).1
    have hsw : ∀ x ∈ s, x ∈ w.toValuationSubring := fun x hx =>
      hBw ⟨x, hs ▸ Algebra.subset_adjoin hx⟩
    obtain ⟨A, h, hA, hsA, hreg⟩ := hLU w.toValuationSubring hw s hsw
    refine ⟨A, hA, ⟨B, hB, ?_⟩, h, hreg⟩
    rw [← hs]
    exact Algebra.adjoin_le hsA
  choose A hA hAX hwA using hex
  obtain ⟨t, ht⟩ := (isCompact_setOf_hasCenterOn hX.2.1).elim_finite_subcover
    (fun w => regularCenterSet (A w))
    (fun w => T8RegularLocus.isOpen_regularCenterSet (A w) (hA w).1)
    (fun w hw => Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hwA ⟨w, hw⟩⟩)
  refine ⟨t.image A, fun A' hA' => ?_, fun V hV => ?_⟩
  · obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hA'
    exact ⟨hA w, hAX w⟩
  · have hmem : ZariskiRiemann.mk (A := k) V (algebraMap_mem_of_hasCenterOn hV) ∈
        {w : ZariskiRiemann k K | HasCenterOn w.toValuationSubring X} := hV
    obtain ⟨w, hw, h, hreg⟩ := by
      simpa only [Set.mem_iUnion, exists_prop] using ht hmem
    exact ⟨A w, Finset.mem_image_of_mem A hw, h, hreg⟩


end Cover

/-! ### An affine model over a chart is a chart of a proper model -/

section Extend

variable (k) in
/-- The chart `k[x/t : x ∈ T]` of the projective closure of `Spec k[T]`, for an element `t ≠ 0` of `T`. -/
def projectiveChart (T : Finset K) (t : K) : Subalgebra k K :=
  Algebra.adjoin k ((fun x => x / t) '' (T : Set K))

/-- The model with the charts `B ⊔ k[x/t : x ∈ T]`, for `B` a chart of `X` and `t ∈ T` with `t ≠ 0`. If `1 ∈ T`, then it is the join of `X` with the projective closure of `Spec k[T]`. -/
def extendModel (X : Set (Subalgebra k K)) (T : Finset K) : Set (Subalgebra k K) :=
  {D | ∃ B ∈ X, ∃ t ∈ T, t ≠ 0 ∧ D = B ⊔ projectiveChart k T t}

/-- For `x ∈ T`, the element `x/t` is in `k[x/t : x ∈ T]`. -/
theorem div_mem_projectiveChart {T : Finset K} {x : K} (hx : x ∈ T) (t : K) :
    x / t ∈ projectiveChart k T t :=
  Algebra.subset_adjoin ⟨x, hx, rfl⟩

/-- The chart for `t = 1` of the projective closure of `Spec k[s]`, with `T = s ∪ {1}`, is `k[s]`. -/
theorem projectiveChart_insert_one [DecidableEq K] (s : Finset K) :
    projectiveChart k (insert 1 s) 1 = Algebra.adjoin k (s : Set K) := by
  rw [projectiveChart]
  simp only [div_one, Set.image_id', Finset.coe_insert]
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono (Set.subset_insert _ _))
  rintro x (rfl | hx)
  · exact Subalgebra.one_mem _
  · exact Algebra.subset_adjoin hx

/-- If `1 ∈ T`, then `extendModel X T` is a model of `K/k`. The condition of separatedness holds because `x/t = (x/u)/(t/u)`, and `u/t ∈ V` if `V` contains the chart for `t`. -/
theorem isModel_extendModel {X : Set (Subalgebra k K)} (hX : IsModel k X) {T : Finset K}
    (h1 : (1 : K) ∈ T) : IsModel k (extendModel X T) := by
  classical
  obtain ⟨B₀, hB₀⟩ := hX.1
  refine ⟨⟨_, B₀, hB₀, 1, h1, one_ne_zero, rfl⟩, ?_, ?_, ?_⟩
  · refine ((hX.2.1.prod T.finite_toSet).image
      fun p => p.1 ⊔ projectiveChart k T p.2).subset ?_
    rintro _ ⟨B, hB, t, ht, -, rfl⟩
    exact ⟨(B, t), ⟨hB, ht⟩, rfl⟩
  · rintro _ ⟨B, hB, t, -, -, rfl⟩
    have hBa := hX.2.2.1 B hB
    refine T8Join.isAffineModel_sup hBa ?_
    rw [projectiveChart, ← Finset.coe_image]
    exact Subalgebra.fg_adjoin_finset _
  · rintro _ ⟨B, hB, t, ht, ht0, rfl⟩ _ ⟨B', hB', u, hu, hu0, rfl⟩ V hD hD'
    have hBV : ∀ b : B, (b : K) ∈ V := fun b => hD ⟨b, Algebra.mem_sup_left b.2⟩
    have hB'V : ∀ b : B', (b : K) ∈ V := fun b => hD' ⟨b, Algebra.mem_sup_left b.2⟩
    have hle : B ⊔ projectiveChart k T t ≤
        T8Join.centerLocalSubalgebra V (B' ⊔ projectiveChart k T u) := by
      refine sup_le (fun x hx => ?_) (Algebra.adjoin_le ?_)
      · exact T8Join.centerLocalRing_mono V (le_sup_left : B' ≤ B' ⊔ projectiveChart k T u)
          (hX.2.2.2 B hB B' hB' V hBV hB'V hx)
      · rintro _ ⟨x, hx, rfl⟩
        have hut : u / t ∈ V :=
          hD ⟨u / t, Algebra.mem_sup_right (div_mem_projectiveChart hu t)⟩
        refine ⟨x / u, Algebra.mem_sup_right (div_mem_projectiveChart hx u), t / u,
          Algebra.mem_sup_right (div_mem_projectiveChart ht u), div_ne_zero ht0 hu0,
          by rwa [inv_div], ?_⟩
        rw [div_div_div_cancel_right₀ hu0]
    exact fun x hx => hle hx

/-- If `1 ∈ T`, then `extendModel X T` is proper and birational over `X`. For a valuation `V` with a center on `X`, take `t ∈ T` with the largest value. Then `x/t ∈ V` for each `x ∈ T`, so `V` has a center on the chart for `t`. -/
theorem isProperBirational_extendModel {X : Set (Subalgebra k K)} {T : Finset K}
    (h1 : (1 : K) ∈ T) : IsProperBirational (extendModel X T) X := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨B, hB, t, -, -, rfl⟩ V -
    exact ⟨B, hB, fun x hx => Monomialization.subset_centerLocalRing V _ (Algebra.mem_sup_left hx)⟩
  · rintro V ⟨B, hB, hBV⟩
    obtain ⟨t, ht, hmax⟩ := T.exists_max_image (fun x => V.valuation x) ⟨1, h1⟩
    have ht0 : t ≠ 0 := by
      rintro rfl
      have h : V.valuation 1 ≤ V.valuation 0 := hmax 1 h1
      rw [map_one, map_zero] at h
      exact absurd h (by simp)
    have hvt : 0 < V.valuation t := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ht0)
    let Vk : Subalgebra k K :=
      { V.toSubring with algebraMap_mem' := fun c => hBV (algebraMap k B c) }
    have hle : B ⊔ projectiveChart k T t ≤ Vk := by
      refine sup_le (fun x hx => hBV ⟨x, hx⟩) (Algebra.adjoin_le ?_)
      rintro _ ⟨x, hx, rfl⟩
      change x / t ∈ V
      rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ hvt]
      exact hmax x hx
    exact ⟨_, ⟨B, hB, t, ht, ht0, rfl⟩, fun a => hle a.2⟩

/-- Let `A` be an affine model of `K/k` that contains a chart `B` of the model `X`. Then `A` is a chart of a model `W` that is proper and birational over `X`. The model is `extendModel X T` for `A = k[s]` and `T = s ∪ {1}`. -/
theorem exists_isProperBirational_mem {X : Set (Subalgebra k K)} (hX : IsModel k X)
    {B A : Subalgebra k K} (hB : B ∈ X) (hBA : B ≤ A) (hA : A.FG) :
    ∃ W : Set (Subalgebra k K), IsModel k W ∧ IsProperBirational W X ∧ A ∈ W := by
  classical
  obtain ⟨s, rfl⟩ := hA
  have h1 : (1 : K) ∈ insert 1 s := Finset.mem_insert_self 1 s
  refine ⟨extendModel X (insert 1 s), isModel_extendModel hX h1,
    isProperBirational_extendModel h1, B, hB, 1, h1, one_ne_zero, ?_⟩
  rw [projectiveChart_insert_one, sup_eq_right.mpr hBA]

/-- Box C1 with models (Volume 9, Theorem 12.4.3, Step 1). Let `X` be a model of `K/k`. Assume that each valuation with a center on `X` has local uniformization. Then there are finitely many models `W_1, ..., W_m`, proper and birational over `X`, such that each valuation with a center on `X` has a regular center on some `W_i`. -/
theorem exists_finset_isProperBirational_hasRegularCenterOn {X : Set (Subalgebra k K)}
    (hX : IsModel k X)
    (hLU : ∀ V : ValuationSubring K, HasCenterOn V X → HasLocalUniformization k V) :
    ∃ L : Finset (Set (Subalgebra k K)), (∀ W ∈ L, IsModel k W ∧ IsProperBirational W X) ∧
      ∀ V : ValuationSubring K, HasCenterOn V X → ∃ W ∈ L, HasRegularCenterOn V W := by
  classical
  obtain ⟨t, ht, hV⟩ := exists_finset_regularCenter_of_isModel hX hLU
  have hex : ∀ A ∈ t, ∃ W : Set (Subalgebra k K), IsModel k W ∧ IsProperBirational W X ∧
      A ∈ W := by
    intro A hA
    obtain ⟨hAa, B, hB, hBA⟩ := ht A hA
    exact exists_isProperBirational_mem hX hB hBA hAa.1
  choose! W hW hWX hAW using hex
  refine ⟨t.image W, fun W' hW' => ?_, fun V hVX => ?_⟩
  · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hW'
    exact ⟨hW A hA, hWX A hA⟩
  · obtain ⟨A, hA, h, hreg⟩ := hV V hVX
    exact ⟨W A, Finset.mem_image_of_mem W hA, A, hAW A hA, h, hreg⟩

end Extend

end Singularity.T8Compactness
