/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8Reductions
import Singularity.Valuation.T8Compactness
import Singularity.Algebra.RegularIntegrallyClosed
import Singularity.Algebra.NormalLocus

/-!
# Normal completions and the restriction of models

Target T8, box E9 of milestone S16 (#686). Box E8 (`Singularity/Valuation/T8Reductions.lean`) proves that `Fund_4` gives `PatchFour` over an algebraically closed field. It takes two named statements as hypotheses: `CompleteNormalCompletion k K` and `ModelRestriction k K`. This file proves `ModelRestriction k K` with no hypothesis. It proves the parts of `CompleteNormalCompletion k K` that box E8 uses. So `Fund_4` alone gives `PatchFour` over an algebraically closed field.

## Main definitions

* `projModel k T`: the projective closure of `Spec k[T]`, with the charts `k[x/t : x ∈ T]`.
* `normalizationChart C`: the integral closure of the chart `C` in `K`.
* `normalization X`: the model of the normalizations of the charts of `X`.
* `NagataCompactification k K`: each model is a set of charts of a complete model. This is the theorem of Nagata.

## Main results

* `modelRestriction`: `ModelRestriction k K` holds for each field extension `K/k`.
* `isCompleteNormalModel_normalization`: the normalization of a complete model is a complete normal model.
* `isNormalCompletion_normalization`: if the model `X` is a set of charts of a complete model `X'`, then the normalization of `X'` is a normal completion of `X`.
* `exists_isNormalCompletion_singleton`: an affine model has a normal completion.
* `exists_completion_of_isModel`: each model `M` has a complete normal model `M̄` that maps to `M` above `M`. This is the part of `CompleteNormalCompletion` that box E8 uses for `M`.
* `completeNormalCompletion_of_nagataCompactification`: `CompleteNormalCompletion k K` from the theorem of Nagata.
* `patchFour_conclusion_of_fundamentalPair'`, `patchFourAlgClosed_of_fundamentalTheoremInDim'`: box E8 with `Fund_4` as its only hypothesis.
* `twoModelsFourAlgClosed_of_fundamentalTheoremInDim'`: the bridge from `Fund_4` to `TwoModelsFour`, with the theorem of Nagata.

## The choices

The restriction of models. Let `S` and `W` be models as in `ModelRestriction`. Let `V` have a center on `S`. Then `V` contains a chart `C` of `W`, and a chart `A` of `S` lies in the local ring of `C` at the center of `V`. Each generator of `A` is `a/s` with `a` and `s` in `C` and `s` a unit of `V`. Let `D` be `C` with the inverses of these `s` adjoined. Then `D` is a basic open set of `Spec C`, and `D` contains `A`. The valuations that contain `D` form an open set. The valuations with a center on `S` form a compact set. So finitely many of these charts `D` cover them. These charts form the model `Y`.

The completion. Let `A = k[s]` be an affine model and let `T = s ∪ {1}`. The charts `k[x/t : x ∈ T]` for `t ∈ T` with `t ≠ 0` form the projective closure of `Spec A`. It is a complete model, and `A` is its chart for `t = 1`. For a model `M` with the charts `A_1, ..., A_n`, the join of the projective closures of the `Spec A_i` is a complete model `X'`. A valuation that contains `A_i` and a chart `C` of `X'` has `A_i` in the local ring of `C`. The normalization of `X'` is a complete normal model, by the theorem of E. Noether on the finiteness of the integral closure. This gives the first two conditions of `IsNormalCompletion M M̄`.

The third condition of `IsNormalCompletion M M̄` says that `M̄ → M` is an isomorphism above the regular points of `M`. This needs `M` to be an open set of a complete model. For a model with one chart this is the projective closure. For a general model this is the theorem of Nagata, which this file does not prove. It is the named statement `NagataCompactification k K`. Box E8 needs the third condition only for models with one chart. So box E8 does not need the theorem of Nagata. The bridge to `TwoModelsFour` needs it for two general models.

## References

* [Nag62] M. Nagata, *Imbedding of an abstract variety in a complete variety*, J. Math. Kyoto Univ. 2 (1962), 1-10.
* [Con07] B. Conrad, *Deligne's notes on Nagata compactifications*, J. Ramanujan Math. Soc. 22 (2007), 205-257, Theorem 4.1.
* [EGA I] A. Grothendieck and J. Dieudonne, *Elements de geometrie algebrique I*, Proposition 7.2.1.
* [ZS60] O. Zariski and P. Samuel, *Commutative algebra, Volume II*, 1960, Chapter VI, Section 17.
* The handbook, Volume 9, Section 12.1, Proposition 12.1.7.
-/

universe u

namespace Singularity.T8Completion

open IsLocalRing T8Statements T8Models T8Join T8Reductions

section Restriction

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A valuation subring `V` that contains the image of `k`, as a `k`-subalgebra of `K`. -/
def valuationSubalgebra (V : ValuationSubring K) (h : ∀ c : k, algebraMap k K c ∈ V) :
    Subalgebra k K :=
  { V.toSubring with algebraMap_mem' := h }

/-- If a valuation subring `V` contains `k` and a set `s`, then it contains `k[s]`. -/
theorem forall_mem_adjoin {V : ValuationSubring K} (hk : ∀ c : k, algebraMap k K c ∈ V)
    {s : Set K} (hs : ∀ x ∈ s, x ∈ V) : ∀ a : Algebra.adjoin k s, (a : K) ∈ V :=
  fun a => (Algebra.adjoin_le (S := valuationSubalgebra V hk) hs) a.2

/-- The valuations that contain a finitely generated subalgebra `D` form an open set of `ZR(K/k)`. If `D = k[F]`, it is the basic open set `U(F)`. -/
theorem isOpen_setOf_forall_mem {D : Subalgebra k K} (hD : D.FG) :
    IsOpen {w : ZariskiRiemann k K | ∀ d : D, (d : K) ∈ w.toValuationSubring} := by
  obtain ⟨F, rfl⟩ := hD
  have h : {w : ZariskiRiemann k K |
      ∀ d : Algebra.adjoin k (F : Set K), (d : K) ∈ w.toValuationSubring} =
      ZariskiRiemann.basicOpen F := by
    ext w
    simp only [Set.mem_ofPred_eq, ZariskiRiemann.mem_basicOpen]
    refine ⟨fun hw x hx => hw ⟨x, Algebra.subset_adjoin (Finset.mem_coe.mpr hx)⟩,
      fun hw => forall_mem_adjoin w.algebraMap_mem fun x hx => hw x hx⟩
  rw [h]
  exact ZariskiRiemann.isOpen_basicOpen F

/-- If `C ≤ D` and `D` lies in the local ring of `C` at the center of `V`, then `C` and `D` have the same local ring at the center of `V`. -/
theorem centerLocalRing_eq_of_le {V : ValuationSubring K} {C D : Subalgebra k K} (hCD : C ≤ D)
    (hDC : (D : Set K) ⊆ centerLocalRing V C) : centerLocalRing V D = centerLocalRing V C :=
  (centerLocalRing_subset_of_subset hDC).antisymm (centerLocalRing_mono V hCD)

/-- Let the finitely generated algebra `A` lie in the local ring of `C` at the center of `V`. Then there is a finite set `I` of units of `V`, with inverses in `C`, such that `A ≤ C[I]`. -/
theorem exists_finset_le_sup {V : ValuationSubring K} {A C : Subalgebra k K} (hA : A.FG)
    (hAC : (A : Set K) ⊆ centerLocalRing V C) :
    ∃ I : Finset K, (∀ y ∈ I, y ≠ 0 ∧ y⁻¹ ∈ C ∧ y ∈ V) ∧
      A ≤ C ⊔ Algebra.adjoin k (I : Set K) := by
  classical
  obtain ⟨g, rfl⟩ := hA
  have hex : ∀ x ∈ g, ∃ s ∈ C, s ≠ 0 ∧ s⁻¹ ∈ V ∧ x * s ∈ C := by
    intro x hx
    obtain ⟨a, ha, s, hs, hs0, hsV, hxa⟩ := hAC (Algebra.subset_adjoin (Finset.mem_coe.mpr hx))
    exact ⟨s, hs, hs0, hsV, by rwa [hxa, div_mul_cancel₀ a hs0]⟩
  choose! s hsC hs0 hsV hxs using hex
  refine ⟨g.image fun x => (s x)⁻¹, fun y hy => ?_, Algebra.adjoin_le fun x hx => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨inv_ne_zero (hs0 x hx), by rw [inv_inv]; exact hsC x hx, hsV x hx⟩
  · have hx' : x ∈ g := Finset.mem_coe.mp hx
    have hmem : x * s x * (s x)⁻¹ ∈
        C ⊔ Algebra.adjoin k ((g.image fun x => (s x)⁻¹ : Finset K) : Set K) :=
      Subalgebra.mul_mem _ (Algebra.mem_sup_left (hxs x hx'))
        (Algebra.mem_sup_right (Algebra.subset_adjoin
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx'))))
    rwa [mul_assoc, mul_inv_cancel₀ (hs0 x hx'), mul_one] at hmem

/-- Let `I` be a finite set of nonzero elements with inverses in `C`. If `V` contains `C[I]`, then `C[I]` lies in the local ring of `C` at the center of `V`: an element `y` of `I` is `1/y⁻¹`. So `Spec C[I]` is an open set of `Spec C`. -/
theorem sup_adjoin_le_centerLocalSubalgebra {V : ValuationSubring K} {C : Subalgebra k K}
    {I : Finset K} (hI : ∀ y ∈ I, y ≠ 0 ∧ y⁻¹ ∈ C)
    (hV : ∀ d : (C ⊔ Algebra.adjoin k (I : Set K) : Subalgebra k K), (d : K) ∈ V) :
    C ⊔ Algebra.adjoin k (I : Set K) ≤ centerLocalSubalgebra V C := by
  refine sup_le (fun x hx => Monomialization.subset_centerLocalRing V C hx)
    (Algebra.adjoin_le fun y hy => ?_)
  have hyV : y ∈ V := hV ⟨y, Algebra.mem_sup_right (Algebra.subset_adjoin hy)⟩
  exact ⟨1, C.one_mem, y⁻¹, (hI y hy).2, inv_ne_zero (hI y hy).1, by rwa [inv_inv],
    by rw [one_div, inv_inv]⟩

/-- `ModelRestriction k K` holds for each field extension `K/k`. Let `S` and `W` be models such that each valuation with a center on `S` has a center on `W`, and such that the rational map `W ⇢ S` is defined at the center of each such valuation. Then the open set `Y` of `W` above `S` is a model. It is proper and birational over `S`, and it has its local rings in `W`. The set `Y` is covered by finitely many basic open sets of the charts of `W`, by the compactness of `ZR(K/k)`. -/
theorem modelRestriction : ModelRestriction k K := by
  classical
  intro S W hS hW hSW hdef
  have hex : ∀ w : {w : ZariskiRiemann k K // HasCenterOn w.toValuationSubring S},
      ∃ C ∈ W, ∃ A ∈ S, ∃ I : Finset K, (∀ y ∈ I, y ≠ 0 ∧ y⁻¹ ∈ C) ∧
        A ≤ C ⊔ Algebra.adjoin k (I : Set K) ∧
        ∀ d : (C ⊔ Algebra.adjoin k (I : Set K) : Subalgebra k K),
          (d : K) ∈ w.1.toValuationSubring := by
    rintro ⟨w, hw⟩
    obtain ⟨C, hC, hCw⟩ := hSW _ hw
    obtain ⟨A, hA, hAC⟩ := hdef _ hw C hC hCw
    obtain ⟨I, hI, hAD⟩ := exists_finset_le_sup (hS.2.2.1 A hA).1 hAC
    refine ⟨C, hC, A, hA, I, fun y hy => ⟨(hI y hy).1, (hI y hy).2.1⟩, hAD, ?_⟩
    exact sup_subset_valuationSubring hCw
      (forall_mem_adjoin w.algebraMap_mem fun y hy => (hI y hy).2.2)
  choose C hC A hA I hI hAD hDw using hex
  let D : {w : ZariskiRiemann k K // HasCenterOn w.toValuationSubring S} → Subalgebra k K :=
    fun w => C w ⊔ Algebra.adjoin k (I w : Set K)
  have hDa : ∀ w, IsAffineModel (D w) := fun w =>
    isAffineModel_sup (hW.2.2.1 (C w) (hC w)) (Subalgebra.fg_adjoin_finset _)
  have hDC : ∀ w, ∀ V : ValuationSubring K, (∀ d : D w, (d : K) ∈ V) →
      D w ≤ centerLocalSubalgebra V (C w) := fun w V hV =>
    sup_adjoin_le_centerLocalSubalgebra (hI w) hV
  obtain ⟨t, ht⟩ := (T8Compactness.isCompact_setOf_hasCenterOn hS.2.1).elim_finite_subcover
    (fun w => {w' : ZariskiRiemann k K | ∀ d : D w, (d : K) ∈ w'.toValuationSubring})
    (fun w => isOpen_setOf_forall_mem (hDa w).1)
    (fun w hw => Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hDw ⟨w, hw⟩⟩)
  have hcov : ∀ V : ValuationSubring K, HasCenterOn V S → ∃ w ∈ t, ∀ d : D w, (d : K) ∈ V := by
    intro V hV
    have hmem : ZariskiRiemann.mk (A := k) V (algebraMap_mem_of_hasCenterOn hV) ∈
        {w : ZariskiRiemann k K | HasCenterOn w.toValuationSubring S} := hV
    obtain ⟨w, hw, hDV⟩ := by simpa only [Set.mem_iUnion, exists_prop] using ht hmem
    exact ⟨w, hw, hDV⟩
  have hmemY : ∀ w ∈ t, D w ∈ (t.image D : Set (Subalgebra k K)) := fun w hw =>
    Finset.mem_coe.mpr (Finset.mem_image_of_mem D hw)
  refine ⟨(t.image D : Set (Subalgebra k K)), ⟨?_, (t.image D).finite_toSet, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨A₀, hA₀⟩ := hS.1
    obtain ⟨w, hw, -⟩ := hcov ⊤ ⟨A₀, hA₀, fun a => ValuationSubring.mem_top _⟩
    exact ⟨D w, hmemY w hw⟩
  · intro E hE
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hE)
    exact hDa w
  · intro E hE E' hE' V hEV hE'V
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hE)
    obtain ⟨w', -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hE')
    have hCV : ∀ c : C w, (c : K) ∈ V := fun c => hEV ⟨c, Algebra.mem_sup_left c.2⟩
    have hC'V : ∀ c : C w', (c : K) ∈ V := fun c => hE'V ⟨c, Algebra.mem_sup_left c.2⟩
    intro x hx
    have h1 : x ∈ centerLocalRing V (C w) := hDC w V hEV hx
    have h2 := centerLocalRing_subset_of_subset
      (hW.2.2.2 (C w) (hC w) (C w') (hC w') V hCV hC'V) h1
    exact centerLocalRing_mono V (le_sup_left : C w' ≤ D w') h2
  · intro E hE V hEV
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hE)
    exact ⟨A w, hA w, fun x hx => Monomialization.subset_centerLocalRing V (D w) (hAD w hx)⟩
  · intro V hV
    obtain ⟨w, hw, hDV⟩ := hcov V hV
    exact ⟨D w, hmemY w hw, hDV⟩
  · intro E hE V hEV
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hE)
    exact ⟨C w, hC w, fun c => hEV ⟨c, Algebra.mem_sup_left c.2⟩,
      centerLocalRing_eq_of_le le_sup_left (hDC w V hEV)⟩

end Restriction

/-! ### The projective closure of an affine model -/

section Projective

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

variable (k) in
/-- The projective closure of `Spec k[T]`: the charts `k[x/t : x ∈ T]` for `t ∈ T` with `t ≠ 0`. -/
def projModel (T : Finset K) : Set (Subalgebra k K) :=
  {D | ∃ t ∈ T, t ≠ 0 ∧ D = T8Compactness.projectiveChart k T t}

/-- Let `1 ∈ T`, and let `k[T]` contain an affine model. Then each chart `k[x/t : x ∈ T]` with `t ≠ 0` has the fraction field `K`. Each `x ∈ T` is `(x/t)/(1/t)`. -/
theorem isFractionRing_projectiveChart {T : Finset K} (h1 : (1 : K) ∈ T)
    {A : Subalgebra k K} (hA : IsAffineModel A) (hAT : A ≤ Algebra.adjoin k (T : Set K))
    {t : K} (ht0 : t ≠ 0) : IsFractionRing (T8Compactness.projectiveChart k T t) K := by
  have : IsFractionRing A K := hA.2
  have hT : ∀ x ∈ T, x ∈ IntermediateField.adjoin k ((fun x => x / t) '' (T : Set K)) := by
    intro x hx
    have hx' : x / t ∈ IntermediateField.adjoin k ((fun x => x / t) '' (T : Set K)) :=
      IntermediateField.subset_adjoin k _ ⟨x, hx, rfl⟩
    have h1' : 1 / t ∈ IntermediateField.adjoin k ((fun x => x / t) '' (T : Set K)) :=
      IntermediateField.subset_adjoin k _ ⟨1, h1, rfl⟩
    have h := div_mem hx' h1'
    rwa [div_div_div_cancel_right₀ ht0, div_one] at h
  have hAL : A ≤ (IntermediateField.adjoin k ((fun x => x / t) '' (T : Set K))).toSubalgebra :=
    hAT.trans (Algebra.adjoin_le fun x hx => hT x hx)
  refine IsFractionRing.of_field _ K fun z => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) z
  have ha : (a : K) ∈ IntermediateField.adjoin k ((fun x => x / t) '' (T : Set K)) := hAL a.2
  have hb : (b : K) ∈ IntermediateField.adjoin k ((fun x => x / t) '' (T : Set K)) := hAL b.2
  obtain ⟨r, hr, s, hs, hrs⟩ := IntermediateField.mem_adjoin_iff_div.mp (div_mem ha hb)
  exact ⟨⟨r, hr⟩, ⟨s, hs⟩, hrs⟩

/-- Let `1 ∈ T`, and let `k[T]` contain an affine model. Then the projective closure of `Spec k[T]` is a model. It is separated because `x/t = (x/u)/(t/u)`. -/
theorem isModel_projModel {T : Finset K} (h1 : (1 : K) ∈ T) {A : Subalgebra k K}
    (hA : IsAffineModel A) (hAT : A ≤ Algebra.adjoin k (T : Set K)) :
    IsModel k (projModel k T) := by
  classical
  refine ⟨⟨_, 1, h1, one_ne_zero, rfl⟩, ?_, ?_, ?_⟩
  · refine (T.finite_toSet.image fun t => T8Compactness.projectiveChart k T t).subset ?_
    rintro _ ⟨t, ht, -, rfl⟩
    exact ⟨t, ht, rfl⟩
  · rintro _ ⟨t, -, ht0, rfl⟩
    refine ⟨?_, isFractionRing_projectiveChart h1 hA hAT ht0⟩
    rw [T8Compactness.projectiveChart, ← Finset.coe_image]
    exact Subalgebra.fg_adjoin_finset _
  · rintro _ ⟨t, ht, ht0, rfl⟩ _ ⟨u, hu, hu0, rfl⟩ V hD -
    have hle : T8Compactness.projectiveChart k T t ≤
        centerLocalSubalgebra V (T8Compactness.projectiveChart k T u) := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨x, hx, rfl⟩
      have hut : u / t ∈ V := hD ⟨u / t, T8Compactness.div_mem_projectiveChart hu t⟩
      refine ⟨x / u, T8Compactness.div_mem_projectiveChart hx u, t / u,
        T8Compactness.div_mem_projectiveChart ht u, div_ne_zero ht0 hu0, by rwa [inv_div], ?_⟩
      rw [div_div_div_cancel_right₀ hu0]
    exact fun x hx => hle hx

/-- If `1 ∈ T`, then each valuation of `K/k` has a center on the projective closure of `Spec k[T]`. Take `t ∈ T` with the largest value. Then `x/t ∈ V` for each `x ∈ T`. -/
theorem hasCenterOn_projModel {T : Finset K} (h1 : (1 : K) ∈ T) {V : ValuationSubring K}
    (hV : ∀ c : k, algebraMap k K c ∈ V) : HasCenterOn V (projModel k T) := by
  obtain ⟨t, ht, hmax⟩ := T.exists_max_image (fun x => V.valuation x) ⟨1, h1⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    have h : V.valuation 1 ≤ V.valuation 0 := hmax 1 h1
    rw [map_one, map_zero] at h
    exact absurd h (by simp)
  have hvt : 0 < V.valuation t := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ht0)
  refine ⟨_, ⟨t, ht, ht0, rfl⟩,
    forall_mem_adjoin (s := (fun x => x / t) '' (T : Set K)) hV ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  change x / t ∈ V
  rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ hvt]
  exact hmax x hx

/-- Each affine model `A` is a chart of a complete model: the projective closure of `Spec A`. -/
theorem exists_complete_mem {A : Subalgebra k K} (hA : IsAffineModel A) :
    ∃ X : Set (Subalgebra k K), A ∈ X ∧ IsModel k X ∧
      ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → HasCenterOn V X := by
  classical
  obtain ⟨s, hs⟩ := hA.1
  have h1 : (1 : K) ∈ insert 1 s := Finset.mem_insert_self 1 s
  refine ⟨projModel k (insert 1 s), ⟨1, h1, one_ne_zero, ?_⟩, isModel_projModel h1 hA ?_,
    fun V hV => hasCenterOn_projModel h1 hV⟩
  · rw [T8Compactness.projectiveChart_insert_one, hs]
  · rw [← hs, Finset.coe_insert]
    exact Algebra.adjoin_mono (Set.subset_insert _ _)

/-- Let `M` be a finite set of affine models, and let `A₀` be an affine model. Then there is a complete model `X` such that each member `A` of `M` lies in the local ring of each chart `C` of `X` at the center of each valuation that contains `A` and `C`. The model `X` is the join of the projective closures of `Spec A₀` and of the `Spec A` for `A ∈ M`. -/
theorem exists_complete_of_finite {M : Set (Subalgebra k K)} (hM : M.Finite)
    (hMa : ∀ A ∈ M, IsAffineModel A) {A₀ : Subalgebra k K} (hA₀ : IsAffineModel A₀) :
    ∃ X : Set (Subalgebra k K), IsModel k X ∧
      (∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → HasCenterOn V X) ∧
      ∀ A ∈ M, ∀ C ∈ X, ∀ V : ValuationSubring K, (∀ a : A, (a : K) ∈ V) →
        (∀ c : C, (c : K) ∈ V) → (A : Set K) ⊆ centerLocalRing V C := by
  revert hMa
  induction M, hM using Set.Finite.induction_on with
  | empty =>
    intro _
    obtain ⟨X, -, hX, hXc⟩ := exists_complete_mem hA₀
    exact ⟨X, hX, hXc, fun A hA => by simp at hA⟩
  | @insert A M hAM hM ih =>
    intro hMa
    obtain ⟨X₁, hX₁, hc₁, hsub₁⟩ := ih fun B hB => hMa B (Set.mem_insert_of_mem A hB)
    obtain ⟨X₂, hAX₂, hX₂, hc₂⟩ := exists_complete_mem (hMa A (Set.mem_insert A M))
    refine ⟨join X₁ X₂, isModel_join hX₁ hX₂,
      fun V hV => hasCenterOn_join_iff.2 ⟨hc₁ V hV, hc₂ V hV⟩, ?_⟩
    rintro B hB _ ⟨C₁, hC₁, C₂, hC₂, rfl⟩ V hBV hCV
    have hC₁V : ∀ c : C₁, (c : K) ∈ V := fun c =>
      hCV ⟨c, le_sup_left (a := C₁) (b := C₂) c.2⟩
    have hC₂V : ∀ c : C₂, (c : K) ∈ V := fun c =>
      hCV ⟨c, le_sup_right (a := C₁) (b := C₂) c.2⟩
    rcases hB with rfl | hB
    · exact (hX₂.2.2.2 _ hAX₂ C₂ hC₂ V hBV hC₂V).trans
        (centerLocalRing_mono V (le_sup_right (a := C₁) (b := C₂)))
    · exact (hsub₁ B hB C₁ hC₁ V hBV hC₁V).trans
        (centerLocalRing_mono V (le_sup_left (a := C₁) (b := C₂)))

end Projective

/-! ### Normalization -/

section Normalization

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- The normalization of a chart `C`: the integral closure of `C` in `K`, as a `k`-subalgebra. -/
def normalizationChart (C : Subalgebra k K) : Subalgebra k K :=
  (integralClosure C K).restrictScalars k

/-- An element of `K` is in the normalization of `C` if and only if it is integral over `C`. -/
theorem mem_normalizationChart {C : Subalgebra k K} {x : K} :
    x ∈ normalizationChart C ↔ IsIntegral C x :=
  Iff.rfl

/-- A chart lies in its normalization. -/
theorem le_normalizationChart (C : Subalgebra k K) : C ≤ normalizationChart C := fun x hx =>
  isIntegral_algebraMap (R := C) (x := (⟨x, hx⟩ : C))

/-- The normalization of a chart in `V` is in `V`, because `V` is integrally closed. -/
theorem normalizationChart_subset {C : Subalgebra k K} {V : ValuationSubring K}
    (h : ∀ c : C, (c : K) ∈ V) : ∀ a : normalizationChart C, (a : K) ∈ V := by
  intro a
  let φ : C →+* V := (C.val : C →+* K).codRestrict V h
  have hint : IsIntegral V (RingHom.id K a) :=
    IsIntegral.map_of_comp_eq φ (RingHom.id K) (by ext; rfl) (mem_normalizationChart.mp a.2)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [RingHom.id_apply] at hy
  rw [← hy]
  exact y.2

/-- The normalization of an affine model is an affine model. This is the theorem of E. Noether: the integral closure is finite over the chart. -/
theorem isAffineModel_normalizationChart {C : Subalgebra k K} (hC : IsAffineModel C) :
    IsAffineModel (normalizationChart C) := by
  have hft : Algebra.FiniteType k C := (Subalgebra.fg_iff_finiteType C).mp hC.1
  have : IsFractionRing C K := hC.2
  have hfin : Module.Finite C (integralClosure C K) :=
    Singularity.Algebra.finite_integralClosure_of_isFractionRing k C K
  have hftB : Algebra.FiniteType k (integralClosure C K) :=
    Algebra.FiniteType.trans (S := C) hft inferInstance
  have hftA : Algebra.FiniteType k (normalizationChart C) := hftB
  refine ⟨(Subalgebra.fg_iff_finiteType _).mpr hftA, ?_⟩
  refine IsFractionRing.of_field _ K fun z => ?_
  obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := C) z
  exact ⟨⟨x, le_normalizationChart C x.2⟩, ⟨y, le_normalizationChart C y.2⟩, rfl⟩

/-- The normalization of a chart with fraction field `K` is integrally closed. -/
theorem isIntegrallyClosed_normalizationChart {C : Subalgebra k K} (hC : IsFractionRing C K) :
    IsIntegrallyClosed (normalizationChart C) := by
  have hic : IsIntegrallyClosed (integralClosure C K) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension K
  exact hic

/-- Let `T` be an integrally closed subalgebra of `K` with fraction field `K`. If `A ≤ T` and `x` is integral over `A`, then `x ∈ T`. -/
theorem mem_of_isIntegral {T A : Subalgebra k K} [IsIntegrallyClosed T] [IsFractionRing T K]
    (hAT : A ≤ T) {x : K} (hx : IsIntegral A x) : x ∈ T := by
  let φ : A →+* T := (A.val : A →+* K).codRestrict T fun a => hAT a.2
  have hint : IsIntegral T (RingHom.id K x) :=
    IsIntegral.map_of_comp_eq φ (RingHom.id K) (by ext; rfl) hx
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [RingHom.id_apply] at hy
  rw [← hy]
  exact y.2

/-- Let `B ⊆ V` be an integrally closed chart. Then its local ring at the center of `V` is integrally closed. It is the localization of `B` at the center. -/
theorem isIntegrallyClosed_centerLocalSubalgebra {V : ValuationSubring K} (B : Subalgebra k K)
    (h : ∀ b : B, (b : K) ∈ V) [IsIntegrallyClosed B] :
    IsIntegrallyClosed (centerLocalSubalgebra V B) := by
  set T := centerLocalSubalgebra V B
  set q := valuationCenter V B h
  have hmemq : ∀ a : B, a ∈ q ↔ V.valuation a < 1 := fun a =>
    V.valuation_lt_one_iff ⟨a, h a⟩
  have hBT : ∀ a : B, (a : K) ∈ T := fun a => Monomialization.subset_centerLocalRing V B a.2
  let j : B →+* T := (B.val : B →+* K).codRestrict T hBT
  let _ : Algebra B T := j.toAlgebra
  have hloc : IsLocalization q.primeCompl T := by
    refine (isLocalization_iff q.primeCompl T).mpr
      ⟨fun a => ?_, fun z => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
    · have ha0 : ((a : B) : K) ≠ 0 := fun h0 => a.2 (by
        rw [show (a : B) = 0 from Subtype.ext h0]
        exact q.zero_mem)
      have hv : V.valuation ((a : B) : K) = 1 :=
        le_antisymm ((V.valuation_le_one_iff _).mpr (h _))
          (not_lt.mp ((hmemq _).not.mp (Ideal.mem_primeCompl_iff.mp a.2)))
      have hinv : ((a : B) : K)⁻¹ ∈ T := by
        refine ⟨1, B.one_mem, (a : B), (a : B).2, ha0, ?_, (one_div _).symm⟩
        rw [← V.valuation_le_one_iff, map_inv₀, hv, inv_one]
      refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
      change ((a : B) : K) * ((a : B) : K)⁻¹ = 1
      exact mul_inv_cancel₀ ha0
    · obtain ⟨b, hb, c, hc, hc0, hcV, hz⟩ := z.2
      have hunit : IsUnit (⟨c, h ⟨c, hc⟩⟩ : V) :=
        IsUnit.of_mul_eq_one ⟨c⁻¹, hcV⟩ (Subtype.ext (mul_inv_cancel₀ hc0))
      have hc1 : V.valuation c = 1 := (V.valuation_eq_one_iff _).mp hunit
      have hcq : (⟨c, hc⟩ : B) ∈ q.primeCompl := by
        rw [Ideal.mem_primeCompl_iff, hmemq]
        change ¬ V.valuation c < 1
        rw [hc1]
        exact lt_irrefl _
      refine ⟨(⟨b, hb⟩, ⟨_, hcq⟩), Subtype.ext ?_⟩
      change (z : K) * c = b
      rw [hz, div_mul_cancel₀ b hc0]
    · have hab' : (a : K) = b := congrArg (fun t : T => (t : K)) hab
      rw [Subtype.ext hab']
  exact isIntegrallyClosed_of_isLocalization T q.primeCompl q.primeCompl_le_nonZeroDivisors

/-- Let `A ⊆ V` be a chart with a regular local ring at the center of `V`. Then this local ring, as a subalgebra of `K`, is integrally closed. A regular local ring is integrally closed. -/
theorem isIntegrallyClosed_centerLocalSubalgebra_of_isRegular {V : ValuationSubring K}
    {A : Subalgebra k K} (hAV : ∀ a : A, (a : K) ∈ V)
    (hreg : IsRegularLocalRing (Localization.AtPrime (valuationCenter V A hAV))) :
    IsIntegrallyClosed (centerLocalSubalgebra V A) := by
  have hT : centerSubring V A.toSubring = (centerLocalSubalgebra V A).toSubring :=
    SetLike.coe_injective (centerLocalRing_eq_centerSubring hAV).symm
  have h1 := (isRegularLocalRing_localization_iff A hAV).mp hreg
  have h2 : IsRegularLocalRing (centerLocalSubalgebra V A) :=
    IsRegularLocalRing.of_ringEquiv (RingEquiv.subringCongr hT)
  exact Singularity.Algebra.isIntegrallyClosed_of_isRegularLocalRing _

/-- Let `B` be a chart with fraction field `K`, whose local ring at the center of `V` is integrally closed. If the chart `C` lies in this local ring, then so does the normalization of `C`. -/
theorem normalizationChart_subset_centerLocalRing {V : ValuationSubring K}
    {B C : Subalgebra k K} (hBf : IsFractionRing B K)
    (hT : IsIntegrallyClosed (centerLocalSubalgebra V B))
    (hCB : (C : Set K) ⊆ centerLocalRing V B) :
    (normalizationChart C : Set K) ⊆ centerLocalRing V B := by
  have : IsFractionRing (centerLocalSubalgebra V B) K := by
    refine IsFractionRing.of_field _ K fun z => ?_
    obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := B) z
    exact ⟨⟨x, Monomialization.subset_centerLocalRing V B x.2⟩,
      ⟨y, Monomialization.subset_centerLocalRing V B y.2⟩, rfl⟩
  exact fun x hx => mem_of_isIntegral (T := centerLocalSubalgebra V B) hCB
    (mem_normalizationChart.mp hx)

/-- The normalization of a set of charts. -/
def normalization (X : Set (Subalgebra k K)) : Set (Subalgebra k K) :=
  normalizationChart '' X

/-- The normalization of a complete model is a complete normal model. -/
theorem isCompleteNormalModel_normalization {X : Set (Subalgebra k K)} (hX : IsModel k X)
    (hc : ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → HasCenterOn V X) :
    IsCompleteNormalModel k (normalization X) := by
  refine ⟨hX.2.1.image _, ?_, fun V hV => ?_, ?_⟩
  · rintro _ ⟨C, hC, rfl⟩
    exact ⟨isAffineModel_normalizationChart (hX.2.2.1 C hC),
      isIntegrallyClosed_normalizationChart (hX.2.2.1 C hC).2⟩
  · obtain ⟨C, hC, hCV⟩ := hc V hV
    exact ⟨_, ⟨C, hC, rfl⟩, normalizationChart_subset hCV⟩
  · rintro _ ⟨C, hC, rfl⟩ _ ⟨C', hC', rfl⟩ V hV hV'
    have hCV : ∀ c : C, (c : K) ∈ V := fun c => hV ⟨c, le_normalizationChart C c.2⟩
    have hC'V : ∀ c : C', (c : K) ∈ V := fun c => hV' ⟨c, le_normalizationChart C' c.2⟩
    have : IsIntegrallyClosed (normalizationChart C') :=
      isIntegrallyClosed_normalizationChart (hX.2.2.1 C' hC').2
    exact normalizationChart_subset_centerLocalRing
      (isAffineModel_normalizationChart (hX.2.2.1 C' hC')).2
      (isIntegrallyClosed_centerLocalSubalgebra _ hV')
      ((hX.2.2.2 C hC C' hC' V hCV hC'V).trans
        (centerLocalRing_mono V (le_normalizationChart C')))

/-- Let the model `X` be a set of charts of a complete model `X'`. Then the normalization of `X'` is a normal completion of `X`. At a regular center on `X`, the local ring of `X` is integrally closed, so the normalization does not change it. -/
theorem isNormalCompletion_normalization {X X' : Set (Subalgebra k K)} (hX : IsModel k X)
    (hXX' : X ⊆ X') (hX' : IsModel k X')
    (hc : ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → HasCenterOn V X') :
    IsNormalCompletion X (normalization X') := by
  refine ⟨isCompleteNormalModel_normalization hX' hc, ?_, ?_⟩
  · rintro _ ⟨C, hC, rfl⟩ V hV ⟨A, hA, hAV⟩
    exact ⟨A, hA, (hX'.2.2.2 A (hXX' hA) C hC V hAV
      fun c => hV ⟨c, le_normalizationChart C c.2⟩).trans
        (centerLocalRing_mono V (le_normalizationChart C))⟩
  · rintro V hreg _ ⟨C, hC, rfl⟩ A hA hV hAV
    have hCV : ∀ c : C, (c : K) ∈ V := fun c => hV ⟨c, le_normalizationChart C c.2⟩
    have hregA := isRegular_of_hasRegularCenterOn (isSeparatedModel_of_isModel hX) hreg hA hAV
    have h1 : (normalizationChart C : Set K) ⊆ centerLocalRing V A :=
      normalizationChart_subset_centerLocalRing (hX.2.2.1 A hA).2
        (isIntegrallyClosed_centerLocalSubalgebra_of_isRegular hAV hregA)
        (hX'.2.2.2 C hC A (hXX' hA) V hCV hAV)
    have h2 : (A : Set K) ⊆ centerLocalRing V (normalizationChart C) :=
      (hX'.2.2.2 A (hXX' hA) C hC V hAV hCV).trans
        (centerLocalRing_mono V (le_normalizationChart C))
    exact (centerLocalRing_subset_of_subset h1).antisymm (centerLocalRing_subset_of_subset h2)

/-- An affine model `A` has a normal completion: the normalization of the projective closure of `Spec A`. -/
theorem exists_isNormalCompletion_singleton {A : Subalgebra k K} (hA : IsAffineModel A) :
    ∃ Abar : Set (Subalgebra k K), IsNormalCompletion {A} Abar := by
  obtain ⟨X, hAX, hX, hXc⟩ := exists_complete_mem hA
  exact ⟨normalization X, isNormalCompletion_normalization (isModel_singleton hA)
    (Set.singleton_subset_iff.mpr hAX) hX hXc⟩

/-- Each model `M` has a complete normal model `M̄` that maps to `M` above `M`: if a valuation has a center on `M` and contains a chart `C` of `M̄`, then a chart of `M` lies in the local ring of `C`. These are the first two conditions of `IsNormalCompletion M M̄`. The model `M̄` is the normalization of the join of the projective closures of the charts of `M`. -/
theorem exists_completion_of_isModel {M : Set (Subalgebra k K)} (hM : IsModel k M) :
    ∃ Mbar : Set (Subalgebra k K), IsCompleteNormalModel k Mbar ∧
      ∀ C ∈ Mbar, ∀ V : ValuationSubring K, (∀ c : C, (c : K) ∈ V) → HasCenterOn V M →
        ∃ A ∈ M, (A : Set K) ⊆ centerLocalRing V C := by
  obtain ⟨A₀, hA₀⟩ := hM.1
  obtain ⟨X, hX, hXc, hXM⟩ := exists_complete_of_finite hM.2.1 hM.2.2.1 (hM.2.2.1 A₀ hA₀)
  refine ⟨normalization X, isCompleteNormalModel_normalization hX hXc, ?_⟩
  rintro _ ⟨C, hC, rfl⟩ V hV ⟨A, hA, hAV⟩
  exact ⟨A, hA, (hXM A hA C hC V hAV fun c => hV ⟨c, le_normalizationChart C c.2⟩).trans
    (centerLocalRing_mono V (le_normalizationChart C))⟩

end Normalization

/-! ### The theorem of Nagata -/

section Nagata

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

/-- The theorem of Nagata on compactification, for the models of Zariski. Each model `X` of `K/k` is a set of charts of a complete model `X'`: each valuation of `K/k` has a center on `X'`.

This is a known theorem. A separated scheme `X` of finite type over `k` is an open subscheme of a proper scheme `X'` over `k` ([Nag62], [Con07, Theorem 4.1]). If `X` is integral, then the closure of `X` in `X'` is integral, so take `X'` integral with function field `K`. Cover the closed set `X' \ X` by finitely many affine open sets of `X'`. Their coordinate rings and the charts of `X` form a separated model. It is complete by the valuative criterion of properness. -/
def NagataCompactification : Prop :=
  ∀ X : Set (Subalgebra k K), IsModel k X → ∃ X' : Set (Subalgebra k K), X ⊆ X' ∧
    IsModel k X' ∧ ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → HasCenterOn V X'

variable {k K}

/-- The theorem of Nagata gives `CompleteNormalCompletion k K`. The normal completion is the normalization of the complete model. -/
theorem completeNormalCompletion_of_nagataCompactification (h : NagataCompactification k K) :
    CompleteNormalCompletion k K := by
  intro X hX
  obtain ⟨X', hXX', hX', hc⟩ := h X hX
  exact ⟨normalization X', isNormalCompletion_normalization hX hXX' hX' hc⟩

end Nagata

/-! ### Box E8 with the fundamental theorem as its only hypothesis -/

section FundamentalPair

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- `Fund_n`, applied once for each member of a finite set `t` of affine models. This is `T8Reductions.exists_regularOn_finset` with the normal completion of an affine model of this file. -/
theorem exists_regularOn_finset' (hF : FundamentalPair k K) {M₀ : Set (Subalgebra k K)}
    (h₀ : IsCompleteNormalModel k M₀) (t : Finset (Subalgebra k K))
    (ht : ∀ B ∈ t, IsAffineModel B) :
    ∃ W : Set (Subalgebra k K), IsCompleteNormalModel k W ∧ ModelDominates W M₀ ∧
      ∀ V : ValuationSubring K, HasRegularCenterOn V M₀ ∨
        HasRegularCenterOn V (t : Set (Subalgebra k K)) → HasRegularCenterOn V W := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨M₀, h₀, modelDominates_refl M₀, fun V hV => ?_⟩
    rcases hV with hV | ⟨B, hB, -⟩
    · exact hV
    · simp at hB
  | @insert A t hAt ih =>
    obtain ⟨W, hW, hWM, hWreg⟩ := ih fun B hB => ht B (Finset.mem_insert_of_mem hB)
    obtain ⟨Abar, hAbar⟩ :=
      exists_isNormalCompletion_singleton (ht A (Finset.mem_insert_self A t))
    obtain ⟨W', hW', hW'W, -, hW'reg⟩ := hF W Abar hW hAbar.1
    refine ⟨W', hW', modelDominates_trans hW'W hWM, fun V hV => ?_⟩
    rcases hV with hV | ⟨B, hB, hBV, hreg⟩
    · exact hW'reg V (Or.inl (hWreg V (Or.inl hV)))
    · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hB) with rfl | hB
      · exact hW'reg V (Or.inr
          (hasRegularCenterOn_of_isNormalCompletion hAbar ⟨B, Set.mem_singleton _, hBV, hreg⟩))
      · exact hW'reg V (Or.inl (hWreg V (Or.inr ⟨B, Finset.mem_coe.mpr hB, hBV, hreg⟩)))

/-- Box E8 (Proposition 12.1.7 of Volume 9), for one function field, with the conclusion of `Fund_n` as its only hypothesis. Let `M` be a model such that each valuation with a center on `M` has `LU^-`. Then there is a regular model `W` that is proper and birational over `M`. The proof is the proof of `T8Reductions.patchFour_conclusion_of_fundamentalPair`, with the completion and the restriction of this file. -/
theorem patchFour_conclusion_of_fundamentalPair' (hF : FundamentalPair k K)
    {M : Set (Subalgebra k K)} (hM : IsModel k M)
    (hLU : ∀ V : ValuationSubring K, HasCenterOn V M → HasRegularCenter k V ∅) :
    ∃ W : Set (Subalgebra k K), IsModel k W ∧ IsProperBirational W M ∧ IsRegularModel W := by
  obtain ⟨t, ht, htV⟩ := exists_finset_of_isModel hM.2.1 hLU
  obtain ⟨Mbar, hMbar, hMbarM⟩ := exists_completion_of_isModel hM
  obtain ⟨W, hW, hWM, hWreg⟩ := exists_regularOn_finset' hF hMbar t ht
  obtain ⟨Y, hY, hYM, hYW⟩ := modelRestriction M W hM (isModel_of_isCompleteNormalModel hW)
    (fun V hV => hasCenterOn_of_isCompleteNormalModel hW (algebraMap_mem_of_hasCenterOn hV))
    (fun V hV C hC hCV => by
      obtain ⟨D, hD, hDV, hDC⟩ := exists_center_of_modelDominates hWM hC hCV
      obtain ⟨A, hA, hAD⟩ := hMbarM D hD V hDV hV
      exact ⟨A, hA, hAD.trans hDC⟩)
  refine ⟨Y, hY, hYM, isRegularModel_of_forall (isSeparatedModel_of_isModel hY) fun V hV => ?_⟩
  exact hasRegularCenterOn_of_hasLocalRingsIn (isSeparatedModel_of_isCompleteNormalModel hW) hYW
    hV (hWreg V (Or.inr (htV V (hasCenterOn_of_modelDominates hYM.1 hV))))

end FundamentalPair

/-! ### The statements over algebraically closed fields -/

/-- `ModelRestriction k K` for each function field `K/k`. This is the hypothesis `hR` of box E8 (`T8Reductions.patchFourAlgClosed_of_fundamentalTheoremInDim`). -/
theorem modelRestriction_of_isFunctionField (k K : Type u) [Field k] [Field K] [Algebra k K]
    (_hK : IsFunctionField k K) : ModelRestriction k K :=
  modelRestriction

/-- Box E8 (Proposition 12.1.7 of Volume 9) with `Fund_4` as its only hypothesis. `Fund_4` gives `PatchFour p` over algebraically closed fields. -/
theorem patchFourAlgClosed_of_fundamentalTheoremInDim' {p : ℕ}
    (hF : FundamentalTheoremInDim.{u} p 4) : PatchFourAlgClosed.{u} p := by
  intro k K _ _ _ _ _ hK htr M hM hLU
  exact patchFour_conclusion_of_fundamentalPair' (hF k K hK htr) hM
    fun V hV => by simpa using hLU V hV ∅ (by simp)

/-- Box E8 with the theorem of Nagata in place of `CompleteNormalCompletion`. This passes the proofs of this file to `T8Reductions.patchFourAlgClosed_of_fundamentalTheoremInDim`. -/
theorem patchFourAlgClosed_of_fundamentalTheoremInDim_of_nagata {p : ℕ}
    (hF : FundamentalTheoremInDim.{u} p 4)
    (hN : ∀ (k K : Type u) [Field k] [Field K] [Algebra k K], IsFunctionField k K →
      NagataCompactification k K) :
    PatchFourAlgClosed.{u} p :=
  patchFourAlgClosed_of_fundamentalTheoremInDim hF
    (fun k K _ _ _ hK => completeNormalCompletion_of_nagataCompactification (hN k K hK))
    (fun k K _ _ _ hK => modelRestriction_of_isFunctionField k K hK)

/-- The bridge from `Fund_4` to `TwoModelsFour p` over algebraically closed fields, with the theorem of Nagata. The restriction of models is proved in this file. -/
theorem twoModelsFourAlgClosed_of_fundamentalTheoremInDim' {p : ℕ}
    (hF : FundamentalTheoremInDim.{u} p 4)
    (hN : ∀ (k K : Type u) [Field k] [Field K] [Algebra k K], IsFunctionField k K →
      NagataCompactification k K) :
    TwoModelsFourAlgClosed.{u} p :=
  twoModelsFourAlgClosed_of_fundamentalTheoremInDim hF
    (fun k K _ _ _ hK => completeNormalCompletion_of_nagataCompactification (hN k K hK))
    (fun k K _ _ _ hK => modelRestriction_of_isFunctionField k K hK)

end Singularity.T8Completion
