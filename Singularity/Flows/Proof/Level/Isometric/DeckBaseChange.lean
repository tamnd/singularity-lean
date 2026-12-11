/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Evaluation
import Singularity.Flows.Proof.Level.Isometric.BaseChange
import Singularity.Flows.Proof.Level.Terminal

/-!
# Deck transformations of a base change

This file is part of item F26-6 of the plan for Statement F (issue #1434). Let `S` be a model at
level `j` over a large valued field `(P, w)` with the deck properties, and let `S₀` be a base change
of `S` to a big isometric extension `E₀` of `P`. Then `S₀` has the deck properties
(`Singularity.Model.PowerSeriesModel.DeckProperties.of_isBaseChange`), and if `S₀` has finitely many
deck transformations, so does `S`
(`Singularity.Model.PowerSeriesModel.deckTransformationsFinite_of_isBaseChange`).

* Sums along an isometry. Since `P` is spherically complete, a family of `P` has a sum exactly when
  its image in an isometric extension has one, and the sums correspond
  (`Singularity.Polydisc.valuedSum_map`). Hence composition and displacement norms commute with
  mapping the coefficients (`Singularity.Polydisc.comp_map`,
  `Singularity.Polydisc.displacementNorm_map`).
* Deck transformations of `S₀`. By the field `baseChange` of the deck properties of `S`, they are
  the images of the deck transformations of `S`. This gives every field of the deck properties of
  `S₀` except `hasSameFibreNorms`
  (`Singularity.Model.PowerSeriesModel.DeckProperties.of_isBaseChange_of_hasSameFibreNorms`).
  Homogeneity and base change of `S₀` use those of `S` at the composite extensions.
* Fibre norms. By the field `baseChange` again, `a` and `δ(a)` have the same fibre norms for `S₀`
  once `δ` is the only deck transformation of `S₀` taking `a` to `δ(a)`. Every deck transformation
  `δ₁` of `S` has a left inverse `ε`, found by the uniqueness at `0`
  (`Singularity.Model.PowerSeriesModel.DeckProperties.exists_comp_eq_X`). If `δ₂(a) = δ₁(a)`, then
  `ε ∘ δ₂` fixes `a`, so it is the identity by the uniqueness at `a`, and a left inverse of `ε`
  gives `δ₂(0) = δ₁(0)`, so `δ₂ = δ₁` by the uniqueness at `0`
  (`Singularity.Model.PowerSeriesModel.DeckProperties.eq_of_valueAt_map_eq`). The values of
  compositions come from `Singularity.Polydisc.valueAt_comp`.
* Finiteness. The deck transformations of `S` embed into those of `S₀`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Polydisc

section Map

variable {P Q ι : Type*} [Field P] [Field Q] {w : Valuation P ℝ≥0} {w' : Valuation Q ℝ≥0}
  (φ : P →+* Q) (hφ : ∀ x, w' (φ x) = w x)

include hφ

/-- An isometric embedding maps a sum of a family to a sum of the image family. -/
theorem HasValuedSum.map {g : ι → P} {y : P} (h : HasValuedSum w g y) :
    HasValuedSum w' (fun i => φ (g i)) (φ y) := fun ε hε => by
  obtain ⟨S, hS⟩ := h ε hε
  exact ⟨S, fun T hT => by rw [← map_sum, ← map_sub, hφ]; exact hS T hT⟩

/-- Over a spherically complete field, a family whose image under an isometric embedding has a sum
has a sum. -/
theorem HasValuedSum.exists_of_map (hP : IsSphericallyComplete w) {g : ι → P} {y' : Q}
    (h : HasValuedSum w' (fun i => φ (g i)) y') : ∃ y, HasValuedSum w g y := by
  classical
  choose S hS using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  set U : ℕ → Finset ι := fun n => (Finset.range (n + 1)).biUnion S
  have hU : ∀ n T, U n ⊆ T → w' (y' - φ (∑ i ∈ T, g i)) < 1 / (n + 1) := fun n T hT => by
    rw [map_sum]
    exact hS n T (subset_trans (Finset.subset_biUnion_of_mem S (Finset.self_mem_range_succ n)) hT)
  have hdist : ∀ n T T', U n ⊆ T → U n ⊆ T' →
      w (∑ i ∈ T, g i - ∑ i ∈ T', g i) < 1 / (n + 1) := fun n T T' hT hT' => by
    rw [← hφ, map_sub, show φ (∑ i ∈ T, g i) - φ (∑ i ∈ T', g i) =
      (y' - φ (∑ i ∈ T', g i)) - (y' - φ (∑ i ∈ T, g i)) by ring]
    exact (w'.map_sub _ _).trans_lt (max_lt (hU n T' hT') (hU n T hT))
  have hmono : ∀ m n, m ≤ n → U m ⊆ U n := fun m n hmn =>
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (Nat.succ_le_succ hmn))
  obtain ⟨x, hx⟩ := hP.exists_forall (fun n => ∑ i ∈ U n, g i) (fun n => 1 / (n + 1))
    fun m n => by
      rcases le_total m n with hmn | hnm
      · exact (hdist m _ _ le_rfl (hmono m n hmn)).le.trans (le_max_left _ _)
      · exact (hdist n _ _ (hmono n m hnm) le_rfl).le.trans (le_max_right _ _)
  refine ⟨x, fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨U n, fun T hT => ?_⟩
  have : x - ∑ i ∈ T, g i = (x - ∑ i ∈ U n, g i) + (∑ i ∈ U n, g i - ∑ i ∈ T, g i) := by ring
  rw [this]
  exact (w.map_add _ _).trans_lt
    (max_lt ((hx n).trans_lt hn) ((hdist n _ _ le_rfl hT).trans hn))

/-- Over a spherically complete field, sums commute with an isometric embedding. -/
theorem valuedSum_map (hP : IsSphericallyComplete w) (g : ι → P) :
    valuedSum w' (fun i => φ (g i)) = φ (valuedSum w g) := by
  by_cases h : ∃ y, HasValuedSum w g y
  · obtain ⟨y, hy⟩ := h
    rw [hy.valuedSum_eq, (hy.map φ hφ).valuedSum_eq]
  · have h' : ¬∃ y', HasValuedSum w' (fun i => φ (g i)) y' := fun ⟨_, hy'⟩ =>
      h (hy'.exists_of_map φ hφ hP)
    unfold valuedSum
    rw [dite_eq_right h', dite_eq_right h, map_zero]

/-- Over a spherically complete field, composition commutes with an isometric embedding. -/
theorem comp_map (hP : IsSphericallyComplete w) {j : ℕ} (δ : Fin j → MvPowerSeries (Fin j) P)
    (f : MvPowerSeries (Fin j) P) :
    MvPowerSeries.map φ (comp w δ f) =
      comp w' (fun m => MvPowerSeries.map φ (δ m)) (MvPowerSeries.map φ f) := by
  ext u
  rw [coeff_map]
  change φ (valuedSum w _) = valuedSum w' _
  rw [← valuedSum_map φ hφ hP]
  congr 1
  funext v
  rw [show (v.prod fun i e => MvPowerSeries.map φ (δ i) ^ e) =
      MvPowerSeries.map φ (v.prod fun i e => δ i ^ e) by
    simp only [Finsupp.prod, map_prod, map_pow], coeff_map, coeff_map, map_mul]

/-- Over a spherically complete field, composition of families commutes with an isometric embedding.
-/
theorem compFamily_map (hP : IsSphericallyComplete w) {j : ℕ}
    (δ δ' : Fin j → MvPowerSeries (Fin j) P) :
    compFamily w' (fun m => MvPowerSeries.map φ (δ m)) (fun m => MvPowerSeries.map φ (δ' m)) =
      fun m => MvPowerSeries.map φ (compFamily w δ δ' m) :=
  funext fun m => (comp_map φ hφ hP δ (δ' m)).symm

/-- An isometric embedding keeps displacement norms. -/
theorem displacementNorm_map {j : ℕ} (δ : Fin j → MvPowerSeries (Fin j) P) :
    displacementNorm w' (fun m => MvPowerSeries.map φ (δ m)) = displacementNorm w δ := by
  unfold displacementNorm
  congr 1
  funext m
  rw [← unitNorm_map φ hφ (δ m - X m), map_sub, map_X]

omit hφ in
/-- Mapping the coefficients along a ring map of fields is injective on families. -/
theorem map_family_injective {σ τ : Type*} :
    Function.Injective fun (δ : τ → MvPowerSeries σ P) m => MvPowerSeries.map φ (δ m) :=
  fun δ δ' h => funext fun m => by
    ext u
    apply φ.injective
    rw [← coeff_map, ← coeff_map]
    exact congrArg (coeff u) (congrFun h m)

end Map

section Identity

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- The coefficients of the monomial `X^v`. -/
theorem coeff_finsuppProd_X {σ : Type*} [DecidableEq σ] (v u : σ →₀ ℕ) :
    coeff u (v.prod fun i e => (X i : MvPowerSeries σ P) ^ e) = if u = v then 1 else 0 := by
  rw [← MvPowerSeries.monomial_one_eq, coeff_monomial]

/-- Composition with the identity family `X` is the identity. -/
theorem comp_X (f : MvPowerSeries (Fin j) P) : comp w (fun m => X m) f = f := by
  classical
  ext u
  change valuedSum w _ = _
  refine HasValuedSum.valuedSum_eq ?_
  convert hasValuedSum_of_support_subset (w := w) {u}
    (g := fun v => coeff v f * coeff u (v.prod fun i e => (X i : MvPowerSeries (Fin j) P) ^ e))
    (fun v hv => by
      rw [coeff_finsuppProd_X, ite_eq_right fun h => hv (Finset.mem_singleton.2 h.symm), mul_zero])
    using 1
  rw [Finset.sum_singleton, coeff_finsuppProd_X, ite_eq_left rfl, mul_one]

end Identity

end Polydisc

namespace Model

open Polydisc Hull

namespace PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K} {hj : j ≤ n}
  {S : PowerSeriesModel p w η t j} {E₀ : BigIsometricExtension k w}
  {S₀ : PowerSeriesModel p E₀.val (E₀.i.comp η) t j}

/-- The deck transformations of a base change are the images of the deck transformations. -/
theorem DeckProperties.isDeckTransformation_iff (hD : S.DeckProperties hj)
    (h₀ : S.IsBaseChange E₀ S₀) {δ' : Fin j → MvPowerSeries (Fin j) E₀.Q} :
    S₀.IsDeckTransformation hj δ' ↔ ∃ δ, S.IsDeckTransformation hj δ ∧
      δ' = fun m => MvPowerSeries.map (E₀.i : P →+* E₀.Q) (δ m) :=
  (hD.baseChange E₀ S₀ h₀).1 δ'

/-- The deck transformations of a base change up to a displacement are the images of the deck
transformations up to that displacement. -/
theorem DeckProperties.deckSet_eq (hD : S.DeckProperties hj) (h₀ : S.IsBaseChange E₀ S₀)
    (ρ : ℝ) : {δ' | S₀.IsDeckTransformation hj δ' ∧ displacementNorm E₀.val δ' ≤ ρ} =
      (fun δ m => MvPowerSeries.map (E₀.i : P →+* E₀.Q) (δ m)) ''
        {δ | S.IsDeckTransformation hj δ ∧ displacementNorm w δ ≤ ρ} := by
  ext δ'
  constructor
  · rintro ⟨hδ', hρ⟩
    obtain ⟨δ, hδ, rfl⟩ := (hD.isDeckTransformation_iff h₀).1 hδ'
    rw [displacementNorm_map (E₀.i : P →+* E₀.Q) E₀.val_i] at hρ
    exact ⟨δ, ⟨hδ, hρ⟩, rfl⟩
  · rintro ⟨δ, ⟨hδ, hρ⟩, rfl⟩
    exact ⟨(hD.isDeckTransformation_iff h₀).2 ⟨δ, hδ, rfl⟩, by
      rw [displacementNorm_map (E₀.i : P →+* E₀.Q) E₀.val_i]; exact hρ⟩

/-- **Deck properties of a base change**, given the field `hasSameFibreNorms`. If `S` has the deck
properties over the large field `P`, and every deck transformation of `S₀` moves every point of the
open unit polydisc of `E₀` to a point with the same fibre norms, then `S₀` has the deck properties.
-/
theorem DeckProperties.of_isBaseChange_of_hasSameFibreNorms (hP : IsLargeValuedField k w)
    (hD : S.DeckProperties hj) (h₀ : S.IsBaseChange E₀ S₀)
    (hsame : ∀ δ', S₀.IsDeckTransformation hj δ' → ∀ a, InOpenUnitPolydisc E₀.val a →
      S₀.HasSameFibreNorms hj a fun m => valueAt E₀.val a (δ' m)) :
    S₀.DeckProperties hj where
  existsUnique a a' h := (((hD.baseChange E₀ S₀ h₀).2 a a').1 h).2
  hasSameFibreNorms := hsame
  compFamily δ₁' δ₂' h₁ h₂ := by
    obtain ⟨δ₁, hδ₁, rfl⟩ := (hD.isDeckTransformation_iff h₀).1 h₁
    obtain ⟨δ₂, hδ₂, rfl⟩ := (hD.isDeckTransformation_iff h₀).1 h₂
    rw [compFamily_map (E₀.i : P →+* E₀.Q) E₀.val_i hP.isSphericallyComplete]
    exact (hD.isDeckTransformation_iff h₀).2 ⟨_, hD.compFamily δ₁ δ₂ hδ₁ hδ₂, rfl⟩
  displacementNorm_lt δ' h := by
    obtain ⟨δ, hδ, rfl⟩ := (hD.isDeckTransformation_iff h₀).1 h
    rw [displacementNorm_map (E₀.i : P →+* E₀.Q) E₀.val_i]
    exact hD.displacementNorm_lt δ hδ
  finite ρ hρ := by
    rw [hD.deckSet_eq h₀]
    exact (hD.finite ρ hρ).image _
  isHomogeneousEverywhere ρ E a ha := by
    obtain ⟨g, τ, hτ, hconj⟩ := hD.isHomogeneousEverywhere ρ (E₀.trans E) a ha
    have hβ : (fun m => MvPowerSeries.map (E.i : E₀.Q →+* E.Q) (S₀.baseMap hj m)) =
        fun m => MvPowerSeries.map ((E₀.trans E).i : P →+* (E₀.trans E).Q) (S.baseMap hj m) :=
      funext fun m => by rw [h₀.baseMap_eq hj m, BigIsometricExtension.map_trans]
    have hΔ : (fun δ m => MvPowerSeries.map (E.i : E₀.Q →+* E.Q) (δ m)) ''
        {δ' | S₀.IsDeckTransformation hj δ' ∧ displacementNorm E₀.val δ' ≤ ρ} =
        (fun δ m => MvPowerSeries.map ((E₀.trans E).i : P →+* (E₀.trans E).Q) (δ m)) ''
          {δ | S.IsDeckTransformation hj δ ∧ displacementNorm w δ ≤ ρ} := by
      rw [hD.deckSet_eq h₀, Set.image_image]
      exact Set.image_congr fun δ _ => funext fun m => (BigIsometricExtension.map_trans E₀ E _).symm
    refine ⟨g, τ, hτ, ?_⟩
    rw [hβ, hΔ]
    exact hconj
  baseChange E S' h' := by
    have hb := hD.baseChange (E₀.trans E) S' (h₀.trans h')
    refine ⟨fun δ'' => ⟨fun h => ?_, ?_⟩, hb.2⟩
    · obtain ⟨δ, hδ, rfl⟩ := (hb.1 δ'').1 h
      exact ⟨_, (hD.isDeckTransformation_iff h₀).2 ⟨δ, hδ, rfl⟩,
        funext fun m => BigIsometricExtension.map_trans E₀ E _⟩
    · rintro ⟨δ', hδ', rfl⟩
      obtain ⟨δ, hδ, rfl⟩ := (hD.isDeckTransformation_iff h₀).1 hδ'
      exact (hb.1 _).2 ⟨δ, hδ, funext fun m => (BigIsometricExtension.map_trans E₀ E _).symm⟩

/-- **Finiteness passes down from a base change.** If `S` has the deck properties and a base change
of `S` has finitely many deck transformations, so does `S`. -/
theorem deckTransformationsFinite_of_isBaseChange (hD : S.DeckProperties hj)
    (h₀ : S.IsBaseChange E₀ S₀) (hF : S₀.DeckTransformationsFinite hj) :
    S.DeckTransformationsFinite hj :=
  (hF.preimage (map_family_injective (E₀.i : P →+* E₀.Q)).injOn).subset fun δ hδ =>
    (hD.isDeckTransformation_iff h₀).2 ⟨δ, hδ, rfl⟩

/-- The identity family is a deck transformation. -/
theorem isDeckTransformation_X (S : PowerSeriesModel p w η t j) (hj : j ≤ n) :
    S.IsDeckTransformation hj fun m => X m :=
  ⟨isUnitPolydiscAutomorphism_X w, fun _ => comp_X _, fun r c h _ => by simp only [comp_X]⟩

/-- The origin lies in the open unit polydisc. -/
theorem inOpenUnitPolydisc_zero : InOpenUnitPolydisc w (0 : Fin j → P) := fun _ => by
  simp

/-- The value of the composition `δ' ∘ δ` of deck transformations at `a` is `δ'(δ(a))`. -/
theorem valueAt_compFamily (hsc : IsSphericallyComplete w) {δ δ' : Fin j → MvPowerSeries (Fin j) P}
    (hδ : S.IsDeckTransformation hj δ) (hδ' : S.IsDeckTransformation hj δ') {a : Fin j → P}
    (ha : InOpenUnitPolydisc w a) (m : Fin j) :
    valueAt w a (Polydisc.compFamily w δ δ' m) =
      valueAt w (fun i => valueAt w a (δ i)) (δ' m) :=
  valueAt_comp hsc (fun i => hδ.1.1 i) (fun i => hδ.1.2.1 i)
    (HasIntegralCoeffs.isUnitBounded fun u => hδ'.1.1 m u) ha

/-- A deck transformation moves a point of the open unit polydisc to a point of the open unit
polydisc. -/
theorem IsDeckTransformation.inOpenUnitPolydisc (hsc : IsSphericallyComplete w)
    {δ : Fin j → MvPowerSeries (Fin j) P} (hδ : S.IsDeckTransformation hj δ) {a : Fin j → P}
    (ha : InOpenUnitPolydisc w a) : InOpenUnitPolydisc w fun m => valueAt w a (δ m) :=
  inOpenUnitPolydisc_valueAt hsc (fun i => hδ.1.1 i) (fun i => hδ.1.2.1 i) ha

/-- **Left inverses.** Every deck transformation `δ` has a deck transformation `ε` with `ε ∘ δ = X`.
-/
theorem DeckProperties.exists_comp_eq_X (hD : S.DeckProperties hj) (hsc : IsSphericallyComplete w)
    {δ : Fin j → MvPowerSeries (Fin j) P} (hδ : S.IsDeckTransformation hj δ) :
    ∃ ε, S.IsDeckTransformation hj ε ∧ Polydisc.compFamily w δ ε = fun m => X m := by
  have h0 := inOpenUnitPolydisc_zero (w := w) (j := j)
  obtain ⟨ε, ⟨hε, hε0⟩, -⟩ :=
    hD.existsUnique _ 0 (hD.hasSameFibreNorms δ hδ 0 h0).symm
  refine ⟨ε, hε, ?_⟩
  obtain ⟨_, -, huniq⟩ := hD.existsUnique 0 0 (hasSameFibreNorms_refl h0)
  have hc := hD.compFamily δ ε hδ hε
  refine (huniq _ ⟨hc, ?_⟩).trans (huniq _ ⟨S.isDeckTransformation_X hj, ?_⟩).symm
  · funext m
    rw [valueAt_compFamily hsc hδ hε h0]
    exact congrFun hε0 m
  · funext m
    exact (valueAt_X _ _ m).symm

/-- **Uniqueness over a big extension.** Two deck transformations of a model with the deck
properties whose images take the same value at a point of the open unit polydisc of a base change
are equal. -/
theorem DeckProperties.eq_of_valueAt_map_eq (hP : IsLargeValuedField k w)
    (hD : S.DeckProperties hj) (h₀ : S.IsBaseChange E₀ S₀)
    {δ₁ δ₂ : Fin j → MvPowerSeries (Fin j) P} (h₁ : S.IsDeckTransformation hj δ₁)
    (h₂ : S.IsDeckTransformation hj δ₂) {a : Fin j → E₀.Q} (ha : InOpenUnitPolydisc E₀.val a)
    (he : ∀ m, valueAt E₀.val a (MvPowerSeries.map (E₀.i : P →+* E₀.Q) (δ₁ m)) =
      valueAt E₀.val a (MvPowerSeries.map (E₀.i : P →+* E₀.Q) (δ₂ m))) : δ₁ = δ₂ := by
  have hsc := hP.isSphericallyComplete
  have hsc₀ := E₀.isLarge.isSphericallyComplete
  set φ : P →+* E₀.Q := (E₀.i : P →+* E₀.Q)
  have hφ : ∀ x, E₀.val (φ x) = w x := E₀.val_i
  -- the images of deck transformations are deck transformations of `S₀`
  have hmap : ∀ δ, S.IsDeckTransformation hj δ →
      S₀.IsDeckTransformation hj fun m => MvPowerSeries.map φ (δ m) := fun δ hδ =>
    (hD.isDeckTransformation_iff h₀).2 ⟨δ, hδ, rfl⟩
  obtain ⟨ε, hε, hε₁⟩ := hD.exists_comp_eq_X hsc h₁
  -- `ε ∘ δ₂` fixes `a`, so it is the identity
  have hε₂ : Polydisc.compFamily w δ₂ ε = fun m => X m := by
    obtain ⟨-, _, -, huniq⟩ :=
      ((hD.baseChange E₀ S₀ h₀).2 a a).1 (hasSameFibreNorms_refl ha)
    have hc := hmap _ (hD.compFamily δ₂ ε h₂ hε)
    have key := (huniq _ ⟨hc, ?_⟩).trans (huniq _ ⟨S₀.isDeckTransformation_X hj, ?_⟩).symm
    · apply map_family_injective φ
      refine key.trans (funext fun m => ?_)
      simp
    · have c : ∀ δ m, MvPowerSeries.map φ (Polydisc.compFamily w δ ε m) =
          Polydisc.compFamily E₀.val (fun i => MvPowerSeries.map φ (δ i))
            (fun i => MvPowerSeries.map φ (ε i)) m := fun δ m =>
        (congrFun (compFamily_map φ hφ hsc δ ε) m).symm
      funext m
      rw [c, valueAt_compFamily hsc₀ (hmap _ h₂) (hmap _ hε) ha,
        show (fun i => valueAt E₀.val a (MvPowerSeries.map φ (δ₂ i))) =
          fun i => valueAt E₀.val a (MvPowerSeries.map φ (δ₁ i)) from funext fun i => (he i).symm,
        ← valueAt_compFamily hsc₀ (hmap _ h₁) (hmap _ hε) ha, ← c]
      simp [hε₁, valueAt_X]
    · funext m
      exact (valueAt_X _ _ m).symm
  -- so `δ₁(0) = δ₂(0)`, using a left inverse of `ε`
  obtain ⟨ζ, hζ, hζε⟩ := hD.exists_comp_eq_X hsc hε
  have h0 := inOpenUnitPolydisc_zero (w := w) (j := j)
  have hinv : ∀ δ, S.IsDeckTransformation hj δ → Polydisc.compFamily w δ ε = (fun m => X m) →
      (fun m => valueAt w 0 (δ m)) = fun m => valueAt w 0 (ζ m) :=
    fun δ hδ hδε => by
      have hpt : (fun i => valueAt w (fun i => valueAt w 0 (δ i)) (ε i)) = 0 := by
        funext i
        rw [← valueAt_compFamily hsc hδ hε h0]
        simp [hδε, valueAt_X]
      funext m
      have := valueAt_compFamily hsc hε hζ (hδ.inOpenUnitPolydisc hsc h0) m
      simp only [hζε, valueAt_X, hpt] at this
      exact this
  have hval : (fun m => valueAt w 0 (δ₁ m)) = fun m => valueAt w 0 (δ₂ m) :=
    (hinv δ₁ h₁ hε₁).trans (hinv δ₂ h₂ hε₂).symm
  obtain ⟨_, -, huniq⟩ := hD.existsUnique 0 _ (hD.hasSameFibreNorms δ₁ h₁ 0 h0)
  exact (huniq δ₁ ⟨h₁, rfl⟩).trans (huniq δ₂ ⟨h₂, hval⟩).symm

/-- **Deck transformations of a base change keep fibre norms.** -/
theorem DeckProperties.hasSameFibreNorms_of_isBaseChange (hP : IsLargeValuedField k w)
    (hD : S.DeckProperties hj) (h₀ : S.IsBaseChange E₀ S₀) :
    ∀ δ', S₀.IsDeckTransformation hj δ' → ∀ a, InOpenUnitPolydisc E₀.val a →
      S₀.HasSameFibreNorms hj a fun m => valueAt E₀.val a (δ' m) := by
  intro δ' hδ' a ha
  refine ((hD.baseChange E₀ S₀ h₀).2 a _).2 ⟨ha, δ', ⟨hδ', rfl⟩, fun δ'' hδ'' => ?_⟩
  obtain ⟨δ₁, h₁, rfl⟩ := (hD.isDeckTransformation_iff h₀).1 hδ'
  obtain ⟨δ₂, h₂, rfl⟩ := (hD.isDeckTransformation_iff h₀).1 hδ''.1
  rw [hD.eq_of_valueAt_map_eq hP h₀ h₁ h₂ ha fun m => congrFun hδ''.2 m]

/-- **Deck properties of a base change.** A base change of a model with the deck properties over a
large field to a big extension has the deck properties. -/
theorem DeckProperties.of_isBaseChange (hP : IsLargeValuedField k w) (hD : S.DeckProperties hj)
    (h₀ : S.IsBaseChange E₀ S₀) : S₀.DeckProperties hj :=
  hD.of_isBaseChange_of_hasSameFibreNorms hP h₀ (hD.hasSameFibreNorms_of_isBaseChange hP h₀)

end PowerSeriesModel

end Model

end Singularity
