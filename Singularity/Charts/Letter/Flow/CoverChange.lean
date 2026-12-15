/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Additive.PolyEval
import Singularity.Charts.Letter.Additive.ValueRange

/-!
# Moving additive covers

Part of block B3.4a of round R1 of Statement C (issue #1435). An additive cover of the generic
values of a word family is taken relative to an intermediate field `L` of `κ / F`. Over `L` the
closure of `X` in the algebraic matroid is the closure over `F` of `L ∪ X`, so closures, generic
tuples, algebraic elements and flats of finite rank over `L` move along an automorphism `τ` of `κ`
over `F`, and covers move with them (`IsAdditiveCover.map_semilinear`). Up an intermediate field
`L'` of finite rank over `L` the generic values subgroup does not change, since a value at a tuple
generic over `L` is a value word at a family generic over `L'` (`exists_frameLength`), and a flat
over `L'` contains `L'`. So covers move up as well (`IsAdditiveCover.of_le`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.Letter

open Set Polynomial Dimension

variable {F κ : Type*} [Field F] [Field κ] [Algebra F κ] (p : ℕ) {N e : ℕ}

local notation "𝔸" => AlgebraicIndependent.matroid F κ

/-- Over an intermediate field `L`, the closure of `X` is the closure over `F` of `L` and `X`. -/
theorem closure_intermediateField_eq (L : IntermediateField F κ) (X : Set κ) :
    (AlgebraicIndependent.matroid L κ).closure X = (𝔸).closure ((L : Set κ) ∪ X) := by
  rw [closure_algebraicMatroid_tower (K := F), Words.range_algebraMap_intermediateField]

/-- A tuple is generic over `B` relative to `L` exactly when it is generic over `L ∪ B` relative to
`F`. -/
theorem isGenericTupleOver_iff_union (L : IntermediateField F κ) {ι : Type*} {B : Set κ}
    {a : ι → κ} :
    Words.IsGenericTupleOver L B a ↔ Words.IsGenericTupleOver F ((L : Set κ) ∪ B) a := by
  rw [Words.isGenericTupleOver_iff, Words.isGenericTupleOver_iff]
  simp only [closure_intermediateField_eq, union_assoc]

/-- An element is algebraic over `L` exactly when it lies in the closure of `L` over `F`. -/
theorem isAlgebraic_iff_mem_closure (L : IntermediateField F κ) {x : κ} :
    IsAlgebraic L x ↔ x ∈ (𝔸).closure L := by
  have e := closure_intermediateField_eq L ∅
  rw [union_empty] at e
  rw [← e, mem_closure_algebraicMatroid_iff, Algebra.adjoin_empty,
    Subalgebra.isAlgebraic_bot_iff (algebraMap L κ).injective]

variable {L₁ L₂ : IntermediateField F κ} (σ : κ ≃ₐ[F] κ)

/-- An automorphism `σ` over `F` carrying `L₁` onto `L₂` carries closures over `L₁` to closures
over `L₂`. -/
theorem closure_image_intermediateField (hL : (L₂ : Set κ) = σ '' L₁) (X : Set κ) :
    (AlgebraicIndependent.matroid L₂ κ).closure (σ '' X) =
      σ '' (AlgebraicIndependent.matroid L₁ κ).closure X := by
  rw [closure_intermediateField_eq, closure_intermediateField_eq, hL, ← image_union,
    closure_image_algEquiv]

/-- A tuple is generic over `B` relative to `L₁` exactly when its image under `σ` is generic over
`σ '' B` relative to `L₂`. -/
theorem isGenericTupleOver_image_iff (hL : (L₂ : Set κ) = σ '' L₁) {ι : Type*} {B : Set κ}
    {a : ι → κ} :
    Words.IsGenericTupleOver L₂ (σ '' B) (fun i => σ (a i)) ↔ Words.IsGenericTupleOver L₁ B a := by
  rw [isGenericTupleOver_iff_union, isGenericTupleOver_iff_union, hL, ← image_union]
  refine ⟨fun h => ?_, fun h => h.image σ⟩
  simpa only [image_image, AlgEquiv.symm_apply_apply, image_id'] using h.image σ.symm

/-- `σ` carries elements algebraic over `L₁` to elements algebraic over `L₂`. -/
theorem isAlgebraic_image (hL : (L₂ : Set κ) = σ '' L₁) {x : κ} (hx : IsAlgebraic L₁ x) :
    IsAlgebraic L₂ (σ x) := by
  rw [isAlgebraic_iff_mem_closure] at hx ⊢
  rw [hL, closure_image_algEquiv]
  exact mem_image_of_mem σ hx

/-- `σ` carries flats of finite rank over `L₁` to flats of finite rank over `L₂`. -/
theorem isFinFlat_image (hL : (L₂ : Set κ) = σ '' L₁) {X : Set κ}
    (hX : IsFinFlat (AlgebraicIndependent.matroid L₁ κ) X) :
    IsFinFlat (AlgebraicIndependent.matroid L₂ κ) (σ '' X) := by
  obtain ⟨I, hI, hIfin⟩ := hX.2.exists_finite_isBasis'
  refine ⟨Matroid.isFlat_iff_closure_eq.2 (by rw [closure_image_intermediateField σ hL,
    hX.1.closure]), ?_⟩
  have hr := ((AlgebraicIndependent.matroid L₂ κ).isRkFinite_of_finite (hIfin.image σ)).closure
  refine hr.subset ?_
  rw [closure_image_intermediateField σ hL, hI.closure_eq_closure]
  exact image_mono ((AlgebraicIndependent.matroid L₁ κ).subset_closure X (subset_univ _))

/-- Additive covers move along an automorphism `τ` of `κ` over `F` carrying `L` onto `L'`, with a
group isomorphism `φ` that matches `h` with `h'` at generic tuples and `Θ` with `Θ'`. -/
theorem IsAdditiveCover.map_semilinear {L L' : IntermediateField F κ} {G G' : Type*} [Group G]
    [Group G'] (τ : κ ≃ₐ[F] κ) (hτ : L.map τ.toAlgHom = L') (φ : G ≃* G')
    {h : (Fin N → κ) → κ → G} {h' : (Fin N → κ) → κ → G'} {Θ : (Fin e → κ) → G}
    {Θ' : (Fin e → κ) → G'}
    (hh : ∀ α, Words.IsGenericTupleOver L ∅ α → ∀ s, h' (τ ∘ α) (τ s) = φ (h α s))
    (hΘ : ∀ z, Θ' (τ ∘ z) = φ (Θ z)) (hc : IsAdditiveCover p L h Θ) :
    IsAdditiveCover p L' h' Θ' := by
  have hL : (L' : Set κ) = τ '' L := by rw [← hτ, IntermediateField.coe_map]; rfl
  have hL' : (L : Set κ) = τ.symm '' L' := by rw [hL, image_image]; simp
  have hΘ' : ∀ z, Θ' z = φ (Θ fun l => τ.symm (z l)) := fun z => by
    rw [← hΘ]; congr 1; funext l; simp
  -- Genericity over the empty set moves both ways.
  have hgen : ∀ α : Fin N → κ, Words.IsGenericTupleOver L ∅ α →
      Words.IsGenericTupleOver L' ∅ (τ ∘ α) := fun α hα => by
    have := (isGenericTupleOver_image_iff τ hL).2 hα; rwa [image_empty] at this
  have hgen' : ∀ α : Fin N → κ, Words.IsGenericTupleOver L' ∅ α →
      Words.IsGenericTupleOver L ∅ fun i => τ.symm (α i) := fun α hα => by
    have := (isGenericTupleOver_image_iff τ.symm hL').2 hα; rwa [image_empty] at this
  refine ⟨fun s t => ?_, ?_, fun s hs l => ?_, ?_⟩
  · rw [hΘ', hΘ', hΘ', ← map_mul, ← hc.map_add]
    congr 2; funext l; simp
  · have hr : range Θ' = φ '' range Θ := by
      ext g
      refine ⟨?_, ?_⟩
      · rintro ⟨z, rfl⟩
        exact ⟨_, mem_range_self _, (hΘ' z).symm⟩
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        exact ⟨τ ∘ z, hΘ z⟩
    have hgens : {g | ∃ α s, Words.IsGenericTupleOver L' ∅ α ∧ h' α s = g} =
        φ '' {g | ∃ α s, Words.IsGenericTupleOver L ∅ α ∧ h α s = g} := by
      ext g
      refine ⟨?_, ?_⟩
      · rintro ⟨α, s, hα, rfl⟩
        refine ⟨_, ⟨_, τ.symm s, hgen' α hα, rfl⟩, ?_⟩
        rw [← hh _ (hgen' α hα)]
        simp [Function.comp_def]
      · rintro ⟨_, ⟨α, s, hα, rfl⟩, rfl⟩
        exact ⟨τ ∘ α, τ s, hgen α hα, hh α hα s⟩
    rw [hr, hc.range_eq, genericValuesSubgroup, genericValuesSubgroup, hgens,
      ← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_closure, Subgroup.coe_map]
  · have h1 : Θ (fun l => τ.symm (s l)) = 1 :=
      (map_eq_one_iff φ φ.injective).1 ((hΘ' s).symm.trans hs)
    simpa using isAlgebraic_image τ hL (hc.isAlgebraic_of_eq_one _ h1 l)
  · intro B hB χ hχ hχB α hα B' hB' s z hz hs a b ha hb hb0 hab
    subst hB'
    -- Pull everything back along `τ⁻¹`, apply the degree condition over `L`, and push forward.
    set f : κ →+* κ := τ.symm.toRingEquiv.toRingHom
    have hcoeff : ∀ {C : Set κ} {c : κ[X]}, CoeffsMem C c → CoeffsMem (τ.symm '' C) (c.map f) :=
      fun hc n => by rw [coeff_map]; exact mem_image_of_mem _ (hc n)
    have hα₀ := (isGenericTupleOver_image_iff τ.symm hL').2 hα
    have hB₀ : (AlgebraicIndependent.matroid L κ).closure
        (τ.symm '' B ∪ range fun i => τ.symm (α i)) =
          τ.symm '' (AlgebraicIndependent.matroid L' κ).closure (B ∪ range α) := by
      rw [← closure_image_intermediateField τ.symm hL', image_union, ← range_comp]
      rfl
    have hz₀ : Θ (fun l => τ.symm (z l)) = h (fun i => τ.symm (α i)) (τ.symm s) :=
      φ.injective (by
        rw [← hΘ, ← hh _ (hα₀.mono (empty_subset _))]
        simpa [Function.comp_def] using hz)
    have hchar : characterEval p (fun l => (χ l).map f) (fun l => f (z l)) =
        f (characterEval p χ z) := by
      simp only [characterEval, additivePolyEval_map, map_sum]
    have hab₀ : additivePolyEval p (a.map f) (f s) +
        additivePolyEval p (b.map f) (characterEval p (fun l => (χ l).map f) fun l => f (z l)) ∈
          τ.symm '' (AlgebraicIndependent.matroid L' κ).closure (B ∪ range α) := by
      rw [hchar, additivePolyEval_map, additivePolyEval_map, ← f.map_add]
      exact mem_image_of_mem _ hab
    obtain ⟨ha₀, hdeg⟩ := hc.degree (τ.symm '' B) (isFinFlat_image τ.symm hL' hB)
      (fun l => (χ l).map f)
      (fun h0 => hχ (funext fun l => (Polynomial.map_eq_zero f).1 (congrFun h0 l)))
      (fun l => hcoeff (hχB l)) _ hα₀ _ hB₀ (τ.symm s) _ hz₀
      (fun hm => hs (τ.symm.injective.mem_set_image.1 hm)) (a.map f) (b.map f) (hcoeff ha)
      (hcoeff hb) (fun h0 => hb0 ((Polynomial.map_eq_zero f).1 h0)) hab₀
    have hχdeg : characterDegree (fun l => (χ l).map f) = characterDegree χ := by
      simp only [characterDegree, Polynomial.natDegree_map]
    refine ⟨fun h0 => ha₀ (by rw [h0, Polynomial.map_zero]), ?_⟩
    rwa [Polynomial.natDegree_map, Polynomial.natDegree_map, hχdeg] at hdeg

variable {L L' : IntermediateField F κ} (hle : L ≤ L')
  (hfin : (AlgebraicIndependent.matroid L κ).IsRkFinite (L' : Set κ))

include hle hfin

/-- The degree condition moves up from `L` to an extension `L'` of finite rank over `L`. -/
theorem CharacterDegreeCondition.of_le {G : Type*} [Group G] {h : (Fin N → κ) → κ → G}
    {Θ : (Fin e → κ) → G} (hd : CharacterDegreeCondition p L h Θ) :
    CharacterDegreeCondition p L' h Θ := by
  intro B hB χ hχ hχB α hα B' hB'
  have hL : (L : Set κ) ⊆ L' := fun x hx => hle hx
  -- A flat over `L'` contains `L'`, so above it closures over `L` and over `L'` agree.
  have hLB : (L' : Set κ) ⊆ B := fun x hx => by
    rw [← hB.1.closure, closure_intermediateField_eq]
    exact (𝔸).subset_closure _ (subset_univ _) (Or.inl hx)
  have hcl : ∀ X, B ⊆ X → (AlgebraicIndependent.matroid L κ).closure X =
      (AlgebraicIndependent.matroid L' κ).closure X := fun X hX => by
    rw [closure_intermediateField_eq, closure_intermediateField_eq,
      union_eq_right.2 ((hL.trans hLB).trans hX), union_eq_right.2 (hLB.trans hX)]
  have hflat : IsFinFlat (AlgebraicIndependent.matroid L κ) B := by
    refine ⟨Matroid.isFlat_iff_closure_eq.2 (by rw [hcl B subset_rfl, hB.1.closure]), ?_⟩
    obtain ⟨I, hI, hIfin⟩ := hB.2.exists_finite_isBasis'
    have hr := (hfin.union ((AlgebraicIndependent.matroid L κ).isRkFinite_of_finite hIfin)).closure
    refine hr.subset ?_
    rw [closure_intermediateField_eq, ← union_assoc, union_eq_right.2 hL,
      ← closure_intermediateField_eq, hI.closure_eq_closure]
    exact (AlgebraicIndependent.matroid L' κ).subset_closure B (subset_univ _)
  have hαL : Words.IsGenericTupleOver L B α := (isGenericTupleOver_iff_union L).2
    (((isGenericTupleOver_iff_union L').1 hα).mono (union_subset_union_left B hL))
  exact hd B hflat χ hχ hχB α hαL B' (by rw [hcl _ subset_union_left, hB'])

variable [IsAlgClosed κ] (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
  {G : Type*} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {n : ℕ}
  (hF : HasBoundedSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) G n)
  {u : MvPolynomial (Fin N) L} {h : (Fin N → κ) → κ → G} (hu : IsWordFamily L u h)

include hinf hF hu

/-- The generic values subgroup does not change from `L` to an extension `L'` of finite rank over
`L`. -/
theorem genericValuesSubgroup_eq_of_le :
    genericValuesSubgroup L' h = genericValuesSubgroup L h := by
  have hL : (L : Set κ) ⊆ L' := fun x hx => hle hx
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ((Subgroup.closure_le _).2 ?_)
  · rintro _ ⟨α, s, hα, rfl⟩
    exact Subgroup.subset_closure ⟨α, s, (isGenericTupleOver_iff_union L).2
      (((isGenericTupleOver_iff_union L').1 hα).mono (union_subset_union_left _ hL)), rfl⟩
  · rintro _ ⟨α, s, hα, rfl⟩
    -- `h α s` is a value word at a family `β` generic over `L'` and, with `α`, over `L`.
    obtain ⟨e, -, -, hval⟩ := exists_frameLength hinf hu hF
    obtain ⟨β, hβ⟩ := Words.exists_isGenericFamilyOver_of_not_isRkFinite hinf
      (hfin.union ((AlgebraicIndependent.matroid L κ).isRkFinite_of_finite (finite_range α)))
      (Fin e) N
    have hcons : Words.IsGenericFamilyOver L ∅ (Fin.cons α β : Fin (e + 1) → Fin N → κ) := by
      refine Words.isGenericFamilyOver_succ_iff.2 ⟨by simpa using hα, ?_⟩
      simp only [Fin.cons_zero, Fin.cons_succ, empty_union]
      exact hβ.mono subset_union_right
    obtain ⟨z, hz⟩ := hval α β hcons s
    rw [← hz, valueWord]
    refine list_prod_mem fun g hg => ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hg
    refine zpow_mem (Subgroup.subset_closure
      (show h (β j) (z j) ∈ {g | ∃ α s, Words.IsGenericTupleOver L' ∅ α ∧ h α s = g} from
        ⟨β j, z j, ?_, rfl⟩)) _
    refine (isGenericTupleOver_iff_union L').2
      (((isGenericTupleOver_iff_union L).1 (hβ.apply j)).mono ?_)
    rw [union_empty]
    exact subset_union_left.trans subset_union_right

/-- Additive covers move up from `L` to an extension `L'` of finite rank over `L`. -/
theorem IsAdditiveCover.of_le {e : ℕ} {Θ : (Fin e → κ) → G} (hc : IsAdditiveCover p L h Θ) :
    IsAdditiveCover p L' h Θ where
  map_add := hc.map_add
  range_eq := by rw [hc.range_eq, genericValuesSubgroup_eq_of_le hle hfin hinf hF hu]
  isAlgebraic_of_eq_one s hs l := by
    have hl := hc.isAlgebraic_of_eq_one s hs l
    rw [isAlgebraic_iff_mem_closure] at hl ⊢
    exact (𝔸).closure_subset_closure (fun x hx => hle hx) hl
  degree := CharacterDegreeCondition.of_le p hle hfin hc.degree

end Singularity.Charts.Letter
