/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Large.Embedding
import Singularity.Flows.Proof.Large.Extension
import Singularity.Flows.Proof.Level.HullDefs

/-!
# Embeddings into big extensions with a large residue field

This file is part 1a of step F26-1 of item F26 of the plan for Statement F (issue #1434), the step `Singularity.Model.ExistsLevelTower`. The tower of a level lives in a big isometric extension `E` of `(P, w)` (`Singularity.Hull.BigIsometricExtension`), and its fields are built by embedding valued fields into `E` (paragraph *The inputs at one level.* of the subsection "The descent on levels" of Section 19.3). Two facts make this possible.

1. Every big extension `E₁` lies isometrically, over `P`, in a big extension `E` whose residue field has more than any given cardinal number of elements.
2. Let `(Q, v)` be a large valued field over `k` of characteristic `p`. Every valued field `F` over an intermediate field `M`, with an isometric `k`-embedding `τ : M → Q` and fewer elements than the residue field of `Q`, embeds isometrically into `Q`, extending `τ`.

## Main results

* `Singularity.LargeField.trdeg_eq_cardinalMk`: a field `E` with more elements than `F` and than `ℵ₀` has transcendence degree `#E` over `F`.
* `Singularity.LargeField.res_C_bijective`: the residue field of `κ((t^ℝ))` is `κ`, through the constants.
* `Singularity.LargeField.trdeg_resBase_eq_cardinalMk`: the residue field of a large valued field with more elements than `k` has transcendence degree its cardinality over the residues of `k`.
* `Singularity.LargeField.exists_algHom_extends_of_lt`: fact 2.
* `Singularity.Hull.BigIsometricExtension.exists_lt_cardinalMk_residueField`: fact 1.

## The proofs

For fact 1, let `κ` be an algebraic closure of a field of rational functions over `k` in a set of variables with more elements than `c`, `ℵ₀` and `Q₁`, as in `Singularity.Charts.exists_isModelField`. Then `κ((t^ℝ))` is large valued, its residue field `κ` has more than `c` elements, and `Q₁` embeds isometrically into it over `k` (`Singularity.Charts.exists_algHom_absVal_eq_of_trdeg_le_trdeg`), since the transcendence degree of `Q₁` is at most `#Q₁`.

For fact 2, let `κ` be the residue field of `Q`, a `k`-algebra through the residues of `k`. It is algebraically closed and has transcendence degree `#κ` over `k`, which is more than the transcendence degree of `F`. So `F` embeds isometrically into the large valued field `Ω = κ((t^ℝ))` over `k`. The residue fields of `Ω` and `Q` are both `κ`, so they have the same transcendence degree over the residues of `k`, and the image of `M` in `Ω` has smaller transcendence degree. By `Singularity.LargeField.exists_algEquiv_of_trdeg_lt` the embedding of the image of `M` into `Q` given by `τ` extends to an isometric `k`-isomorphism `Ω → Q`. Its composite with the embedding of `F` is the embedding sought.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal

universe u

namespace Singularity

namespace LargeField

/-- **The transcendence degree of a big field.** If `E ⊇ F` has more elements than `F` and than `ℵ₀`, then its transcendence degree over `F` is `#E`: a field algebraic over a field of transcendence degree `d` over `F` has at most `#F + d + ℵ₀` elements. -/
theorem trdeg_eq_cardinalMk {F E : Type u} [Field F] [Field E] [Algebra F E] (hF : #F < #E)
    (hE : ℵ₀ < #E) : Algebra.trdeg F E = #E := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' F E
  rw [← hx.cardinalMk_eq_trdeg]
  refine le_antisymm (mk_le_of_injective hx.1.injective) ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h0 : Algebra.trdeg F E = 0 := by
      rw [← hx.cardinalMk_eq_trdeg, mk_eq_zero]
    have := trdeg_eq_zero_iff.1 h0
    have h1 := Algebra.IsAlgebraic.cardinalMk_le_max F E
    exact absurd (h1.trans_lt (max_lt hF hE)) (lt_irrefl _)
  · have h : #E = #F ⊔ #ι ⊔ ℵ₀ := by simpa using hx.lift_cardinalMk_eq_max_lift
    by_contra hlt
    rw [not_le] at hlt
    exact absurd (h.trans_lt (max_lt (max_lt hF hlt) hE)) (lt_irrefl _)

/-- The transcendence degree of a field is at most its cardinality. -/
theorem trdeg_le_cardinalMk' (F E : Type*) [Field F] [Field E] [Algebra F E] :
    Algebra.trdeg F E ≤ #E := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' F E
  rw [← hx.cardinalMk_eq_trdeg]
  exact mk_le_of_injective hx.1.injective

section Hahn

variable {κ : Type u} [Field κ]

/-- **The residue field of `κ((t^ℝ))` is `κ`.** The residue of a constant `c` is a bijection from `κ` onto the residue field: two constants with the same residue differ by an element of absolute value less than `1`, and an element `x` with `|x| ≤ 1` has the residue of its constant coefficient. -/
theorem res_C_bijective :
    Function.Bijective fun c : κ => res Charts.absVal (HahnSeries.C c : HahnSeries ℝ κ) := by
  refine ⟨fun a b hab => ?_, fun r => ?_⟩
  · have h := (res_eq_res_iff (Charts.absVal_C_le_one a) (Charts.absVal_C_le_one b)).1 hab
    rw [← map_sub] at h
    by_contra hne
    rw [Charts.absVal_C (sub_ne_zero.2 hne)] at h
    exact lt_irrefl _ h
  · obtain ⟨x, hx, rfl⟩ := exists_res_eq (v := Charts.absVal (κ := κ)) r
    set c := Charts.residue x
    have hres : Charts.residue (x - HahnSeries.C c) = 0 := by
      have h := Monomialization.residue_add (x - HahnSeries.C c) (HahnSeries.C c)
      rw [sub_add_cancel, Monomialization.residue_C] at h
      linear_combination -h
    have hle : Charts.absVal (x - HahnSeries.C c) ≤ 1 :=
      (Valuation.map_sub _ _ _).trans (max_le hx (Charts.absVal_C_le_one c))
    have hlt := (Charts.residue_eq_zero_iff hle).1 hres
    refine ⟨c, (res_eq_res_iff (Charts.absVal_C_le_one c) hx).2 ?_⟩
    rw [Valuation.map_sub_swap]
    exact hlt

/-- The residue field of `κ((t^ℝ))` has the cardinality of `κ`. -/
theorem cardinalMk_residueField_absVal :
    #(ResidueField (Charts.absVal (κ := κ))) = #κ :=
  (mk_congr (Equiv.ofBijective _ res_C_bijective)).symm

end Hahn

variable {P : Type u} [Field P] {v : Valuation P ℝ≥0} {k : Type u} [Field k] [Algebra k P]

/-- The residues of `k` have the cardinality of `k`. -/
theorem cardinalMk_resBase (h : IsLargeValuedField k v) : #(resBase v k) = #k :=
  (mk_congr (Equiv.ofBijective _ (resAlg_bijective h))).symm

/-- The residue field of a large valued field is uncountable. -/
theorem aleph0_lt_cardinalMk_residueField (h : IsLargeValuedField k v) :
    ℵ₀ < #(ResidueField v) :=
  (aleph0_lt_trdeg_resBase h).trans_le (trdeg_le_cardinalMk' _ _)

/-- **The residue transcendence degree of a large valued field.** If the residue field of a large valued field `P` over `k` has more elements than `k`, then its transcendence degree over the residues of `k` is its cardinality. -/
theorem trdeg_resBase_eq_cardinalMk (h : IsLargeValuedField k v) (hk : #k < #(ResidueField v)) :
    Algebra.trdeg (resBase v k) (ResidueField v) = #(ResidueField v) :=
  trdeg_eq_cardinalMk (by rwa [cardinalMk_resBase h]) (aleph0_lt_cardinalMk_residueField h)

/-- **Small valued fields embed into a large valued field (F26-1a).** Let `(P, v)` be a large valued field over `k` of characteristic `p`, `M ⊆ F` a tower of fields over `k`, `vF` a real absolute value on `F`, and `τ : M → P` a `k`-embedding with `v(τ x) = vF(x)`. If `F` has fewer elements than the residue field of `P`, then `τ` extends to a `k`-embedding `σ : F → P` with `v(σ x) = vF(x)`. -/
theorem exists_algHom_extends_of_lt (h : IsLargeValuedField k v) (p : ℕ) [Fact p.Prime]
    [CharP k p] {M F : Type u} [Field M] [Algebra k M] [Field F] [Algebra k F] [Algebra M F]
    [IsScalarTower k M F] (vF : Valuation F ℝ≥0) (τ : M →ₐ[k] P)
    (hτ : ∀ x, v (τ x) = vF (algebraMap M F x)) (hF : #F < #(ResidueField v)) :
    ∃ σ : F →ₐ[k] P, (∀ x, v (σ x) = vF x) ∧ ∀ x : M, σ (algebraMap M F x) = τ x := by
  have := h.isAlgClosed
  set κ := ResidueField v
  let _ : Algebra k κ := ((resBase v k).subtype.comp (resAlg h)).toAlgebra
  have : IsAlgClosed κ := isAlgClosed_residueField
  have hkF : #k ≤ #F := mk_le_of_injective (algebraMap k F).injective
  have hMF : #M ≤ #F := mk_le_of_injective (algebraMap M F).injective
  have hκ := aleph0_lt_cardinalMk_residueField h
  have htκ : Algebra.trdeg k κ = #κ := trdeg_eq_cardinalMk (hkF.trans_lt hF) hκ
  -- `F` embeds isometrically into `Ω = κ((t^ℝ))`.
  have hvF : ∀ c : k, c ≠ 0 → vF (algebraMap k F c) = 1 := fun c hc => by
    rw [IsScalarTower.algebraMap_apply k M F, ← hτ, AlgHom.commutes]
    exact h.valuation_algebraMap c hc
  obtain ⟨σ₀, hσ₀⟩ := Charts.exists_algHom_absVal_eq_of_trdeg_le_trdeg p
    (((trdeg_le_cardinalMk' k F).trans hF.le).trans htκ.ge) vF hvF
  have h' : IsLargeValuedField k (Charts.absVal (κ := κ)) :=
    Charts.isLargeValuedField_absVal (by rw [htκ]; exact hκ)
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap k (HahnSeries ℝ κ)).injective p
  -- The two residue fields have the same transcendence degree.
  have hκ' : #(ResidueField (Charts.absVal (κ := κ))) = #κ := cardinalMk_residueField_absVal
  have hk : #k < #κ := hkF.trans_lt hF
  have hres : Algebra.trdeg (resBase (Charts.absVal (κ := κ)) k) (ResidueField (Charts.absVal (κ := κ))) =
      Algebra.trdeg (resBase v k) (ResidueField v) := by
    have e1 := trdeg_resBase_eq_cardinalMk h' (hk.trans_eq hκ'.symm)
    have e2 := trdeg_resBase_eq_cardinalMk h hk
    rw [e1, e2, hκ']
  -- The image of `M` and the embedding of it into `P` given by `τ`.
  set φ : M →ₐ[k] HahnSeries ℝ κ := σ₀.comp (IsScalarTower.toAlgHom k M F)
  set e := AlgHom.equivFieldRange φ
  have hM : Algebra.trdeg k φ.fieldRange < Algebra.trdeg (resBase v k) (ResidueField v) := by
    rw [trdeg_resBase_eq_cardinalMk h hk]
    refine (trdeg_le_cardinalMk' k φ.fieldRange).trans_lt ?_
    rw [← mk_congr e.toEquiv]
    exact hMF.trans_lt hF
  set σ : φ.fieldRange →ₐ[k] P := τ.comp e.symm.toAlgHom
  have hσ : ∀ x, v (σ x) = Charts.absVal (x : HahnSeries ℝ κ) := fun x => by
    obtain ⟨m, rfl⟩ := e.surjective x
    simp only [σ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply, e,
      AlgHom.equivFieldRange_apply_coe, φ, IsScalarTower.coe_toAlgHom', hτ, hσ₀]
  obtain ⟨g, hg, hgM⟩ := exists_algEquiv_of_trdeg_lt h' h p hres hM σ hσ
  refine ⟨(g : HahnSeries ℝ κ →ₐ[k] P).comp σ₀, fun x => ?_, fun x => ?_⟩
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hg, hσ₀]
  · have h1 := hgM (e x)
    simp only [σ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      AlgEquiv.symm_apply_apply, e, AlgHom.equivFieldRange_apply_coe, φ,
      IsScalarTower.coe_toAlgHom'] at h1
    simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] using h1

end LargeField

namespace Hull.BigIsometricExtension

variable {k P : Type u} [Field k] [Field P] [Algebra k P] {w : Valuation P ℝ≥0}

/-- **Big extensions with a large residue field (F26-1a).** Let `k` have characteristic `p`. Every big isometric extension `E₁` of `(P, w)` lies in a big isometric extension `E` whose residue field has more than `c` elements: there is an isometric `k`-embedding `e : E₁ → E` over `P`. -/
theorem exists_lt_cardinalMk_residueField (p : ℕ) [Fact p.Prime] [CharP k p]
    (E₁ : BigIsometricExtension k w) (c : Cardinal.{u}) :
    ∃ (E : BigIsometricExtension k w) (e : E₁.Q →ₐ[k] E.Q), (∀ x, E.val (e x) = E₁.val x) ∧
      (∀ x, e (E₁.i x) = E.i x) ∧ c < #(LargeField.ResidueField E.val) := by
  let ι := Set (ULift.{u} ℕ ⊕ (E₁.Q ⊕ c.out))
  let F := FractionRing (MvPolynomial ι k)
  let κ := AlgebraicClosure F
  let f : MvPolynomial ι k →ₐ[k] κ :=
    (IsScalarTower.toAlgHom k F κ).comp (IsScalarTower.toAlgHom k (MvPolynomial ι k) F)
  have hf : Function.Injective f :=
    (algebraMap F κ).injective.comp (IsFractionRing.injective (MvPolynomial ι k) F)
  have hind := (MvPolynomial.algebraicIndependent_X ι k).map' hf
  have hle : #ι ≤ Algebra.trdeg k κ := by simpa using hind.lift_cardinalMk_le_trdeg
  have hlt : ℵ₀ + (#E₁.Q + c) < #ι := by
    have h := cantor #(ULift.{u} ℕ ⊕ (E₁.Q ⊕ c.out))
    rw [← mk_set] at h
    simpa only [mk_sum, lift_id, mk_out, mk_uLift, mk_nat, lift_aleph0] using h
  have : IsAlgClosed κ := AlgebraicClosure.isAlgClosed F
  have hL : IsLargeValuedField k (Charts.absVal (κ := κ)) :=
    Charts.isLargeValuedField_absVal (((self_le_add_right _ _).trans_lt hlt).trans_le hle)
  have hQ : Algebra.trdeg k E₁.Q ≤ Algebra.trdeg k κ :=
    (LargeField.trdeg_le_cardinalMk' k E₁.Q).trans
      ((((self_le_add_right _ c).trans (self_le_add_left _ _)).trans hlt.le).trans hle)
  obtain ⟨e, he⟩ := Charts.exists_algHom_absVal_eq_of_trdeg_le_trdeg p hQ E₁.val
    E₁.isLarge.valuation_algebraMap
  refine ⟨⟨HahnSeries ℝ κ, Charts.absVal, hL, e.comp E₁.i,
    fun x => (by rw [AlgHom.comp_apply, he, E₁.val_i])⟩, e, he, fun x => rfl, ?_⟩
  show c < #(LargeField.ResidueField (Charts.absVal (κ := κ)))
  rw [LargeField.cardinalMk_residueField_absVal]
  exact ((((self_le_add_left c _).trans (self_le_add_left _ _)).trans_lt hlt).trans_le
    (mk_le_of_injective (hind.injective)))

end Hull.BigIsometricExtension

end Singularity
