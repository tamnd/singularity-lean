/-
Copyright (c) 2026 Singularity Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Singularity.Valuation.T3PBasisChoice
import Singularity.Valuation.T3PBasisClosure
import Singularity.Valuation.T3DenseGenerator

/-!
# Target T3: the completion of `F` inside `Ω`

This file is a part of the proof of Target T3 (issue #673, box B4). It connects the three settings that the proof of Theorem 7.3.12 (Theorem 6.8.3) of Volume 9 of the handbook uses. Lemma 7.3.10 (`Singularity.T3PBasisChoice`) works with a valued field `F` and its completion `F̂ = UniformSpace.Completion F`. Proposition 7.3.7 (`Singularity.T3PBasisClosure`) works with subfields of a complete valued field `Ω` and their closures. Theorem 7.3.4 (`Singularity.T3DenseGenerator`) works with a field `F` with a map to `Ω`, the closures `fieldClosure v` and the images `imageField`. In the handbook all three are the same objects: `F̂` is the closure of `F` in `Ω` (Section 7.2, after the quoted facts).

## Main definitions

* `Singularity.T3CompletionEmbedding.completionHom`: the map `F̂ → Ω` that extends a uniform embedding `f : F → Ω`.
* `Singularity.T3CompletionEmbedding.completionEquiv`: the isomorphism of `F̂` with the closure of `f(F)` in `Ω`.

## Main results

* `Singularity.T3CompletionEmbedding.isUniformInducing_of_valuation_eq`: a ring map that keeps the values is a uniform embedding.
* `Singularity.T3CompletionEmbedding.fieldRange_completionHom`: the image of `F̂` in `Ω` is the closure of `f(F)`.
* `Singularity.T3CompletionEmbedding.isPBasis_image_ringEquiv`: a `p`-basis goes to a `p`-basis under an isomorphism of fields.
* `Singularity.T3CompletionEmbedding.isPBasisIn_image_val`: a `p`-basis of a subfield `L`, as a field, is a `p`-basis of `L` in the sense of `IsPBasisIn`.
* `Singularity.T3CompletionEmbedding.isPBasisIn_topologicalClosure`: a `p`-basis of `F̂` goes to a `p`-basis of the closure of `f(F)` in `Ω`.
* `Singularity.T3CompletionEmbedding.isPBasis_iff_bot`: over a perfect field `k`, a `p`-basis over `k` is a `p`-basis over the prime field.
* `Singularity.T3CompletionEmbedding.isSequentiallyComplete_of_completeSpace`: a complete valued field is sequentially complete.
* `Singularity.T3CompletionEmbedding.mem_fieldClosure_iff`: the closure `fieldClosure` of Theorem 7.3.4 is the topological closure.
* `Singularity.T3CompletionEmbedding.imageField_adjoin_eq_genField`: the field `imageField (k(x))` of Theorem 7.3.4 is the field `genField` of Proposition 7.3.7.

## The proof

A ring map `f` with `v (f x) = v x` keeps the distances of the norms that the valuations give, so it is a uniform embedding. Its extension to `F̂` is a uniform embedding too (`UniformSpace.Completion.isUniformInducing_extension`). So the image of `F̂` is complete, and so it is closed. It contains `f(F)`, and `f(F)` is dense in it. So the image is the closure of `f(F)`. A map of fields is injective, so `F̂` is isomorphic to this closure.

An isomorphism `e` of fields keeps the `p`-degree and the `p`-independence (`Singularity.T3PBasisChoice.isPIndependent_of_image`, for `e` and its inverse). A `p`-independent set `B` with `[K : K^p] = p ^ |B|` is a `p`-basis. If `k` is perfect, then the image of `k` lies in `K^p`, so the rings `k K^p` and `K^p` are equal.

## The scope

* The field `Ω` is any complete valued field with values in `ℝ≥0`. In the handbook `Ω` is the completion of an algebraic closure of `F̂`.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.2: the Setting and the quoted facts.
* The handbook, Volume 9, Section 7.3: Proposition 7.3.7, Lemma 7.3.10 and Theorem 7.3.12.
-/

open scoped NNReal

open Module Singularity.Algebra Singularity.T3CompletionDegree

namespace Singularity

namespace T3CompletionEmbedding

/-! ### The completion as a closure -/

section Embedding

variable {F : Type*} [Field F] [Valued F ℝ≥0] {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0]

/-- **A map that keeps the values is a uniform embedding.** Let `F` and `Ω` be valued fields with values in `ℝ≥0` and valuations that are not trivial. A ring map `f : F → Ω` with `v (f x) = v x` for each `x` is a uniform embedding. -/
theorem isUniformInducing_of_valuation_eq [(Valued.v : Valuation F ℝ≥0).IsNontrivial]
    [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] (f : F →+* Ω)
    (hf : ∀ x, Valued.v (f x) = Valued.v x) : IsUniformInducing f := by
  let := rankOne (Valued.v : Valuation F ℝ≥0)
  let := Valued.toNormedField F ℝ≥0
  let := rankOne (Valued.v : Valuation Ω ℝ≥0)
  let := Valued.toNormedField Ω ℝ≥0
  have hd : ∀ a b : F, dist (f a) (f b) = dist a b := by
    intro a b
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_eq, norm_eq, hf]
  exact (Isometry.of_dist_eq hd).isUniformInducing

variable [CompleteSpace Ω] (f : F →+* Ω) (hf : IsUniformInducing f)

/-- **The map of the completion.** The extension `F̂ → Ω` of a uniform embedding `f : F → Ω` into a complete field. -/
noncomputable def completionHom : UniformSpace.Completion F →+* Ω :=
  UniformSpace.Completion.extensionHom f hf.uniformContinuous.continuous

theorem completionHom_coe (a : F) : completionHom f hf a = f a :=
  UniformSpace.Completion.extensionHom_coe f _ a

theorem completionHom_comp_coe : completionHom f hf ∘ ((↑) : F → UniformSpace.Completion F) = f :=
  funext (completionHom_coe f hf)

/-- **The map of the completion is a uniform embedding.** -/
theorem isUniformInducing_completionHom : IsUniformInducing (completionHom f hf) :=
  UniformSpace.Completion.isUniformInducing_extension hf

/-- **The image of the completion is the closure.** The image of `F̂` in `Ω` is the closure of `f(F)`. -/
theorem range_completionHom : Set.range (completionHom f hf) = closure (Set.range f) := by
  have hc := (isUniformInducing_completionHom f hf).uniformContinuous.continuous
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    have h := image_closure_subset_closure_image hc
      ⟨z, UniformSpace.Completion.denseRange_coe z, rfl⟩
    rwa [← Set.range_comp, completionHom_comp_coe] at h
  · refine ((isUniformInducing_completionHom f hf).isComplete_range.isClosed).closure_subset_iff.2 ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨a, completionHom_coe f hf a⟩

/-- **The image of the completion is the closure, as a subfield.** -/
theorem fieldRange_completionHom :
    (completionHom f hf).fieldRange = f.fieldRange.topologicalClosure := by
  apply SetLike.ext'
  rw [RingHom.coe_fieldRange, range_completionHom]
  show _ = closure ((f.fieldRange : Subfield Ω) : Set Ω)
  rw [RingHom.coe_fieldRange]

theorem completionHom_mem (z : UniformSpace.Completion F) :
    completionHom f hf z ∈ f.fieldRange.topologicalClosure := by
  rw [← fieldRange_completionHom f hf]
  exact RingHom.mem_fieldRange.2 ⟨z, rfl⟩

/-- **The completion is the closure.** The field `F̂` is isomorphic to the closure of `f(F)` in `Ω`, by the extension of `f`. -/
noncomputable def completionEquiv : UniformSpace.Completion F ≃+* f.fieldRange.topologicalClosure :=
  RingEquiv.ofBijective ((completionHom f hf).codRestrict _ (completionHom_mem f hf))
    ⟨fun a b h => (completionHom f hf).injective (congrArg Subtype.val h), fun y => by
      have hy : (y : Ω) ∈ (completionHom f hf).fieldRange := by
        rw [fieldRange_completionHom f hf]
        exact y.2
      obtain ⟨z, hz⟩ := RingHom.mem_fieldRange.1 hy
      exact ⟨z, Subtype.ext hz⟩⟩

theorem coe_completionEquiv (z : UniformSpace.Completion F) :
    (completionEquiv f hf z : Ω) = completionHom f hf z :=
  rfl

end Embedding

/-! ### Transfer of `p`-bases -/

section Transfer

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
/-- **An isomorphism keeps the `p`-degree.** -/
theorem pDegree_eq_of_ringEquiv {K K' : Type*} [Field K] [Field K'] (e : K ≃+* K') :
    pDegree K p = pDegree K' p := by
  let i : pthPowers K p ≃+* pthPowers K' p :=
    { toFun := fun c => ⟨e c, map_mem_pthPowers (e : K →+* K') c.2⟩
      invFun := fun c => ⟨e.symm c, map_mem_pthPowers (e.symm : K' →+* K) c.2⟩
      left_inv := fun c => Subtype.ext (e.symm_apply_apply c)
      right_inv := fun c => Subtype.ext (e.apply_symm_apply c)
      map_mul' := fun a b => Subtype.ext (map_mul e a.1 b.1)
      map_add' := fun a b => Subtype.ext (map_add e a.1 b.1) }
  exact Algebra.finrank_eq_of_equiv_equiv i e (by ext c; rfl)

/-- **A `p`-independent set of the right size is a `p`-basis.** If `B` is `p`-independent in `K` and `[K : K^p] = p ^ |B|`, then `B` is a `p`-basis of `K`. -/
theorem isPBasis_of_isPIndependent {K : Type*} [Field K] [CharP K p] {B : Finset K}
    (hB : IsPIndependent (⊥ : Subfield K) p B) (hd : pDegree K p = p ^ B.card) :
    IsPBasis (⊥ : Subfield K) p B := by
  classical
  rw [T3CompletionDegree.isPIndependent_bot_iff] at hB
  rw [T3CompletionDegree.isPBasis_bot_iff]
  refine ⟨hB, ?_⟩
  have hpos : 0 < finrank (pthPowers K p) K := by
    show 0 < pDegree K p
    rw [hd]
    exact pow_pos hp.out.pos _
  have := Module.finite_of_finrank_pos hpos
  have h1 := linearIndependent_iff_card_eq_finrank_span.1 hB
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at h1
  exact Submodule.eq_top_of_finrank_eq (h1.symm.trans hd.symm)

/-- **An isomorphism keeps `p`-bases.** If `B` is a `p`-basis of `K` and `e : K ≃ K'` is an isomorphism of fields, then `e(B)` is a `p`-basis of `K'`. -/
theorem isPBasis_image_ringEquiv {K K' : Type*} [Field K] [Field K'] [CharP K p] [CharP K' p]
    [DecidableEq K'] (e : K ≃+* K') {B : Finset K} (hB : IsPBasis (⊥ : Subfield K) p B) :
    IsPBasis (⊥ : Subfield K') p (B.image e) := by
  classical
  have hcard : (B.image e).card = B.card := Finset.card_image_of_injective _ e.injective
  have hBB : (B.image e).image (e.symm : K' →+* K) = B := by
    rw [Finset.image_image]
    convert Finset.image_id (s := B)
    ext x
    simp
  refine isPBasis_of_isPIndependent ?_ ?_
  · refine T3PBasisChoice.isPIndependent_of_image (e.symm : K' →+* K) ?_
    rw [hBB]
    exact hB.1
  · rw [← pDegree_eq_of_ringEquiv e, hcard]
    exact pDegree_eq_of_isPBasis hB

/-- **A `p`-basis of a subfield.** Let `L` be a subfield of `Ω` and `B` a finite `p`-basis of the field `L`. Then the image of `B` in `Ω` is a `p`-basis of `L` in the sense of `IsPBasisIn`. -/
theorem isPBasisIn_image_val {Ω : Type*} [Field Ω] [CharP Ω p] [DecidableEq Ω] {L : Subfield Ω}
    {B : Finset L}
    (hB : IsPBasis (⊥ : Subfield L) p B) : T3PBasisClosure.IsPBasisIn L p (B.image ((↑) : L → Ω)) := by
  classical
  have : CharP L p := RingHom.charP (Subfield.subtype L) Subtype.val_injective p
  rw [T3CompletionDegree.isPBasis_bot_iff] at hB
  have hsub : ((B.image ((↑) : L → Ω) : Finset Ω) : Set Ω) ⊆ L := by
    intro y hy
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hy
    exact b.2
  let σ : B ≃ B.image ((↑) : L → Ω) := Equiv.ofBijective
    (fun b => ⟨((b : L) : Ω), Finset.mem_image_of_mem _ b.2⟩)
    ⟨fun a b h => by
      have h' := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext h'), fun y => by
      obtain ⟨b, hb, hby⟩ := Finset.mem_image.1 y.2
      exact ⟨⟨b, hb⟩, Subtype.ext hby⟩⟩
  have hmon : T3PBasisClosure.pMonomialIn L (p := p) hsub =
      pMonomial (p := p) B ∘ (σ.arrowCongr (Equiv.refl (Fin p))).symm := by
    funext α
    apply Subtype.ext
    simp only [T3PBasisClosure.pMonomialIn, pMonomial, Function.comp_apply, Equiv.arrowCongr_symm,
      Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
      Equiv.symm_symm, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
    exact (Fintype.prod_equiv σ _ _ fun b => rfl).symm
  refine ⟨hsub, ?_, ?_⟩
  · rw [hmon]
    exact hB.1.comp _ (Equiv.injective _)
  · rw [hmon, (Equiv.surjective _).range_comp]
    exact hB.2

/-- **A `p`-basis of the completion gives a `p`-basis of the closure.** Let `f : F → Ω` be a uniform embedding into a complete field, and let `B` be a finite `p`-basis of `F̂`. Then the image of `B` in `Ω` is a `p`-basis of the closure of `f(F)`. -/
theorem isPBasisIn_topologicalClosure {F : Type*} [Field F] [Valued F ℝ≥0] [CharP F p]
    {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [CompleteSpace Ω] [CharP Ω p] [DecidableEq Ω]
    (f : F →+* Ω) (hf : IsUniformInducing f) {B : Finset (UniformSpace.Completion F)}
    (hB : IsPBasis (⊥ : Subfield (UniformSpace.Completion F)) p B) :
    T3PBasisClosure.IsPBasisIn f.fieldRange.topologicalClosure p (B.image (completionHom f hf)) := by
  classical
  set L := f.fieldRange.topologicalClosure
  have : CharP L p := RingHom.charP (Subfield.subtype L) Subtype.val_injective p
  have h := isPBasisIn_image_val (isPBasis_image_ringEquiv (completionEquiv f hf) hB)
  rwa [Finset.image_image] at h

/-- **The ring `k K^p` for a perfect field `k`.** If each element of `k` is a `p`-th power, then the ring `k K^p` is the ring `K^p` that the prime field and the `p`-th powers generate. -/
theorem pSubring_eq_bot {k K : Type*} [Field k] [Field K] [Algebra k K] [CharP K p]
    (hk : ∀ c : k, ∃ c' : k, c' ^ p = c) :
    pSubring (K := K) k p = pSubring (K := K) (⊥ : Subfield K) p := by
  rw [pSubring_bot_eq]
  refine le_antisymm (Subring.closure_le.mpr ?_) ?_
  · rintro _ (⟨c, rfl⟩ | ⟨a, rfl⟩)
    · obtain ⟨c', rfl⟩ := hk c
      rw [map_pow]
      exact pow_mem_pthPowers p _
    · exact pow_mem_pthPowers p a
  · intro x hx
    have hx' : x ∈ (pthPowers K p : Set K) := hx
    rw [coe_pthPowers_eq_range] at hx'
    obtain ⟨a, rfl⟩ := hx'
    exact pow_mem_pSubring (k := k) (p := p) a

/-- **`p`-bases over a perfect field.** If each element of `k` is a `p`-th power, then a finite set is a `p`-basis of `K` over `k` if and only if it is a `p`-basis of `K` over the prime field. -/
theorem isPBasis_iff_bot {k K : Type*} [Field k] [Field K] [Algebra k K] [CharP K p]
    (hk : ∀ c : k, ∃ c' : k, c' ^ p = c) (B : Finset K) :
    IsPBasis k p B ↔ IsPBasis (⊥ : Subfield K) p B := by
  unfold IsPBasis
  rw [pSubring_eq_bot hk]

end Transfer

/-! ### Transfer of closures -/

section Closure

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

/-- **A complete field is sequentially complete.** The converse of `Singularity.T3DenseGenerator.completeSpace_of_isSequentiallyComplete`. -/
theorem isSequentiallyComplete_of_completeSpace [hc : CompleteSpace Ω] :
    IsSequentiallyComplete (Valued.v : Valuation Ω ℝ≥0) := by
  let := rankOne (Valued.v : Valuation Ω ℝ≥0)
  let := Valued.toNormedField Ω ℝ≥0
  intro a ha
  have hcs : CauchySeq a := Metric.cauchySeq_iff.2 fun ε hε => by
    obtain ⟨N, hN⟩ := ha ⟨ε, hε.le⟩ hε
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm, norm_eq]
    exact_mod_cast hN i j hi hj
  obtain ⟨x, hx⟩ := hc.complete hcs
  refine ⟨x, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hx ε (by exact_mod_cast hε)
  refine ⟨N, fun i hi => ?_⟩
  have h := hN i hi
  rw [dist_eq_norm, norm_eq] at h
  exact_mod_cast h

/-- **The closure of Theorem 7.3.4 is the topological closure.** For a field `A` with a map to `Ω`, the closure `fieldClosure` of the image of `A` is its topological closure in `Ω`. -/
theorem mem_fieldClosure_iff {A : Type*} [Field A] [Algebra A Ω] {y : Ω} :
    y ∈ T3ClosureAction.fieldClosure (Valued.v : Valuation Ω ℝ≥0) A ↔
      y ∈ closure (Set.range (algebraMap A Ω)) := by
  rw [T3ClosureAction.mem_approxClosure, ← RingHom.coe_fieldRange,
    T3PDegreeAtMostM.mem_closure_iff_valuation]
  rfl

/-- **The closure of an algebraic closure.** The closure `fieldClosure` of the algebraic closure of `K` in `Ω` is the closure of `algClosure K`, the field `C` of Proposition 7.3.7. -/
theorem mem_fieldClosure_algebraicClosure_iff [IsAlgClosed Ω] {K : Subfield Ω} {y : Ω} :
    y ∈ T3ClosureAction.fieldClosure (Valued.v : Valuation Ω ℝ≥0) (algebraicClosure K Ω) ↔
      y ∈ closure (T3AxSenTate.algClosure K : Set Ω) := by
  have hset : Set.range (algebraMap (algebraicClosure K Ω) Ω) =
      (T3AxSenTate.algClosure K : Set Ω) :=
    Set.ext fun z => ⟨by rintro ⟨w, rfl⟩; exact w.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
  rw [mem_fieldClosure_iff, hset]

end Closure

/-! ### The field `k(x)` in the two settings -/

section Generated

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {Ω : Type*} [Field Ω] [Algebra F Ω]
  [Algebra k Ω] [IsScalarTower k F Ω]

/-- **The field `k(S)` in `Ω`.** The image in `Ω` of the field `k(S)` is the subfield of `Ω` that the image of `k` and the image of `S` generate. -/
theorem imageField_adjoin (S : Set F) :
    (T3DenseGenerator.imageField (Ω := Ω) (IntermediateField.adjoin k S) : Subfield Ω) =
      Subfield.closure (((algebraMap k Ω).fieldRange : Set Ω) ∪ algebraMap F Ω '' S) := by
  rw [T3DenseGenerator.imageField, IntermediateField.adjoin_toSubfield, RingHom.map_field_closure,
    Set.image_union, ← Set.range_comp, RingHom.coe_fieldRange, ← RingHom.coe_comp,
    ← IsScalarTower.algebraMap_eq]

/-- **The field `k(x)` in the two settings.** For a family `x` in `F`, the image in `Ω` of the field `k(x)` (the field of Theorem 7.3.4) is the field `genField` of Proposition 7.3.7 for the image of `k` and the image of `x`. -/
theorem imageField_adjoin_eq_genField {m : ℕ} (x : Fin m → F) :
    (T3DenseGenerator.imageField (Ω := Ω) (IntermediateField.adjoin k (Set.range x)) : Subfield Ω) =
      T3ClosurePDegree.genField (algebraMap k Ω).fieldRange (fun i => algebraMap F Ω (x i)) := by
  rw [imageField_adjoin, T3ClosurePDegree.genField, ← Set.range_comp]
  rfl

end Generated

end T3CompletionEmbedding

end Singularity
