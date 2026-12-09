/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.Multiplicativity
import Singularity.Monomialization.Valuation.RamificationNorm
import Singularity.Monomialization.Valuation.RamificationNormal

/-!
# The index of the inertia group is at most the separable degree of `κ_{K^V} / κ_K`

This file proves a counting step of Theorem 4.5.3 of Volume 10 of the handbook, the main theorem of ramification theory. Let `L / K` be a finite Galois extension, `w` a valuation of `L` with decomposition group `G^Z`, inertia group `G^T` and ramification field `K^V`, and let `v'` be the restriction of `w` to `K^V`. Write `κ_K ⊆ κ_{K^V} ⊆ κ_w` for the images of the residue fields of `K` and `K^V` in `κ_w`. Then

  `(G^Z : G^T) ≤ [κ_{K^V} : κ_K]_s ≤ f(v' / v)`.

The proof follows [EP, Theorem 5.2.7], with `κ_{K^V}` in place of `κ_w`.

* An element `σ ∈ G^Z` acts on `κ_w` and fixes `κ_K`, so it restricts to a `κ_K`-embedding of `κ_{K^V}` into `κ_w`.
* Two elements `σ, τ ∈ G^Z` give the same embedding if and only if `σ⁻¹ τ ∈ G^T`. If `σ⁻¹ τ` fixes `κ_{K^V}`, take `x ∈ κ_w`. Since `κ_w / κ_{K^V}` is purely inseparable, `x ^ (p ^ n) ∈ κ_{K^V}` for some `n`, so `(σ⁻¹ τ x - x) ^ (p ^ n) = 0`, and `σ⁻¹ τ` fixes `x`.
* So `G^Z / G^T` embeds into the `κ_K`-embeddings of `κ_{K^V}` into an algebraic closure, and there are `[κ_{K^V} : κ_K]_s` of these.

If `v` is henselian, then `G^Z` is the whole Galois group, and this bounds the index `(G : G^T)`.

## Main definitions

* `Singularity.Monomialization.residueIntermediateField K W F`: the image of the residue field of an intermediate field `F` in `κ_w`, as an intermediate field over the image of the residue field of `K`.

## Main results

* `Singularity.Monomialization.finrank_residueIntermediateField`: its degree is the inertia degree `f(v' / v)`.
* `Singularity.Monomialization.relIndex_inertiaGroup_le_finSepDegree`: `(G^Z : G^T) ≤ [κ_{K^V} : κ_K]_s`.
* `Singularity.Monomialization.index_inertiaGroup_le_finSepDegree`: over a henselian field, `(G : G^T) ≤ [κ_{K^V} : κ_K]_s`.
* `Singularity.Monomialization.isSeparable_of_finSepDegree_eq_inertiaDegree`: if `[κ_{K^V} : κ_K]_s = f(v' / v)`, then `κ_{K^V} / κ_K` is separable.

## References

* [EP] A. J. Engler and A. Prestel, *Valued fields*, 2005, Theorem 5.2.7.
-/

open IsLocalRing

universe u v

namespace Singularity.Monomialization

/-- A subgroup `H` of a group `G` has index at most `|X|` if some map `f : G → X` to a finite set has `f a = f b` exactly when `a⁻¹ b ∈ H`. -/
theorem index_le_natCard_of_forall_eq_iff {G X : Type*} [Group G] [Finite X] (H : Subgroup G)
    (f : G → X) (hf : ∀ a b, f a = f b ↔ a⁻¹ * b ∈ H) : H.index ≤ Nat.card X := by
  rw [Subgroup.index]
  refine Nat.card_le_card_of_injective
    (Quotient.lift f fun a b h => (hf a b).2 (QuotientGroup.leftRel_apply.1 h)) fun x y h => ?_
  induction x using QuotientGroup.induction_on
  induction y using QuotientGroup.induction_on
  exact QuotientGroup.eq.2 ((hf _ _).1 h)

section Residue

variable (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L] (W : ValuationSubring L)

/-- The image of the residue field of `K` in `κ_w` lies in the image of the residue field of an intermediate field `F`. -/
theorem residueImage_le_residueImage (F : IntermediateField K L) :
    residueImage K W ≤ residueImage F W :=
  Subfield.closure_mono (Set.image_mono fun _ ⟨c, hc⟩ =>
    ⟨algebraMap K F c, (IsScalarTower.algebraMap_apply K F L c).symm.trans hc⟩)

/-- The image `κ_F` of the residue field of an intermediate field `F` in `κ_w`, as an intermediate field of `κ_w` over the image `κ_K` of the residue field of `K`. -/
noncomputable def residueIntermediateField (F : IntermediateField K L) :
    IntermediateField (residueImage K W) (ResidueField W) :=
  Subfield.extendScalars (residueImage_le_residueImage K W F)

theorem mem_residueIntermediateField {F : IntermediateField K L} {x : ResidueField W} :
    x ∈ residueIntermediateField K W F ↔ x ∈ residueImage F W :=
  Iff.rfl

/-- The degree `[κ_F : κ_K]` is the inertia degree of the restriction of `w` to `F` over `K`. -/
theorem finrank_residueIntermediateField (F : IntermediateField K L) :
    Module.finrank (residueImage K W) (residueIntermediateField K W F) =
      inertiaDegree K (W.comap (algebraMap F L)) := by
  rw [residueIntermediateField, ← Subfield.relfinrank_eq_finrank_of_le,
    ← map_residueImage (L := F) K W, ← map_top_residueField W, Subfield.relfinrank_map_map,
    Subfield.relfinrank_top_right]
  rfl

/-- For `L / K` finite, `κ_F` is finite over `κ_K`. -/
theorem finiteDimensional_residueIntermediateField [FiniteDimensional K L]
    (F : IntermediateField K L) :
    FiniteDimensional (residueImage K W) (residueIntermediateField K W F) :=
  Module.finite_of_finrank_pos (by
    rw [finrank_residueIntermediateField]
    exact inertiaDegree_pos K _)

variable {K W}

/-- An element `σ` of the decomposition group `G^Z` fixes the image `κ_K` of the residue field of `K`. -/
theorem smul_eq_of_mem_residueImage (σ : W.decompositionSubgroup K) {x : ResidueField W}
    (hx : x ∈ residueImage K W) : σ • x = x := by
  have hle : residueImage K W ≤
      (MulSemiringAction.toRingHom _ (ResidueField W) σ).eqLocusField (RingHom.id _) := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨a, ⟨c, hc⟩, rfl⟩
    show σ • residue W a = residue W a
    rw [← ResidueField.residue_smul]
    congr 1
    refine Subtype.ext ?_
    show (σ : L ≃ₐ[K] L) a = a
    rw [← hc, AlgEquiv.commutes]
  exact hle hx

/-- An element of the inertia group `G^T` acts trivially on `κ_w`. -/
theorem smul_eq_of_mem_inertiaGroup {σ : W.decompositionSubgroup K}
    (hσ : (σ : L ≃ₐ[K] L) ∈ inertiaGroup K W) (x : ResidueField W) : σ • x = x := by
  obtain ⟨τ, hτ, hτσ⟩ := hσ
  rw [Subtype.ext hτσ] at hτ
  exact DFunLike.congr_fun (MonoidHom.mem_ker.1 hτ) x

/-- The `κ_K`-embedding of `κ_F` into `κ_w` given by an element `σ` of `G^Z`. -/
noncomputable def residueEmbedding (F : IntermediateField K L) (σ : W.decompositionSubgroup K) :
    residueIntermediateField K W F →ₐ[residueImage K W] ResidueField W where
  toRingHom := (MulSemiringAction.toRingHom _ (ResidueField W) σ).comp
    (residueIntermediateField K W F).val.toRingHom
  commutes' c := smul_eq_of_mem_residueImage σ c.2

theorem residueEmbedding_apply (F : IntermediateField K L) (σ : W.decompositionSubgroup K)
    (x : residueIntermediateField K W F) : residueEmbedding F σ x = σ • (x : ResidueField W) :=
  rfl

variable [FiniteDimensional K L] [IsGalois K L] (p : ℕ) [ExpChar (ResidueField W) p]

include p in
/-- **An element of `G^Z` fixing `κ_{K^V}` is in `G^T`.** For `x ∈ κ_w`, some `x ^ (p ^ n)` lies in `κ_{K^V}`, since `κ_w / κ_{K^V}` is purely inseparable. Then `(σ x - x) ^ (p ^ n) = σ (x ^ (p ^ n)) - x ^ (p ^ n) = 0`. -/
theorem mem_inertiaGroup_of_forall_smul_eq (σ : W.decompositionSubgroup K)
    (h : ∀ x ∈ residueImage (ramificationField K W) W, σ • x = x) :
    (σ : L ≃ₐ[K] L) ∈ inertiaGroup K W := by
  have hpi := isPurelyInseparable_residueField_ramificationField (K := K) (W := W) p
  rw [isPurelyInseparable_iff_pow_mem _ p] at hpi
  refine ⟨σ, MonoidHom.mem_ker.2 (RingEquiv.ext fun r => ?_), rfl⟩
  show σ • r = r
  obtain ⟨n, y, hy⟩ := hpi r
  have h1 : (σ • r) ^ p ^ n = r ^ p ^ n := by
    rw [← smul_pow', ← hy]
    exact h _ y.2
  rw [← sub_eq_zero, ← pow_eq_zero_iff (pow_ne_zero n (expChar_pos (ResidueField W) p).ne'),
    sub_pow_expChar_pow, h1, sub_self]

include p in
/-- Two elements `σ, τ` of `G^Z` act in the same way on `κ_{K^V}` if and only if `σ⁻¹ τ ∈ G^T`. -/
theorem forall_smul_eq_iff (σ τ : W.decompositionSubgroup K) :
    (∀ x ∈ residueImage (ramificationField K W) W, σ • x = τ • x) ↔
      σ⁻¹ * τ ∈ (inertiaGroup K W).subgroupOf (W.decompositionSubgroup K) := by
  rw [Subgroup.mem_subgroupOf]
  refine ⟨fun h => mem_inertiaGroup_of_forall_smul_eq p _ fun x hx => ?_, fun h x _ => ?_⟩
  · rw [mul_smul, ← h x hx, inv_smul_smul]
  · calc σ • x = σ • ((σ⁻¹ * τ) • x) := by rw [smul_eq_of_mem_inertiaGroup h x]
      _ = τ • x := by rw [smul_smul, mul_inv_cancel_left]

include p in
/-- **Theorem 4.5.3, `(G^Z : G^T) ≤ [κ_{K^V} : κ_K]_s`** ([EP, Theorem 5.2.7]). For `L / K` finite Galois, the index of the inertia group in the decomposition group is at most the separable degree of the image of the residue field of `K^V` over the image of the residue field of `K`. The map `σ ↦ σ|_{κ_{K^V}}` embeds `G^Z / G^T` into the `κ_K`-embeddings of `κ_{K^V}` into an algebraic closure of `κ_w`. -/
theorem relIndex_inertiaGroup_le_finSepDegree :
    (inertiaGroup K W).relIndex (W.decompositionSubgroup K) ≤
      Field.finSepDegree (residueImage K W)
        (residueIntermediateField K W (ramificationField K W)) := by
  have := finiteDimensional_residueIntermediateField K W (ramificationField K W)
  set Ω := AlgebraicClosure (ResidueField W)
  rw [Field.finSepDegree_eq_of_isAlgClosed _ _ Ω]
  refine index_le_natCard_of_forall_eq_iff _
    (fun σ => (IsScalarTower.toAlgHom (residueImage K W) (ResidueField W) Ω).comp
      (residueEmbedding (ramificationField K W) σ)) fun σ τ => ?_
  rw [← forall_smul_eq_iff p]
  refine ⟨fun h x hx => (algebraMap (ResidueField W) Ω).injective ?_, fun h => ?_⟩
  · exact AlgHom.congr_fun h ⟨x, hx⟩
  · ext x
    exact congrArg (algebraMap (ResidueField W) Ω) (h x x.2)

end Residue

section Henselian

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  {V : ValuationSubring K} {W : ValuationSubring L}

/-- **Theorem 4.5.3, `(G : G^T) ≤ [κ_{K^V} : κ_K]_s`, over a henselian field.** Then the decomposition group is the whole Galois group. -/
theorem index_inertiaGroup_le_finSepDegree (hV : IsHenselian V) (hW : IsExtension V W) (p : ℕ)
    [ExpChar (ResidueField W) p] :
    (inertiaGroup K W).index ≤
      Field.finSepDegree (residueImage K W)
        (residueIntermediateField K W (ramificationField K W)) := by
  rw [← Subgroup.relIndex_top_right, ← decompositionSubgroup_eq_top hV hW]
  exact relIndex_inertiaGroup_le_finSepDegree p

end Henselian

section Separable

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  {W : ValuationSubring L}

/-- The separable degree `[κ_F : κ_K]_s` is at most the inertia degree of the restriction of `w` to `F` over `K`. -/
theorem finSepDegree_le_inertiaDegree (F : IntermediateField K L) :
    Field.finSepDegree (residueImage K W) (residueIntermediateField K W F) ≤
      inertiaDegree K (W.comap (algebraMap F L)) := by
  have := finiteDimensional_residueIntermediateField K W F
  rw [← finrank_residueIntermediateField]
  exact Field.finSepDegree_le_finrank _ _

/-- If the separable degree `[κ_F : κ_K]_s` is the inertia degree `[κ_F : κ_K]`, then every element of `κ_F` is separable over `κ_K`. -/
theorem isSeparable_of_finSepDegree_eq_inertiaDegree (F : IntermediateField K L)
    (h : Field.finSepDegree (residueImage K W) (residueIntermediateField K W F) =
      inertiaDegree K (W.comap (algebraMap F L))) :
    ∀ x ∈ residueImage F W, IsSeparable (residueImage K W) x := by
  have := finiteDimensional_residueIntermediateField K W F
  rw [← finrank_residueIntermediateField, Field.finSepDegree_eq_finrank_iff] at h
  exact fun x hx => IntermediateField.isSeparable_of_mem_isSeparable (residueImage K W) (ResidueField W)
    (L := residueIntermediateField K W F) hx

end Separable

end Singularity.Monomialization
