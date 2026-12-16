/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.IsometricEmbedding
import Singularity.Charts.NearIdentity
import Singularity.Flows.Proof.Large.Hahn

/-!
# Embedding a valued function field into a large valued field

Let `k` be a field of characteristic `p`. Every field `K ⊇ k` of countable transcendence degree with a real absolute value `v` trivial on `k`, in particular every function field over `k`, has an isometric `k`-embedding into a large valued field over `k` (`Singularity.IsLargeValuedField`). The proof of Statement F (`Singularity.ApproximateAdditiveFlowOver`) works in such a field.

## Main results

* `Singularity.Charts.exists_isModelField`: over every field `k` there is a field `κ` of Definition 20.2.1, algebraically closed with transcendence degree over `k` larger than `ℵ₀` and than the cardinality of `k`.
* `Singularity.Charts.IsModelField.isLargeValuedField`: the model `κ((t^ℝ))` over such a `κ` is a large valued field over `k`.
* `Singularity.Charts.IsModelField.exists_algHom_absVal_eq`: the isometric `k`-embedding of `K` into the model.
* `Singularity.exists_isLargeValuedField_algHom`: `K` embeds isometrically into a large valued field over `k`.
* `Singularity.exists_isLargeValuedField_algHom_of_isFunctionField`: the same for a function field `K` and an absolute value whose valuation ring contains `k`, the setting of Statement F.

## The proof

The field `κ` is an algebraic closure of the field of rational functions over `k` in a set of variables indexed by `Set (ℕ ⊕ k)`. The variables are algebraically independent, and by Cantor's theorem there are more of them than `ℵ₀ + #k`. The model `κ((t^ℝ))` is large valued by `Singularity.Charts.isLargeValuedField_absVal`. The embedding is Kaplansky's, Proposition 20.2.2(c) (`Singularity.Charts.exists_algHom_absVal_eq`): extend `v` to an algebraic closure of `K`, choose an algebraically closed field of representatives `F` of the residue field, embed into `F((t^ℝ))` by Kaplansky's uniqueness of maximal immediate extensions, and map `F` into `κ` over `k`.

An absolute value whose valuation ring `V` contains `k` is trivial on `k`: for `c ≠ 0` in `k` both `c` and `c⁻¹` lie in `V`, so `|c| ≤ 1` and `|c⁻¹| ≤ 1`, while `|c| |c⁻¹| = 1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal

universe u

namespace Singularity

namespace Charts

/-- Over every field `k` there is a field `κ` of Definition 20.2.1: an algebraic closure of the field of rational functions over `k` in variables indexed by `Set (ℕ ⊕ k)`. It is algebraically closed, and its transcendence degree over `k` is at least `2 ^ (ℵ₀ + #k)`, so larger than `ℵ₀` and than `#k`. -/
theorem exists_isModelField (k : Type u) [Field k] :
    ∃ (κ : Type u) (_ : Field κ) (_ : Algebra k κ), IsModelField k κ := by
  let ι := Set (ULift.{u} ℕ ⊕ k)
  let F := FractionRing (MvPolynomial ι k)
  let f : MvPolynomial ι k →ₐ[k] AlgebraicClosure F :=
    (IsScalarTower.toAlgHom k F (AlgebraicClosure F)).comp
      (IsScalarTower.toAlgHom k (MvPolynomial ι k) F)
  have hf : Function.Injective f :=
    (algebraMap F (AlgebraicClosure F)).injective.comp
      (IsFractionRing.injective (MvPolynomial ι k) F)
  have hle : #ι ≤ Algebra.trdeg k (AlgebraicClosure F) := by
    simpa using ((MvPolynomial.algebraicIndependent_X ι k).map' hf).lift_cardinalMk_le_trdeg
  have hlt : ℵ₀ + #k < #ι := by
    have h := cantor #(ULift.{u} ℕ ⊕ k)
    rwa [← mk_set, mk_sum, lift_id, lift_id, mk_uLift, mk_nat, lift_aleph0] at h
  exact ⟨AlgebraicClosure F, inferInstance, inferInstance, AlgebraicClosure.isAlgClosed F,
    ((self_le_add_right _ _).trans_lt hlt).trans_le hle,
    ((self_le_add_left _ _).trans_lt hlt).trans_le hle⟩

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]

/-- The model `Ω = κ((t^ℝ))` over a field `κ` of Definition 20.2.1, with the absolute value `|f| = exp (-ord f)`, is a large valued field over `k`. -/
theorem IsModelField.isLargeValuedField (h : IsModelField k κ) :
    IsLargeValuedField k (absVal (κ := κ)) :=
  haveI := h.isAlgClosed
  isLargeValuedField_absVal h.aleph0_lt_trdeg

/-- **Kaplansky's embedding into the model** (Proposition 20.2.2(c)). Let `k` have characteristic `p` and let `κ` be a field of Definition 20.2.1. Every field `K ⊇ k` with `trdeg_k K ≤ ℵ₀` and a real absolute value `v` trivial on `k` has a `k`-embedding `σ : K → κ((t^ℝ))` with `|σ a| = v a`. -/
theorem IsModelField.exists_algHom_absVal_eq (p : ℕ) [Fact p.Prime] [CharP k p]
    (h : IsModelField k κ) {K : Type u} [Field K] [Algebra k K]
    (hK : Algebra.trdeg k K ≤ ℵ₀) (v : Valuation K ℝ≥0)
    (hv : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) :
    ∃ σ : K →ₐ[k] HahnSeries ℝ κ, ∀ a : K, absVal (σ a) = v a :=
  haveI := h.isAlgClosed
  Charts.exists_algHom_absVal_eq p h.aleph0_lt_trdeg.le hK v hv

end Charts

section Embedding

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

/-- A real absolute value whose valuation ring contains `k` is trivial on `k`: for `c ≠ 0` both `c` and `c⁻¹` have absolute value at most `1`, and their product has absolute value `1`. -/
theorem valuation_algebraMap_eq_one_of_isScalarTower (v : Valuation K ℝ≥0)
    [Algebra k v.valuationSubring] [IsScalarTower k v.valuationSubring K] {c : k} (hc : c ≠ 0) :
    v (algebraMap k K c) = 1 := by
  have hle : ∀ c : k, v (algebraMap k K c) ≤ 1 := fun c => by
    rw [IsScalarTower.algebraMap_apply k v.valuationSubring K]
    exact (Valuation.mem_valuationSubring_iff v _).1 (algebraMap k v.valuationSubring c).2
  have h1 : v (algebraMap k K c) * v (algebraMap k K c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm (hle c) ?_
  have h2 : v (algebraMap k K c) * v (algebraMap k K c⁻¹) ≤ v (algebraMap k K c) :=
    mul_le_of_le_one_right zero_le (hle c⁻¹)
  rwa [h1] at h2

/-- A function field over `k` has countable transcendence degree over `k`. -/
theorem IsFunctionField.trdeg_le_aleph0 (hK : IsFunctionField k K) : Algebra.trdeg k K ≤ ℵ₀ := by
  have : FinTrdeg k K := ⟨⟨⊤, hK, ⟨fun x =>
    isAlgebraic_algebraMap (⟨x, trivial⟩ : (⊤ : IntermediateField k K))⟩⟩⟩
  exact (trdeg_lt_aleph0 k K).le

/-- **Embedding into a large valued field.** Let `k` have characteristic `p`. Every field `K ⊇ k` with `trdeg_k K ≤ ℵ₀` and a real absolute value `v` trivial on `k` has an isometric `k`-embedding `σ : K → P` into a large valued field `(P, w)` over `k`: `w (σ a) = v a`. The field `P` is the model `κ((t^ℝ))` over a field `κ` of Definition 20.2.1. -/
theorem exists_isLargeValuedField_algHom (p : ℕ) [Fact p.Prime] [CharP k p]
    (hK : Algebra.trdeg k K ≤ ℵ₀) (v : Valuation K ℝ≥0)
    (hv : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) :
    ∃ (P : Type u) (_ : Field P) (_ : Algebra k P) (w : Valuation P ℝ≥0),
      IsLargeValuedField k w ∧ ∃ σ : K →ₐ[k] P, ∀ a : K, w (σ a) = v a := by
  obtain ⟨κ, _, _, hκ⟩ := Charts.exists_isModelField k
  obtain ⟨σ, hσ⟩ := hκ.exists_algHom_absVal_eq p hK v hv
  exact ⟨HahnSeries ℝ κ, inferInstance, inferInstance, Charts.absVal, hκ.isLargeValuedField,
    σ, hσ⟩

/-- **Embedding into a large valued field, in the setting of Statement F.** Let `K` be a function field of characteristic `p` over `k`, and `v` a real absolute value of `K` whose valuation ring contains `k`, as in `Singularity.ApproximateAdditiveFlowOver`. Then `K` has an isometric `k`-embedding `σ : K → P` into a large valued field `(P, w)` over `k`. -/
theorem exists_isLargeValuedField_algHom_of_isFunctionField (p : ℕ) [Fact p.Prime] [CharP K p]
    (hK : IsFunctionField k K) (v : Valuation K ℝ≥0) [Algebra k v.valuationSubring]
    [IsScalarTower k v.valuationSubring K] :
    ∃ (P : Type u) (_ : Field P) (_ : Algebra k P) (w : Valuation P ℝ≥0),
      IsLargeValuedField k w ∧ ∃ σ : K →ₐ[k] P, ∀ a : K, w (σ a) = v a :=
  haveI : CharP k p := (RingHom.charP_iff_charP (algebraMap k K) p).2 inferInstance
  exists_isLargeValuedField_algHom p hK.trdeg_le_aleph0 v fun _ hc =>
    valuation_algebraMap_eq_one_of_isScalarTower v hc

end Embedding

end Singularity
