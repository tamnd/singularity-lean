/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3DenseGenerator

/-!
# The isometry group is the group over the henselization

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B4 of the proof tree. It proves part 1 of Lemma 7.3.3 of Volume 9 of the handbook (Lemma 6.6.2, part 1).

## Main results

* `Singularity.T3IsometryGroup.valuation_apply_of_forall_mem`: let `H` be an intermediate field of `Ω/K` that is algebraic over `K` and whose valuation ring is henselian. Then each automorphism of `K̃` over `K` that fixes each point of `H` keeps the valuation.
* `Singularity.T3IsometryGroup.apply_eq_of_mem_henselizationOver`: each automorphism of `K̃` over `K` that keeps the valuation fixes each point of the henselization `K^h` of `K` in `Ω`.
* `Singularity.T3IsometryGroup.mem_isometryGroup_iff`: Lemma 7.3.3, part 1. An automorphism of `K̃` over `K` keeps the valuation if and only if it fixes each point of `K^h`. So the group `G = Aut(K̃ | K^h)` of the handbook is `Singularity.T3ClosureAction.isometryGroup v K`.

## The proof

Let `σ` fix `H`. Then `σ` is an automorphism of the algebraic closure of `H` in `Ω` over `H`, because this algebraic closure is `K̃`. Over the henselian field `H` each such automorphism keeps the valuation (`Singularity.T3DenseGenerator.valuation_algEquiv_apply`, Step C of the proof of Theorem 7.3.4). Apply this to `H = K^h`, which is henselian (`Singularity.henselianLocalRing_henselizationOver`).

Conversely, let `σ` keep the valuation. The map `σ` sends separable elements to separable elements, so it restricts to an automorphism `ρ` of the separable closure `K^s` of `K` in `Ω`. The map `ρ` keeps the valuation ring, so it lies in the decomposition group. The field `K^h` is the fixed field of the decomposition group (`Singularity.henselizationOver`), so `ρ` and `σ` fix `K^h`.

## The scope

* The handbook uses the universal property of the henselization for the converse. Here the henselization is the fixed field of the decomposition group, and the converse follows from this definition.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.3, Lemma 7.3.3, part 1 (Lemma 6.6.2, part 1).
* The handbook, Volume 9, Section 3.45, facts (a) and (b), and Lemma 3.52.1.
-/

open scoped NNReal

open IntermediateField

namespace Singularity

namespace T3IsometryGroup

open T3ClosureAction T3DenseGenerator

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (v : Valuation Ω ℝ≥0) {K : Type*} [Field K]
  [Algebra K Ω]

/-- **An automorphism over a henselian field keeps the valuation** (Volume 9, Lemma 7.3.3, part 1, the first claim, which is Lemma 6.6.2, part 1, of the handbook). Let `H` be an intermediate field of `Ω/K` that is algebraic over `K` and whose valuation ring is henselian. Then each automorphism `σ` of the algebraic closure `K̃` of `K` in `Ω` over `K` that fixes each point of `H` keeps the valuation. -/
theorem valuation_apply_of_forall_mem (H : IntermediateField K Ω)
    [HenselianLocalRing (v.valuationSubring.comap (algebraMap H Ω))]
    (hHA : ∀ h : H, IsIntegral K (h : Ω))
    (σ : algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω)
    (hσ : ∀ w : algebraicClosure K Ω, (w : Ω) ∈ H → (σ w : Ω) = w) (w : algebraicClosure K Ω) :
    v (σ w : Ω) = v (w : Ω) := by
  have hint : Algebra.IsIntegral K H :=
    ⟨fun h => (isIntegral_algHom_iff H.val H.val.injective).1 (hHA h)⟩
  have hLA : ∀ z : algebraicClosure H Ω, (z : Ω) ∈ algebraicClosure K Ω := fun z =>
    mem_algebraicClosure_iff'.2 (isIntegral_trans (R := K) (A := H) (z : Ω)
      (mem_algebraicClosure_iff'.1 z.2))
  have hAL : ∀ w : algebraicClosure K Ω, (w : Ω) ∈ algebraicClosure H Ω := fun w =>
    mem_algebraicClosure_iff'.2 ((mem_algebraicClosure_iff'.1 w.2).tower_top)
  let φ : algebraicClosure H Ω →ₐ[H] algebraicClosure H Ω :=
    { toFun := fun z => ⟨σ ⟨z, hLA z⟩, hAL _⟩
      map_one' := Subtype.ext <| by
        change ((σ (1 : algebraicClosure K Ω) : algebraicClosure K Ω) : Ω) = 1
        rw [map_one]
        rfl
      map_mul' := fun z z' => Subtype.ext <| by
        change ((σ (⟨z, hLA z⟩ * ⟨z', hLA z'⟩) : algebraicClosure K Ω) : Ω) = _
        rw [map_mul]
        rfl
      map_zero' := Subtype.ext <| by
        change ((σ (0 : algebraicClosure K Ω) : algebraicClosure K Ω) : Ω) = 0
        rw [map_zero]
        rfl
      map_add' := fun z z' => Subtype.ext <| by
        change ((σ (⟨z, hLA z⟩ + ⟨z', hLA z'⟩) : algebraicClosure K Ω) : Ω) = _
        rw [map_add]
        rfl
      commutes' := fun h => Subtype.ext (hσ ⟨(h : Ω), hLA (algebraMap H _ h)⟩ h.2) }
  let τ : algebraicClosure H Ω ≃ₐ[H] algebraicClosure H Ω :=
    AlgEquiv.ofBijective φ (Algebra.IsAlgebraic.algHom_bijective φ)
  exact valuation_algEquiv_apply v τ ⟨w, hAL w⟩

/-- **An automorphism that keeps the valuation fixes the henselization** (Volume 9, Lemma 7.3.3, part 1, the converse, which is Lemma 6.6.2, part 1, of the handbook). Let `σ` be an automorphism of the algebraic closure `K̃` of `K` in `Ω` over `K` that keeps the valuation. Then `σ` fixes each point of the henselization `K^h` of `K` in `Ω`. -/
theorem apply_eq_of_mem_henselizationOver
    (σ : algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω) (hσv : σ ∈ isometryGroup v K)
    (w : algebraicClosure K Ω) (hw : (w : Ω) ∈ henselizationOver (F := K) v.valuationSubring) :
    (σ w : Ω) = w := by
  have hσ : ∀ y : algebraicClosure K Ω,
      v (algebraMap (algebraicClosure K Ω) Ω (σ y)) = v (algebraMap (algebraicClosure K Ω) Ω y) :=
    hσv
  have hSA : ∀ z : separableClosure K Ω, (z : Ω) ∈ algebraicClosure K Ω := fun z =>
    mem_algebraicClosure_iff'.2 (mem_separableClosure_iff.1 z.2).isIntegral
  have hsepσ : ∀ z : separableClosure K Ω,
      IsSeparable K ((σ ⟨z, hSA z⟩ : algebraicClosure K Ω) : Ω) := by
    intro z
    have h1 : minpoly K ((σ ⟨z, hSA z⟩ : algebraicClosure K Ω) : Ω) = minpoly K (z : Ω) := by
      change minpoly K ((algebraicClosure K Ω).val (σ ⟨z, hSA z⟩)) =
        minpoly K ((algebraicClosure K Ω).val ⟨z, hSA z⟩)
      rw [minpoly.algHom_eq _ Subtype.val_injective, minpoly.algHom_eq _ Subtype.val_injective,
        minpoly.algEquiv_eq]
    unfold IsSeparable
    rw [h1]
    exact mem_separableClosure_iff.1 z.2
  let φ : separableClosure K Ω →ₐ[K] separableClosure K Ω :=
    { toFun := fun z => ⟨σ ⟨z, hSA z⟩, mem_separableClosure_iff.2 (hsepσ z)⟩
      map_one' := Subtype.ext <| by
        change ((σ (1 : algebraicClosure K Ω) : algebraicClosure K Ω) : Ω) = 1
        rw [map_one]
        rfl
      map_mul' := fun z z' => Subtype.ext <| by
        change ((σ (⟨z, hSA z⟩ * ⟨z', hSA z'⟩) : algebraicClosure K Ω) : Ω) = _
        rw [map_mul]
        rfl
      map_zero' := Subtype.ext <| by
        change ((σ (0 : algebraicClosure K Ω) : algebraicClosure K Ω) : Ω) = 0
        rw [map_zero]
        rfl
      map_add' := fun z z' => Subtype.ext <| by
        change ((σ (⟨z, hSA z⟩ + ⟨z', hSA z'⟩) : algebraicClosure K Ω) : Ω) = _
        rw [map_add]
        rfl
      commutes' := fun c => Subtype.ext <| by
        change ((σ (algebraMap K (algebraicClosure K Ω) c) : algebraicClosure K Ω) : Ω) = _
        rw [AlgEquiv.commutes]
        rfl }
  let ρ : separableClosure K Ω ≃ₐ[K] separableClosure K Ω :=
    AlgEquiv.ofBijective φ (Algebra.IsAlgebraic.algHom_bijective φ)
  have hρ : ρ ∈ sepDecompositionSubgroup (F := K) v.valuationSubring := by
    unfold sepDecompositionSubgroup
    rw [mem_decompositionSubgroup_iff]
    intro y
    simp only [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff]
    have e : algebraMap (separableClosure K Ω) Ω (ρ y) =
        algebraMap (algebraicClosure K Ω) Ω (σ ⟨y, hSA y⟩) := rfl
    rw [e, hσ]
    rfl
  obtain ⟨z, hz, hzw⟩ := hw
  have hfix : ρ z = z := (mem_fixedField_iff _ z).1 hz ρ hρ
  have hw' : w = ⟨z, hSA z⟩ := Subtype.ext hzw.symm
  rw [hw']
  have h2 := congrArg (fun x : separableClosure K Ω => (x : Ω)) hfix
  exact h2

/-- **Lemma 7.3.3, part 1** (Volume 9 of the handbook, which is Lemma 6.6.2, part 1). Let `Ω` be algebraically closed. An automorphism `σ` of the algebraic closure `K̃` of `K` in `Ω` over `K` keeps the valuation if and only if it fixes each point of the henselization `K^h` of `K` in `Ω`. So the group `G = Aut(K̃ | K^h)` of the handbook is the group `Singularity.T3ClosureAction.isometryGroup v K`. -/
theorem mem_isometryGroup_iff (σ : algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω) :
    σ ∈ isometryGroup v K ↔ ∀ w : algebraicClosure K Ω,
      (w : Ω) ∈ henselizationOver (F := K) v.valuationSubring → (σ w : Ω) = w := by
  refine ⟨fun h w hw => apply_eq_of_mem_henselizationOver v σ h w hw, fun h w => ?_⟩
  have : HenselianLocalRing (v.valuationSubring.comap
      (algebraMap (henselizationOver (F := K) v.valuationSubring) Ω)) :=
    henselianLocalRing_henselizationOver v.valuationSubring
  exact valuation_apply_of_forall_mem v (henselizationOver (F := K) v.valuationSubring)
    (fun h => (mem_separableClosure_iff.1 (henselizationOver_le_separableClosure _ h.2)).isIntegral)
    σ h w

end T3IsometryGroup

end Singularity
