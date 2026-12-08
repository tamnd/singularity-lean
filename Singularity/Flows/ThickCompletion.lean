/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.LinearDisjoint
import Singularity.Flows.Bridge
import Singularity.Monomialization.Main.FFinite
import Singularity.Monomialization.PBasis.Degree
import Singularity.Monomialization.PBasis.MacLane
import Singularity.Monomialization.Thick.ValuedCompletion

/-!
# Thickness and the completion

Proposition 18.4.4 of Volume 10 of the handbook, with the forms (iv) to (vii) about the completion. Let `K` be a field of characteristic `p` with a nontrivial rank one absolute value, given as a valued field structure `Valued K ℝ≥0`, and let `K̂` be the completion of `K`. Let `B` be a finite `p`-basis of `K` over a perfect subfield `k`, for instance `𝔽_p`, so that `B` is a `p`-basis of `K`, and write `g = ∑_α c_α B^α` with `c_α ∈ k K^p = K^p`. The following are equivalent:

1. the absolute value is thick: every additive derivation of `K` is bounded;
2. the partial derivatives `∂_b`, `b ∈ B`, are bounded;
3. there is `C` with `|c_α B^α| ≤ C |g|` for all `g ∈ K` and all `α`;
4. `B` is `p`-independent in `K̂`;
5. `[K̂ : K̂^p] = [K : K^p]`;
6. `K` and `K̂^p` are linearly disjoint over `K^p`;
7. `K̂/K` is separable.

The forms (i) to (iii) are Proposition 17.6.2(a) (`Singularity.Monomialization.isAbsolutelyThick_tfae`), and the forms (v) and (vii), with the linear independence of the monomials `B^α` over `K̂^p`, are its forms about the completion (`Singularity.Monomialization.isAbsolutelyThick_tfae_completion`). This file adds the forms (iv) and (vi) of Proposition 18.4.4 and collects the seven forms. The last assertion of Proposition 18.4.4, `K̂ = K̂^p[B]` for every absolute value, is `Singularity.Monomialization.ValuedCompletion.span_pMonomial`.

## Main definitions

* `Singularity.completionRange K p`: the image of `K` in `K̂`, as an intermediate field of `K̂` over `K^p`.
* `Singularity.completionPthPowers K p`: the field `K̂^p`, as an intermediate field of `K̂` over `K^p`.

## Main results

* `Singularity.linearDisjoint_completion_iff`: `K` and `K̂^p` are linearly disjoint over `K^p` exactly when a basis of `K` over `K^p` stays linearly independent over `K̂^p`.
* `Singularity.isThick_tfae_completion`: Proposition 18.4.4.

## Choices

Form (iv) is `IsPIndependent` over the prime field of `K̂` for the image of `B`, which is Definition 3.2.1. Form (v) compares the degrees `Module.finrank`. Form (vi) is `IntermediateField.LinearDisjoint` for the intermediate fields `completionRange K p` and `completionPthPowers K p` of `K̂` over `K^p`. Form (vii) is `PreservesPIndep p K K̂`, the separability of Definition 3.2.2 in the form of Mac Lane's criterion.

## Proof

Form (iv) says that the monomials `B^α` are linearly independent over the subring of `p`-th powers of `K̂` (`Singularity.isPIndependent_image_iff`), which is `K̂^p`. The monomials are a basis of `K` over `K^p` (`Singularity.Monomialization.pSubring_eq_pthPowers`), and (vi) says that this basis stays linearly independent over `K̂^p` (`IntermediateField.LinearDisjoint.of_basis_left`), which is again (iv). The other forms are those of Proposition 17.6.2(a).
-/

namespace Singularity

open Module Singularity.Algebra Singularity.Algebra.MacLaneCriterion
open scoped NNReal

section LinearDisjoint

variable (K : Type*) [Field K] [Valued K ℝ≥0] (p : ℕ)

/-- The image of `K` in its completion `K̂`, as an intermediate field of `K̂` over `K^p`. -/
noncomputable def completionRange : IntermediateField (pthPowers K p) (UniformSpace.Completion K) :=
  (IsScalarTower.toAlgHom (pthPowers K p) K (UniformSpace.Completion K)).fieldRange

/-- The field `K̂^p` of the `p`-th powers of the completion, as an intermediate field of `K̂` over `K^p`. -/
noncomputable def completionPthPowers :
    IntermediateField (pthPowers K p) (UniformSpace.Completion K) :=
  (pthPowers (UniformSpace.Completion K) p).toIntermediateField fun x =>
    T3CompletionDegree.map_mem_pthPowers UniformSpace.Completion.coeRingHom x.2

variable {K p}

/-- Proposition 18.4.4, (vi) in the form of a basis: `K` and `K̂^p` are linearly disjoint over `K^p` exactly when a basis of `K` over `K^p` stays linearly independent over `K̂^p`. -/
theorem linearDisjoint_completion_iff {ι : Type*} (b : Basis ι (pthPowers K p) K) :
    (completionRange K p).LinearDisjoint (completionPthPowers K p) ↔
      LinearIndependent (pthPowers (UniformSpace.Completion K) p)
        fun i => (b i : UniformSpace.Completion K) := by
  let φ := IsScalarTower.toAlgHom (pthPowers K p) K (UniformSpace.Completion K)
  let a : Basis ι (pthPowers K p) (completionRange K p) :=
    b.map (AlgEquiv.ofInjectiveField φ).toLinearEquiv
  have ha : (completionRange K p).val ∘ a = fun i => (b i : UniformSpace.Completion K) := rfl
  constructor
  · intro H
    have h := H.linearIndependent_left a.linearIndependent
    rw [ha] at h
    exact h
  · intro h
    refine IntermediateField.LinearDisjoint.of_basis_left a ?_
    rw [ha]
    exact h

end LinearDisjoint

variable {K : Type*} [Field K] [Valued K ℝ≥0] [(Valued.v : Valuation K ℝ≥0).IsNontrivial]
  {p : ℕ} [Fact p.Prime] [CharP K p]
  {k : Type*} [Field k] [Algebra k K] [CharP k p] [PerfectField k] [NeZero p]
  {B : Finset K} (hB : IsPBasis k p B)

/-- **Proposition 18.4.4** of Volume 10 (forms of thickness). Let `K` be a field of characteristic `p` with a nontrivial rank one absolute value, let `K̂` be its completion, and let `B` be a finite `p`-basis of `K` over a perfect subfield `k`, for instance `𝔽_p`. Write `g = ∑_α c_α B^α` with `c_α ∈ k K^p = K^p`. The following are equivalent: (i) the absolute value is thick; (ii) the partial derivatives `∂_b`, `b ∈ B`, are bounded; (iii) there is `C` with `|c_α B^α| ≤ C |g|` for all `g` and `α`; (iv) `B` is `p`-independent in `K̂`; (v) `[K̂ : K̂^p] = [K : K^p]`; (vi) `K` and `K̂^p` are linearly disjoint over `K^p`; (vii) `K̂/K` is separable. -/
theorem isThick_tfae_completion [DecidableEq (UniformSpace.Completion K)] :
    List.TFAE [IsAbsolutelyThick (Valued.v : Valuation K ℝ≥0),
      ∀ b : B, ∃ C : ℝ≥0, ∀ g, Valued.v (pBasisPartial hB b g) ≤ C * Valued.v g,
      ∃ C : ℝ≥0, ∀ (g : K) (α : B → Fin p),
        Valued.v (((Module.Basis.mk hB.1 hB.2).repr g α : K) * pMonomial B α) ≤ C * Valued.v g,
      IsPIndependent (⊥ : Subfield (UniformSpace.Completion K)) p
        (B.image (algebraMap K (UniformSpace.Completion K))),
      finrank (pthPowers (UniformSpace.Completion K) p) (UniformSpace.Completion K) =
        finrank (pthPowers K p) K,
      (completionRange K p).LinearDisjoint (completionPthPowers K p),
      PreservesPIndep p K (UniformSpace.Completion K)] := by
  classical
  have hk := Monomialization.pSubring_eq_pthPowers (k := k) (K := K) (p := p)
  let bas : Basis (B → Fin p) (pthPowers K p) K :=
    Basis.mk ((linearIndependent_subring_congr hk _).1 hB.1)
      ((span_subring_eq_top_congr hk _).1 hB.2)
  have hbas : ∀ α, bas α = pMonomial B α := fun α => Basis.mk_apply _ _ α
  have hT : (pthPowers (UniformSpace.Completion K) p).toSubring =
      (frobenius (UniformSpace.Completion K) p).range := by
    ext x
    rw [Subfield.mem_toSubring, RingHom.mem_range, ← SetLike.mem_coe,
      T3CompletionDegree.coe_pthPowers_eq_range]
    rfl
  have h4 : IsPIndependent (⊥ : Subfield (UniformSpace.Completion K)) p
        (B.image (algebraMap K (UniformSpace.Completion K))) ↔
      LinearIndependent (pthPowers (UniformSpace.Completion K) p)
        fun α : B → Fin p => ((pMonomial B α : K) : UniformSpace.Completion K) :=
    (isPIndependent_image_iff B).trans (linearIndependent_subring_congr hT _).symm
  have h6 : LinearIndependent (pthPowers (UniformSpace.Completion K) p)
        (fun α : B → Fin p => ((pMonomial B α : K) : UniformSpace.Completion K)) ↔
      (completionRange K p).LinearDisjoint (completionPthPowers K p) := by
    rw [linearDisjoint_completion_iff bas]
    simp only [hbas]
  have h13 := Monomialization.isAbsolutelyThick_tfae hB (Valued.v : Valuation K ℝ≥0)
  have hM := Monomialization.isAbsolutelyThick_tfae_completion hB
  tfae_have 1 ↔ 2 := h13.out 0 1
  tfae_have 1 ↔ 3 := h13.out 0 2
  tfae_have 4 ↔ 1 := h4.trans (hM.out 2 5)
  tfae_have 5 ↔ 1 := hM.out 1 5
  tfae_have 6 ↔ 4 := h6.symm.trans h4.symm
  tfae_have 7 ↔ 1 := hM.out 3 5
  tfae_finish

end Singularity
