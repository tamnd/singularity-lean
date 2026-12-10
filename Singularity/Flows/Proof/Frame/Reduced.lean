/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Frame.Triangular
import Singularity.Flows.Proof.Level.HullDefs

/-!
# The reduced relations of an orthonormal flag frame

This file closes item F29a of the plan for the proof of Statement F (issue #1434). It defines when an orthonormal flag frame (`Singularity.Hull.OrthonormalFlagFrame`) at a level of the descent is wound.

Let `T` be a tangent setting with base field `K'`, and `F` an orthonormal flag frame of `T` with vectors `x_a = ∑_l A_{al} η(h_l)` and degree bound `N`. A polynomial `G` in `M` variables with coefficients in the valuation ring of `K'` is an approximate relation of the frame when `|G(x)| < 1`. The reduced relations of `F` (`Singularity.Hull.OrthonormalFlagFrame.reducedRelations`) are the reductions of the approximate relations to the residue field of `K'` that have total degree at most `N`. They are the part of degree at most `N` of the reduction ideal of `x`. The frame is wound (`Singularity.Hull.OrthonormalFlagFrame.IsWound`) when this set is wound in the sense of item F27 (`Singularity.Wound.IsWound`).

The degree bound `N` of the frame is such that every approximate relation is congruent, modulo the maximal ideal, to a combination of exact relations of degree at most `N`. So the reduced relations generate the reduction ideal of `x`, and a lower unitriangular substitution stabilizes their span exactly when it stabilizes the reduction ideal. Woundness of the frame is therefore a property of the reduction ideal of `x`.

## Main definitions

* `Singularity.Hull.OrthonormalFlagFrame.evalVec F G`: the value of `G` at the vectors of the frame.
* `Singularity.Hull.OrthonormalFlagFrame.reducedRelations F`: the reduced relations of degree at most `N`.
* `Singularity.Hull.OrthonormalFlagFrame.IsWound F`: the reduced relations are wound.

## Main results

* `Singularity.Hull.OrthonormalFlagFrame.boundedTotalDegree_reducedRelations`: the reduced relations have bounded total degree.
* `Singularity.Hull.OrthonormalFlagFrame.IsWound.eq_map_C`: stabilizing curves of the reduced relations of a wound frame are constant.
-/

open MvPolynomial NNReal

universe u

namespace Singularity

namespace Hull

namespace OrthonormalFlagFrame

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n n' j : ℕ}
  {T : TangentSetting p w η n n' j}

/-- The value at the vectors `x_a = ∑_l A_{al} η(h_l)` of the frame of a polynomial with
coefficients in the valuation ring of `K'`. -/
noncomputable def evalVec (F : OrthonormalFlagFrame T)
    (G : MvPolynomial (Fin F.M) (w.comap T.K'.subtype).valuationSubring) : P :=
  eval₂ (T.K'.subtype.comp (algebraMap (w.comap T.K'.subtype).valuationSubring T.K'))
    (flagVec F.A η F.h) G

/-- **The reduced relations** of an orthonormal flag frame: the reductions to the residue field of
`K'` of the polynomials `G` with coefficients in the valuation ring of `K'` and `|G(x)| < 1`, of
total degree at most the degree bound `N` of the frame. -/
def reducedRelations (F : OrthonormalFlagFrame T) :
    Set (MvPolynomial (Fin F.M) (LargeField.ResidueField (w.comap T.K'.subtype))) :=
  {Gb | Gb.totalDegree ≤ F.N ∧ ∃ G : MvPolynomial (Fin F.M) (w.comap T.K'.subtype).valuationSubring,
    w (F.evalVec G) < 1 ∧ MvPolynomial.map (IsLocalRing.residue _) G = Gb}

/-- **Wound frames.** An orthonormal flag frame is wound when its reduced relations are wound over
the residue field of `K'`. -/
def IsWound (F : OrthonormalFlagFrame T) : Prop :=
  Wound.IsWound F.reducedRelations

theorem mem_reducedRelations {F : OrthonormalFlagFrame T}
    {Gb : MvPolynomial (Fin F.M) (LargeField.ResidueField (w.comap T.K'.subtype))} :
    Gb ∈ F.reducedRelations ↔ Gb.totalDegree ≤ F.N ∧
      ∃ G : MvPolynomial (Fin F.M) (w.comap T.K'.subtype).valuationSubring,
        w (F.evalVec G) < 1 ∧ MvPolynomial.map (IsLocalRing.residue _) G = Gb :=
  Iff.rfl

/-- `0` is a reduced relation. -/
theorem zero_mem_reducedRelations (F : OrthonormalFlagFrame T) : 0 ∈ F.reducedRelations :=
  ⟨by simp, 0, by simp [evalVec], by simp⟩

/-- The reduced relations have total degree at most the degree bound of the frame. -/
theorem boundedTotalDegree_reducedRelations (F : OrthonormalFlagFrame T) :
    Wound.BoundedTotalDegree F.reducedRelations :=
  ⟨F.N, fun _ hG => hG.1⟩

/-- Stabilizing curves of the reduced relations of a wound frame are constant. -/
theorem IsWound.eq_map_C {F : OrthonormalFlagFrame T} (hF : F.IsWound)
    {L : Type*} [Field L] [Algebra (LargeField.ResidueField (w.comap T.K'.subtype)) L]
    [Algebra.IsSeparable (LargeField.ResidueField (w.comap T.K'.subtype)) L]
    {γ : Matrix (Fin F.M) (Fin F.M) (Polynomial L)} (hγ : Wound.IsLowerUnitriangular γ)
    (hs : Wound.Stabilizes
      (Polynomial.C.comp (algebraMap (LargeField.ResidueField (w.comap T.K'.subtype)) L))
      F.reducedRelations γ) :
    γ = (γ.map Polynomial.constantCoeff).map Polynomial.C :=
  (Wound.IsWound.isWoundOver hF L).eq_map_C_of_fg
    F.boundedTotalDegree_reducedRelations.span_fg hγ hs

end OrthonormalFlagFrame

end Hull

end Singularity
