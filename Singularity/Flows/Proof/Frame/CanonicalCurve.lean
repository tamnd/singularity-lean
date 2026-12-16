/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Frame.Reduced
import Singularity.Flows.Proof.Wound.CanonicalDescent

/-!
# The canonical curve of an orthonormal flag frame

This file is the frame part of step C1-11 of the canonical subgroup C1 of item F41 (S9) of the plan
for the proof of Statement F (issue #1434). Let `F` be an orthonormal flag frame of a tangent
setting whose base field `P` has characteristic `p`, and suppose `F` is not wound. Its reduced
relations have bounded total degree, so they have a canonical curve over the residue field of `K'`
(`Singularity.Wound.canonicalCurve`), with a pivot `(a₀, l₀)` below the diagonal. The canonical
scale of `F` is the pivot ratio `A_{l₀ l₀} / A_{a₀ a₀}` of the triangular matrix of the frame, the
factor by which the twist of the canonical curve rescales the variable.

## Main definitions

* `Singularity.Hull.OrthonormalFlagFrame.canonicalCurve F hF`: the canonical curve of the reduced
  relations of a frame that is not wound.
* `Singularity.Hull.OrthonormalFlagFrame.canonicalPivot F hF`: its pivot.
* `Singularity.Hull.OrthonormalFlagFrame.canonicalScale F hF`: the pivot ratio
  `A_{l₀ l₀} / A_{a₀ a₀}`.

## Main results

* `Singularity.Hull.OrthonormalFlagFrame.charP_residueField`: the residue field of `K'` has
  characteristic `p`.
* `Singularity.Hull.OrthonormalFlagFrame.isCanonicalCurve_canonicalCurve`: with an absolute
  `p`-basis `u` of the residue field, the canonical curve is canonical at its pivot for the maps
  sending `u` to an absolute `p`-basis.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial NNReal

universe u

namespace Singularity

namespace Hull

namespace OrthonormalFlagFrame

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n n' j : ℕ}
  {T : TangentSetting p w η n n' j} [Fact p.Prime]

/-- The residue field of `K'` has characteristic `p`. -/
instance charP_residueField : CharP (LargeField.ResidueField (w.comap T.K'.subtype)) p := by
  have : CharP P p := by
    cases ‹ExpChar P p› with
    | zero => exact absurd Fact.out Nat.not_prime_one
    | prime _ => assumption
  refine (CharP.charP_iff_prime_eq_zero Fact.out).2 ?_
  rw [← map_natCast (IsLocalRing.residue (w.comap T.K'.subtype).valuationSubring)]
  convert map_zero (IsLocalRing.residue (w.comap T.K'.subtype).valuationSubring)
  apply Subtype.ext
  apply Subtype.ext
  simp

/-- **The canonical curve** of an orthonormal flag frame that is not wound: the canonical curve
of its reduced relations over the residue field of `K'`. -/
noncomputable def canonicalCurve (F : OrthonormalFlagFrame T) (hF : ¬ F.IsWound) :
    Matrix (Fin F.M) (Fin F.M) (LargeField.ResidueField (w.comap T.K'.subtype))[X] :=
  Wound.canonicalCurve p F.boundedTotalDegree_reducedRelations hF

/-- **The pivot of the canonical curve** of an orthonormal flag frame that is not wound. -/
noncomputable def canonicalPivot (F : OrthonormalFlagFrame T) (hF : ¬ F.IsWound) :
    Fin F.M × Fin F.M :=
  Wound.canonicalPivot p F.boundedTotalDegree_reducedRelations hF

/-- **The canonical scale** of an orthonormal flag frame that is not wound: the pivot ratio
`A_{l₀ l₀} / A_{a₀ a₀}` of its triangular matrix at the pivot `(a₀, l₀)` of the canonical curve. -/
noncomputable def canonicalScale (F : OrthonormalFlagFrame T) (hF : ¬ F.IsWound) : P :=
  F.A (F.canonicalPivot hF).2 (F.canonicalPivot hF).2 /
    F.A (F.canonicalPivot hF).1 (F.canonicalPivot hF).1

/-- With an absolute `p`-basis `u` of the residue field of `K'`, the canonical curve of a frame
that is not wound is canonical at its pivot for the maps sending `u` to an absolute `p`-basis. -/
theorem isCanonicalCurve_canonicalCurve (F : OrthonormalFlagFrame T) (hF : ¬ F.IsWound)
    {ι : Type*} [Fintype ι] {u : ι → LargeField.ResidueField (w.comap T.K'.subtype)}
    (hu : IsAbsolutePBasis p u) :
    Wound.IsCanonicalCurve (fun E _ φ => ∃ _ : ExpChar E p, IsAbsolutePBasis p (φ ∘ u))
      F.reducedRelations (F.canonicalCurve hF) (F.canonicalPivot hF).1
      (F.canonicalPivot hF).2 :=
  Wound.isCanonicalCurve_canonicalCurve_of_isAbsolutePBasis p hu _ hF

end OrthonormalFlagFrame

end Hull

end Singularity
