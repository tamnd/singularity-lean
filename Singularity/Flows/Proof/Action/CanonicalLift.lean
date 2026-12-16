/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.ActionCore
import Singularity.Flows.Proof.Action.LevelCurve

/-!
# Moving a lift to the ring of a curve setting

This file is the first part of step C3c of item F41 of the plan for Statement F (issue #1434). The
lift of the action on the canonical curve of an orthonormal flag frame lives on the closure of
`K'[η(K)]` of the tangent setting. A curve setting built on the tangent setting has this closure as
its ring, but only up to an equality of subrings, so the lift is moved along that equality. The
pivot ratio `A_{ll} / A_{aa}` of the matrix of the frame is a nonzero element of `P₀`.

## Main definitions

* `Singularity.Arc.liftCast`: a family `D_m : A' → A'` moved to `A` along `A = A'`.

## Main results

* `Singularity.Arc.IsLiftOfGaAction.liftCast`: a moved lift of an action of the additive group is
  again one.
* `Singularity.Arc.CurveSetting.eq_adjoinClosureSubring`: the ring of a curve setting built on a
  tangent setting is the closure of `K'[η(K)]` as a subring.
* `Singularity.Hull.OrthonormalFlagFrame.diag_div_diag_mem`,
  `Singularity.Hull.OrthonormalFlagFrame.diag_div_diag_ne_zero`: the ratio of two diagonal
  entries of the matrix of the frame is a nonzero element of `P₀`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity

namespace Arc

open Hull

section Cast

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {K' : Subfield P} {A A' : Subring P}

/-- The family `D_m : A' → A'` moved to `A` along the equality `A = A'`: the value at `x` is the
value of `D_m` at `x` seen in `A'`. -/
def liftCast (hAA : A = A') (D : ℕ → A' → A') : ℕ → A → A :=
  fun m x => ⟨D m ⟨x, hAA ▸ x.2⟩, hAA ▸ (D m ⟨x, hAA ▸ x.2⟩).2⟩

@[simp]
theorem coe_liftCast (hAA : A = A') (D : ℕ → A' → A') (m : ℕ) (x : A) :
    (liftCast hAA D m x : P) = D m ⟨x, hAA ▸ x.2⟩ :=
  rfl

/-- Moving a family along an equality of a subring with itself does nothing, by definition. -/
theorem liftCast_self (hAA : A = A) (D : ℕ → A → A) : liftCast hAA D = D :=
  rfl

/-- A lift of an action of the additive group moved along an equality of subrings is a lift of an
action of the additive group. -/
theorem IsLiftOfGaAction.liftCast (hAA : A = A') {D : ℕ → A' → A'}
    (h : IsLiftOfGaAction w K' A' D) : IsLiftOfGaAction w K' A (liftCast hAA D) := by
  subst hAA
  exact h

end Cast

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0}

/-- The ring of a curve setting whose ring is the closure of `K'[η(K)]` of a tangent setting is
that closure as a subring. -/
theorem CurveSetting.eq_adjoinClosureSubring (S : CurveSetting k p v) {n n' : ℕ}
    {T : TangentSetting p S.w S.η n n' S.j} (hA : (S.A : Set S.P) = T.adjoinClosure) :
    S.A = T.adjoinClosureSubring :=
  SetLike.coe_injective (hA.trans T.coe_adjoinClosureSubring.symm)

end Arc

namespace Hull.OrthonormalFlagFrame

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n n' j : ℕ}
  {T : TangentSetting p w η n n' j}

/-- The ratio of two diagonal entries of the matrix of an orthonormal flag frame lies in `P₀`. -/
theorem diag_div_diag_mem (F : OrthonormalFlagFrame T) (a b : Fin F.M) :
    F.A a a / F.A b b ∈ T.P₀ :=
  T.P₀.div_mem (F.diag_mem a) (F.diag_mem b)

/-- The ratio of two diagonal entries of the matrix of an orthonormal flag frame is nonzero. -/
theorem diag_div_diag_ne_zero (F : OrthonormalFlagFrame T) (a b : Fin F.M) :
    F.A a a / F.A b b ≠ 0 :=
  div_ne_zero (F.diag_ne_zero a) (F.diag_ne_zero b)

end Hull.OrthonormalFlagFrame

end Singularity
