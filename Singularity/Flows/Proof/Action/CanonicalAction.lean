/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.CanonicalLift
import Singularity.Flows.Proof.Action.FrameAction
import Singularity.Flows.Proof.Frame.CanonicalCurve

/-!
# The lift of the action on the canonical curve

This file is the second part of step C3c of item F41 of the plan for Statement F (issue #1434).
Let `F` be an orthonormal flag frame of a tangent setting `T` that is not wound. Its canonical curve
(`Singularity.Hull.OrthonormalFlagFrame.canonicalCurve`) is a lower unitriangular additive curve
other than `1` that stabilizes the reduced relations of `F`, so it lifts to an action of the
additive group on the closure `A` of `K'[η(K)]`
(`Singularity.Hull.OrthonormalFlagFrame.liftOfAdditiveCurve`). This lift and the canonical scale
of `F` are the intended witnesses of the action core at frame settings.

On a curve setting `S` built on `T`, whose ring equals the closure of `K'[η(K)]` only up to an
equality of subrings, the lift is moved along that equality (`Singularity.Arc.liftCast`). For the
curve setting of a level the two rings agree by definition, and the moved lift is the lift itself
by `rfl`.

## Main definitions

* `Singularity.Hull.TangentSetting.canonicalLift T F hF`: the lift of the action on the canonical
  curve of `F`.
* `Singularity.Arc.canonicalLift S T hA F hF`: the canonical lift moved to the ring of a curve
  setting `S` built on `T`.

## Main results

* `Singularity.Hull.TangentSetting.isLiftOfGaAction_canonicalLift`: the canonical lift is a lift of
  an action of the additive group.
* `Singularity.Hull.TangentSetting.canonicalLift_flagVec`: the residue formula
  `D_m(x_a) ≡ ∑_l γ_{al,m} x_l` for the canonical curve `γ`.
* `Singularity.Arc.isLiftOfGaAction_canonicalLift`: the moved lift is a lift of an action of the
  additive group on the ring of `S`.
* `Singularity.Arc.canonicalLift_ofLevel`: on the curve setting of a level the moved lift is the
  canonical lift, by `rfl`.
* `Singularity.Hull.OrthonormalFlagFrame.canonicalScale_mem`,
  `Singularity.Hull.OrthonormalFlagFrame.canonicalScale_ne_zero`: the canonical scale is a
  nonzero element of `P₀`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity

namespace Hull

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] [Fact p.Prime] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n n' j : ℕ}

namespace TangentSetting

/-- **The canonical lift** of an orthonormal flag frame `F` that is not wound: the lift to the
closure of `K'[η(K)]` of the action of the additive group on the canonical curve of `F`. -/
noncomputable def canonicalLift (T : TangentSetting p w η n n' j) (F : OrthonormalFlagFrame T)
    (hF : ¬ F.IsWound) : ℕ → T.adjoinClosureSubring → T.adjoinClosureSubring :=
  F.liftOfAdditiveCurve (F.canonicalCurve hF)

/-- The canonical lift of a frame that is not wound is a lift of an action of the additive group. -/
theorem isLiftOfGaAction_canonicalLift (T : TangentSetting p w η n n' j)
    (F : OrthonormalFlagFrame T) (hF : ¬ F.IsWound) :
    Arc.IsLiftOfGaAction w T.K' T.adjoinClosureSubring (T.canonicalLift F hF) :=
  have h := Wound.isCanonicalCurve_canonicalCurve p F.boundedTotalDegree_reducedRelations hF
  OrthonormalFlagFrame.isLiftOfGaAction_liftOfAdditiveCurve h.lowerUnitriangular h.stabilizes
    h.additive h.ne_one

/-- **The residue formula** for the canonical lift: for `m > 0`, `D_m(x_a)` is congruent to
`∑_l c_l x_l` whenever the residues of the `c_l` are the coefficients of `t ^ m` of row `a` of the
canonical curve. -/
theorem canonicalLift_flagVec (T : TangentSetting p w η n n' j) (F : OrthonormalFlagFrame T)
    (hF : ¬ F.IsWound) {m : ℕ} (hm : 0 < m) (a : Fin F.M)
    (c : Fin F.M → (w.comap T.K'.subtype).valuationSubring)
    (hc : ∀ l, IsLocalRing.residue _ (c l) = (F.canonicalCurve hF a l).coeff m) :
    w ((T.canonicalLift F hF m ⟨flagVec F.A η F.h a, T.flagVec_mem_adjoinClosureSubring F a⟩ :
      P) - ∑ l, ((c l : T.K') : P) * flagVec F.A η F.h l) < 1 :=
  OrthonormalFlagFrame.liftOfAdditiveCurve_flagVec
    (Wound.isCanonicalCurve_canonicalCurve p F.boundedTotalDegree_reducedRelations hF).stabilizes
    hm a c hc

end TangentSetting

namespace OrthonormalFlagFrame

variable {T : TangentSetting p w η n n' j}

/-- The canonical scale of a frame that is not wound lies in `P₀`. -/
theorem canonicalScale_mem (F : OrthonormalFlagFrame T) (hF : ¬ F.IsWound) :
    F.canonicalScale hF ∈ T.P₀ :=
  T.P₀.div_mem (F.diag_mem _) (F.diag_mem _)

/-- The canonical scale of a frame that is not wound is nonzero. -/
theorem canonicalScale_ne_zero (F : OrthonormalFlagFrame T) (hF : ¬ F.IsWound) :
    F.canonicalScale hF ≠ 0 :=
  div_ne_zero (F.diag_ne_zero _) (F.diag_ne_zero _)

end OrthonormalFlagFrame

end Hull

namespace Arc

open Polydisc Hull Model

section Curve

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0}

/-- **The canonical lift on a curve setting.** For a curve setting `S` whose ring is the closure
of `K'[η(K)]` of a tangent setting `T`, the canonical lift of a frame `F` of `T` that is not
wound, moved to the ring of `S`. -/
noncomputable def canonicalLift (S : CurveSetting k p v) {n n' : ℕ}
    (T : TangentSetting p S.w S.η n n' S.j) (hA : (S.A : Set S.P) = T.adjoinClosure)
    (F : OrthonormalFlagFrame T) (hF : ¬ F.IsWound) : ℕ → S.A → S.A :=
  liftCast (S.eq_adjoinClosureSubring hA) (T.canonicalLift F hF)

/-- The canonical lift on a curve setting with the field `K'` of `T` is a lift of an action of the
additive group on the ring of the curve setting. -/
theorem isLiftOfGaAction_canonicalLift (S : CurveSetting k p v) {n n' : ℕ}
    (T : TangentSetting p S.w S.η n n' S.j) (hK' : T.K' = S.K')
    (hA : (S.A : Set S.P) = T.adjoinClosure) (F : OrthonormalFlagFrame T) (hF : ¬ F.IsWound) :
    IsLiftOfGaAction S.w S.K' S.A (canonicalLift S T hA F hF) := by
  rw [← hK']
  exact (T.isLiftOfGaAction_canonicalLift F hF).liftCast _

end Curve

section Level

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [Fact p.Prime] [ExpChar P p] {v : Valuation K ℝ≥0} {w : Valuation P ℝ≥0} {η : K →ₐ[k] P}
  {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind}

/-- On the curve setting of a level, whose ring is the closure of `K'[η(K)]` by definition, the
canonical lift on the curve setting is the canonical lift of the tangent setting, by `rfl`. -/
theorem canonicalLift_ofLevel [PerfectField k] (hη : ∀ g, w (η g) = v g)
    (Y : LevelData p w η t j hj κ) (F₀ : OrthonormalFlagFrame Y.T.toTangentSetting)
    (happrox : ∀ (h : K) (e : ℕ) (Z : P), Z ∈ Y.T.KK → ∀ s : ℝ≥0, w (η h - Z ^ p ^ e) < s →
      ∃ a : K, w (η (h - a ^ p ^ e)) < s)
    (hgauss : HasGaussPoints (k := k) w (Y.T.KK : Set P))
    (hext : ExtendsIsometries k w Y.T.KK)
    (hconst : ∀ g : K, g ≠ 0 → ∃ e : ℕ, ∃ c ∈ Y.T.K', w (η g ^ p ^ e - c) < w (η g) ^ p ^ e)
    (D : ℕ → Y.T.adjoinClosureSubring → Y.T.adjoinClosureSubring)
    (hga : IsLiftOfGaAction w Y.T.K' Y.T.adjoinClosureSubring D)
    (F : OrthonormalFlagFrame Y.T.toTangentSetting) (hF : ¬ F.IsWound) :
    canonicalLift (CurveSetting.ofLevel hη Y F₀ happrox hgauss hext hconst D hga)
      Y.T.toTangentSetting rfl F hF = Y.T.toTangentSetting.canonicalLift F hF :=
  rfl

end Level

end Arc

end Singularity
