/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.AxisData
import Singularity.Charts.Proof.AxisTranslation
import Singularity.Charts.Proof.PushGround

/-!
# The later formal flows of a push

On a push of a configuration `X` whose law constants lie in `k`, each formal flow `α_l` of `K`
gives a formal flow `α'_l` of the later field `Q(K(u))`. It moves to `Q(K)` along `Q`
(`Charts.FormalFlow.transportOf`), whose law constant stays in `k` because `Q` is a `k`-algebra
map, and then to `Q(K)(u)` by fixing `u`, which is transcendental over `Q(K)`.

## Main statements

* `Charts.FormalFlow.lawConst_transportOf_eq`: transport keeps a law constant in `k`.
* `Charts.Configuration.exists_laterFlows_of_lawConst`: the later formal flows of a push.
-/

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- Transport along a `k`-isomorphism keeps a law constant in `k`. -/
theorem FormalFlow.lawConst_transportOf_eq {L L' : IntermediateField k Ω} (F : FormalFlow L)
    (Q : L ≃ₐ[k] L') (hc : absVal ((Q F.lawConst : L') : Ω) ≤ 1) {x : k}
    (hx : F.lawConst = algebraMap k L x) :
    (F.transportOf Q hc).lawConst = algebraMap k L' x :=
  (congrArg Q hx).trans (Q.commutes x)

namespace Configuration

/-- **The later formal flows.** On a push of a configuration whose law constants lie in `k`, each
`α'_l` has the cap of `α_l`, moves `Q(f)` as `α_l` moves `f`, fixes `u`, and has a law constant in
`k`. -/
theorem exists_laterFlows_of_lawConst {X : Configuration k κ} {p : ℕ}
    {FF : Fin X.q → Bridge.IsometricFamily X.field X.a} {nA : ℕ}
    {ℓA : Fin nA → Letter.HenselianPointAction X.field 1}
    {R : Tower.TowerData p X.field X.a FF ℓA} {V : Descent.PushView R} (hV : V.IsPush)
    (hL0 : ∀ l, ∃ x : k, (X.α l).lawConst = algebraMap k _ x) :
    ∃ α' : Fin X.m → FormalFlow (X.pushField V.Q), ∀ l, (α' l).cap = (X.α l).cap ∧
      (∀ f ∈ X.field, ∀ e, seriesCoeff (X.pushField V.Q) (α' l).toAlgHom e (pushFun V.Q f) =
        pushFun V.Q (seriesCoeff X.field (X.α l).toAlgHom e f)) ∧
      (α' l).toAlgHom (ofAmbient _ V.u) = PowerSeries.C (ofAmbient _ V.u) ∧
      ∃ x : k, (α' l).lawConst = algebraMap k _ x := by
  have hC : V.IsPushCoreView :=
    ⟨hV.r_pos, hV.r_lt_one, hV.push, hV.log_r, hV.gauss, hV.Q_u, hV.Q_top, hV.corank_lt⟩
  have hL : adjoinTuple V.QK.fieldRange ![V.u] = X.pushField V.Q :=
    ((pushField_eq V hC).trans hC.fieldRange_Q).symm
  have hind : AlgebraicIndependent V.QK.fieldRange ![V.u] :=
    hC.isGaussTuple_u.algebraicIndependent fun _ => hC.r_pos
  have hce (l : Fin X.m) :
      absVal ((V.QK.equivFieldRange (X.α l).lawConst : V.QK.fieldRange) : Ω) ≤ 1 := by
    obtain ⟨x, hx⟩ := hL0 l
    have h1 : ((V.QK.equivFieldRange (X.α l).lawConst : V.QK.fieldRange) : Ω) =
        algebraMap k Ω x :=
      congrArg Subtype.val ((congrArg V.QK.equivFieldRange hx).trans
        (V.QK.equivFieldRange.commutes x))
    exact (congrArg absVal (h1.trans (congrArg Subtype.val hx).symm)).trans_le
      (X.α l).absVal_lawConst_le_one
  refine ⟨fun l => (((X.α l).transportOf V.QK.equivFieldRange (hce l)).extendTuple hind).cast hL,
    fun l => ?_⟩
  beta_reduce
  refine ⟨(FormalFlow.cap_cast hL _).trans rfl, fun f hf e => ?_, ?_, ?_⟩
  · have h1 : pushFun V.Q f = ((V.QK.equivFieldRange ⟨f, hf⟩ : V.QK.fieldRange) : Ω) :=
      (QK_eq_pushFun V ⟨f, hf⟩).symm.trans (AlgHom.equivFieldRange_apply_coe V.QK _).symm
    have h2 : pushFun V.Q (seriesCoeff X.field (X.α l).toAlgHom e f) =
        ((V.QK.equivFieldRange (PowerSeries.coeff e ((X.α l).toAlgHom ⟨f, hf⟩)) :
          V.QK.fieldRange) : Ω) :=
      (congrArg (pushFun V.Q) ((X.α l).seriesCoeff_coe e ⟨f, hf⟩)).trans
        ((QK_eq_pushFun V _).symm.trans (AlgHom.equivFieldRange_apply_coe V.QK _).symm)
    rw [h1, h2, FormalFlow.seriesCoeff_cast, FormalFlow.seriesCoeff_extendTuple
      ((X.α l).transportOf V.QK.equivFieldRange (hce l)) hind (V.QK.equivFieldRange ⟨f, hf⟩).2 e]
    exact ((X.α l).isPushforward_transportOf V.QK.equivFieldRange (hce l)).seriesCoeff_eq ⟨f, hf⟩ e
  · have hu := FormalFlow.extendTuple_fix
      ((X.α l).transportOf V.QK.equivFieldRange (hce l)) hind 0
    rw [Matrix.cons_val_zero] at hu
    exact FormalFlow.cast_fix hL _ hu
  · refine FormalFlow.exists_lawConst_cast hL _ ?_
    exact (hL0 l).imp fun _ hx => FormalFlow.lawConst_extendTuple_eq _ hind
      (FormalFlow.lawConst_transportOf_eq (X.α l) V.QK.equivFieldRange (hce l) hx)

end Configuration

end Singularity.Charts
