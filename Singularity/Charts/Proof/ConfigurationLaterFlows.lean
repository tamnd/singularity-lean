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
* `Charts.FormalFlow.laterFlow`: the flow of `φ(L)(u)` built from a flow of `L` and `φ`.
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

namespace FormalFlow

variable {L : IntermediateField k (HahnSeries ℝ κ)} (F : FormalFlow L)
  (φ : L →ₐ[k] HahnSeries ℝ κ)

/-- A law constant in `k` keeps its absolute value at most `1` under `φ`. -/
theorem absVal_equivFieldRange_lawConst_le_one {x : k} (hx : F.lawConst = algebraMap k L x) :
    absVal ((φ.equivFieldRange F.lawConst : φ.fieldRange) : Ω) ≤ 1 := by
  have h : ((φ.equivFieldRange F.lawConst : φ.fieldRange) : Ω) = ((F.lawConst : L) : Ω) := by
    rw [AlgHom.equivFieldRange_apply_coe, hx, AlgHom.commutes,
      IntermediateField.coe_algebraMap_apply]
  exact (congrArg absVal h).trans_le F.absVal_lawConst_le_one

/-- The formal flow of `L' = φ(L)(u)` that moves `φ(f)` as `F` moves `f` and fixes `u`. -/
noncomputable irreducible_def laterFlow
    (hc : absVal ((φ.equivFieldRange F.lawConst : φ.fieldRange) : Ω) ≤ 1) {u : Ω}
    (hind : AlgebraicIndependent φ.fieldRange ![u]) {L' : IntermediateField k Ω}
    (hL : adjoinTuple φ.fieldRange ![u] = L') : FormalFlow L' :=
  ((F.transportOf φ.equivFieldRange hc).extendTuple hind).cast hL

variable (hc : absVal ((φ.equivFieldRange F.lawConst : φ.fieldRange) : HahnSeries ℝ κ) ≤ 1)
  {u : HahnSeries ℝ κ} (hind : AlgebraicIndependent φ.fieldRange ![u])
  {L' : IntermediateField k (HahnSeries ℝ κ)} (hL : adjoinTuple φ.fieldRange ![u] = L')

/-- `laterFlow` has the cap of `F`. -/
theorem cap_laterFlow : (F.laterFlow φ hc hind hL).cap = F.cap := by
  rw [laterFlow_def, cap_cast,
    ((F.transportOf φ.equivFieldRange hc).extendsTo_extendTuple hind).cap_eq,
    (F.isPushforward_transportOf φ.equivFieldRange hc).cap_eq]

/-- `laterFlow` moves `φ(f)` as `F` moves `f`. -/
theorem seriesCoeff_laterFlow (f : L) (e : ℕ) :
    seriesCoeff L' (F.laterFlow φ hc hind hL).toAlgHom e (φ f) =
      φ (PowerSeries.coeff e (F.toAlgHom f)) := by
  have hQ (g : L) : ((φ.equivFieldRange.toAlgHom g : φ.fieldRange) : Ω) = φ g :=
    (congrArg Subtype.val (AlgEquiv.toAlgHom_apply (e := φ.equivFieldRange) g)).trans
      (φ.equivFieldRange_apply_coe g)
  calc seriesCoeff L' (F.laterFlow φ hc hind hL).toAlgHom e (φ f)
      = seriesCoeff φ.fieldRange (F.transportOf φ.equivFieldRange hc).toAlgHom e
          ((φ.equivFieldRange.toAlgHom f : φ.fieldRange) : Ω) := by
        rw [hQ, laterFlow_def, seriesCoeff_cast,
          (F.transportOf φ.equivFieldRange hc).seriesCoeff_extendTuple hind
            (AlgHom.mem_fieldRange.2 ⟨f, rfl⟩ : φ f ∈ φ.fieldRange) e]
    _ = φ (PowerSeries.coeff e (F.toAlgHom f)) :=
        ((F.isPushforward_transportOf φ.equivFieldRange hc).seriesCoeff_eq f e).trans (hQ _)

/-- `laterFlow` fixes `u`. -/
theorem laterFlow_fix :
    (F.laterFlow φ hc hind hL).toAlgHom (ofAmbient L' u) = PowerSeries.C (ofAmbient L' u) := by
  have hu := (F.transportOf φ.equivFieldRange hc).extendTuple_fix hind 0
  rw [Matrix.cons_val_zero] at hu
  rw [laterFlow_def]
  exact cast_fix hL _ hu

/-- `laterFlow` keeps a law constant in `k`. -/
theorem exists_lawConst_laterFlow {x : k} (hx : F.lawConst = algebraMap k L x) :
    ∃ y : k, (F.laterFlow φ hc hind hL).lawConst = algebraMap k L' y := by
  rw [laterFlow_def]
  exact exists_lawConst_cast hL _ ⟨x, lawConst_extendTuple_eq _ hind
    (lawConst_transportOf_eq F φ.equivFieldRange hc hx)⟩

end FormalFlow

namespace Configuration

section Push

variable {X : Configuration k κ} {p : ℕ} {FF : Fin X.q → Bridge.IsometricFamily X.field X.a}
  {nA : ℕ} {ℓA : Fin nA → Letter.HenselianPointAction X.field 1}
  {R : Tower.TowerData p X.field X.a FF ℓA} {V : Descent.PushView R}

/-- On a push, the later field `Q(K₀)(Q(T), u)` is `Q(K)(u)`. -/
theorem adjoinTuple_QK_u_eq (hV : V.IsPush) :
    adjoinTuple V.QK.fieldRange ![V.u] = X.pushField V.Q := by
  have hC : V.IsPushCoreView :=
    ⟨hV.r_pos, hV.r_lt_one, hV.push, hV.log_r, hV.gauss, hV.Q_u, hV.Q_top, hV.corank_lt⟩
  rw [pushField_eq V hC, hC.fieldRange_Q, ← Descent.PushView.field]

/-- On a push, `u` is algebraically independent over `Q(K)`. -/
theorem algebraicIndependent_QK_u (hV : V.IsPush) :
    AlgebraicIndependent V.QK.fieldRange ![V.u] := by
  have hC : V.IsPushCoreView :=
    ⟨hV.r_pos, hV.r_lt_one, hV.push, hV.log_r, hV.gauss, hV.Q_u, hV.Q_top, hV.corank_lt⟩
  rw [← Descent.PushView.field]
  exact hC.isGaussTuple_u.algebraicIndependent fun _ => hC.r_pos

/-- `laterFlow` moves `Q(f)` as `F` moves `f`, read through `pushFun Q`. -/
theorem seriesCoeff_laterFlow_pushFun (F : FormalFlow X.field)
    (hc : absVal ((V.QK.equivFieldRange F.lawConst : V.QK.fieldRange) : Ω) ≤ 1)
    (hind : AlgebraicIndependent V.QK.fieldRange ![V.u])
    (hL : adjoinTuple V.QK.fieldRange ![V.u] = X.pushField V.Q) (f : X.field) (e : ℕ) :
    seriesCoeff (X.pushField V.Q) (F.laterFlow V.QK hc hind hL).toAlgHom e (pushFun V.Q f) =
      pushFun V.Q (seriesCoeff X.field F.toAlgHom e f) := by
  rw [← QK_eq_pushFun V f, F.seriesCoeff_laterFlow V.QK hc hind hL f e, F.seriesCoeff_coe e f]
  exact QK_eq_pushFun V _

end Push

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
  have hL := adjoinTuple_QK_u_eq hV
  have hind := algebraicIndependent_QK_u hV
  choose x hx using hL0
  have hc (l : Fin X.m) := (X.α l).absVal_equivFieldRange_lawConst_le_one V.QK (hx l)
  exact ⟨fun l => (X.α l).laterFlow V.QK (hc l) hind hL, fun l =>
    ⟨(X.α l).cap_laterFlow V.QK (hc l) hind hL,
      fun f hf e => seriesCoeff_laterFlow_pushFun (X.α l) (hc l) hind hL ⟨f, hf⟩ e,
      (X.α l).laterFlow_fix V.QK (hc l) hind hL,
      (X.α l).exists_lawConst_laterFlow V.QK (hc l) hind hL (hx l)⟩⟩

end Configuration

end Singularity.Charts
