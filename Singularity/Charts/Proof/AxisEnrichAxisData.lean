/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.AxisEnrichConfig

/-!
# Axis data of the enriched configuration

Item SC14 of the proof of Statement C (Volume 10, Section 21.3). Let `X⁺` be the configuration of
an enrichment of `X` by the new variables `b` (`Charts.Enrichment.toConfiguration`). The axis block
gives axis data of `X⁺` over the base field `K` with the formal flows `α_l` of `X`.

## The proof

The variable of `α_l` is `b_l = T_{j + l}`, its flow is the `l`-th flow `g_{q + l}` of the axis
block and the parameter is `a_0`. Each datum is a definition over the indices of `X⁺`, and each
clause is stated in terms of these definitions.

* `α_l` extends to the `l`-th formal flow of `X⁺`, which is the cast of its extension to `K(b)`.
* The axis clause is the axis clause of the enrichment, read through `T_{j + l} = b_l` and
  `g_{q + l} = g^{ax}_l`.
* `|b_l|` is the radius of `α_l` by the Gauss clause, and the formal flows of `X⁺` fix `b`.

## Main results

* `Charts.Enrichment.axisData`: the axis data of `X⁺`.
-/

universe u

namespace Singularity.Charts

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

namespace Enrichment

variable {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {X : Configuration k κ}
  {n : ℕ} (E : Enrichment G X) (hind : AlgebraicIndependent X.field E.b)

/-- The formal flows `α_l` of `X` over `K`, indexed by the formal flows of `X⁺`. -/
def baseFlow : Fin (E.toConfiguration hind).m → FormalFlow X.field := X.α

/-- The index `j + l` of the variable `b_l` among the variables of `X⁺`. -/
def axisVar : Fin (E.toConfiguration hind).m → Fin (E.toConfiguration hind).j :=
  fun l => Fin.natAdd X.j l

/-- The index `q + l` of the `l`-th flow of the axis block among the flows of `X⁺`. -/
def axisFam : Fin (E.toConfiguration hind).m → Fin (E.toConfiguration hind).q :=
  fun l => Fin.natAdd X.q (Fin.castAdd X.m l)

/-- The index `0` of the parameter `a_0` of `X⁺`. -/
def axisPar (hX : X.IsConfiguration G n) : Fin (E.toConfiguration hind).N := ⟨0, hX.N_pos⟩

/-- The sets `R_l` of the axis block, indexed by the formal flows of `X⁺`. -/
def axisSet : Fin (E.toConfiguration hind).m → Subalgebra k (HahnSeries ℝ κ) := E.R

/-- The affine models `A_l` of the axis block, indexed by the formal flows of `X⁺`. -/
def axisModel : Fin (E.toConfiguration hind).m → Subalgebra k (HahnSeries ℝ κ) := E.A

/-- The variable `T_{j + l}` of `X⁺` is `b_l`. -/
theorem T_toConfiguration_natAdd (l : Fin (E.toConfiguration hind).m) :
    (E.toConfiguration hind).T (Fin.natAdd X.j l) = E.b l :=
  Fin.append_right X.T E.b l

/-- The variable of `X⁺` at the index `axisVar l` is `b_l`: the index is `j + l` by definition. -/
theorem T_toConfiguration_axisVar (l : Fin (E.toConfiguration hind).m) :
    (E.toConfiguration hind).T (E.axisVar hind l) = E.b l :=
  (congrArg (E.toConfiguration hind).T (show E.axisVar hind l = Fin.natAdd X.j l from rfl)).trans
    (T_toConfiguration_natAdd E hind l)

/-- The flow `g_{q + l}` of `X⁺` is the `l`-th flow of the axis block. -/
theorem g_toConfiguration_natAdd_castAdd (l : Fin (E.toConfiguration hind).m) :
    (E.toConfiguration hind).g (Fin.natAdd X.q (Fin.castAdd X.m l)) = E.gAx l :=
  (Fin.append_right E.gOld (Fin.append E.gAx E.gTor) (Fin.castAdd X.m l)).trans
    (Fin.append_left E.gAx E.gTor l)

/-- The field `K` lies in the field `K(b)` of `X⁺`. -/
theorem le_field_toConfiguration : X.field ≤ (E.toConfiguration hind).field := by
  rw [field_toConfiguration]
  exact le_adjoinTuple X.field E.b

/-- `α_l` extends to the `l`-th formal flow of `X⁺`. -/
theorem extendsTo_baseFlow (l : Fin (E.toConfiguration hind).m) :
    (E.baseFlow hind l).ExtendsTo ((E.toConfiguration hind).α l) :=
  Configuration.extendsTo_of_eq_cast (field_toConfiguration E hind).symm
    (α_toConfiguration_eq_cast E hind l) ((X.α l).extendsTo_extendTuple hind)

/-- Distinct formal flows of `X⁺` have distinct variables. -/
theorem axisVar_injective : Function.Injective (E.axisVar hind) :=
  Fin.natAdd_injective X.m X.j

/-- `A_l` is an affine model of `K`. -/
theorem isAffineModelIn_axisModel (l : Fin (E.toConfiguration hind).m) :
    IsAffineModelIn X.field (E.axisModel hind l) :=
  E.model l

/-- `A_l` lies in `R_l`. -/
theorem axisModel_le_axisSet (l : Fin (E.toConfiguration hind).m) :
    E.axisModel hind l ≤ E.axisSet hind l :=
  E.model_le l

/-- The `l`-th flow of the axis block is an axis family for `α_l` at `b_l a_0` on `R_l`. -/
theorem axis_toConfiguration (hX : X.IsConfiguration G n) (l : Fin (E.toConfiguration hind).m) :
    IsAxisFamily X.field (E.baseFlow hind l).toAlgHom (E.axisSet hind l)
      ((E.toConfiguration hind).T (E.axisVar hind l)) (E.toConfiguration hind).a (E.axisPar hind hX)
      ((E.toConfiguration hind).g (E.axisFam hind l)) := by
  have h := E.ax_axis l hX.N_pos
  rw [← T_toConfiguration_natAdd E hind l, ← g_toConfiguration_natAdd_castAdd E hind l] at h
  exact h

/-- The variable `b_l` of `α_l` in `X⁺` has norm the radius of `α_l`. -/
theorem var_norm_toConfiguration (hX : X.IsConfiguration G n)
    (l : Fin (E.toConfiguration hind).m) :
    absVal ((E.toConfiguration hind).T (E.axisVar hind l)) =
      ((E.toConfiguration hind).α l).radius :=
  (congrArg absVal (T_toConfiguration_natAdd E hind l)).trans
    ((E.gaussK.absVal_eq l).trans (radius_toConfiguration E hind hX l).symm)

/-- The formal flow `α_l` of `X⁺` fixes its variable `b_l`. -/
theorem var_fix_toConfiguration (l : Fin (E.toConfiguration hind).m) :
    ((E.toConfiguration hind).α l).toAlgHom (ofAmbient (E.toConfiguration hind).field
        ((E.toConfiguration hind).T (E.axisVar hind l))) =
      PowerSeries.C (ofAmbient (E.toConfiguration hind).field
        ((E.toConfiguration hind).T (E.axisVar hind l))) := by
  rw [E.T_toConfiguration_axisVar hind l]
  exact E.toConfiguration_fix hind l l

/-- **The axis data of `X⁺`**, over the base field `K` with the formal flows `α_l`: the variable
of `α_l` is `b_l`, its flow is the `l`-th flow of the axis block, and the parameter is `a_0`. -/
def axisData (hX : X.IsConfiguration G n) : (E.toConfiguration hind).AxisData where
  L := X.field
  le := E.le_field_toConfiguration hind
  β := E.baseFlow hind
  extendsTo := E.extendsTo_baseFlow hind
  var := E.axisVar hind
  var_injective := E.axisVar_injective hind
  fam := E.axisFam hind
  par := E.axisPar hind hX
  R := E.axisSet hind
  A := E.axisModel hind
  model := E.isAffineModelIn_axisModel hind
  model_le := E.axisModel_le_axisSet hind
  axis := E.axis_toConfiguration hind hX
  var_norm := E.var_norm_toConfiguration hind hX
  var_fix := E.var_fix_toConfiguration hind

end Enrichment

end

end Singularity.Charts
