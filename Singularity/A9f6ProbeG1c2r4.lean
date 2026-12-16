import Singularity.Charts.Proof.AxisEnrich
import Singularity.Charts.Proof.PairSymmetry
import Singularity.Charts.Proof.PolynomialPush

/-! Probe for G1c2, round 4: four forms of the fixed-variable clause, each definition with a
lowered heartbeat limit so that a kernel timeout fails fast (not for merge). -/

universe u

namespace Singularity.Charts

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

theorem Configuration.qExtendsTo_of_eq_cast {Y : Configuration k κ} {L M : IntermediateField k Ω}
    (h : L = Y.field) {F : FormalFlow L} {l : Fin Y.m} (hα : Y.α l = F.cast h)
    {β : FormalFlow M} (hβ : β.ExtendsTo F) : β.ExtendsTo (Y.α l) := by
  rw [hα]
  exact FormalFlow.ExtendsTo.cast h hβ

/-- A formal flow of a configuration that is the cast of `F` has a polynomial model when the cast
of `F` has one. -/
theorem Configuration.qHasPolynomialModel_of_eq_cast {Y : Configuration k κ}
    {L : IntermediateField k Ω} (h : L = Y.field) {F : FormalFlow L} {l : Fin Y.m}
    (hα : Y.α l = F.cast h) (hF : (F.cast h).HasPolynomialModel) :
    (Y.α l).HasPolynomialModel := by
  rw [hα]
  exact hF

namespace Enrichment

variable {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {X : Configuration k κ}
  {n : ℕ} (E : Enrichment G X) (hind : AlgebraicIndependent X.field E.b)

theorem qT (l : Fin (E.toConfiguration hind).m) :
    (E.toConfiguration hind).T (Fin.natAdd X.j l) = E.b l :=
  Fin.append_right X.T E.b l

/-- The flow `g_{q + l}` of `X⁺` is the `l`-th flow of the axis block. -/
theorem qG (l : Fin (E.toConfiguration hind).m) :
    (E.toConfiguration hind).g (Fin.natAdd X.q (Fin.castAdd X.m l)) = E.gAx l :=
  (Fin.append_right E.gOld (Fin.append E.gAx E.gTor) (Fin.castAdd X.m l)).trans
    (Fin.append_left E.gAx E.gTor l)

set_option maxHeartbeats 20000 in
def qBeta : Fin (E.toConfiguration hind).m → FormalFlow X.field := X.α

set_option maxHeartbeats 20000 in
def qVar : Fin (E.toConfiguration hind).m → Fin (E.toConfiguration hind).j := fun l => Fin.natAdd X.j l

set_option maxHeartbeats 20000 in
def qFam : Fin (E.toConfiguration hind).m → Fin (E.toConfiguration hind).q := fun l => Fin.natAdd X.q (Fin.castAdd X.m l)

set_option maxHeartbeats 20000 in
def qPar (hX : X.IsConfiguration G n) : Fin (E.toConfiguration hind).N := ⟨0, hX.N_pos⟩

set_option maxHeartbeats 20000 in
def qR : Fin (E.toConfiguration hind).m → Subalgebra k Ω := E.R

set_option maxHeartbeats 20000 in
def qA : Fin (E.toConfiguration hind).m → Subalgebra k Ω := E.A

theorem qLe : X.field ≤ (E.toConfiguration hind).field := by
  rw [field_toConfiguration]
  exact le_adjoinTuple X.field E.b

theorem qExtendsTo (l : Fin (E.toConfiguration hind).m) : (E.qBeta hind l).ExtendsTo ((E.toConfiguration hind).α l) :=
  Configuration.qExtendsTo_of_eq_cast (field_toConfiguration E hind).symm
    (α_toConfiguration_eq_cast E hind l) ((X.α l).extendsTo_extendTuple hind)

theorem qVar_injective : Function.Injective (E.qVar hind) :=
  Fin.natAdd_injective X.m X.j

theorem qModel (l : Fin (E.toConfiguration hind).m) : IsAffineModelIn X.field (E.qA hind l) :=
  E.model l

theorem qModel_le (l : Fin (E.toConfiguration hind).m) : E.qA hind l ≤ E.qR hind l :=
  E.model_le l

theorem qAxis (hX : X.IsConfiguration G n) (l : Fin (E.toConfiguration hind).m) :
    IsAxisFamily X.field (E.qBeta hind l).toAlgHom (E.qR hind l) ((E.toConfiguration hind).T (E.qVar hind l))
      (E.toConfiguration hind).a (E.qPar hind hX) ((E.toConfiguration hind).g (E.qFam hind l)) := by
  have h := E.ax_axis l hX.N_pos
  rw [← qT E hind l, ← qG E hind l] at h
  exact h

theorem qVarNorm (hX : X.IsConfiguration G n) (l : Fin (E.toConfiguration hind).m) :
    absVal ((E.toConfiguration hind).T (E.qVar hind l)) = ((E.toConfiguration hind).α l).radius :=
  (congrArg absVal (qT E hind l)).trans
    ((E.gaussK.absVal_eq l).trans (radius_toConfiguration E hind hX l).symm)

theorem qVarFixA (l : Fin (E.toConfiguration hind).m) :
    ((E.toConfiguration hind).α l).toAlgHom (ofAmbient (E.toConfiguration hind).field ((E.toConfiguration hind).T (E.qVar hind l))) =
      PowerSeries.C (ofAmbient (E.toConfiguration hind).field ((E.toConfiguration hind).T (E.qVar hind l))) := by
  have h := E.toConfiguration_fix hind l l
  rw [← qT E hind l] at h
  unfold qVar
  exact h

set_option maxHeartbeats 20000 in
def qV9a (hX : X.IsConfiguration G n) : (E.toConfiguration hind).AxisData where
  L := X.field
  le := E.qLe hind
  β := E.qBeta hind
  extendsTo := E.qExtendsTo hind
  var := E.qVar hind
  var_injective := E.qVar_injective hind
  fam := E.qFam hind
  par := E.qPar hind hX
  R := E.qR hind
  A := E.qA hind
  model := E.qModel hind
  model_le := E.qModel_le hind
  axis := E.qAxis hind hX
  var_norm := E.qVarNorm hind hX
  var_fix := E.qVarFixA hind

theorem qVarFixB (l : Fin (E.toConfiguration hind).m) :
    ((E.toConfiguration hind).α l).toAlgHom (ofAmbient (E.toConfiguration hind).field ((E.toConfiguration hind).T (E.qVar hind l))) =
      PowerSeries.C (ofAmbient (E.toConfiguration hind).field ((E.toConfiguration hind).T (E.qVar hind l))) := by
  have h := E.toConfiguration_fix hind l l
  rw [← qT E hind l] at h
  rw [show E.qVar hind l = Fin.natAdd X.j l from rfl]
  exact h

set_option maxHeartbeats 20000 in
def qV9b (hX : X.IsConfiguration G n) : (E.toConfiguration hind).AxisData where
  L := X.field
  le := E.qLe hind
  β := E.qBeta hind
  extendsTo := E.qExtendsTo hind
  var := E.qVar hind
  var_injective := E.qVar_injective hind
  fam := E.qFam hind
  par := E.qPar hind hX
  R := E.qR hind
  A := E.qA hind
  model := E.qModel hind
  model_le := E.qModel_le hind
  axis := E.qAxis hind hX
  var_norm := E.qVarNorm hind hX
  var_fix := E.qVarFixB hind

theorem qVarFixC (l : Fin (E.toConfiguration hind).m) :
    ((E.toConfiguration hind).α l).toAlgHom (ofAmbient (E.toConfiguration hind).field ((E.toConfiguration hind).T (Fin.natAdd X.j l))) =
      PowerSeries.C (ofAmbient (E.toConfiguration hind).field ((E.toConfiguration hind).T (Fin.natAdd X.j l))) := by
  have h := E.toConfiguration_fix hind l l
  rw [← qT E hind l] at h
  exact h

set_option maxHeartbeats 20000 in
def qV9c (hX : X.IsConfiguration G n) : (E.toConfiguration hind).AxisData where
  L := X.field
  le := E.qLe hind
  β := E.qBeta hind
  extendsTo := E.qExtendsTo hind
  var := E.qVar hind
  var_injective := E.qVar_injective hind
  fam := E.qFam hind
  par := E.qPar hind hX
  R := E.qR hind
  A := E.qA hind
  model := E.qModel hind
  model_le := E.qModel_le hind
  axis := E.qAxis hind hX
  var_norm := E.qVarNorm hind hX
  var_fix l := show
      ((E.toConfiguration hind).α l).toAlgHom (ofAmbient (E.toConfiguration hind).field ((E.toConfiguration hind).T (E.qVar hind l))) =
        PowerSeries.C (ofAmbient (E.toConfiguration hind).field ((E.toConfiguration hind).T (E.qVar hind l))) from E.qVarFixC hind l

theorem qVar_eq (l : Fin (E.toConfiguration hind).m) : E.qVar hind l = Fin.natAdd X.j l := rfl

theorem qVarFixD (l : Fin (E.toConfiguration hind).m) :
    ((E.toConfiguration hind).α l).toAlgHom (ofAmbient (E.toConfiguration hind).field ((E.toConfiguration hind).T (E.qVar hind l))) =
      PowerSeries.C (ofAmbient (E.toConfiguration hind).field ((E.toConfiguration hind).T (E.qVar hind l))) := by
  have h := E.toConfiguration_fix hind l l
  rw [← qT E hind l] at h
  exact E.qVar_eq hind l ▸ h

set_option maxHeartbeats 20000 in
def qV9d (hX : X.IsConfiguration G n) : (E.toConfiguration hind).AxisData where
  L := X.field
  le := E.qLe hind
  β := E.qBeta hind
  extendsTo := E.qExtendsTo hind
  var := E.qVar hind
  var_injective := E.qVar_injective hind
  fam := E.qFam hind
  par := E.qPar hind hX
  R := E.qR hind
  A := E.qA hind
  model := E.qModel hind
  model_le := E.qModel_le hind
  axis := E.qAxis hind hX
  var_norm := E.qVarNorm hind hX
  var_fix := E.qVarFixD hind

end Enrichment

end

end Singularity.Charts

#print axioms Singularity.Charts.Enrichment.qVarFixA
#print axioms Singularity.Charts.Enrichment.qV9a
#print axioms Singularity.Charts.Enrichment.qVarFixB
#print axioms Singularity.Charts.Enrichment.qV9b
#print axioms Singularity.Charts.Enrichment.qVarFixC
#print axioms Singularity.Charts.Enrichment.qV9c
#print axioms Singularity.Charts.Enrichment.qVar_eq
#print axioms Singularity.Charts.Enrichment.qVarFixD
#print axioms Singularity.Charts.Enrichment.qV9d
