import Singularity.Charts.Proof.AxisEnrich
import Singularity.Charts.Proof.PairSymmetry
import Singularity.Charts.Proof.PolynomialPush
import Mathlib.Util.CountHeartbeats

/-! Probe for G1c2, round 5: forms E, F, G, H, I of the variable map and its fixed-variable clause,
each definition with a lowered heartbeat limit so that a kernel timeout fails fast (not for merge). -/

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

/-! Form E: the variable map is the lambda `fun l => Fin.natAdd X.j l`, with every clause stated
with `Fin.natAdd X.j l`. -/

theorem rAxisE (hX : X.IsConfiguration G n) (l : Fin (E.toConfiguration hind).m) :
    IsAxisFamily X.field (E.qBeta hind l).toAlgHom (E.qR hind l) ((E.toConfiguration hind).T (Fin.natAdd X.j l))
      (E.toConfiguration hind).a (E.qPar hind hX) ((E.toConfiguration hind).g (E.qFam hind l)) := by
  have h := E.ax_axis l hX.N_pos
  rw [← qT E hind l, ← qG E hind l] at h
  exact h

theorem rVarNormE (hX : X.IsConfiguration G n) (l : Fin (E.toConfiguration hind).m) :
    absVal ((E.toConfiguration hind).T (Fin.natAdd X.j l)) = ((E.toConfiguration hind).α l).radius :=
  (congrArg absVal (qT E hind l)).trans
    ((E.gaussK.absVal_eq l).trans (radius_toConfiguration E hind hX l).symm)

#count_heartbeats in
set_option maxHeartbeats 200000 in
theorem rVarFixE (l : Fin (E.toConfiguration hind).m) :
    ((E.toConfiguration hind).α l).toAlgHom (ofAmbient (E.toConfiguration hind).field ((E.toConfiguration hind).T (Fin.natAdd X.j l))) =
      PowerSeries.C (ofAmbient (E.toConfiguration hind).field ((E.toConfiguration hind).T (Fin.natAdd X.j l))) := by
  have h := E.toConfiguration_fix hind l l
  rw [← qT E hind l] at h
  exact h

#count_heartbeats in
set_option maxHeartbeats 20000 in
def rV9e (hX : X.IsConfiguration G n) : (E.toConfiguration hind).AxisData where
  L := X.field
  le := E.qLe hind
  β := E.qBeta hind
  extendsTo := E.qExtendsTo hind
  var := fun l => Fin.natAdd X.j l
  var_injective := Fin.natAdd_injective X.m X.j
  fam := E.qFam hind
  par := E.qPar hind hX
  R := E.qR hind
  A := E.qA hind
  model := E.qModel hind
  model_le := E.qModel_le hind
  axis := E.rAxisE hind hX
  var_norm := E.rVarNormE hind hX
  var_fix := E.rVarFixE hind

/-! Form F: the variable map is an `abbrev`. -/

set_option maxHeartbeats 20000 in
abbrev rVarF : Fin (E.toConfiguration hind).m → Fin (E.toConfiguration hind).j := fun l => Fin.natAdd X.j l

theorem rAxisF (hX : X.IsConfiguration G n) (l : Fin (E.toConfiguration hind).m) :
    IsAxisFamily X.field (E.qBeta hind l).toAlgHom (E.qR hind l) ((E.toConfiguration hind).T (E.rVarF hind l))
      (E.toConfiguration hind).a (E.qPar hind hX) ((E.toConfiguration hind).g (E.qFam hind l)) := by
  have h := E.ax_axis l hX.N_pos
  rw [← qT E hind l, ← qG E hind l] at h
  exact h

theorem rVarNormF (hX : X.IsConfiguration G n) (l : Fin (E.toConfiguration hind).m) :
    absVal ((E.toConfiguration hind).T (E.rVarF hind l)) = ((E.toConfiguration hind).α l).radius :=
  (congrArg absVal (qT E hind l)).trans
    ((E.gaussK.absVal_eq l).trans (radius_toConfiguration E hind hX l).symm)

#count_heartbeats in
set_option maxHeartbeats 200000 in
theorem rVarFixF (l : Fin (E.toConfiguration hind).m) :
    ((E.toConfiguration hind).α l).toAlgHom (ofAmbient (E.toConfiguration hind).field ((E.toConfiguration hind).T (E.rVarF hind l))) =
      PowerSeries.C (ofAmbient (E.toConfiguration hind).field ((E.toConfiguration hind).T (E.rVarF hind l))) := by
  have h := E.toConfiguration_fix hind l l
  rw [← qT E hind l] at h
  exact h

#count_heartbeats in
set_option maxHeartbeats 20000 in
def rV9f (hX : X.IsConfiguration G n) : (E.toConfiguration hind).AxisData where
  L := X.field
  le := E.qLe hind
  β := E.qBeta hind
  extendsTo := E.qExtendsTo hind
  var := E.rVarF hind
  var_injective := Fin.natAdd_injective X.m X.j
  fam := E.qFam hind
  par := E.qPar hind hX
  R := E.qR hind
  A := E.qA hind
  model := E.qModel hind
  model_le := E.qModel_le hind
  axis := E.rAxisF hind hX
  var_norm := E.rVarNormF hind hX
  var_fix := E.rVarFixF hind

/-! Form G: the variable map is the def `qVar`; the fixed-variable clause is rewritten along the
explicit equation `T (qVar l) = b l` and closed by `toConfiguration_fix`. -/

theorem rT_qVar (l : Fin (E.toConfiguration hind).m) : (E.toConfiguration hind).T (E.qVar hind l) = E.b l :=
  (congrArg (E.toConfiguration hind).T (show E.qVar hind l = Fin.natAdd X.j l from rfl)).trans (qT E hind l)

#count_heartbeats in
set_option maxHeartbeats 200000 in
theorem rVarFixG (l : Fin (E.toConfiguration hind).m) :
    ((E.toConfiguration hind).α l).toAlgHom (ofAmbient (E.toConfiguration hind).field ((E.toConfiguration hind).T (E.qVar hind l))) =
      PowerSeries.C (ofAmbient (E.toConfiguration hind).field ((E.toConfiguration hind).T (E.qVar hind l))) := by
  rw [E.rT_qVar hind l]
  exact E.toConfiguration_fix hind l l

#count_heartbeats in
set_option maxHeartbeats 20000 in
def rV9g (hX : X.IsConfiguration G n) : (E.toConfiguration hind).AxisData where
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
  var_fix := E.rVarFixG hind

/-! Form H: the variable map is a `@[reducible] def` with the body of `qVar` (the same `X.j` term
as the passing round 4 statement). -/

set_option maxHeartbeats 20000 in
@[reducible] def rVarH : Fin (E.toConfiguration hind).m → Fin (E.toConfiguration hind).j :=
  fun l => Fin.natAdd X.j l

theorem rAxisH (hX : X.IsConfiguration G n) (l : Fin (E.toConfiguration hind).m) :
    IsAxisFamily X.field (E.qBeta hind l).toAlgHom (E.qR hind l) ((E.toConfiguration hind).T (E.rVarH hind l))
      (E.toConfiguration hind).a (E.qPar hind hX) ((E.toConfiguration hind).g (E.qFam hind l)) := by
  have h := E.ax_axis l hX.N_pos
  rw [← qT E hind l, ← qG E hind l] at h
  exact h

theorem rVarNormH (hX : X.IsConfiguration G n) (l : Fin (E.toConfiguration hind).m) :
    absVal ((E.toConfiguration hind).T (E.rVarH hind l)) = ((E.toConfiguration hind).α l).radius :=
  (congrArg absVal (qT E hind l)).trans
    ((E.gaussK.absVal_eq l).trans (radius_toConfiguration E hind hX l).symm)

#count_heartbeats in
set_option maxHeartbeats 200000 in
theorem rVarFixH (l : Fin (E.toConfiguration hind).m) :
    ((E.toConfiguration hind).α l).toAlgHom (ofAmbient (E.toConfiguration hind).field ((E.toConfiguration hind).T (E.rVarH hind l))) =
      PowerSeries.C (ofAmbient (E.toConfiguration hind).field ((E.toConfiguration hind).T (E.rVarH hind l))) := by
  have h := E.toConfiguration_fix hind l l
  rw [← qT E hind l] at h
  exact h

#count_heartbeats in
set_option maxHeartbeats 20000 in
def rV9h (hX : X.IsConfiguration G n) : (E.toConfiguration hind).AxisData where
  L := X.field
  le := E.qLe hind
  β := E.qBeta hind
  extendsTo := E.qExtendsTo hind
  var := E.rVarH hind
  var_injective := Fin.natAdd_injective X.m X.j
  fam := E.qFam hind
  par := E.qPar hind hX
  R := E.qR hind
  A := E.qA hind
  model := E.qModel hind
  model_le := E.qModel_le hind
  axis := E.rAxisH hind hX
  var_norm := E.rVarNormH hind hX
  var_fix := E.rVarFixH hind

/-! Form I: the variable map is an `@[irreducible]` def, bridged to `Fin.natAdd X.j l` by a
propositional equation; each clause is moved along the bridge from its `Fin.natAdd` statement
(form E). Variant I2 moves the fixed-variable clause with `▸` instead of `rw`. -/

set_option maxHeartbeats 20000 in
@[irreducible] def rVarI : Fin (E.toConfiguration hind).m → Fin (E.toConfiguration hind).j :=
  fun l => Fin.natAdd X.j l

#count_heartbeats in
set_option maxHeartbeats 200000 in
theorem rVarI_eq (l : Fin (E.toConfiguration hind).m) : E.rVarI hind l = Fin.natAdd X.j l := by
  apply Fin.ext
  first
  | (simp only [rVarI, Fin.coe_natAdd]; done)
  | (unfold rVarI; simp)
  | (rw [rVarI]; simp)

theorem rVarI_injective : Function.Injective (E.rVarI hind) := by
  intro a b h
  rw [E.rVarI_eq hind a, E.rVarI_eq hind b] at h
  exact Fin.natAdd_injective X.m X.j h

theorem rAxisI (hX : X.IsConfiguration G n) (l : Fin (E.toConfiguration hind).m) :
    IsAxisFamily X.field (E.qBeta hind l).toAlgHom (E.qR hind l) ((E.toConfiguration hind).T (E.rVarI hind l))
      (E.toConfiguration hind).a (E.qPar hind hX) ((E.toConfiguration hind).g (E.qFam hind l)) := by
  rw [E.rVarI_eq hind l]
  exact E.rAxisE hind hX l

theorem rVarNormI (hX : X.IsConfiguration G n) (l : Fin (E.toConfiguration hind).m) :
    absVal ((E.toConfiguration hind).T (E.rVarI hind l)) = ((E.toConfiguration hind).α l).radius := by
  rw [E.rVarI_eq hind l]
  exact E.rVarNormE hind hX l

#count_heartbeats in
set_option maxHeartbeats 200000 in
theorem rVarFixI (l : Fin (E.toConfiguration hind).m) :
    ((E.toConfiguration hind).α l).toAlgHom (ofAmbient (E.toConfiguration hind).field ((E.toConfiguration hind).T (E.rVarI hind l))) =
      PowerSeries.C (ofAmbient (E.toConfiguration hind).field ((E.toConfiguration hind).T (E.rVarI hind l))) := by
  rw [E.rVarI_eq hind l]
  exact E.rVarFixE hind l

#count_heartbeats in
set_option maxHeartbeats 200000 in
theorem rVarFixI2 (l : Fin (E.toConfiguration hind).m) :
    ((E.toConfiguration hind).α l).toAlgHom (ofAmbient (E.toConfiguration hind).field ((E.toConfiguration hind).T (E.rVarI hind l))) =
      PowerSeries.C (ofAmbient (E.toConfiguration hind).field ((E.toConfiguration hind).T (E.rVarI hind l))) :=
  (E.rVarI_eq hind l) ▸ E.rVarFixE hind l

#count_heartbeats in
set_option maxHeartbeats 20000 in
def rV9i (hX : X.IsConfiguration G n) : (E.toConfiguration hind).AxisData where
  L := X.field
  le := E.qLe hind
  β := E.qBeta hind
  extendsTo := E.qExtendsTo hind
  var := E.rVarI hind
  var_injective := E.rVarI_injective hind
  fam := E.qFam hind
  par := E.qPar hind hX
  R := E.qR hind
  A := E.qA hind
  model := E.qModel hind
  model_le := E.qModel_le hind
  axis := E.rAxisI hind hX
  var_norm := E.rVarNormI hind hX
  var_fix := E.rVarFixI hind

#count_heartbeats in
set_option maxHeartbeats 20000 in
def rV9i2 (hX : X.IsConfiguration G n) : (E.toConfiguration hind).AxisData where
  L := X.field
  le := E.qLe hind
  β := E.qBeta hind
  extendsTo := E.qExtendsTo hind
  var := E.rVarI hind
  var_injective := E.rVarI_injective hind
  fam := E.qFam hind
  par := E.qPar hind hX
  R := E.qR hind
  A := E.qA hind
  model := E.qModel hind
  model_le := E.qModel_le hind
  axis := E.rAxisI hind hX
  var_norm := E.rVarNormI hind hX
  var_fix := E.rVarFixI2 hind

end Enrichment

end

end Singularity.Charts

#print axioms Singularity.Charts.Enrichment.rAxisE
#print axioms Singularity.Charts.Enrichment.rVarNormE
#print axioms Singularity.Charts.Enrichment.rVarFixE
#print axioms Singularity.Charts.Enrichment.rV9e
#print axioms Singularity.Charts.Enrichment.rVarF
#print axioms Singularity.Charts.Enrichment.rAxisF
#print axioms Singularity.Charts.Enrichment.rVarNormF
#print axioms Singularity.Charts.Enrichment.rVarFixF
#print axioms Singularity.Charts.Enrichment.rV9f
#print axioms Singularity.Charts.Enrichment.rT_qVar
#print axioms Singularity.Charts.Enrichment.rVarFixG
#print axioms Singularity.Charts.Enrichment.rV9g
#print axioms Singularity.Charts.Enrichment.rVarH
#print axioms Singularity.Charts.Enrichment.rAxisH
#print axioms Singularity.Charts.Enrichment.rVarNormH
#print axioms Singularity.Charts.Enrichment.rVarFixH
#print axioms Singularity.Charts.Enrichment.rV9h
#print axioms Singularity.Charts.Enrichment.rVarI
#print axioms Singularity.Charts.Enrichment.rVarI_eq
#print axioms Singularity.Charts.Enrichment.rVarI_injective
#print axioms Singularity.Charts.Enrichment.rAxisI
#print axioms Singularity.Charts.Enrichment.rVarNormI
#print axioms Singularity.Charts.Enrichment.rVarFixI
#print axioms Singularity.Charts.Enrichment.rVarFixI2
#print axioms Singularity.Charts.Enrichment.rV9i
#print axioms Singularity.Charts.Enrichment.rV9i2
