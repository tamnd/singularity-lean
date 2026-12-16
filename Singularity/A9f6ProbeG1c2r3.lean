import Singularity.Charts.Proof.AxisEnrich
import Singularity.Charts.Proof.PairSymmetry
import Singularity.Charts.Proof.PolynomialPush

/-! Probe for G1c2, round 3: the axis data field by field, each definition with a lowered
heartbeat limit so that a kernel timeout fails fast (not for merge). -/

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

theorem qV1 (hpoly : X.HasPolynomialModels) (l : Fin X.m) :
    ((E.toConfiguration hind).α l).HasPolynomialModel := by
  obtain ⟨D, t, θ, P, hF⟩ := hpoly l
  refine Configuration.qHasPolynomialModel_of_eq_cast (field_toConfiguration E hind).symm
    (α_toConfiguration_eq_cast E hind l) ⟨_, _, _, _, (hF.adjoinTuple E.gaussK
      (fun i => (X.α i).radius_lt_one.le) (F' := (X.α l).extendTuple hind)
      (fun f hf e => (X.α l).seriesCoeff_extendTuple hind hf e)
      fun j => ⟨fun e => ?_, 0, fun e he => ?_⟩).cast (field_toConfiguration E hind).symm⟩
  · rw [FormalFlow.seriesCoeff_extendTuple_self (X.α l) hind j e]
    split_ifs
    · exact Monomialization.mem_localRing_of_mem (Algebra.subset_adjoin
        (Set.mem_insert_of_mem _ ⟨Fin.natAdd D j, Fin.append_right t E.b j⟩))
    · exact zero_mem _
  · rw [FormalFlow.seriesCoeff_extendTuple_self (X.α l) hind j e, ite_eq_right he.ne']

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

set_option maxHeartbeats 20000 in
def qV7 (hX : X.IsConfiguration G n) : (E.toConfiguration hind).AxisData where
  L := X.field
  le := sorry
  β := E.qBeta hind
  extendsTo := sorry
  var := E.qVar hind
  var_injective := sorry
  fam := E.qFam hind
  par := E.qPar hind hX
  R := E.qR hind
  A := E.qA hind
  model := sorry
  model_le := sorry
  axis := sorry
  var_norm := sorry
  var_fix := sorry

set_option maxHeartbeats 20000 in
def qV8 (hX : X.IsConfiguration G n) : (E.toConfiguration hind).AxisData where
  L := (E.toConfiguration hind).field
  le := sorry
  β := (E.toConfiguration hind).α
  extendsTo := sorry
  var := E.qVar hind
  var_injective := sorry
  fam := E.qFam hind
  par := E.qPar hind hX
  R := E.qR hind
  A := E.qA hind
  model := sorry
  model_le := sorry
  axis := sorry
  var_norm := sorry
  var_fix := sorry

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

theorem qVarFix (l : Fin (E.toConfiguration hind).m) :
    ((E.toConfiguration hind).α l).toAlgHom (ofAmbient (E.toConfiguration hind).field ((E.toConfiguration hind).T (E.qVar hind l))) =
      PowerSeries.C (ofAmbient (E.toConfiguration hind).field ((E.toConfiguration hind).T (E.qVar hind l))) := by
  have h := E.toConfiguration_fix hind l l
  rw [← qT E hind l] at h
  exact h

set_option maxHeartbeats 20000 in
def qV9 (hX : X.IsConfiguration G n) : (E.toConfiguration hind).AxisData where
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
  var_fix := E.qVarFix hind

end Enrichment

end

end Singularity.Charts

#print axioms Singularity.Charts.Enrichment.qV1
#print axioms Singularity.Charts.Enrichment.qBeta
#print axioms Singularity.Charts.Enrichment.qVar
#print axioms Singularity.Charts.Enrichment.qFam
#print axioms Singularity.Charts.Enrichment.qPar
#print axioms Singularity.Charts.Enrichment.qR
#print axioms Singularity.Charts.Enrichment.qA
#print axioms Singularity.Charts.Enrichment.qV7
#print axioms Singularity.Charts.Enrichment.qV8
#print axioms Singularity.Charts.Enrichment.qLe
#print axioms Singularity.Charts.Enrichment.qExtendsTo
#print axioms Singularity.Charts.Enrichment.qVar_injective
#print axioms Singularity.Charts.Enrichment.qModel
#print axioms Singularity.Charts.Enrichment.qModel_le
#print axioms Singularity.Charts.Enrichment.qAxis
#print axioms Singularity.Charts.Enrichment.qVarNorm
#print axioms Singularity.Charts.Enrichment.qVarFix
#print axioms Singularity.Charts.Enrichment.qV9
