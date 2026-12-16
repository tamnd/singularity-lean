import Singularity.Charts.Proof.AxisEnrich
import Singularity.Charts.Proof.PairSymmetry
import Singularity.Charts.Proof.PolynomialPush

/-! Probe for G1c2, round 2: the polynomial model rewrite and three forms of the axis data, each
with a lowered heartbeat limit so that a kernel timeout fails fast (not for merge). -/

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

set_option maxHeartbeats 50000 in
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
    · exact mem_localRing_of_mem (Algebra.subset_adjoin
        (Set.mem_insert_of_mem _ ⟨Fin.natAdd D j, Fin.append_right t E.b j⟩))
    · exact zero_mem _
  · rw [FormalFlow.seriesCoeff_extendTuple_self (X.α l) hind j e, if_neg he.ne']

set_option maxHeartbeats 50000 in
theorem qV1b (hpoly : X.HasPolynomialModels) (l : Fin X.m) :
    ((E.toConfiguration hind).α l).HasPolynomialModel := by
  obtain ⟨D, t, θ, P, hF⟩ := hpoly l
  refine Configuration.qHasPolynomialModel_of_eq_cast (field_toConfiguration E hind).symm
    (α_toConfiguration_eq_cast E hind l) ⟨_, _, _, _, (hF.adjoinTuple E.gaussK
      (fun i => (X.α i).radius_lt_one.le) (F' := (X.α l).extendTuple hind)
      (fun f hf e => (X.α l).seriesCoeff_extendTuple hind hf e)
      fun j => ⟨fun e => ?_, 0, fun e he => ?_⟩).cast (field_toConfiguration E hind).symm⟩
  · simp only [FormalFlow.seriesCoeff_extendTuple_self]
    split_ifs
    · exact mem_localRing_of_mem (Algebra.subset_adjoin
        (Set.mem_insert_of_mem _ ⟨Fin.natAdd D j, Fin.append_right t E.b j⟩))
    · exact zero_mem _
  · simp only [FormalFlow.seriesCoeff_extendTuple_self, if_neg he.ne']

set_option maxHeartbeats 50000 in
theorem qV1c (hpoly : X.HasPolynomialModels) (l : Fin X.m) :
    ((E.toConfiguration hind).α l).HasPolynomialModel := by
  obtain ⟨D, t, θ, P, hF⟩ := hpoly l
  refine Configuration.qHasPolynomialModel_of_eq_cast (field_toConfiguration E hind).symm
    (α_toConfiguration_eq_cast E hind l) ⟨_, _, _, _, (hF.adjoinTuple E.gaussK
      (fun i => (X.α i).radius_lt_one.le) (F' := (X.α l).extendTuple hind)
      (fun f hf e => (X.α l).seriesCoeff_extendTuple hind hf e)
      fun j => ⟨fun e => ?_, 0, fun e he => ?_⟩).cast (field_toConfiguration E hind).symm⟩
  · rw [FormalFlow.seriesCoeff_extendTuple_self (L := X.field) (X.α l) hind j e]
    split_ifs
    · exact mem_localRing_of_mem (Algebra.subset_adjoin
        (Set.mem_insert_of_mem _ ⟨Fin.natAdd D j, Fin.append_right t E.b j⟩))
    · exact zero_mem _
  · rw [FormalFlow.seriesCoeff_extendTuple_self (L := X.field) (X.α l) hind j e, if_neg he.ne']

theorem qT (l : Fin (E.toConfiguration hind).m) :
    (E.toConfiguration hind).T (Fin.natAdd X.j l) = E.b l :=
  Fin.append_right X.T E.b l

/-- The flow `g_{q + l}` of `X⁺` is the `l`-th flow of the axis block. -/
theorem qG (l : Fin (E.toConfiguration hind).m) :
    (E.toConfiguration hind).g (Fin.natAdd X.q (Fin.castAdd X.m l)) = E.gAx l :=
  (Fin.append_right E.gOld (Fin.append E.gAx E.gTor) (Fin.castAdd X.m l)).trans
    (Fin.append_left E.gAx E.gTor l)

theorem qAxis (hX : X.IsConfiguration G n) (l : Fin X.m) :
    IsAxisFamily X.field (X.α l).toAlgHom (E.R l) ((E.toConfiguration hind).T (Fin.natAdd X.j l))
      (E.toConfiguration hind).a ⟨0, hX.N_pos⟩
      ((E.toConfiguration hind).g (Fin.natAdd X.q (Fin.castAdd X.m l))) := by
  have h := E.ax_axis l hX.N_pos
  rw [← qT E hind l, ← qG E hind l] at h
  exact h

/-- The variable `b_l` of `α_l` in `X⁺` has norm the radius of `α_l`. -/
theorem qVarNorm (hX : X.IsConfiguration G n) (l : Fin X.m) :
    absVal ((E.toConfiguration hind).T (Fin.natAdd X.j l)) =
      ((E.toConfiguration hind).α l).radius :=
  (congrArg absVal (qT E hind l)).trans
    ((E.gaussK.absVal_eq l).trans (radius_toConfiguration E hind hX l).symm)

/-- The formal flow `α_l` of `X⁺` fixes its variable `b_l`. -/
theorem qVarFix (l : Fin X.m) :
    ((E.toConfiguration hind).α l).toAlgHom (ofAmbient (E.toConfiguration hind).field
        ((E.toConfiguration hind).T (Fin.natAdd X.j l))) =
      PowerSeries.C (ofAmbient (E.toConfiguration hind).field
        ((E.toConfiguration hind).T (Fin.natAdd X.j l))) := by
  have h := E.toConfiguration_fix hind l l
  rw [← qT E hind l] at h
  exact h

theorem qAxis4 (hX : X.IsConfiguration G n) (l : Fin (E.toConfiguration hind).m) :
    IsAxisFamily X.field (X.α l).toAlgHom (E.R l) ((E.toConfiguration hind).T (Fin.natAdd X.j l))
      (E.toConfiguration hind).a ⟨0, hX.N_pos⟩
      ((E.toConfiguration hind).g (Fin.natAdd X.q (Fin.castAdd X.m l))) := by
  have h := E.ax_axis l hX.N_pos
  rw [← qT E hind l, ← qG E hind l] at h
  exact h

/-- The variable `b_l` of `α_l` in `X⁺` has norm the radius of `α_l`. -/
theorem qVarNorm4 (hX : X.IsConfiguration G n) (l : Fin (E.toConfiguration hind).m) :
    absVal ((E.toConfiguration hind).T (Fin.natAdd X.j l)) =
      ((E.toConfiguration hind).α l).radius :=
  (congrArg absVal (qT E hind l)).trans
    ((E.gaussK.absVal_eq l).trans (radius_toConfiguration E hind hX l).symm)

/-- The formal flow `α_l` of `X⁺` fixes its variable `b_l`. -/
theorem qVarFix4 (l : Fin (E.toConfiguration hind).m) :
    ((E.toConfiguration hind).α l).toAlgHom (ofAmbient (E.toConfiguration hind).field
        ((E.toConfiguration hind).T (Fin.natAdd X.j l))) =
      PowerSeries.C (ofAmbient (E.toConfiguration hind).field
        ((E.toConfiguration hind).T (Fin.natAdd X.j l))) := by
  have h := E.toConfiguration_fix hind l l
  rw [← qT E hind l] at h
  exact h

set_option maxHeartbeats 50000 in
def qV2 (hX : X.IsConfiguration G n) : (E.toConfiguration hind).AxisData where
  L := X.field
  le := by
    show X.field ≤ (E.toConfiguration hind).field
    rw [field_toConfiguration]
    exact le_adjoinTuple X.field E.b
  β := X.α
  extendsTo l := Configuration.qExtendsTo_of_eq_cast (field_toConfiguration E hind).symm
    (α_toConfiguration_eq_cast E hind l) ((X.α l).extendsTo_extendTuple hind)
  var l := Fin.natAdd X.j l
  var_injective := Fin.natAdd_injective X.m X.j
  fam l := Fin.natAdd X.q (Fin.castAdd X.m l)
  par := ⟨0, hX.N_pos⟩
  R := E.R
  A := E.A
  model := E.model
  model_le := E.model_le
  axis l := E.qAxis hind hX l
  var_norm l := E.qVarNorm hind hX l
  var_fix l := E.qVarFix hind l

set_option maxHeartbeats 50000 in
def qV3 (hX : X.IsConfiguration G n) : (E.toConfiguration hind).AxisData where
  L := X.field
  le := by
    show X.field ≤ (E.toConfiguration hind).field
    rw [field_toConfiguration]
    exact le_adjoinTuple X.field E.b
  β := X.α
  extendsTo l := Configuration.qExtendsTo_of_eq_cast (field_toConfiguration E hind).symm
    (α_toConfiguration_eq_cast E hind l) ((X.α l).extendsTo_extendTuple hind)
  var l := Fin.natAdd (m := X.m) X.j l
  var_injective := Fin.natAdd_injective X.m X.j
  fam l := Fin.natAdd X.q (Fin.castAdd (n := X.m) X.m l)
  par := ⟨0, hX.N_pos⟩
  R := E.R
  A := E.A
  model := E.model
  model_le := E.model_le
  axis l := E.qAxis hind hX l
  var_norm l := E.qVarNorm hind hX l
  var_fix l := E.qVarFix hind l

set_option maxHeartbeats 50000 in
def qV4 (hX : X.IsConfiguration G n) : (E.toConfiguration hind).AxisData where
  L := X.field
  le := by
    show X.field ≤ (E.toConfiguration hind).field
    rw [field_toConfiguration]
    exact le_adjoinTuple X.field E.b
  β := X.α
  extendsTo l := Configuration.qExtendsTo_of_eq_cast (field_toConfiguration E hind).symm
    (α_toConfiguration_eq_cast E hind l) ((X.α l).extendsTo_extendTuple hind)
  var l := Fin.natAdd X.j l
  var_injective := Fin.natAdd_injective X.m X.j
  fam l := Fin.natAdd X.q (Fin.castAdd X.m l)
  par := ⟨0, hX.N_pos⟩
  R := E.R
  A := E.A
  model := E.model
  model_le := E.model_le
  axis l := E.qAxis4 hind hX l
  var_norm l := E.qVarNorm4 hind hX l
  var_fix l := E.qVarFix4 hind l

set_option maxHeartbeats 50000 in
def qV6 (hX : X.IsConfiguration G n) : (E.toConfiguration hind).AxisData where
  L := X.field
  le := by
    show X.field ≤ (E.toConfiguration hind).field
    rw [field_toConfiguration]
    exact le_adjoinTuple X.field E.b
  β l := (X.α l : FormalFlow X.field)
  extendsTo l := Configuration.qExtendsTo_of_eq_cast (field_toConfiguration E hind).symm
    (α_toConfiguration_eq_cast E hind l) ((X.α l).extendsTo_extendTuple hind)
  var l := Fin.natAdd (m := X.m) X.j l
  var_injective := Fin.natAdd_injective X.m X.j
  fam l := Fin.natAdd X.q (Fin.castAdd (n := X.m) X.m l)
  par := ⟨0, hX.N_pos⟩
  R := E.R
  A := E.A
  model := E.model
  model_le := E.model_le
  axis l := E.qAxis hind hX l
  var_norm l := E.qVarNorm hind hX l
  var_fix l := E.qVarFix hind l

set_option maxHeartbeats 50000 in
def qV5 (hX : X.IsConfiguration G n) : (E.toConfiguration hind).AxisData where
  L := X.field
  le := sorry
  β := X.α
  extendsTo l := sorry
  var l := Fin.natAdd X.j l
  var_injective := sorry
  fam l := Fin.natAdd X.q (Fin.castAdd X.m l)
  par := ⟨0, hX.N_pos⟩
  R := E.R
  A := E.A
  model := sorry
  model_le := sorry
  axis l := sorry
  var_norm l := sorry
  var_fix l := sorry

set_option maxHeartbeats 50000 in
def qV6s (hX : X.IsConfiguration G n) : (E.toConfiguration hind).AxisData where
  L := X.field
  le := sorry
  β l := (X.α l : FormalFlow X.field)
  extendsTo l := sorry
  var l := Fin.natAdd (m := X.m) X.j l
  var_injective := sorry
  fam l := Fin.natAdd X.q (Fin.castAdd (n := X.m) X.m l)
  par := ⟨0, hX.N_pos⟩
  R := E.R
  A := E.A
  model := sorry
  model_le := sorry
  axis l := sorry
  var_norm l := sorry
  var_fix l := sorry

end Enrichment

end

end Singularity.Charts

#print axioms Singularity.Charts.Enrichment.qV1
#print axioms Singularity.Charts.Enrichment.qV2
#print axioms Singularity.Charts.Enrichment.qV3
#print axioms Singularity.Charts.Enrichment.qV4
#print axioms Singularity.Charts.Enrichment.qV1b
#print axioms Singularity.Charts.Enrichment.qV1c
#print axioms Singularity.Charts.Enrichment.qV6
