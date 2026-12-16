import Singularity.Charts.Proof.AxisEnrich
import Singularity.Charts.Proof.PairSymmetry
import Singularity.Charts.Proof.PolynomialPush

/-! Probe for G1c2: variant B proofs of the axis data fields (not for merge). -/

universe u

namespace Singularity.Charts

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

namespace Enrichment

variable {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {X : Configuration k κ}
  {n : ℕ} (E : Enrichment G X) (hind : AlgebraicIndependent X.field E.b)

theorem pT_toConfiguration : (E.toConfiguration hind).T = Fin.append X.T E.b := rfl

theorem pg_toConfiguration :
    (E.toConfiguration hind).g = Fin.append E.gOld (Fin.append E.gAx E.gTor) := rfl

/-- B1: T lemma by rw on an rfl lemma. -/
theorem pT_natAdd (l : Fin (E.toConfiguration hind).m) :
    (E.toConfiguration hind).T (Fin.natAdd X.j l) = E.b l := by
  rw [pT_toConfiguration]
  exact Fin.append_right X.T E.b l

/-- B2: g lemma by rw on an rfl lemma. -/
theorem pg_natAdd_castAdd (l : Fin (E.toConfiguration hind).m) :
    (E.toConfiguration hind).g (Fin.natAdd X.q (Fin.castAdd X.m l)) = E.gAx l := by
  rw [pg_toConfiguration]
  exact (Fin.append_right E.gOld (Fin.append E.gAx E.gTor) (Fin.castAdd X.m l)).trans
    (Fin.append_left E.gAx E.gTor l)

/-- B3: axis data with forward rewrites in the goals and `var` as a partial application. -/
def paxisDataB (hX : X.IsConfiguration G n) : (E.toConfiguration hind).AxisData where
  L := X.field
  le := by
    show X.field ≤ (E.toConfiguration hind).field
    rw [field_toConfiguration]
    exact le_adjoinTuple X.field E.b
  β := X.α
  extendsTo l := FormalFlow.ExtendsTo.cast (adjoinTuple_adjoinTuple_append X.K₀ X.T E.b)
    ((X.α l).extendsTo_extendTuple hind)
  var := Fin.natAdd X.j
  var_injective := Fin.natAdd_injective X.m X.j
  fam l := Fin.natAdd X.q (Fin.castAdd X.m l)
  par := ⟨0, hX.N_pos⟩
  R := E.R
  A := E.A
  model := E.model
  model_le := E.model_le
  axis l := by
    simp only [pT_natAdd, pg_natAdd_castAdd]
    exact E.ax_axis l hX.N_pos
  var_norm l := by
    rw [pT_natAdd, radius_toConfiguration E hind hX l, E.gaussK.absVal_eq l]
  var_fix l := by
    rw [pT_natAdd]
    exact E.toConfiguration_fix hind l l

/-- B4: axis data with `var_fix` through the cast lemma and an explicit element. -/
def paxisDataC (hX : X.IsConfiguration G n) : (E.toConfiguration hind).AxisData where
  L := X.field
  le := by
    show X.field ≤ (E.toConfiguration hind).field
    rw [field_toConfiguration]
    exact le_adjoinTuple X.field E.b
  β := X.α
  extendsTo l := FormalFlow.ExtendsTo.cast (adjoinTuple_adjoinTuple_append X.K₀ X.T E.b)
    ((X.α l).extendsTo_extendTuple hind)
  var l := Fin.natAdd X.j l
  var_injective := Fin.natAdd_injective X.m X.j
  fam l := Fin.natAdd X.q (Fin.castAdd X.m l)
  par := ⟨0, hX.N_pos⟩
  R := E.R
  A := E.A
  model := E.model
  model_le := E.model_le
  axis l := by
    rw [pT_natAdd, pg_natAdd_castAdd]
    exact E.ax_axis l hX.N_pos
  var_norm l := by
    rw [pT_natAdd E hind l, radius_toConfiguration E hind hX l]
    exact E.gaussK.absVal_eq l
  var_fix l := Configuration.fix_of_eq_cast (field_toConfiguration E hind).symm
    (α_toConfiguration_eq_cast E hind l) (x := (E.toConfiguration hind).T (Fin.natAdd X.j l))
    (by rw [pT_natAdd E hind l]; exact (X.α l).extendTuple_fix hind l)

end Enrichment

end

end Singularity.Charts

#print axioms Singularity.Charts.Enrichment.pT_natAdd
#print axioms Singularity.Charts.Enrichment.pg_natAdd_castAdd
#print axioms Singularity.Charts.Enrichment.paxisDataB
#print axioms Singularity.Charts.Enrichment.paxisDataC
