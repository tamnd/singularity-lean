/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.GaussRelations
import Singularity.Flows.Proof.Action.Rigidity
import Singularity.Flows.Proof.Wound.CarriedDegree

/-!
# The twist matrix carries the reduced relations on the Gauss residue

This file is part of item F41 of the plan for Statement F (issue #1434). Let `F` be an orthonormal
flag frame of a tangent setting whose field `K'` is the field of a curve setting with a generic
frame setting `G`, let `h` be an isometry of `P` fixing `η(K)` with induced pair `(τ, σ)`, and let
`Θ` be the twist matrix of the matrix of `F`. On the residue `E` of the Gauss norm, the fraction
field of the power series over the residue field in the base variables, the reduction `Θ̄` of `Θ`
carries the reduced relations of `F` from `T₂ = σ̄ h̄ T₁` to the residue `T₁` of the Taylor map
of `K'`.

## Main definitions

* `Singularity.Arc.GenericFrameSetting.frameMatrix`: the matrix of a frame, over `K'`.
* `Singularity.Arc.GenericFrameSetting.GaussResidue`: the field `E`.

## Main results

* `Singularity.Hull.OrthonormalFlagFrame.reducedRelations_eq_inter_totalDegree`: the reduced
  relations are the members of degree at most `N` of the reduction ideal.
* `Singularity.Arc.GenericFrameSetting.linearSubst_twist_mem_map_reductionIdeal`: the reduction of
  the twist matrix carries the reduction ideal from `T₂` into its extension along `T₁`.
* `Singularity.Arc.GenericFrameSetting.carries_twistMatrix`: the reduction of the twist matrix
  carries the reduced relations from `T₂` to `T₁` on `E`.

## Proof

A member `Ḡ` of the reduction ideal is the reduction of a polynomial `G` over the valuation ring of
`K'` with `|G(x)| < 1` (`Singularity.Hull.OrthonormalFlagFrame.mem_reductionIdeal_iff`). Let `Q`
be `G` with coefficients moved to `σ(h(T(c)))` and then substituted linearly by `Θ`. By Lemma TW
(`Singularity.Arc.GenericFrameSetting.twistMatrix_spec`) the value `∑_β base(Q_β) taylor(y^β)` is
`τ(h(taylor(G(y))))`, of sup norm `|G(y)| < 1`. Lemma RS without a degree bound
(`Singularity.Arc.GenericFrameSetting.mem_map_reductionIdeal`) puts the reduction of `Q`, which
is the linear substitution of `Θ̄` in the image of `Ḡ` under `T₂`, in the extension of the
reduction ideal along `T₁`. Over the field `E` this carries the members of degree at most `N` of
the reduction ideal (`Singularity.Wound.carries_inter_totalDegree_le`), and these are the reduced
relations.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

open Polydisc

namespace Hull.OrthonormalFlagFrame

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n n' j : ℕ}
  {T : TangentSetting p w η n n' j}

/-- The reduced relations of a frame are the members of degree at most `N` of its reduction
ideal, by the span lemma (`Singularity.Hull.OrthonormalFlagFrame.mem_reductionIdeal_iff`). -/
theorem reducedRelations_eq_inter_totalDegree (F : OrthonormalFlagFrame T) :
    F.reducedRelations = {Gb | Gb ∈ F.reductionIdeal ∧ Gb.totalDegree ≤ F.N} := by
  ext Gb
  exact ⟨fun h => ⟨mem_reductionIdeal_iff.2 h.2, h.1⟩, fun h => ⟨h.2, mem_reductionIdeal_iff.1 h.1⟩⟩

end Hull.OrthonormalFlagFrame

namespace Arc

open Hull

namespace GenericFrameSetting

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0} {S : CurveSetting k p v} (G : GenericFrameSetting S) {n n' : ℕ}
  {T : Hull.TangentSetting p S.w S.η n n' S.j} (hK' : T.K' = S.K') (F : Hull.OrthonormalFlagFrame T)

/-- The matrix of the frame `F`, over the field `K'` of the curve setting. -/
def frameMatrix : Matrix (Fin F.M) (Fin F.M) S.K' :=
  Matrix.of fun a l => ⟨F.A a l, hK' ▸ F.A_mem a l⟩

variable (S) in
/-- **The Gauss residue** of a curve setting: the fraction field of the power series over the
residue field in the base variables. It is a field, since power series over a field have no zero
divisors. -/
abbrev GaussResidue :=
  FractionRing (MvPowerSeries (Fin S.j) (LargeField.ResidueField S.w))

instance isDomain_gaussSeries : IsDomain (MvPowerSeries (Fin S.j) (LargeField.ResidueField S.w)) :=
  NoZeroDivisors.to_isDomain _

variable {G} {h : S.P ≃ₐ[k] S.P} {τ : Fin G.n → MvPowerSeries (Fin G.n) S.P}
  {σ : Fin S.j → MvPowerSeries (Fin S.j) S.P}

omit [Fact p.Prime] in
/-- Evaluating after a linear substitution evaluates at the substituted values. -/
theorem eval₂_linearSubst {R B : Type*} [CommRing R] [CommRing B] {m : ℕ} (f : R →+* B)
    (g : Fin m → B) (Θ : Matrix (Fin m) (Fin m) R) (P : MvPolynomial (Fin m) R) :
    MvPolynomial.eval₂ f g (Wound.linearSubst Θ P) =
      MvPolynomial.eval₂ f (fun a => ∑ l, f (Θ a l) * g l) P := by
  have key : (MvPolynomial.eval₂Hom f g).comp (Wound.linearSubst Θ).toRingHom =
      MvPolynomial.eval₂Hom f (fun a => ∑ l, f (Θ a l) * g l) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun a => ?_
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq,
        MvPolynomial.eval₂_C]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.coe_eval₂Hom, Wound.linearSubst_X, MvPolynomial.eval₂_X,
        MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
  exact congrArg (fun φ : MvPolynomial (Fin m) R →+* B => φ P) key

/-- **The twist carries the reduction ideal.** For an isometry `h` fixing `η(K)` with induced pair
`(τ, σ)`, the linear substitution of the reduction `Θ̄` of the twist matrix of the matrix of `F`
maps the image of a member of the reduction ideal under `T₂ = σ̄ h̄ T₁` into the extension of the
reduction ideal along the residue `T₁` of the Taylor map of `K'`. The diagonal condition `hdiag`
follows from `T.P₀ ≤ S.P₀` and `Singularity.Hull.OrthonormalFlagFrame.diag_mem`. -/
theorem linearSubst_twist_mem_map_reductionIdeal (hh : IsIsometryFixing S.w (Set.range S.η) h)
    (hτσ : IsInducedPair S.w S.η S.mem_A G.taylor G.base h τ σ) (hdiag : ∀ a, F.A a a ∈ S.P₀)
    {Gb : MvPolynomial (Fin F.M) (LargeField.ResidueField (S.w.comap T.K'.subtype))}
    (hGb : Gb ∈ F.reductionIdeal) :
    Wound.linearSubst ((twistMatrix σ h (frameMatrix hK' F)).map (LargeField.gaussReduce S.w))
        (MvPolynomial.map ((LargeField.gaussTwist hτσ.2.2.1 hτσ.2.2.2.1 h.toRingEquiv
          hh.1).toRingHom.comp (S.gaussTaylorK' hK')) Gb) ∈
      F.reductionIdeal.map (MvPolynomial.map (S.gaussTaylorK' hK')) := by
  classical
  obtain ⟨GO, hGO, rfl⟩ := OrthonormalFlagFrame.mem_reductionIdeal_iff.1 hGb
  -- The flag vectors in the ring of the curve, and Lemma TW.
  have hyA : ∀ a, Hull.flagVec F.A S.η F.h a ∈ S.A := fun a =>
    sum_mem fun l _ => mul_mem (S.mem_A_of_mem_K' (hK' ▸ F.A_mem a l)) (S.mem_A _)
  let y : Fin F.M → S.A := fun a => ⟨Hull.flagVec F.A S.η F.h a, hyA a⟩
  have hA : (frameMatrix hK' F).IsLowerTriangular := fun a l hal =>
    Subtype.ext (F.lower a l (OrderDual.toDual_lt_toDual.1 hal))
  have hd : ∀ a, frameMatrix hK' F a a ≠ 0 := fun a h0 =>
    F.diag_ne_zero a (congrArg Subtype.val h0)
  have hy' : ∀ a, (y a : S.P) =
      Hull.flagVec ((frameMatrix hK' F).map S.K'.subtype) S.η F.h a := fun _ => rfl
  obtain ⟨-, -, hint, hTW⟩ := G.twistMatrix_spec hh hτσ hA hdiag hd hy' F.valuation_le_one
    fun c hc a => F.orthonormal c (fun b => hK' ▸ hc b) a
  have hΘi : ∀ a b, HasIntegralCoeffs S.w (twistMatrix σ h (frameMatrix hK' F) a b) :=
    fun a b u => by exact_mod_cast ((hint a b).1.coeff_le u).trans (hint a b).2
  -- Ring maps: the base series, the twist, the coefficients and their points.
  have hb : HasSubst G.base := hasSubst_of_constantCoeff_zero G.constantCoeff_base
  have hτs : HasSubst τ := hasSubst_of_constantCoeff_zero hτσ.2.1
  have hσs : HasSubst σ := hasSubst_of_constantCoeff_zero hτσ.2.2.2.1
  let Sb : MvPowerSeries (Fin S.j) S.P →+* MvPowerSeries (Fin G.n) S.P :=
    (substAlgHom hb).toRingHom
  have hSb : ∀ f, Sb f = subst G.base f := fun f => substAlgHom_apply hb f
  let Ψ : MvPowerSeries (Fin G.n) S.P →+* MvPowerSeries (Fin G.n) S.P :=
    (substAlgHom hτs).toRingHom.comp (MvPowerSeries.map (h : S.P →+* S.P))
  have hΨ : ∀ f, Ψ f = subst τ (MvPowerSeries.map (h : S.P →+* S.P) f) := fun f =>
    substAlgHom_apply hτs _
  let ι : (S.w.comap T.K'.subtype).valuationSubring →+* S.K' :=
    (Subfield.inclusion hK'.le).comp (algebraMap _ T.K')
  let φ : (S.w.comap T.K'.subtype).valuationSubring →+* MvPowerSeries (Fin S.j) S.P :=
    ((substAlgHom hσs).toRingHom.comp (MvPowerSeries.map (h : S.P →+* S.P))).comp
      (S.taylorK'.comp ι)
  have hφ : ∀ c, φ c = subst σ (MvPowerSeries.map (h : S.P →+* S.P) (S.taylorK' (ι c))) :=
    fun c => substAlgHom_apply hσs _
  let jA : (S.w.comap T.K'.subtype).valuationSubring →+* S.A :=
    { toFun := fun c => ⟨(ι c : S.P), S.mem_A_of_mem_K' (ι c).2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hcO : ∀ c, HasIntegralCoeffs S.w (S.taylorK' (ι c)) := fun c u =>
    (S.valuation_coeff_taylorK'_le _ u).trans ((Valuation.mem_valuationSubring_iff _ _).1 c.2)
  have hφi : ∀ c, HasIntegralCoeffs S.w (φ c) := fun c => by
    rw [hφ]
    exact (LargeField.gaussReduce_subst hτσ.2.2.1.1 hτσ.2.2.2.1
      ((hcO c).map_of_isometry (h : S.P →+* S.P) hh.1)).1
  -- The polynomial `Q`, over series with coefficients in the valuation ring of `P`.
  have hPV : MvPolynomial.map φ GO ∈
      Set.range (MvPolynomial.map (MvPowerSeries.map S.w.valuationSubring.subtype)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro f hf
    obtain ⟨u, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hf
    rw [MvPolynomial.coeff_map]
    exact LargeField.exists_map_subtype_eq (hφi _)
  obtain ⟨PV, hPV⟩ := hPV
  have hPVc : ∀ u, MvPowerSeries.map S.w.valuationSubring.subtype (PV.coeff u) = φ (GO.coeff u) :=
    fun u => by rw [← MvPolynomial.coeff_map, hPV, MvPolynomial.coeff_map]
  choose ΘV hΘV using fun a b => LargeField.exists_map_subtype_eq (hΘi a b)
  have hQ : MvPolynomial.map (MvPowerSeries.map S.w.valuationSubring.subtype)
      (Wound.linearSubst (Matrix.of ΘV) PV) =
      Wound.linearSubst (twistMatrix σ h (frameMatrix hK' F)) (MvPolynomial.map φ GO) := by
    rw [Wound.map_linearSubst, hPV,
      show (Matrix.of ΘV).map (MvPowerSeries.map S.w.valuationSubring.subtype) =
        twistMatrix σ h (frameMatrix hK' F) from Matrix.ext hΘV]
  -- The reduction of `Q`.
  have hM : (Matrix.of ΘV).map (MvPowerSeries.map (IsLocalRing.residue S.w.valuationSubring)) =
      (twistMatrix σ h (frameMatrix hK' F)).map (LargeField.gaussReduce S.w) := by
    ext a b
    rw [Matrix.map_apply, Matrix.map_apply, ← hΘV a b, LargeField.gaussReduce_map_subtype]
    rfl
  have hP : MvPolynomial.map (MvPowerSeries.map (IsLocalRing.residue S.w.valuationSubring)) PV =
      MvPolynomial.map ((LargeField.gaussTwist hτσ.2.2.1 hτσ.2.2.2.1 h.toRingEquiv
        hh.1).toRingHom.comp (S.gaussTaylorK' hK'))
        (MvPolynomial.map (IsLocalRing.residue (S.w.comap T.K'.subtype).valuationSubring) GO) := by
    refine MvPolynomial.ext _ _ fun u => ?_
    simp only [MvPolynomial.coeff_map]
    rw [← LargeField.gaussReduce_map_subtype, hPVc u, hφ]
    exact (LargeField.gaussTwist_gaussReduce hτσ.2.2.1 hτσ.2.2.2.1 h.toRingEquiv hh.1
      (f := S.taylorK' (ι (GO.coeff u))) (hcO _)).symm
  rw [← hM, ← hP, ← Wound.map_linearSubst]
  -- The value of `Q` is the twist of the Taylor series of `G(y)`.
  have hval : ∑ β ∈ (MvPolynomial.map (MvPowerSeries.map S.w.valuationSubring.subtype)
      (Wound.linearSubst (Matrix.of ΘV) PV)).support,
      subst G.base ((MvPolynomial.map (MvPowerSeries.map S.w.valuationSubring.subtype)
        (Wound.linearSubst (Matrix.of ΘV) PV)).coeff β) * G.taylor (∏ a, y a ^ β a) =
      Ψ (G.taylor (MvPolynomial.eval₂ jA y GO)) := by
    calc _ = MvPolynomial.eval₂ Sb (fun a => G.taylor (y a))
          (MvPolynomial.map (MvPowerSeries.map S.w.valuationSubring.subtype)
            (Wound.linearSubst (Matrix.of ΘV) PV)) := by
          rw [MvPolynomial.eval₂_eq']
          simp only [hSb, map_prod, map_pow]
      _ = MvPolynomial.eval₂ Sb (fun a => Ψ (G.taylor (y a))) (MvPolynomial.map φ GO) := by
          rw [hQ, eval₂_linearSubst]
          congr 1
          funext a
          rw [hΨ, hTW a]
          simp only [hSb]
      _ = _ := by
          rw [MvPolynomial.eval₂_map, ← RingHom.comp_apply Ψ G.taylor,
            MvPolynomial.eval₂_comp_left]
          congr 1
          refine RingHom.ext fun c => ?_
          simp only [RingHom.comp_apply]
          rw [hSb, hφ, hΨ]
          exact (subst_map_taylor_K' hτσ (ι c)).symm
  have hGy : S.w ((MvPolynomial.eval₂ jA y GO : S.A) : S.P) < 1 := by
    have e : ((MvPolynomial.eval₂ jA y GO : S.A) : S.P) = F.evalVec GO := by
      show S.A.subtype (MvPolynomial.eval₂ jA y GO) = _
      rw [MvPolynomial.eval₂_comp_left]
      rfl
    rw [e]
    exact hGO
  refine G.mem_map_reductionIdeal hK' F (y := y) (fun _ => rfl)
    (MvPolynomial.map (MvPowerSeries.map S.w.valuationSubring.subtype)
      (Wound.linearSubst (Matrix.of ΘV) PV))
    (fun β => by rw [MvPolynomial.coeff_map]; exact LargeField.hasIntegralCoeffs_map_subtype _)
    ?_ fun β => by
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, LargeField.gaussReduce_map_subtype]
  rw [hval, hΨ]
  have htb : IsUnitBounded S.w (G.taylor (MvPolynomial.eval₂ jA y GO)) :=
    isUnitBounded_of_le fun I => G.valuation_coeff_taylor_le _ I
  rw [(unitNorm_subst_map_of_isUnitPolydiscAutomorphism hτσ.1 hτσ.2.1 (h : S.P →+* S.P) hh.1
    htb).2]
  refine (unitNorm_le_of_forall
    (NNReal.coe_nonneg (S.w ((MvPolynomial.eval₂ jA y GO : S.A) : S.P))) fun t => ?_).trans_lt ?_
  · exact_mod_cast G.valuation_coeff_taylor_le _ t
  · exact_mod_cast hGy

/-- **The twist matrix carries the reduced relations on the Gauss residue.** For an isometry `h`
fixing `η(K)` with induced pair `(τ, σ)`, the reduction `Θ̄` of the twist matrix of the matrix of
`F` carries the reduced relations of `F` from `T₂ = σ̄ h̄ T₁` to the residue `T₁` of the Taylor
map of `K'`, on the Gauss residue `E`. The diagonal condition `hdiag` follows from
`T.P₀ ≤ S.P₀` and `Singularity.Hull.OrthonormalFlagFrame.diag_mem`. -/
theorem carries_twistMatrix (hh : IsIsometryFixing S.w (Set.range S.η) h)
    (hτσ : IsInducedPair S.w S.η S.mem_A G.taylor G.base h τ σ) (hdiag : ∀ a, F.A a a ∈ S.P₀) :
    Wound.Carries
      ((algebraMap (MvPowerSeries (Fin S.j) (LargeField.ResidueField S.w)) (GaussResidue S)).comp
        (S.gaussTaylorK' hK'))
      ((algebraMap (MvPowerSeries (Fin S.j) (LargeField.ResidueField S.w)) (GaussResidue S)).comp
        ((LargeField.gaussTwist hτσ.2.2.1 hτσ.2.2.2.1 h.toRingEquiv hh.1).toRingHom.comp
          (S.gaussTaylorK' hK')))
      F.reducedRelations
      (((twistMatrix σ h (frameMatrix hK' F)).map (LargeField.gaussReduce S.w)).map
        (algebraMap (MvPowerSeries (Fin S.j) (LargeField.ResidueField S.w)) (GaussResidue S))) := by
  rw [OrthonormalFlagFrame.reducedRelations_eq_inter_totalDegree]
  refine Wound.carries_inter_totalDegree_le F.N fun Gb hGb => ?_
  have h1 := Ideal.mem_map_of_mem (MvPolynomial.map
    (algebraMap (MvPowerSeries (Fin S.j) (LargeField.ResidueField S.w)) (GaussResidue S)))
    (linearSubst_twist_mem_map_reductionIdeal hK' F hh hτσ hdiag hGb)
  rw [Wound.map_linearSubst, MvPolynomial.map_map, Ideal.map_map,
    show (MvPolynomial.map (algebraMap (MvPowerSeries (Fin S.j) (LargeField.ResidueField S.w))
      (GaussResidue S))).comp (MvPolynomial.map (S.gaussTaylorK' hK')) =
      MvPolynomial.map ((algebraMap (MvPowerSeries (Fin S.j) (LargeField.ResidueField S.w))
        (GaussResidue S)).comp (S.gaussTaylorK' hK')) from
      RingHom.ext fun q => MvPolynomial.map_map _ _ q] at h1
  exact h1

end GenericFrameSetting

end Arc

end Singularity
