/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.GaussReduce

/-!
# The residue of the twist and of the Taylor map

This file is part 1b of step C3a of item F41 of the plan for Statement F (issue #1434). The residue
of a Gauss frame lives in power series over the residue field `κ` of the large field. This file
builds the residue `T₁` of a Taylor map and the residue `σR` of the twist `f ↦ σ(h(f))`, using the
reduction of series with integral coefficients (`Action/GaussReduce.lean`).

* The twist. For an automorphism `σ` of the closed unit polydisc fixing the origin and an isometry
  `h`, the map `f ↦ σ̄(h̄(f))` with `σ̄` the reduction of `σ` is a ring automorphism of `κ[[X]]`
  whose inverse comes from the inverse of `σ` (`Singularity.LargeField.gaussTwist`). It reduces
  `σ(h(f))` to `σ̄(h̄(f̄))` (`Singularity.LargeField.gaussTwist_gaussReduce`).
* The Taylor residue. A ring map `T` from a subfield `L` to series whose coefficients are at most
  the absolute value induces a ring map from the residue field of `L` to `κ[[X]]`
  (`Singularity.LargeField.gaussTaylor`), with constant term the residue inclusion.
* For a curve setting, the residue of the Taylor map of `K'` sends the residue of `u_i` to
  `ū_i + X_i` (`Singularity.Arc.CurveSetting.gaussTaylorK'_res_u`), and the residue field of `P`
  is algebraically closed of characteristic `p`, so perfect.

## Main definitions

* `Singularity.LargeField.gaussTwist`, `Singularity.LargeField.gaussTaylor`,
  `Singularity.Arc.CurveSetting.gaussTaylorK'`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal IsLocalRing

universe u

noncomputable section

namespace Singularity

namespace LargeField

open Polydisc

section Twist

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {σ : ι → MvPowerSeries ι P} (hσ : IsUnitPolydiscAutomorphism w σ)
  (hσ0 : ∀ i, constantCoeff (σ i) = 0) (h : P ≃+* P) (hh : ∀ x, w ((h : P →+* P) x) = w x)

theorem resMap_resMap_symm (hh' : ∀ x, w ((h.symm : P →+* P) x) = w x) (c : ResidueField w) :
    resMap (h : P →+* P) hh (resMap (h.symm : P →+* P) hh' c) = c := by
  obtain ⟨x, -, rfl⟩ := exists_res_eq (v := w) c
  rw [resMap_res, resMap_res]
  congr 1
  exact h.apply_symm_apply x

theorem resMap_symm_resMap (hh' : ∀ x, w ((h.symm : P →+* P) x) = w x) (c : ResidueField w) :
    resMap (h.symm : P →+* P) hh' (resMap (h : P →+* P) hh c) = c := by
  obtain ⟨x, -, rfl⟩ := exists_res_eq (v := w) c
  rw [resMap_res, resMap_res]
  congr 1
  exact h.symm_apply_apply x

omit [Fintype ι] [DecidableEq ι] in
theorem map_resMap_map_resMap_symm (hh' : ∀ x, w ((h.symm : P →+* P) x) = w x)
    (f : MvPowerSeries ι (ResidueField w)) :
    map (resMap (h : P →+* P) hh) (map (resMap (h.symm : P →+* P) hh') f) = f := by
  ext u
  rw [coeff_map, coeff_map, resMap_resMap_symm]

/-- **The residue of the twist.** For an automorphism `σ` of the closed unit polydisc fixing the
origin and an isometry `h`, the map `f ↦ σ̄(h̄(f))` of power series over the residue field, with
`σ̄` the reduction of `σ`. It is a ring automorphism, with inverse `g ↦ h̄⁻¹(c̄(g))` for the
inverse `c` of `σ`. -/
def gaussTwist : MvPowerSeries ι (ResidueField w) ≃+* MvPowerSeries ι (ResidueField w) :=
  have hc := hσ.exists_inverse hσ0
  have hh' : ∀ x, w ((h.symm : P →+* P) x) = w x := fun x => by
    rw [← hh]
    exact congrArg w (h.apply_symm_apply x)
  RingEquiv.ofRingHom
    ((substAlgHom (hasSubst_gaussReduce hσ0)).toRingHom.comp (map (resMap (h : P →+* P) hh)))
    ((map (resMap (h.symm : P →+* P) hh')).comp
      (substAlgHom (hasSubst_gaussReduce hc.choose_spec.2.1)).toRingHom)
    (by
      obtain ⟨hci, hc0, -, hσc⟩ := hc.choose_spec
      refine RingHom.ext fun g => ?_
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply,
        RingHom.id_apply, map_resMap_map_resMap_symm]
      rw [subst_comp_subst_apply (hasSubst_gaussReduce hc0) (hasSubst_gaussReduce hσ0)]
      have hX : (fun i => subst (fun i => gaussReduce w (σ i)) (gaussReduce w (hc.choose i))) =
          X := funext fun i => by
        rw [← (gaussReduce_subst hσ.1 hσ0 (hci i)).2, hσc, ← map_X w.valuationSubring.subtype,
          gaussReduce_map_subtype, map_X]
      rw [hX, subst_self]
      rfl)
    (by
      obtain ⟨hci, hc0, hcσ, -⟩ := hc.choose_spec
      refine RingHom.ext fun f => ?_
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply,
        RingHom.id_apply]
      rw [subst_comp_subst_apply (hasSubst_gaussReduce hσ0) (hasSubst_gaussReduce hc0)]
      have hX : (fun i => subst (fun i => gaussReduce w (hc.choose i)) (gaussReduce w (σ i))) =
          X := funext fun i => by
        rw [← (gaussReduce_subst hci hc0 (hσ.1 i)).2, hcσ, ← map_X w.valuationSubring.subtype,
          gaussReduce_map_subtype, map_X]
      rw [hX, subst_self]
      ext u
      rw [id, coeff_map, coeff_map, resMap_symm_resMap])

theorem gaussTwist_apply (f : MvPowerSeries ι (ResidueField w)) :
    gaussTwist hσ hσ0 h hh f =
      subst (fun i => gaussReduce w (σ i)) (map (resMap (h : P →+* P) hh) f) := by
  exact substAlgHom_apply (hasSubst_gaussReduce hσ0) _

/-- **The twist on reductions.** The residue of the twist reduces `σ(h(f))` to `σ̄(h̄(f̄))`. -/
theorem gaussTwist_gaussReduce {f : MvPowerSeries ι P} (hf : HasIntegralCoeffs w f) :
    gaussTwist hσ hσ0 h hh (gaussReduce w f) = gaussReduce w (subst σ (map (h : P →+* P) f)) := by
  rw [gaussTwist_apply, (gaussReduce_subst hσ.1 hσ0 (hf.map (h : P →+* P) hh)).2,
    gaussReduce_map _ hh]

/-- The constant term of the residue of the twist is moved by `h̄`. -/
theorem constantCoeff_gaussTwist (f : MvPowerSeries ι (ResidueField w)) :
    constantCoeff (gaussTwist hσ hσ0 h hh f) = resMap (h : P →+* P) hh (constantCoeff f) := by
  rw [gaussTwist_apply, constantCoeff_subst_of_constantCoeff_zero (hasSubst_gaussReduce hσ0)
    (fun i => by rw [constantCoeff_gaussReduce, hσ0, res_zero]), constantCoeff_map]

end Twist

section Taylor

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {ι : Type*} {L : Subfield P}
  (tay : L →+* MvPowerSeries ι P) (htay : ∀ x u, w (coeff u (tay x)) ≤ w x)

include htay

theorem hasIntegralCoeffs_tay (x : (w.comap L.subtype).valuationSubring) :
    HasIntegralCoeffs w (tay (x : L)) := fun u =>
  (htay x u).trans ((Valuation.mem_valuationSubring_iff _ _).1 x.2)

/-- **The residue of a Taylor map.** A ring map `T` from a subfield `L` to series whose coefficients
are at most the absolute value induces the ring map `x̄ ↦ T(x)‾` from the residue field of `L`. -/
def gaussTaylor : ResidueField (w.comap L.subtype) →+* MvPowerSeries ι (ResidueField w) :=
  Ideal.Quotient.lift _
    { toFun := fun x => gaussReduce w (tay (x : L))
      map_one' := by simp only [OneMemClass.coe_one, map_one, gaussReduce_one]
      map_mul' := fun x y => by
        simp only [MulMemClass.coe_mul, map_mul]
        exact gaussReduce_mul (hasIntegralCoeffs_tay tay htay x) (hasIntegralCoeffs_tay tay htay y)
      map_zero' := by simp only [ZeroMemClass.coe_zero, map_zero, gaussReduce_zero]
      map_add' := fun x y => by
        simp only [AddMemClass.coe_add, map_add]
        exact gaussReduce_add (hasIntegralCoeffs_tay tay htay x)
          (hasIntegralCoeffs_tay tay htay y) }
    fun x hx => by
      ext u
      change coeff u (gaussReduce w (tay (x : L))) = coeff u 0
      rw [coeff_gaussReduce, map_zero, res_eq_zero_iff (hasIntegralCoeffs_tay tay htay x u)]
      exact (htay x u).trans_lt ((Valuation.mem_maximalIdeal_iff _ _).1 hx)

theorem gaussTaylor_residue (x : (w.comap L.subtype).valuationSubring) :
    gaussTaylor tay htay (residue _ x) = gaussReduce w (tay (x : L)) :=
  rfl

theorem gaussTaylor_res {x : L} (hx : w x ≤ 1) :
    gaussTaylor tay htay (res (w.comap L.subtype) x) = gaussReduce w (tay x) := by
  rw [res_of_le_one (v := w.comap L.subtype) hx]
  rfl

/-- The constant term of the residue of a Taylor map with constant terms the identity is the
residue inclusion. -/
theorem constantCoeff_gaussTaylor (htay0 : ∀ x, constantCoeff (tay x) = x)
    (e : ResidueField (w.comap L.subtype)) :
    constantCoeff (gaussTaylor tay htay e) = resMap L.subtype (valuation_subtype_apply w L) e := by
  obtain ⟨x, rfl⟩ := residue_surjective e
  rw [gaussTaylor_residue, constantCoeff_gaussReduce, htay0, ← res_coe, resMap_res]
  rfl

end Taylor

end LargeField

namespace Arc

namespace CurveSetting

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0} (S : CurveSetting k p v)

instance isAlgClosed_residueField : IsAlgClosed (LargeField.ResidueField S.w) :=
  haveI := S.isLarge.isAlgClosed
  LargeField.isAlgClosed_residueField

instance charP_residueField : CharP (LargeField.ResidueField S.w) p :=
  charP_residueField_valuationSubring S.w

/-- The residue field of the large field is perfect. -/
theorem perfectRing_residueField : PerfectRing (LargeField.ResidueField S.w) p :=
  inferInstance

/-- The residue of the Taylor map of `K'`, on the residue field of any subfield `L` equal to `K'`. -/
def gaussTaylorK' {L : Subfield S.P} (hL : L = S.K') :
    LargeField.ResidueField (S.w.comap L.subtype) →+*
      MvPowerSeries (Fin S.j) (LargeField.ResidueField S.w) :=
  LargeField.gaussTaylor (S.taylorK'.comp (Subfield.inclusion hL.le)) fun x u =>
    S.valuation_coeff_taylorK'_le _ u

/-- The constant term of the residue of the Taylor map of `K'` is the residue inclusion. -/
theorem constantCoeff_gaussTaylorK' {L : Subfield S.P} (hL : L = S.K')
    (e : LargeField.ResidueField (S.w.comap L.subtype)) :
    constantCoeff (S.gaussTaylorK' hL e) =
      LargeField.resMap L.subtype (LargeField.valuation_subtype_apply S.w L) e :=
  LargeField.constantCoeff_gaussTaylor (S.taylorK'.comp (Subfield.inclusion hL.le)) _
    (fun x => S.constantCoeff_taylorK' _) e

/-- **The residue of the Taylor map on the `p`-basis.** The residue of the Taylor map of `K'`
sends the residue of `u_i` to `ū_i + X_i`. -/
theorem gaussTaylorK'_res_u {L : Subfield S.P} (hL : L = S.K') (i : Fin S.j) :
    S.gaussTaylorK' hL (LargeField.res (S.w.comap L.subtype) ⟨S.u i, hL ▸ (S.u i).2⟩) =
      C (LargeField.res S.w (S.u i)) + X i := by
  have hu : S.w (S.u i) ≤ 1 := (S.isOrthonormalPBasis_u.2 i).le
  refine (LargeField.gaussTaylor_res (S.taylorK'.comp (Subfield.inclusion hL.le))
    (fun x u => S.valuation_coeff_taylorK'_le _ u) (x := ⟨S.u i, hL ▸ (S.u i).2⟩) hu).trans ?_
  show LargeField.gaussReduce S.w (S.taylorK' (S.u i)) = _
  rw [taylorK', S.isOrthonormalPBasis_u.isRingPBasis.taylorMap_coord S.K'.subtype i]
  exact LargeField.gaussReduce_C_add_X hu i

end CurveSetting

end Arc

end Singularity
