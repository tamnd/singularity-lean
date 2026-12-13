/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.Transport
import Singularity.Flows.Proof.Large.Residue
import Singularity.Flows.Proof.Level.Isometric.TaylorBasis

/-!
# The residue of series with integral coefficients

This file is part 1 of step C3a of item F41 of the plan for Statement F (issue #1434). The residue
of a Gauss frame lives in power series over the residue field `κ` of the large field. This file
reduces series with integral coefficients to `κ`, and builds the three maps of the residue: the
residue `T₁` of a Taylor map, the residue `σR` of the twist `f ↦ σ(h(f))` and the residue map `h̄`
of an isometry.

* Residue maps. A ring map of valued fields keeping absolute values induces a map `h̄` of residue
  fields (`Singularity.LargeField.resMap`) with `h̄(res x) = res(h x)`.
* Reduction. The reduction of a series takes the residues of its coefficients
  (`Singularity.LargeField.gaussReduce`). On series with integral coefficients it is additive and
  multiplicative, commutes with substitutions without constant terms and with isometries
  (`Singularity.LargeField.gaussReduce_subst`, `Singularity.LargeField.gaussReduce_map`). All of
  this comes from the series over the valuation ring.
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

* `Singularity.LargeField.resMap`, `Singularity.LargeField.gaussReduce`,
  `Singularity.LargeField.gaussTwist`, `Singularity.LargeField.gaussTaylor`,
  `Singularity.Arc.CurveSetting.gaussTaylorK'`.
-/

open MvPowerSeries NNReal IsLocalRing

universe u

noncomputable section

namespace Singularity

namespace LargeField

open Polydisc

section Map

variable {K K' : Type*} [Field K] [Field K'] {v : Valuation K ℝ≥0} {v' : Valuation K' ℝ≥0}

/-- The map of residue fields of a ring map of valued fields keeping absolute values. -/
def resMap (φ : K →+* K') (hφ : ∀ x, v' (φ x) = v x) : ResidueField v →+* ResidueField v' :=
  haveI := isLocalHom_valuationSubringMap φ one_ne_zero fun x => by rw [hφ, pow_one]
  ResidueField.map (valuationSubringMap φ fun x => by rw [hφ, pow_one])

/-- The residue map takes the residue of `x` to the residue of `φ(x)`. -/
theorem resMap_res (φ : K →+* K') (hφ : ∀ x, v' (φ x) = v x) (x : K) :
    resMap φ hφ (res v x) = res v' (φ x) := by
  by_cases hx : v x ≤ 1
  · rw [res_of_le_one hx, res_of_le_one (by rwa [hφ])]
    rfl
  · have hx' : ¬ v' (φ x) ≤ 1 := by rwa [hφ]
    simp only [res, hx, hx', dite_false, map_zero]

theorem valuation_subtype_apply (w : Valuation K ℝ≥0) (L : Subfield K) (x : L) :
    w (L.subtype x) = w.comap L.subtype x :=
  rfl

end Map

section Gauss

variable {P : Type*} [Field P] (w : Valuation P ℝ≥0) {ι : Type*}

/-- The reduction of a series: the series of the residues of its coefficients. -/
def gaussReduce (f : MvPowerSeries ι P) : MvPowerSeries ι (ResidueField w) :=
  fun u => res w (coeff u f)

variable {w}

theorem coeff_gaussReduce (f : MvPowerSeries ι P) (u : ι →₀ ℕ) :
    coeff u (gaussReduce w f) = res w (coeff u f) :=
  rfl

theorem constantCoeff_gaussReduce (f : MvPowerSeries ι P) :
    constantCoeff (gaussReduce w f) = res w (constantCoeff f) := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]
  rfl

/-- On series over the valuation ring, the reduction is the map of residues. -/
theorem gaussReduce_map_subtype (f : MvPowerSeries ι w.valuationSubring) :
    gaussReduce w (map w.valuationSubring.subtype f) = map (residue w.valuationSubring) f := by
  ext u
  rw [coeff_gaussReduce, coeff_map, coeff_map]
  exact res_coe _

theorem hasIntegralCoeffs_map_subtype (f : MvPowerSeries ι w.valuationSubring) :
    HasIntegralCoeffs w (map w.valuationSubring.subtype f) := fun u => by
  rw [coeff_map]
  exact (Valuation.mem_valuationSubring_iff w _).1 (coeff u f).2

/-- A series with integral coefficients comes from a series over the valuation ring. -/
theorem exists_map_subtype_eq {f : MvPowerSeries ι P} (hf : HasIntegralCoeffs w f) :
    ∃ f' : MvPowerSeries ι w.valuationSubring, map w.valuationSubring.subtype f' = f :=
  ⟨fun u => ⟨coeff u f, (Valuation.mem_valuationSubring_iff w _).2 (hf u)⟩, by ext u; rfl⟩

theorem gaussReduce_add {f g : MvPowerSeries ι P} (hf : HasIntegralCoeffs w f)
    (hg : HasIntegralCoeffs w g) : gaussReduce w (f + g) = gaussReduce w f + gaussReduce w g := by
  ext u
  simp only [map_add, coeff_gaussReduce]
  exact res_add (hf u) (hg u)

theorem gaussReduce_mul {f g : MvPowerSeries ι P} (hf : HasIntegralCoeffs w f)
    (hg : HasIntegralCoeffs w g) : gaussReduce w (f * g) = gaussReduce w f * gaussReduce w g := by
  obtain ⟨f, rfl⟩ := exists_map_subtype_eq hf
  obtain ⟨g, rfl⟩ := exists_map_subtype_eq hg
  rw [← map_mul, gaussReduce_map_subtype, gaussReduce_map_subtype, gaussReduce_map_subtype,
    map_mul]

theorem gaussReduce_one : gaussReduce w (1 : MvPowerSeries ι P) = 1 := by
  rw [← map_one (map (σ := ι) w.valuationSubring.subtype), gaussReduce_map_subtype, map_one]

theorem gaussReduce_zero : gaussReduce w (0 : MvPowerSeries ι P) = 0 := by
  ext u
  rw [coeff_gaussReduce, map_zero, map_zero, res_zero]

/-- The reduction of `c + X_i` is `c̄ + X_i` for integral `c`. -/
theorem gaussReduce_C_add_X [DecidableEq ι] {c : P} (hc : w c ≤ 1) (i : ι) :
    gaussReduce w (C c + X i) = C (res w c) + X i := by
  rw [show C c + X i = map w.valuationSubring.subtype (C ⟨c, hc⟩ + X i) by simp,
    gaussReduce_map_subtype, map_add, map_C, map_X, res_of_le_one hc]

/-- **Reduction and substitution.** For integral series `a_i` without constant terms and an
integral series `f`, the substitution `f(a)` is integral and reduces to `f̄(ā)`. -/
theorem gaussReduce_subst {κ : Type*} [Finite κ] {a : κ → MvPowerSeries ι P}
    (ha : ∀ i, HasIntegralCoeffs w (a i)) (ha0 : ∀ i, constantCoeff (a i) = 0)
    {f : MvPowerSeries κ P} (hf : HasIntegralCoeffs w f) :
    HasIntegralCoeffs w (subst a f) ∧
      gaussReduce w (subst a f) = subst (fun i => gaussReduce w (a i)) (gaussReduce w f) := by
  choose a' ha' using fun i => exists_map_subtype_eq (ha i)
  obtain rfl : a = fun i => map w.valuationSubring.subtype (a' i) := funext fun i => (ha' i).symm
  obtain ⟨f, rfl⟩ := exists_map_subtype_eq hf
  have h0 : ∀ i, constantCoeff (a' i) = 0 := fun i => by simpa [constantCoeff_map] using ha0 i
  have hs := (map_subst (hasSubst_of_constantCoeff_zero h0) (h := w.valuationSubring.subtype) f).symm
  refine ⟨by rw [hs]; exact hasIntegralCoeffs_map_subtype _, ?_⟩
  rw [hs]
  simp only [gaussReduce_map_subtype]
  exact map_subst (hasSubst_of_constantCoeff_zero h0) f

variable {w' : Valuation P ℝ≥0}

/-- **Reduction and isometries.** Reduction commutes with moving coefficients by a ring map
keeping absolute values. -/
theorem gaussReduce_map (h : P →+* P) (hh : ∀ x, w' (h x) = w x) (f : MvPowerSeries ι P) :
    gaussReduce w' (map h f) = map (resMap h hh) (gaussReduce w f) := by
  ext u
  simp only [coeff_gaussReduce, coeff_map]
  rw [resMap_res]

theorem hasSubst_gaussReduce {κ : Type*} [Finite κ] {a : κ → MvPowerSeries ι P}
    (ha0 : ∀ i, constantCoeff (a i) = 0) : HasSubst fun i => gaussReduce w (a i) :=
  hasSubst_of_constantCoeff_zero fun i => by rw [constantCoeff_gaussReduce, ha0, res_zero]

end Gauss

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

/-- The residue of the Taylor map of `K'`. -/
def gaussTaylorK' :
    LargeField.ResidueField (S.w.comap S.K'.subtype) →+*
      MvPowerSeries (Fin S.j) (LargeField.ResidueField S.w) :=
  LargeField.gaussTaylor S.taylorK' S.valuation_coeff_taylorK'_le

/-- The constant term of the residue of the Taylor map of `K'` is the residue inclusion. -/
theorem constantCoeff_gaussTaylorK' (e : LargeField.ResidueField (S.w.comap S.K'.subtype)) :
    constantCoeff (S.gaussTaylorK' e) = LargeField.resMap S.K'.subtype (LargeField.valuation_subtype_apply S.w S.K') e :=
  LargeField.constantCoeff_gaussTaylor _ _ S.constantCoeff_taylorK' e

/-- **The residue of the Taylor map on the `p`-basis.** The residue of the Taylor map of `K'`
sends the residue of `u_i` to `ū_i + X_i`. -/
theorem gaussTaylorK'_res_u (i : Fin S.j) :
    S.gaussTaylorK' (LargeField.res (S.w.comap S.K'.subtype) (S.u i)) =
      C (LargeField.res S.w (S.u i)) + X i := by
  have hu : S.w (S.u i) ≤ 1 := (S.isOrthonormalPBasis_u.2 i).le
  rw [gaussTaylorK', LargeField.gaussTaylor_res _ _ hu, taylorK',
    S.isOrthonormalPBasis_u.isRingPBasis.taylorMap_coord S.K'.subtype i]
  exact LargeField.gaussReduce_C_add_X hu i

end CurveSetting

end Arc

end Singularity
