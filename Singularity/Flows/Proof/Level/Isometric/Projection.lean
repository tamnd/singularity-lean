/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.IsometricDefs
import Singularity.Flows.Proof.Level.Isometric.OpenSurjective

/-!
# The base series of Taylor data

This file proves the step `Singularity.Model.TaylorDataProjectionSurjective` of item F26 of the
plan for Statement F (issue #1434), as part e of step F26-9, from one hypothesis. The base
series of Taylor data keep sup norms and reach every point of the open unit polydisc of a big
extension at a point of the open unit polydisc, provided the first `j` components of the
coordinate change `c` of the Taylor data do so (`TaylorData.CoordinateChangeSurjective`).

This hypothesis (#1434 comments 7612876691, 7614324430) holds for all Taylor data: part f of step
F26-9 proves it in `Singularity/Flows/Proof/Level/Isometric/CoordinateChange.lean`
(`Singularity.Model.taylorDataCoordinateChangeSurjective`, #1434 comment 7616284408), and
`Singularity.Model.taylorDataProjectionSurjective_holds` there gives the step without it. The
fields of Taylor data alone allow a component `c_m` all of whose coefficients have absolute value
below `1`; the proof uses that `c` comes from Taylor expansions along the orthonormal `p`-basis `ε`.
The route through an integral right inverse of the linear part of `c` (step F26-15) is dropped,
since that step is false in general (#1434 comment 7614240019).

## Main definitions

* `Singularity.Model.castVars`: the base variables `X_(castLE m)` as series in all variables.
* `Singularity.Model.LevelTower.ξBase`: the evaluation at the generic point of a level tower on
  the bounded series in the base variables.
* `Singularity.Model.LevelTower.TaylorData.CoordinateChangeSurjective`: over every big extension,
  the first `j` components of the coordinate change `c` are open surjective.
* `Singularity.Model.TaylorDataCoordinateChangeSurjective`: this holds for all Taylor data of level
  towers, the hypothesis of `taylorDataProjectionSurjective`, proved in `CoordinateChange.lean`.

## Main results

* `Singularity.Model.LevelTower.TaylorData.base_eq_subst_translate`: the base series are the
  translates `W(x + X) - W(x)` of the quotient coordinates at the generic point `x`, followed by
  the coordinate change `c`.
* `Singularity.Model.LevelTower.TaylorData.isOpenSurjective_base`: over a big extension where the
  first `j` components of `c` are open surjective, the base series map the open unit polydisc
  onto the open unit polydisc.
* `Singularity.Model.LevelTower.TaylorData.projectionSurjective`: under
  `CoordinateChangeSurjective`, the base series of Taylor data keep sup norms and reach every
  point of the open unit polydisc.
* `Singularity.Model.taylorDataProjectionSurjective`: the step `TaylorDataProjectionSurjective`,
  under the hypothesis `TaylorDataCoordinateChangeSurjective`.

## Proof

The base coordinate `u_i` is the value `ξ(W_i)` of the quotient coordinate at the generic point.
On `KKj` the Taylor map `taylor` is the Taylor map `tayj` followed by `c`, and `tayj(ξ(f))` is the
expansion `∑_I ξ(D^(I) f) X^I` (compare `Singularity.Model.LevelTower.tayj_comp_ξHomKKj`), since
both are ring maps with the same constant terms and the same values on the variables. So the base
series are the first `j` components of `c` substituted into the translates of `W` at `ξ`. The
quotient coordinates come from an Artin-Schreier tower, so over every big extension the
translates are open surjective
(`Singularity.Polydisc.IsArtinSchreierTower.isOpenSurjective_translateFamily`), and so are the
first `j` components of `c` by the hypothesis. Over the big extension `E` itself, open
surjective families with integral coefficients and constant terms `0` keep sup norms
(`Singularity.Polydisc.unitNorm_subst_of_isOpenSurjective`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Model

open Polydisc Hull PowerSeriesModel

section Cast

variable {Q : Type*} [Field Q] {n j : ℕ} (hj : j ≤ n)

/-- The base variables `X_(castLE m)` as series in all `n` variables. -/
def castVars (m : Fin j) : MvPowerSeries (Fin n) Q :=
  X (Fin.castLE hj m)

variable {hj}

theorem hasIntegralCoeffs_castVars (v : Valuation Q ℝ≥0) (m : Fin j) :
    HasIntegralCoeffs v (castVars hj m : MvPowerSeries (Fin n) Q) := fun u =>
  LineFlows.valuation_coeff_X_le_one v _ u

theorem constantCoeff_castVars (m : Fin j) :
    constantCoeff (castVars hj m : MvPowerSeries (Fin n) Q) = 0 :=
  constantCoeff_X _

theorem map_castVars {Q' : Type*} [Field Q'] (φ : Q →+* Q') :
    (fun m => MvPowerSeries.map φ (castVars hj m : MvPowerSeries (Fin n) Q)) = castVars hj := by
  funext m
  exact map_X φ _

/-- The base variables map the open unit polydisc onto the open unit polydisc. -/
theorem isOpenSurjective_castVars (v : Valuation Q ℝ≥0) :
    IsOpenSurjective v (castVars hj : Fin j → MvPowerSeries (Fin n) Q) := by
  intro z hz
  refine ⟨fun l => if h : (l : ℕ) < j then z ⟨l, h⟩ else 0, fun l => ?_, fun m => ?_⟩
  · dsimp only
    split_ifs with h
    · exact hz _
    · rw [map_zero]
      exact zero_lt_one
  · have hm : ((Fin.castLE hj m : Fin n) : ℕ) < j := m.isLt
    have h := hasValueAt_X (w := v) (fun l : Fin n => if h : (l : ℕ) < j then z ⟨l, h⟩ else 0)
      (Fin.castLE hj m)
    simp only [hm, ↓reduceDIte] at h
    exact h

end Cast

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}

namespace LevelTower

variable {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p] (L : LevelTower S hj W E)

theorem castVars_spec (m : Fin j) :
    HasIntegralCoeffs w (castVars hj m : MvPowerSeries (Fin n) P) ∧
      constantCoeff (castVars hj m : MvPowerSeries (Fin n) P) = 0 :=
  ⟨hasIntegralCoeffs_castVars w m, constantCoeff_castVars m⟩

/-- The evaluation at the generic point on the bounded series in the base variables. -/
def ξBase : unitBoundedSubring (Fin j) w →+* E.Q :=
  L.ξHom.comp (substBounded (castVars hj) castVars_spec)

/-- The generic point is contractive. -/
theorem isContractiveEval_ξHom : IsContractiveEval E.val L.ξHom where
  valuation_le f := (L.valuation_ξ ⟨f.1, f.2⟩).le
  le_valuation f := by
    have h := LineFlows.coeff_le_gaussNorm w (f := f.1) f.2 0
    rw [coeff_zero_eq_constantCoeff_apply] at h
    have h2 : (E.val (L.ξHom f) : ℝ) = unitNorm w f.1 := L.valuation_ξ ⟨f.1, f.2⟩
    exact_mod_cast h.trans h2.symm.le

theorem isContractiveEval_ξBase : IsContractiveEval E.val L.ξBase :=
  L.isContractiveEval_ξHom.comp_substBounded _ castVars_spec

namespace TaylorData

variable {L} (Y : L.TaylorData)

/-- **The hypothesis of F26-9e** (#1434 comments 7612876691, 7614324430). Over every big
extension, the first `j` components of the coordinate change `c` map the open unit polydisc onto
the open unit polydisc. The fields of Taylor data alone do not give it, since they allow a
component `c_m` all of whose coefficients have absolute value below `1`; it holds since `c` comes
from Taylor expansions along the orthonormal `p`-basis `ε`, which is
`Singularity.Model.LevelTower.TaylorData.coordinateChangeSurjective` (F26-9f, #1434 comment
7616284408). -/
def CoordinateChangeSurjective : Prop :=
  ∀ E' : BigIsometricExtension k E.val, IsOpenSurjective E'.val fun m : Fin j =>
    MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.c (Fin.castLE hj m))

variable [Fact p.Prime] [CharP P p] [PerfectRing P p]

/-- The Taylor map of `KKj` of Taylor data after `ξ` is the expansion
`f ↦ ∑_I ξ(D^(I) f) X^I`. -/
theorem tayj_comp_ξHomKKj :
    Y.tayj.comp L.ξHomKKj = (MvPowerSeries.map L.ξHom).comp hasseUnitBounded := by
  have := L.charP_KKj
  have : CharP E.Q p := (expChar_prime_iff (R := E.Q) (Fact.out : p.Prime)).mp inferInstance
  have : CharP (unitBoundedSubring (Fin n) w) p := charP_unitBoundedSubring
  refine ringHom_mvPowerSeries_ext_of_mem mem_frobeniusAdjoin_unitBoundedSubring (fun f => ?_)
    fun i => ?_
  · change constantCoeff (Y.tayj (L.ξHomKKj f)) =
      constantCoeff (MvPowerSeries.map L.ξHom (hasseUnitBounded f))
    rw [Y.constantCoeff_tayj, constantCoeff_map, constantCoeff_hasseUnitBounded, L.coe_ξHomKKj]
  · change Y.tayj (L.ξHomKKj ⟨X i, isUnitBounded_X i⟩) =
      MvPowerSeries.map L.ξHom (hasseUnitBounded ⟨X i, isUnitBounded_X i⟩)
    rw [L.ξHomKKj_X, Y.tayj_εj, hasseUnitBounded_X, map_add, map_C, map_X, L.ξHom_X]

/-- **The base series are translates.** The base series are the translates `W(x + X) - W(x)` of
the quotient coordinates at the generic point, followed by the coordinate change `c`. -/
theorem base_eq_subst_translate (hWi : ∀ m, HasIntegralCoeffs w (W m)) (i : Fin j) :
    Y.base i = subst Y.c (subst (castVars hj : Fin j → MvPowerSeries (Fin n) E.Q)
      (translateFamily L.ξBase
        (fun m => (⟨W m, (hWi m).isUnitBounded⟩ : unitBoundedSubring (Fin j) w)) i)) := by
  have : CharP E.Q p := (expChar_prime_iff (R := E.Q) (Fact.out : p.Prime)).mp inferInstance
  have hc : HasSubst Y.c := hasSubst_of_constantCoeff_zero Y.constantCoeff_c
  let g : Fin j → unitBoundedSubring (Fin j) w := fun m => ⟨W m, (hWi m).isUnitBounded⟩
  let f : unitBoundedSubring (Fin n) w := substBounded (castVars hj) castVars_spec (g i)
  have hu : (L.u i : E.Q) = L.ξHom f := L.u_eq i ⟨f.1, f.2⟩
    (coe_substBounded (castVars hj) castVars_spec (g i))
  have hx : ((L.ξHomKKj f : L.KKj) : E.Q) ∈ L.KK := by
    rw [L.coe_ξHomKKj, ← hu]
    exact L.K'_le (L.u i).2
  have h1 : Y.taylor ⟨L.u i, L.K'_le (L.u i).2⟩ = subst Y.c (Y.tayj (L.ξHomKKj f)) := by
    rw [← Y.taylor_eq _ hx]
    congr 1
    exact Subtype.ext (by rw [L.coe_ξHomKKj, hu])
  have h2 : Y.tayj (L.ξHomKKj f) = translate L.ξHom f :=
    DFunLike.congr_fun Y.tayj_comp_ξHomKKj f
  have hfam : (translateFamily L.ξHom fun m =>
      substBounded (castVars hj) castVars_spec
        (⟨X m, Singularity.isUnitBounded_X m⟩ : unitBoundedSubring (Fin j) w)) =
      castVars hj := by
    funext m
    have hX : substBounded (castVars hj) castVars_spec
        (⟨X m, Singularity.isUnitBounded_X m⟩ : unitBoundedSubring (Fin j) w) =
        ⟨X (Fin.castLE hj m), Singularity.isUnitBounded_X _⟩ :=
      Subtype.ext (substBounded_X _ _ m)
    show translateFamily _ _ m = X (Fin.castLE hj m)
    simp only [translateFamily]
    rw [hX, translate_X, add_sub_cancel_left]
  have h3 := translateFamily_substBounded (p := p) L.ξHom (castVars hj) castVars_spec g i
  rw [hfam] at h3
  have hC : subst Y.c (C (L.ξHom f) : MvPowerSeries (Fin n) E.Q) = C (L.ξHom f) := subst_C _
  rw [Y.base_eq i, h1, h2, hu, ← hC, ← subst_sub hc]
  exact congrArg (subst Y.c) h3

/-- The base series have integral coefficients. -/
theorem hasIntegralCoeffs_base (hWi : ∀ m, HasIntegralCoeffs w (W m)) (i : Fin j) :
    HasIntegralCoeffs E.val (Y.base i) := by
  rw [Y.base_eq_subst_translate hWi i]
  intro u
  exact LineFlows.coeff_subst_le E.val Y.constantCoeff_c Y.valuation_coeff_c_le
    (LineFlows.coeff_subst_le E.val constantCoeff_castVars (hasIntegralCoeffs_castVars E.val)
      (L.isContractiveEval_ξBase.hasIntegralCoeffs_translateFamily _ hWi i)) u

omit [Fact p.Prime] [CharP P p] [PerfectRing P p] in
/-- The base series have constant terms `0`. -/
theorem constantCoeff_base (i : Fin j) : constantCoeff (Y.base i) = 0 := by
  rw [Y.base_eq i, map_sub, Y.constantCoeff_taylor, constantCoeff_C, sub_self]

/-- **Open surjectivity.** Over a big extension where the first `j` components of `c` are open
surjective, the base series map the open unit polydisc onto the open unit polydisc. -/
theorem isOpenSurjective_base {r : ℕ} (hWt : IsArtinSchreierTower w p r W)
    (E' : BigIsometricExtension k E.val) [CharP E'.Q p]
    (hc : IsOpenSurjective E'.val fun m : Fin j =>
      MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.c (Fin.castLE hj m))) :
    IsOpenSurjective E'.val fun i => MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.base i) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hWi := hWt.hasIntegralCoeffs hp
  have := E'.isLarge.isAlgClosed
  have hsc := E'.isLarge.isSphericallyComplete
  set φ : E.Q →+* E'.Q := (E'.i : E.Q →+* E'.Q)
  have hψ : IsContractiveEval E'.val (φ.comp L.ξBase) :=
    L.isContractiveEval_ξBase.comp_isometry φ E'.val_i
  let g : Fin j → unitBoundedSubring (Fin j) w := fun m => ⟨W m, (hWi m).isUnitBounded⟩
  have hT : IsOpenSurjective E'.val (translateFamily (φ.comp L.ξBase) g) :=
    hWt.isOpenSurjective_translateFamily hsc (fun m => (hWi m).isUnitBounded) hψ
  have hTi : ∀ m, HasIntegralCoeffs E'.val (translateFamily (φ.comp L.ξBase) g m) :=
    hψ.hasIntegralCoeffs_translateFamily g hWi
  have hci : ∀ m : Fin j, HasIntegralCoeffs E'.val (MvPowerSeries.map φ (Y.c (Fin.castLE hj m))) :=
    fun m u => by
      rw [coeff_map]
      exact (E'.val_i _).trans_le (Y.valuation_coeff_c_le _ u)
  have hc0 : ∀ m : Fin j, constantCoeff (MvPowerSeries.map φ (Y.c (Fin.castLE hj m))) = 0 :=
    fun m => by rw [constantCoeff_map, Y.constantCoeff_c, map_zero]
  have h2 := hT.subst hsc (fun m => (hTi m).isUnitBounded) hc hci hc0
  have hcS : HasSubst Y.c := hasSubst_of_constantCoeff_zero Y.constantCoeff_c
  have hcjS : HasSubst fun m : Fin j => Y.c (Fin.castLE hj m) :=
    hasSubst_of_constantCoeff_zero fun m => Y.constantCoeff_c _
  have hXS : HasSubst (castVars hj : Fin j → MvPowerSeries (Fin n) E.Q) :=
    hasSubst_of_constantCoeff_zero constantCoeff_castVars
  have hcX : (fun m : Fin j => subst Y.c (castVars hj m : MvPowerSeries (Fin n) E.Q)) =
      fun m => Y.c (Fin.castLE hj m) := by
    funext m
    exact subst_X hcS _
  have heq : (fun i => MvPowerSeries.map φ (Y.base i)) = fun i =>
      subst (fun m : Fin j => MvPowerSeries.map φ (Y.c (Fin.castLE hj m)))
        (translateFamily (φ.comp L.ξBase) g i) := by
    funext i
    rw [Y.base_eq_subst_translate hWi i, subst_comp_subst_apply hXS hcS, hcX, map_subst hcjS,
      ← translateFamily_comp]
  rw [heq]
  exact h2

/-- **Projections.** The base series of Taylor data keep sup norms and reach every point of the
open unit polydisc of a big extension at a point of the open unit polydisc. -/
theorem projectionSurjective [CharP k p] {r : ℕ} (hWt : IsArtinSchreierTower w p r W)
    (hc : Y.CoordinateChangeSurjective) : Y.ProjectionSurjective := by
  have hWi := hWt.hasIntegralCoeffs (Fact.out : p.Prime).ne_zero
  refine ⟨fun g hg => ?_, fun E' z hz => ?_⟩
  · have : CharP E.Q p := (expChar_prime_iff (R := E.Q) (Fact.out : p.Prime)).mp inferInstance
    have : CharP (BigIsometricExtension.self E.isLarge).Q p := this
    have hOS0 := Y.isOpenSurjective_base hWt (BigIsometricExtension.self E.isLarge)
      (hc (BigIsometricExtension.self E.isLarge))
    have hOS : IsOpenSurjective E.val Y.base := fun z hz => by
      obtain ⟨a, ha, h⟩ := hOS0 z hz
      refine ⟨a, ha, fun i => ?_⟩
      have h' : HasValueAt E.val a (MvPowerSeries.map (RingHom.id E.Q) (Y.base i)) (z i) := h i
      rwa [map_id, RingHom.id_apply] at h'
    exact unitNorm_subst_of_isOpenSurjective E.isLarge hOS (Y.hasIntegralCoeffs_base hWi)
      Y.constantCoeff_base hg
  · have : CharP E'.Q p := (Algebra.charP_iff k E'.Q p).1 inferInstance
    exact Y.isOpenSurjective_base hWt E' (hc E') z hz

end TaylorData

end LevelTower

/-- **The hypothesis of F26-9e**, for all Taylor data of level towers (#1434 comments
7612876691, 7614324430): over every big extension, the first `j` components of the coordinate
change `c` are open surjective
(`Singularity.Model.LevelTower.TaylorData.CoordinateChangeSurjective`). It holds:
`Singularity.Model.taylorDataCoordinateChangeSurjective` proves it (F26-9f, #1434 comment
7616284408). -/
def TaylorDataCoordinateChangeSurjective (k : Type u) [Field k] (p : ℕ) : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0) {n : ℕ}
    (t : Fin n → K) (s j : ℕ) (hj : j ≤ n) (P : Type u) [Field P] [Algebra k P]
    (w : Valuation P ℝ≥0) (η : K →ₐ[k] P) (κ : QuotientKind) (S : PowerSeriesModel p w η t j)
    (W β : Fin j → MvPowerSeries (Fin j) P), IsLevelModel k p v w η t s j hj κ S W β →
    ∀ (E : BigIsometricExtension k w) [ExpChar E.Q p] (L : LevelTower S hj W E)
      (Y : L.TaylorData), Y.CoordinateChangeSurjective

/-- **Projections** (step of item F26), from the hypothesis
`TaylorDataCoordinateChangeSurjective`. The base series of Taylor data keep sup norms and reach
every point of the open unit polydisc. The hypothesis is proved in `CoordinateChange.lean`, and
`Singularity.Model.taylorDataProjectionSurjective_holds` gives the step without it. -/
theorem taylorDataProjectionSurjective (k : Type u) [Field k] (p : ℕ)
    (hc : TaylorDataCoordinateChangeSurjective k p) : TaylorDataProjectionSurjective k p := by
  intro K _ _ _ v n t s j hj P _ _ w η κ S W β hL E _ L Y
  have hp : p.Prime :=
    (expChar_is_prime_or_one E.Q p).resolve_right fun h => CharP.char_ne_one K p h
  have : Fact p.Prime := ⟨hp⟩
  have : CharP k p := (Algebra.charP_iff k K p).2 inferInstance
  have : CharP P p := (Algebra.charP_iff k P p).1 inferInstance
  have : IsAlgClosed P := hL.isLarge.isAlgClosed
  obtain ⟨r, hWt⟩ := hL.isQuotientCoordinates.exists_isArtinSchreierTower
  exact Y.projectionSurjective hWt (hc K v t s j hj P w η κ S W β hL E L Y)

end Model

end Singularity
