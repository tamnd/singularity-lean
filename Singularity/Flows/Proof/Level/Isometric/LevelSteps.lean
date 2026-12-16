/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.HullOfModel
import Singularity.Flows.Proof.Level.Isometric.BaseDescent
import Singularity.Flows.Proof.Level.Isometric.CoordinateChange
import Singularity.Flows.Proof.Level.Isometric.CountableCover
import Singularity.Flows.Proof.Level.Isometric.Independent
import Singularity.Flows.Proof.Level.Isometric.ModelHull
import Singularity.Flows.Proof.Level.Isometric.OrthonormalStar
import Singularity.Flows.Proof.Level.Isometric.PerfectCore
import Singularity.Flows.Proof.Level.Isometric.SimpleRoot
import Singularity.Flows.Proof.Level.Isometric.SmallBaseChange
import Singularity.Flows.Proof.Level.Isometric.TaylorModel
import Singularity.Flows.Proof.Level.Isometric.Tower
import Singularity.Flows.Proof.Level.Isometric.Transcendence

/-!
# Isometric level data from the steps

This file belongs to item F26 of the plan for Statement F (issue #1434). It proves the input
`Singularity.Model.ExistsIsometricLevel` of the descent from the steps still open
(`Singularity.Model.IsometricLevelSteps`, stated in `Level/IsometricDefs.lean`), with the hulls
of models from `Singularity.Model.existsHullOfModel`. The proved steps are used directly and are
no longer fields of the steps: `TaylorDataAutomorphismLift`
(`Singularity.Model.taylorDataAutomorphismLift`), `TaylorDataHenselApproximation`
(`Singularity.Model.taylorDataHenselApproximation`), `ExistsSmoothModelHull`
(`Singularity.Model.existsSmoothModelHull`), `FullHullIndependentCoordinates`
(`Singularity.Model.fullHullIndependentCoordinates`), `ExistsSmallBaseChange`
(`Singularity.Model.existsSmallBaseChange`), `ExistsTaylorData` (`Singularity.Model.existsTaylorData`),
`ExistsCountableFullHull` (`Singularity.Model.existsCountableFullHull`),
`LevelTowerResiduePerfectCore` (`Singularity.Model.levelTowerResiduePerfectCore`),
`TaylorDataOrthonormalPreserved` (`Singularity.Model.taylorDataOrthonormalPreserved`),
`TaylorDataProjectionSurjective` (`Singularity.Model.taylorDataProjectionSurjective_holds`),
`BaseFieldTranscendence` (`Singularity.Model.baseFieldTranscendence`) and `ExistsLevelTower`
(`Singularity.Model.existsLevelTower`).

## Main results

* `Singularity.Model.existsIsometricLevel_of_steps`: the input `ExistsIsometricLevel` from the
  steps, with `ExistsHullOfModel` proved as `Singularity.Model.existsHullOfModel`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

namespace Model

open Hull

variable {k : Type u} [Field k] {p : ℕ}

/-- **Isometric level data from the steps** (item F26, part 0). The steps and the hulls of models
(`Singularity.Model.existsHullOfModel`) give the input `Singularity.Model.ExistsIsometricLevel`.
The proved steps `TaylorDataAutomorphismLift`, `TaylorDataHenselApproximation`,
`ExistsSmoothModelHull`, `FullHullIndependentCoordinates`, `ExistsSmallBaseChange`,
`ExistsTaylorData`, `ExistsCountableFullHull`, `LevelTowerResiduePerfectCore`,
`TaylorDataOrthonormalPreserved`, `TaylorDataProjectionSurjective`, `BaseFieldTranscendence` and
`ExistsLevelTower` are not fields of the steps: they are used directly as theorems.

The model is first base changed to a big extension `E₀` in which `η(K)` is small; this model
`S₀` is the model of the level data over its second large field. The full hull step gives a big
extension `E₂` of `E₀`, and a level tower with Taylor data lives in a big extension `E` of `E₂`.
`existsHullOfModel` applied to the model `S'` of the Taylor data gives hulls of a base change of
`S'`, and the hull step carries them to a big extension `E'` of `E`, with a new level tower and new
Taylor data, to which the remaining steps apply. -/
theorem existsIsometricLevel_of_steps (h : IsometricLevelSteps k p) :
    ExistsIsometricLevel k p := by
  intro K _ _ _ v n t s j hj hfr hsj P _ _ w η hP hη S κ hF hQ hD
  obtain ⟨W, β, hQ⟩ := hQ
  have hS : IsLevelModel k p v w η t s j hj κ S W β := ⟨hfr, hsj, hP, hη, hF, hQ⟩
  obtain ⟨E₀, S₀, hb₀, hsmall, hF₀, ⟨W₀, β₀, hQ₀⟩, hD₀, hfin⟩ :=
    existsSmallBaseChange k p K v t s j hj P w η κ S W β hS
  have hη₀ : ∀ g, E₀.val ((E₀.i.comp η) g) = v g := fun g => by
    rw [AlgHom.comp_apply, E₀.val_i, hη]
  have hS₀ : IsLevelModel k p v E₀.val (E₀.i.comp η) t s j hj κ S₀ W₀ β₀ :=
    ⟨hfr, hsj, E₀.isLarge, hη₀, hF₀, hQ₀⟩
  have hD' : κ = .inv → S₀.DeckProperties hj ∧ S₀.IsGeneric := fun hκ =>
    ⟨hD₀ (hD hκ).1, (hD hκ).2.of_isBaseChange hb₀⟩
  obtain ⟨E₂, -, -, -, hfull⟩ :=
    existsCountableFullHull k p K v t s j hj E₀.Q E₀.val (E₀.i.comp η) κ S₀ W₀ β₀ hS₀
      (BigIsometricExtension.self E₀.isLarge)
  obtain ⟨E, _, e₂, he₂, hc₂, ⟨L⟩⟩ :=
    existsLevelTower k p K v t s j hj E₀.Q E₀.val (E₀.i.comp η) κ S₀ W₀ β₀ hS₀ hsmall E₂
  obtain ⟨Y⟩ := existsTaylorData k p K v t s j hj E₀.Q E₀.val (E₀.i.comp η) κ S₀ W₀ β₀ hS₀ E L
  obtain ⟨hF', -⟩ := h.taylorDataPreservesState K v t s j hj E₀.Q E₀.val (E₀.i.comp η) κ S₀
    W₀ β₀ hS₀ hD' E L Y
  obtain ⟨E₁, hhull⟩ := existsHullOfModel k p K v t s j hfr hsj E.Q E.val L.η' E.isLarge
    (fun g => by rw [L.valuation_η', hη₀]) Y.S' hF'
  obtain ⟨E', _, e₃, he₃, hc₃, L', Y', ⟨V⟩⟩ :=
    existsSmoothModelHull k p K v t s j hj E₀.Q E₀.val (E₀.i.comp η) κ S₀ W₀ β₀ hS₀ E L Y E₁
      hhull
  obtain ⟨hF', hQ'⟩ := h.taylorDataPreservesState K v t s j hj E₀.Q E₀.val (E₀.i.comp η) κ S₀
    W₀ β₀ hS₀ hD' E' L' Y'
  have hs := taylorDataProjectionSurjective_holds k p K v t s j hj E₀.Q E₀.val (E₀.i.comp η) κ S₀
    W₀ β₀ hS₀ E' L' Y'
  have ha := taylorDataAutomorphismLift k p K v t s j hj E₀.Q E₀.val (E₀.i.comp η) κ S₀ W₀ β₀
    hS₀ E' L' Y' hQ'
  have hg := taylorDataHenselApproximation k p K v t s j hj E₀.Q E₀.val (E₀.i.comp η) κ S₀ W₀ β₀
    hS₀ E' L'
  obtain ⟨Z, hC, hN⟩ := hfull E' (e₃.comp e₂) (fun x => by rw [AlgHom.comp_apply, he₃, he₂])
    (fun c => by rw [AlgHom.comp_apply, hc₂, hc₃]) L' Y'
  have hI := fullHullIndependentCoordinates k p K v t s j hj E₀.Q E₀.val (E₀.i.comp η) κ S₀ W₀ β₀
    hS₀ E' L' Y' Z hN
  have hpc := levelTowerResiduePerfectCore k p K v t s j hj E₀.Q E₀.val (E₀.i.comp η) κ S₀ W₀ β₀
    hS₀ E' L'
  have hO := taylorDataOrthonormalPreserved k p K v t s j hj E₀.Q E₀.val (E₀.i.comp η) κ S₀ W₀
    β₀ hS₀ E' L' Y' hs ha hg hpc
  have htr := baseFieldTranscendence k K t j hj hfr.isTranscendenceBasis hfr.isSeparable
  have : Fact p.Prime :=
    ⟨(expChar_is_prime_or_one E'.Q p).resolve_right fun h => CharP.char_ne_one K p h⟩
  have hc : ∀ G : MvPowerSeries (Fin n) E'.Q, Polydisc.IsUnitBounded E'.val G →
      Polydisc.unitNorm E'.val (MvPowerSeries.subst Y'.c G) = Polydisc.unitNorm E'.val G :=
    fun G hG => by
      have := Y'.unitNorm_subst_c (BigIsometricExtension.self E'.isLarge) (G := G) hG
      refine (congrArg (fun F => Polydisc.unitNorm E'.val (MvPowerSeries.subst F G)) ?_).trans this
      funext m
      ext u
      rfl
  refine ⟨E'.Q, inferInstance, inferInstance, inferInstance, E'.val, L'.η',
    Y'.toLevelData E₀.isLarge hsmall hF₀ hQ₀ hs ha hg htr Z hI hC hF' hQ' V hc,
    fun g => by rw [L'.valuation_η', hη₀], hO, hD₀, hfin⟩

end Model

end Singularity
