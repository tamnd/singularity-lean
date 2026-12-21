/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.ArcBound
import Singularity.Flows.Proof.Wound.LeafRoute
import Singularity.Flows.Proof.Tate.Descent

/-!
# Arcs force overconvergence

Part of the descent on levels in the plan for Statement F (issue #1434, Handbook Section 19.3).
This file proves `Singularity.Model.ArcOverconvergent`, and with it integral displacement on the
model (`Singularity.Model.IntegralDisplacementOnModel`), so the leaf route to fibre systems no
longer takes integral displacement as a hypothesis.

## Main results

* `Singularity.Model.arcOverconvergent`: arcs force overconvergence.
* `Singularity.Model.integralDisplacementOnModel`: integral displacement on the model.
* `Singularity.Model.existsFibreSystem_of_leafDisc_model`: fibre systems from leaf discs, the
  extension of fibres to the field, `LeafFibreMovesLastBase` and `LeafFibreUniversal`.

## Proof

Let `a` be a disc over an isometric extension `(Q, w')` of `(P, w)`. Since `(P, w)` is large,
`Q` embeds isometrically over `P` into a big isometric extension `E` of `(P, w)`
(`Singularity.Hull.exists_bigIsometricExtension_ringHom`). Mapping the coefficients of `a` into
`E` keeps the hypotheses: the coefficients stay integral, the constant terms stay `0`, and
substitution commutes with the coefficient map, so `β` still fixes `t_m` for `m < j` and moves
`t_j` by the same amounts. Over `E` the bound on the flow is
`Singularity.Model.LevelData.exists_overconvergent_of_line`, whose descent hypothesis on large
complete fields holds since such fields are algebraically closed
(`Singularity.Tate.exists_pow_comp_of_fibreConst`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026).
See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc Hull

variable (k : Type u) [Field k] (p : ℕ)

/-- **Arcs force overconvergence.** An integral disc without constant terms over an isometric
extension, on which `β` fixes the base members `t_m`, `m < j`, and moves `t_j` at some coefficient
by more than the speed `|λ|` of a line flow, makes the flow overconvergent. -/
theorem arcOverconvergent : ArcOverconvergent k p := by
  intro _ K _ _ _ v n t s j hj hS hsj P _ _ _ w η hη Y hY L Q _ _ w' i hi m' a ha hfix hmove
  have hp : Fact p.Prime :=
    ⟨(expChar_is_prime_or_one P p).resolve_right (CharP.char_ne_one (R := K) p)⟩
  have : CharP k p := (algebraMap k K).charP (algebraMap k K).injective p
  obtain ⟨E, σ, hσ, hσi⟩ :=
    exists_bigIsometricExtension_ringHom p Y.T.isLarge w' (i : P →+* Q) hi
  simp only [RingHom.coe_coe] at hσi
  have hEi : (E.i : P →+* E.Q) = σ.comp (i : P →+* Q) := RingHom.ext fun x => (hσi x).symm
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero fun l => (ha l).1
  have hsub : ∀ m, subst (fun l => MvPowerSeries.map σ (a l))
      (MvPowerSeries.map (E.i : P →+* E.Q) (Y.β m)) =
        MvPowerSeries.map σ (subst a (MvPowerSeries.map (i : P →+* Q) (Y.β m))) := fun m => by
    rw [hEi, MvPowerSeries.map_subst hs, MvPowerSeries.map_map]
  have hD : ∀ (F : Type u) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [Algebra k F]
      [CharP F p], IsLargeValuedField k (NormedField.valuation (K := F)) →
        Tate.FibreDescent p F := fun F _ _ _ _ _ hF =>
    haveI := hF.isAlgClosed
    Tate.exists_pow_comp_of_fibreConst (E := F) (p := p)
  obtain ⟨u, hu⟩ := hmove
  refine Y.exists_overconvergent_of_line L E hD (a := fun l => MvPowerSeries.map σ (a l))
    (fun l => ⟨?_, fun e => ?_⟩) (fun m hm => ?_) ⟨u, ?_⟩
  · rw [MvPowerSeries.constantCoeff_map, (ha l).1, map_zero]
  · rw [coeff_map, hσ]
    exact (ha l).2 e
  · rw [hsub, hfix m hm, MvPowerSeries.map_C, hσi]
  · rw [hsub, ← hσi (η (lastBase t hj)), ← MvPowerSeries.map_C, ← map_sub, coeff_map, hσ,
      E.val_i, ← hi]
    exact hu

/-- **Integral displacement on the model.** Every contractive fibre of the model field moves the
last base member by at most the speed of a line flow, since arcs force overconvergence. -/
theorem integralDisplacementOnModel : IntegralDisplacementOnModel k p :=
  integralDisplacement_of_arc k (arcOverconvergent k p)

/-- **Fibre systems from a leaf disc, with integral displacement proved.** Leaf discs, the
extension of fibres to the field, `LeafFibreMovesLastBase` and `LeafFibreUniversal` give
`ExistsFibreSystem`. -/
theorem existsFibreSystem_of_leafDisc_model (hL : ExistsLeafDisc k p) (hX : FibreExtendsToField k p)
    (hM : LeafFibreMovesLastBase k p) (hU : LeafFibreUniversal k p) : ExistsFibreSystem k p :=
  existsFibreSystem_of_leafDisc k p hL (integralDisplacementOnModel k p) hX hM hU

end Model

end Singularity
