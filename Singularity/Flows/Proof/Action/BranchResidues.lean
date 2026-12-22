/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.BranchMap
import Singularity.Flows.Proof.Spectrum.LiftRoots
import Singularity.Flows.Proof.Spectrum.PerturbedRoots

/-!
# The residues of good points at the flag vectors

This file is part of item F41 of the plan for the proof of Statement F (issue #1434), step 8 of
the residue points. Fix the level data `Y` and an orthonormal flag frame `F` with flag vectors
`x_a`. For a radius `π`, a point `γ` and the branch map `σ_{π,γ}`, the residue tuples of `(π, γ)`
are the tuples `e` with `e_a` a root of the minimal polynomial of `σ_{π,γ}(x_a)` over `KK`. Over
the radii `π_i` with `|π_i| = (i + 1) / (i + 2)` and the finitely many common zeros `γ` of the
`G_m(π_i X)` in the closed unit polydisc, these tuples form a countable set.

Let `y` be a good point with point data `z₀`, and `|δ_i| ≤ |π|` for its gap shift `δ`. With the
branch point `γ = τ(a)`, the value `s_a = τ(y(x_a))` is `σ_{π,γ}(x_a)`, and `|s_a| ≤ 1` since `τ`
keeps absolute values. The lift `τ` undoes `ρ_z` on `E' = ρ_z(KK)`, so `y(x_a)` is a root of
the image under `ρ_z` of the minimal polynomial `μ_a` of `s_a` over `KK`, and `μ_a` has
coefficients of absolute value at most `1` because `KK` is complete. As `ρ_z` moves such
coefficients by less than `1`, `y(x_a)` lies within less than `1` of a root of `μ_a`.

## Main results

* `Singularity.Model.LevelData.countable_residueSet`: the residue tuples of all branch data form a
  countable set.
* `Singularity.Model.LevelData.exists_mem_flagResidues`: a good point with point data is within
  less than `1` of a residue tuple of its branch datum at the flag vectors.
* `Singularity.Model.LevelData.residuePointsCountable`: given point data for every good point, the
  values of the good points at the flag vectors lie within less than `1` of a countable set.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open MvPowerSeries NNReal Polynomial

noncomputable section

universe u

namespace Singularity

namespace Model

open Polydisc Hull Arc

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n} {κ : QuotientKind}

namespace LevelData

variable (Y : LevelData p w η t j hj κ) {y : Y.T.adjoinClosureSubring →+* P}
  {z₀ : Fin n → P}

/-- The radius `π_i ∈ P₀` with `|π_i| = (i + 1) / (i + 2)`. -/
def radius (i : ℕ) : Y.T.K' :=
  ⟨(Y.T.exists_valuation_eq ((i + 1) / (i + 2))).choose,
    Y.T.P₀_le (Y.T.exists_valuation_eq ((i + 1) / (i + 2))).choose_spec.1⟩

theorem radius_mem_P₀ (i : ℕ) : (Y.radius i : P) ∈ Y.T.P₀ :=
  (Y.T.exists_valuation_eq _).choose_spec.1

theorem valuation_radius (i : ℕ) : w (Y.radius i : P) = (i + 1) / (i + 2) :=
  (Y.T.exists_valuation_eq _).choose_spec.2

theorem radius_ne_zero (i : ℕ) : (Y.radius i : P) ≠ 0 := by
  rw [← (Valuation.ne_zero_iff w), Y.valuation_radius]
  positivity

theorem valuation_radius_lt_one (i : ℕ) : w (Y.radius i : P) < 1 := by
  rw [Y.valuation_radius, div_lt_one (by positivity)]
  exact add_lt_add_of_le_of_lt le_rfl (by norm_num)

/-- A point of the open unit polydisc lies in the closed polydisc of some radius `|π_i|`. -/
theorem exists_le_valuation_radius {x : Fin j → P} (hx : InOpenUnitPolydisc w x) :
    ∃ i, ∀ l, w (x l) ≤ w (Y.radius i : P) := by
  obtain ⟨r, hr, hxr⟩ := hx.exists_le
  have h1 : 0 < 1 - (r : ℝ) := sub_pos.2 (NNReal.coe_lt_one.2 hr)
  obtain ⟨i, hi⟩ := exists_nat_gt (1 / (1 - (r : ℝ)))
  rw [div_lt_iff₀ h1] at hi
  refine ⟨i, fun l => (hxr l).trans ?_⟩
  rw [Y.valuation_radius, ← NNReal.coe_le_coe, NNReal.coe_div]
  push_cast
  rw [le_div_iff₀ (by positivity)]
  nlinarith [NNReal.coe_nonneg r, h1]

/-- The residue tuples of the branch datum `(π, γ)` at the flag vectors of `F`: the tuples whose
`a`-th entry is a root of the minimal polynomial over `KK` of `σ_{π,γ}(x_a)`. -/
def flagResidues (F : OrthonormalFlagFrame Y.T.toTangentSetting) (π : Y.T.K') (γ : Fin j → P) :
    Set (Fin F.M → P) :=
  Set.univ.pi fun a => {e | e ∈ ((minpoly Y.T.KK (Y.branchMap π γ
    ⟨flagVec F.A η F.h a, Y.T.flagVec_mem_adjoinClosureSubring F a⟩)).map Y.T.KK.subtype).roots}

theorem finite_flagResidues (F : OrthonormalFlagFrame Y.T.toTangentSetting) (π : Y.T.K')
    (γ : Fin j → P) : (Y.flagResidues F π γ).Finite :=
  Set.Finite.pi fun _ => Multiset.finite_toSet _

variable [Fact p.Prime] [CharP P p] [CharP Y.T.K' p]

/-- The common zeros of the `G_m(π X)` in the closed unit polydisc. -/
def gapZeros (π : Y.T.K') : Set (Fin j → P) :=
  {x | (∀ i, w (x i) ≤ 1) ∧ ∀ m, valueAt w x (map Y.T.K'.subtype (Y.scaledGap π m)) = 0}

/-- The residue set: the residue tuples of all branch data `(π_i, γ)` with `γ` a zero of the
`G_m(π_i X)`. -/
def residueSet (F : OrthonormalFlagFrame Y.T.toTangentSetting) : Set (Fin F.M → P) :=
  ⋃ i, ⋃ γ ∈ Y.gapZeros (Y.radius i), Y.flagResidues F (Y.radius i) γ

variable [CharP K p] [CharP Y.P₀ p] [PerfectRing Y.P₀ p] {v : Valuation K ℝ≥0} {s : ℕ}

/-- **The residue set is countable.** For each radius `π_i` there are finitely many zeros `γ`, and
each branch datum has finitely many residue tuples. -/
theorem countable_residueSet (hS : StateFrame k p v t s)
    (F : OrthonormalFlagFrame Y.T.toTangentSetting) : (Y.residueSet F).Countable :=
  Set.countable_iUnion fun i => ((Y.finite_and_isSeparable_scaledGap hS (Y.radius_ne_zero i)
    (Y.valuation_radius_lt_one i)).1.biUnion fun γ _ => Y.finite_flagResidues F _ γ).countable

/-- **Residues at one branch datum.** A good point with point data and gap `|δ| ≤ |π|` has its
values at the flag vectors within less than `1` of a residue tuple of `(π, γ)`. -/
theorem exists_mem_flagResidues (hS : StateFrame k p v t s)
    (hy : IsBoundedCloseToInclusion w Y.T.K' Y.T.adjoinClosureSubring y) (hP : Y.HasPData y z₀)
    {π : Y.T.K'} (hπP : (π : P) ∈ Y.T.P₀) (hπ0 : (π : P) ≠ 0) (hπ : w (π : P) < 1)
    (hδ : ∀ i, w (Y.gapShift y z₀ i) ≤ w (π : P))
    (hA : Algebra.IsAlgebraic (Y.gapField (inOpenUnitPolydisc_tangentPoint hP.1))
      (Y.branchField (inOpenUnitPolydisc_tangentPoint hP.1) y z₀ π))
    (F : OrthonormalFlagFrame Y.T.toTangentSetting) :
    ∃ e ∈ Y.flagResidues F π (Y.branchPoint _ hA), ∀ a,
      w (y ⟨flagVec F.A η F.h a, Y.T.flagVec_mem_adjoinClosureSubring F a⟩ - e a) < 1 := by
  have hz := inOpenUnitPolydisc_tangentPoint hP.1
  have : IsAlgClosed P := Y.T.isLarge.isAlgClosed
  have hτ := Y.branchLift_taylorValueAt hz hA
  have hc := Y.T.isLarge.isSequentiallyComplete_comap_of_isValuedClosed Y.T.isValuedClosed
  have key : ∀ a, ∃ e ∈ ((minpoly Y.T.KK (Y.branchMap π (Y.branchPoint _ hA)
      ⟨flagVec F.A η F.h a, Y.T.flagVec_mem_adjoinClosureSubring F a⟩)).map Y.T.KK.subtype).roots,
      w (e - y ⟨flagVec F.A η F.h a, Y.T.flagVec_mem_adjoinClosureSubring F a⟩) < 1 := by
    intro a
    let x : Y.T.adjoinClosureSubring :=
      ⟨flagVec F.A η F.h a, Y.T.flagVec_mem_adjoinClosureSubring F a⟩
    let l : Y.branchField hz y z₀ π := ⟨y x, Y.mem_branchField hS hy hP hπP hπ0 hπ hδ x⟩
    have hyx : w (y x) ≤ 1 := (hy.1 x).trans (F.valuation_le_one a)
    have hsx : w (Y.branchLift hz hA l) ≤ 1 :=
      (Y.valuation_branchLift hz hπ0 hπ hA l).trans_le hyx
    have hint :=
      @Spectrum.isIntegral_of_lift _ _ _ (Y.taylorValueAt hz) _ (Y.branchLift hz hA) hA hτ l
    let E := IntermediateField.adjoin Y.T.KK {Y.branchLift hz hA l}
    have : FiniteDimensional Y.T.KK E := IntermediateField.adjoin.finiteDimensional hint
    let xs : E := ⟨_, IntermediateField.mem_adjoin_simple_self _ _⟩
    have hb : ∀ i, w (Y.T.KK.subtype ((minpoly Y.T.KK (Y.branchLift hz hA l)).coeff i)) ≤ 1 :=
      fun i => by
        have h := Spectrum.valuation_coeff_minpoly_le_one hc
          ⟨Subfield.inclusion Y.T.K'_le π, (Valuation.ne_zero_iff w).2 hπ0, hπ.ne⟩
          (w := w.comap (algebraMap E P)) (Valuation.ext fun _ => rfl) (x := xs) hsx i
        rwa [IntermediateField.minpoly_eq] at h
    rw [← Y.branchLift_eq_branchMap hS hy hP hπP hπ0 hπ hδ hA x]
    exact Spectrum.exists_root_sub_lt_one_of_map (v := w) Y.T.KK.subtype (Y.taylorValueAt hz)
      (minpoly.monic hint) hb (fun i => Y.valuation_taylorValueAt_sub_lt_one hz (hb i)) hyx
      (Spectrum.isRoot_map_minpoly_of_lift (Y.taylorValueAt hz) (Y.branchLift hz hA) hτ l)
  choose e he hlt using key
  exact ⟨e, fun a _ => he a, fun a => by rw [Valuation.map_sub_swap]; exact hlt a⟩

/-- **The residues of good points are countable.** This is the body of
`FrameSetting.ResiduePointsCountable` for the ring `Y.T.adjoinClosureSubring` and the flag
vectors of `F`: the values of the good points at the flag vectors lie within less than `1` of a
countable set of tuples. The hypothesis `hPd` is the point data of F41 II: every good point has a
point `z₀` of the open unit polydisc with `Y.HasPData y z₀`. -/
theorem residuePointsCountable (hS : StateFrame k p v t s)
    (F : OrthonormalFlagFrame Y.T.toTangentSetting)
    (hPd : ∀ y : Y.T.adjoinClosureSubring →+* P,
      IsBoundedCloseToInclusion w Y.T.K' Y.T.adjoinClosureSubring y →
        (∃ c : ℝ≥0, c < 1 ∧ ∀ g,
          w (y ⟨η g, Y.T.map_mem_adjoinClosureSubring g⟩ - η g) ≤ c * w (η g)) →
          ∃ z₀, Y.HasPData y z₀) :
    ∃ S : Set (Fin F.M → P), S.Countable ∧ ∀ y : Y.T.adjoinClosureSubring →+* P,
      IsBoundedCloseToInclusion w Y.T.K' Y.T.adjoinClosureSubring y →
        (∃ c : ℝ≥0, c < 1 ∧ ∀ g,
          w (y ⟨η g, Y.T.map_mem_adjoinClosureSubring g⟩ - η g) ≤ c * w (η g)) →
          ∃ e ∈ S, ∀ a,
            w (y ⟨flagVec F.A η F.h a, Y.T.flagVec_mem_adjoinClosureSubring F a⟩ - e a) < 1 := by
  refine ⟨Y.residueSet F, Y.countable_residueSet hS F, fun y hy hη => ?_⟩
  obtain ⟨z₀, hP⟩ := hPd y hy hη
  obtain ⟨i, hδ⟩ := Y.exists_le_valuation_radius (Y.inOpenUnitPolydisc_gapShift hy hP.1)
  have := Y.finiteDimensional_branchField hS hy hP (Y.radius_mem_P₀ i) (Y.radius_ne_zero i)
    (Y.valuation_radius_lt_one i) hδ
  have hA : Algebra.IsAlgebraic (Y.gapField (inOpenUnitPolydisc_tangentPoint hP.1))
      (Y.branchField (inOpenUnitPolydisc_tangentPoint hP.1) y z₀ (Y.radius i)) := inferInstance
  obtain ⟨e, he, hlt⟩ := Y.exists_mem_flagResidues hS hy hP (Y.radius_mem_P₀ i)
    (Y.radius_ne_zero i) (Y.valuation_radius_lt_one i) hδ hA F
  exact ⟨e, Set.mem_iUnion.2 ⟨i, Set.mem_biUnion (Y.branchPoint_mem_zeros hy hP (Y.radius_mem_P₀ i)
    (Y.radius_ne_zero i) (Y.valuation_radius_lt_one i) hδ hA) he⟩, hlt⟩

end LevelData

end Model

end Singularity
