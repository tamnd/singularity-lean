/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.OpenCaseResidueAlgebraic
import Singularity.Fidelity.Fundamental

/-!
# The patching hypothesis of the main reduction in the form of `Fund_4`

The main reductions `Singularity.resolutionDimFourCharP_of_problemW` and `Singularity.resolutionDimFourCharP_of_problemW_residueAlgebraic` have the hypothesis `hpatch : resolution_of_localUniformization_four`. It says: if local uniformization holds in each transcendence degree at most 4 over all fields of characteristic `p`, then each variety of dimension at most 4 over each field of characteristic `p` has a resolution. The fundamental theorem of Zariski `Fund_4` (`Singularity.FundamentalTheoremInDim`) is stated over an algebraically closed field. So `hpatch` is not a standard statement. This file splits it into named parts.

The split has two steps.

1. `hpatch` is equivalent to the conjunction of two statements (`Singularity.resolution_of_localUniformization_four_iff`).
   * `Singularity.PatchingAlgClosedFour`: the conclusion of `hpatch` for algebraically closed fields only.
   * `Singularity.ResolutionBaseChangeFour`: the change of the base field. With the premise of `hpatch`, resolution over all algebraically closed fields of characteristic `p` gives resolution over all fields of characteristic `p`.

   This split is a step of logic only. For a field that is not algebraically closed, `ResolutionBaseChangeFour` asks for all of the conclusion of `hpatch`, and no known argument uses its premise of resolution over algebraically closed fields. So it is not smaller than `hpatch` for these fields. Its value is that it isolates the part of `hpatch` that `Fund_4`, which is stated over algebraically closed fields only, cannot reach.
2. `Singularity.PatchingAlgClosedFour` follows from three statements (`Singularity.patchingAlgClosedFour_of_fundamental`).
   * `Singularity.FundamentalTheoremFour`: `Fund_4`, Conjecture 3.24.3 of Volume 9 of the handbook. This is open.
   * `Singularity.regularModification_of_weakLocalUniformization_fundamental_four`: the first half of Theorem 3.24.4 of Volume 9. `LU_4^-` and `Fund_4` give `Res_4^pr`. The handbook proves it with the argument of Cutkosky [Cut09, Theorems 16.1 and 16.2]. It is not proved in Lean.
   * `Singularity.StrongResolutionOfRegularModificationFour`: over an algebraically closed field, with the premise of `hpatch`, a regular modification of each integral variety of dimension 4 gives a resolution of each variety of dimension at most 4, with an isomorphism over the regular locus.

The main theorem `Singularity.resolutionDimFourCharP_of_problemW_fund4` is `Singularity.resolutionDimFourCharP_of_problemW_residueAlgebraic` with `hpatch` replaced by these four statements. `Singularity.resolutionDimFourCharP_of_problemW_fund4'` does the same for `Singularity.resolutionDimFourCharP_of_problemW`.

## Main definitions

* `Singularity.ResolutionInDimAlgClosed`: `ResolutionInDim p n` for algebraically closed fields only.
* `Singularity.PatchingAlgClosedFour`: patching in dimension 4 over algebraically closed fields.
* `Singularity.ResolutionBaseChangeFour`: the change of the base field for resolution in dimension 4.
* `Singularity.regularModification_of_weakLocalUniformization_fundamental_four`: the first half of Theorem 3.24.4.
* `Singularity.StrongResolutionOfRegularModificationFour`: from a regular modification to a resolution, over algebraically closed fields.

## Main results

* `Singularity.resolution_of_localUniformization_four_iff`: `hpatch` holds if and only if `PatchingAlgClosedFour` and `ResolutionBaseChangeFour` hold.
* `Singularity.strongResolutionOfRegularModificationFour_of_patching`: `hpatch` implies `StrongResolutionOfRegularModificationFour`.
* `Singularity.regularModification_of_weakLocalUniformization_fundamental_four_of_iff`: the statement `resolution_iff_weakLocalUniformization_fundamental_four` of Theorem 3.24.4 implies its first half.
* `Singularity.patchingAlgClosedFour_of_fundamental`: `Fund_4`, the first half of Theorem 3.24.4 and `StrongResolutionOfRegularModificationFour` give `PatchingAlgClosedFour`.
* `Singularity.resolution_of_localUniformization_four_of_fundamental`: the four statements give `hpatch`.
* `Singularity.resolutionDimFourCharP_of_problemW_patchingAlgClosed`: the main reduction with `hpatch` replaced by `PatchingAlgClosedFour` and `ResolutionBaseChangeFour`. This is equivalent to the old form.
* `Singularity.resolutionDimFourCharP_of_problemW_fund4`: the main reduction with `hpatch` replaced by `Fund_4`, the first half of Theorem 3.24.4, `StrongResolutionOfRegularModificationFour` and `ResolutionBaseChangeFour`.
* `Singularity.resolutionDimFourCharP_of_problemW_fund4'`: the same change for `resolutionDimFourCharP_of_problemW`.

## What is not proved

This file proves only implications between named statements. The hypotheses are not proved.

* `Fund_4` is open (Volume 9, Conjecture 3.24.3).
* The first half of Theorem 3.24.4 is proved in the handbook, not in Lean.
* `StrongResolutionOfRegularModificationFour` and `ResolutionBaseChangeFour` are open as far as we know. Each one is implied by `hpatch`, and each one holds if `ResolutionDimFourCharP` holds.

The change of the base field cannot be moved into `hperf` (`LocalUniformizationOfPerfectFour`). The hypothesis `hpatch` already gets local uniformization over all fields. What it must still do over an imperfect field `k` is a global step: the patching of local solutions over `k`. The statement `Fund_4` over an algebraically closed field does not give this step, because a model over the algebraic closure of `k` need not come from a model over `k`. So the change of the base field is the new open statement `ResolutionBaseChangeFour`.

The four new statements imply `hpatch`, so the new main theorem follows from the old one. We know no proof that `hpatch` alone implies `Fund_4`. With all the hypotheses of the old main theorem, the converse holds modulo Theorem 3.24.4: the old hypotheses give `ResolutionDimFourCharP`, a resolution of an integral variety is a regular modification, and the second half of Theorem 3.24.4 then gives `Fund_4`. This argument is not in Lean. The intermediate form `resolutionDimFourCharP_of_problemW_patchingAlgClosed` has hypotheses equivalent to the old form, and the first `example` at the end of the file checks the direction from it to the old theorem.

## References

* Volume 9, Section 3.24 of the handbook: Conjecture 3.24.3 (`Fund_4`), Theorem 3.24.4.
* Research note 126, Section 126.6, step 4, and research note 129.
* [Cut09] S. D. Cutkosky, *Resolution of singularities for 3-folds in positive characteristic*, Amer. J. Math. 131 (2009).
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

section Statements

/-- **Resolution over algebraically closed fields.** This is `ResolutionInDim p n` for algebraically closed fields `k` only: each variety `X` of dimension at most `n` over an algebraically closed field `k` of characteristic `p` has a resolution `π : Y ⟶ X` in the sense of `IsResolution`. -/
def ResolutionInDimAlgClosed (p n : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [IsVariety X f], topologicalKrullDim X ≤ n → ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsResolution π

/-- **Patching in dimension 4 over algebraically closed fields.** For each prime `p`, if local uniformization holds in each transcendence degree at most 4 over all fields of characteristic `p`, then each variety of dimension at most 4 over an algebraically closed field of characteristic `p` has a resolution.

This is the conclusion of `resolution_of_localUniformization_four` for algebraically closed fields. The premise is not changed. -/
def PatchingAlgClosedFour : Prop :=
  ∀ p : ℕ, p.Prime → (∀ n ≤ 4, LocalUniformizationInDim.{u} p n) →
    ResolutionInDimAlgClosed.{u} p 4

/-- **The change of the base field for resolution in dimension 4.** For each prime `p`, if local uniformization holds in each transcendence degree at most 4 over all fields of characteristic `p`, and each variety of dimension at most 4 over an algebraically closed field of characteristic `p` has a resolution, then each variety of dimension at most 4 over each field of characteristic `p` has a resolution.

This is an added hypothesis of the main theorem. It is open as far as we know. The field `k` can be imperfect. We know no way to descend a resolution over the algebraic closure of `k` to `k`, and the patching over `k` needs the global step over `k` itself. For `k` not algebraically closed, this statement asks for all of the conclusion of `resolution_of_localUniformization_four`, so it is not smaller than `hpatch` for these fields. -/
def ResolutionBaseChangeFour : Prop :=
  ∀ p : ℕ, p.Prime → (∀ n ≤ 4, LocalUniformizationInDim.{u} p n) →
    ResolutionInDimAlgClosed.{u} p 4 → ResolutionInDim.{u} p 4

/-- **The first half of Theorem 3.24.4** (node SG000000BS): for each prime `p`, `LU_4^-` and `Fund_4` imply `Res_4^pr`, over algebraically closed fields.

The handbook proves it (Volume 9, Theorem 3.24.4, following [Cut09, Theorems 16.1 and 16.2]). This file does not prove it. -/
def regularModification_of_weakLocalUniformization_fundamental_four : Prop :=
  ∀ p : ℕ, p.Prime → WeakLocalUniformizationInDim.{u} p 4 → FundamentalTheoremInDim.{u} p 4 →
    RegularModificationInDim.{u} p 4

/-- **From a regular modification to a resolution, over algebraically closed fields.** For each prime `p`, if local uniformization holds in each transcendence degree at most 4 over all fields of characteristic `p`, and each integral variety of dimension 4 over an algebraically closed field of characteristic `p` has a regular modification (`Res_4^pr`), then each variety of dimension at most 4 over an algebraically closed field of characteristic `p` has a resolution in the sense of `IsResolution`.

This is an added hypothesis of the main theorem. It asks for three things: a variety that is not integral, the components of dimension at most 3, and an isomorphism over the whole regular locus. We know no proof of the third one in dimension 4 from `Res_4^pr` and local uniformization. -/
def StrongResolutionOfRegularModificationFour : Prop :=
  ∀ p : ℕ, p.Prime → (∀ n ≤ 4, LocalUniformizationInDim.{u} p n) →
    RegularModificationInDim.{u} p 4 → ResolutionInDimAlgClosed.{u} p 4

end Statements

section Results

/-- `ResolutionInDim p n` implies `ResolutionInDimAlgClosed p n`: an algebraically closed field is a field. -/
theorem resolutionInDimAlgClosed_of_resolutionInDim {p n : ℕ} (h : ResolutionInDim.{u} p n) :
    ResolutionInDimAlgClosed.{u} p n :=
  fun k _ _ _ X f _ hX => h k X f hX

/-- **`hpatch` is patching over algebraically closed fields plus the change of the base field.** The two statements on the right have the same premise as `hpatch`. -/
theorem resolution_of_localUniformization_four_iff :
    resolution_of_localUniformization_four.{u} ↔
      PatchingAlgClosedFour.{u} ∧ ResolutionBaseChangeFour.{u} :=
  ⟨fun h => ⟨fun p hp hLU => resolutionInDimAlgClosed_of_resolutionInDim (h p hp hLU),
      fun p hp hLU _ => h p hp hLU⟩,
    fun h p hp hLU => h.2 p hp hLU (h.1 p hp hLU)⟩

/-- **`hpatch` implies `StrongResolutionOfRegularModificationFour`.** The conclusion of `hpatch` already gives a resolution over each algebraically closed field, without `Res_4^pr`. -/
theorem strongResolutionOfRegularModificationFour_of_patching
    (h : resolution_of_localUniformization_four.{u}) :
    StrongResolutionOfRegularModificationFour.{u} :=
  fun p hp hLU _ => resolutionInDimAlgClosed_of_resolutionInDim (h p hp hLU)

/-- **Theorem 3.24.4 gives its first half.** The statement `resolution_iff_weakLocalUniformization_fundamental_four` has both halves of Theorem 3.24.4. -/
theorem regularModification_of_weakLocalUniformization_fundamental_four_of_iff
    (h : resolution_iff_weakLocalUniformization_fundamental_four.{u}) :
    regularModification_of_weakLocalUniformization_fundamental_four.{u} :=
  fun p hp => (h p hp).1

/-- **`Fund_4` gives patching over algebraically closed fields.** Let `p` be a prime, and assume local uniformization in each transcendence degree at most 4 over all fields of characteristic `p`. In transcendence degree 4 this gives `LU_4` over algebraically closed fields (`Singularity.Fidelity.affineLocalUniformization_of_localUniformization`), hence `LU_4^-` (`Singularity.Fidelity.weakLocalUniformization_of_affine`). The first half of Theorem 3.24.4 with `Fund_4` gives `Res_4^pr`, and `StrongResolutionOfRegularModificationFour` gives the resolution. -/
theorem patchingAlgClosedFour_of_fundamental (hfund : FundamentalTheoremFour.{u})
    (hreg : regularModification_of_weakLocalUniformization_fundamental_four.{u})
    (hstrong : StrongResolutionOfRegularModificationFour.{u}) : PatchingAlgClosedFour.{u} :=
  fun p hp hLU => hstrong p hp hLU (hreg p hp (Fidelity.weakLocalUniformization_of_affine
    (Fidelity.affineLocalUniformization_of_localUniformization (hLU 4 le_rfl))) (hfund p hp))

/-- **`Fund_4` and the change of the base field give `hpatch`.** -/
theorem resolution_of_localUniformization_four_of_fundamental (hfund : FundamentalTheoremFour.{u})
    (hreg : regularModification_of_weakLocalUniformization_fundamental_four.{u})
    (hstrong : StrongResolutionOfRegularModificationFour.{u})
    (hbase : ResolutionBaseChangeFour.{u}) : resolution_of_localUniformization_four.{u} :=
  resolution_of_localUniformization_four_iff.2
    ⟨patchingAlgClosedFour_of_fundamental hfund hreg hstrong, hbase⟩

end Results

section Main

/-- **The main reduction with patching over algebraically closed fields.** This is `resolutionDimFourCharP_of_problemW_residueAlgebraic` with `hpatch` replaced by `PatchingAlgClosedFour` and `ResolutionBaseChangeFour`. By `resolution_of_localUniformization_four_iff` the two forms have equivalent hypotheses. The library does not prove these hypotheses, and this theorem does not prove resolution in dimension 4. -/
theorem resolutionDimFourCharP_of_problemW_patchingAlgClosed
    (hW : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      ProblemW.{u} p 4 k)
    (hout : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      FoliatedLogMonomializationOutsideOpenCaseAlgebraic.{u} p 4 k)
    (htem : localUniformization_inseparable.{u})
    (hmono : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      MonomialInseparableStepResidueAlgebraic.{u} p 4 k)
    (hperf : LocalUniformizationOfPerfectFour.{u})
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u})
    (hpatchAC : PatchingAlgClosedFour.{u}) (hbase : ResolutionBaseChangeFour.{u}) :
    ResolutionDimFourCharP.{u} :=
  resolutionDimFourCharP_of_problemW_residueAlgebraic hW hout htem hmono hperf htwo hthree
    (resolution_of_localUniformization_four_iff.2 ⟨hpatchAC, hbase⟩)

/-- **The main reduction with `Fund_4`.** This is `resolutionDimFourCharP_of_problemW_residueAlgebraic` with `hpatch` replaced by four statements:
* `hfund`: `Fund_4` over algebraically closed fields (Volume 9, Conjecture 3.24.3, open);
* `hreg`: the first half of Theorem 3.24.4 (proved in the handbook);
* `hstrong`: `StrongResolutionOfRegularModificationFour` (open as far as we know);
* `hbase`: `ResolutionBaseChangeFour`, the change of the base field (open as far as we know).

The library does not prove these hypotheses, and this theorem does not prove resolution in dimension 4. -/
theorem resolutionDimFourCharP_of_problemW_fund4
    (hW : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      ProblemW.{u} p 4 k)
    (hout : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      FoliatedLogMonomializationOutsideOpenCaseAlgebraic.{u} p 4 k)
    (htem : localUniformization_inseparable.{u})
    (hmono : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      MonomialInseparableStepResidueAlgebraic.{u} p 4 k)
    (hperf : LocalUniformizationOfPerfectFour.{u})
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u})
    (hfund : FundamentalTheoremFour.{u})
    (hreg : regularModification_of_weakLocalUniformization_fundamental_four.{u})
    (hstrong : StrongResolutionOfRegularModificationFour.{u})
    (hbase : ResolutionBaseChangeFour.{u}) :
    ResolutionDimFourCharP.{u} :=
  resolutionDimFourCharP_of_problemW_patchingAlgClosed hW hout htem hmono hperf htwo hthree
    (patchingAlgClosedFour_of_fundamental hfund hreg hstrong) hbase

/-- **The first main reduction with `Fund_4`.** This is `resolutionDimFourCharP_of_problemW` with `hpatch` replaced by the four statements of `resolutionDimFourCharP_of_problemW_fund4`. The library does not prove these hypotheses, and this theorem does not prove resolution in dimension 4. -/
theorem resolutionDimFourCharP_of_problemW_fund4'
    (hW : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      ProblemW.{u} p 4 k)
    (hout : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      FoliatedLogMonomializationOutsideOpenCase.{u} p 4 k)
    (htem : localUniformization_inseparable.{u})
    (hmono : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      MonomialInseparableStep.{u} p 4 k)
    (hperf : LocalUniformizationOfPerfectFour.{u})
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u})
    (hfund : FundamentalTheoremFour.{u})
    (hreg : regularModification_of_weakLocalUniformization_fundamental_four.{u})
    (hstrong : StrongResolutionOfRegularModificationFour.{u})
    (hbase : ResolutionBaseChangeFour.{u}) :
    ResolutionDimFourCharP.{u} :=
  resolutionDimFourCharP_of_problemW hW hout htem hmono hperf htwo hthree
    (resolution_of_localUniformization_four_of_fundamental hfund hreg hstrong hbase)

/-- **The old main reduction follows from the form with patching over algebraically closed fields.** The hypotheses of `resolutionDimFourCharP_of_problemW_residueAlgebraic` give those of `resolutionDimFourCharP_of_problemW_patchingAlgClosed`. -/
example
    (hW : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      ProblemW.{u} p 4 k)
    (hout : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      FoliatedLogMonomializationOutsideOpenCaseAlgebraic.{u} p 4 k)
    (htem : localUniformization_inseparable.{u})
    (hmono : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      MonomialInseparableStepResidueAlgebraic.{u} p 4 k)
    (hperf : LocalUniformizationOfPerfectFour.{u})
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u})
    (hpatch : resolution_of_localUniformization_four.{u}) :
    ResolutionDimFourCharP.{u} :=
  have h := resolution_of_localUniformization_four_iff.1 hpatch
  resolutionDimFourCharP_of_problemW_patchingAlgClosed hW hout htem hmono hperf htwo hthree
    h.1 h.2

/-- **The new main reduction follows from the old one.** The four hypotheses of `resolutionDimFourCharP_of_problemW_fund4` give `hpatch` (`resolution_of_localUniformization_four_of_fundamental`). We know no proof that `hpatch` alone gives `Fund_4`. -/
example
    (hW : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      ProblemW.{u} p 4 k)
    (hout : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      FoliatedLogMonomializationOutsideOpenCaseAlgebraic.{u} p 4 k)
    (htem : localUniformization_inseparable.{u})
    (hmono : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      MonomialInseparableStepResidueAlgebraic.{u} p 4 k)
    (hperf : LocalUniformizationOfPerfectFour.{u})
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u})
    (hfund : FundamentalTheoremFour.{u})
    (hreg : regularModification_of_weakLocalUniformization_fundamental_four.{u})
    (hstrong : StrongResolutionOfRegularModificationFour.{u})
    (hbase : ResolutionBaseChangeFour.{u}) :
    ResolutionDimFourCharP.{u} :=
  resolutionDimFourCharP_of_problemW_residueAlgebraic hW hout htem hmono hperf htwo hthree
    (resolution_of_localUniformization_four_of_fundamental hfund hreg hstrong hbase)

end Main

end Singularity
