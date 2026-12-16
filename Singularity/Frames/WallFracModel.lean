/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.WallModelTransport
import Singularity.Link.ModelIndependence
import Singularity.Scheme.NormalizedBlowupExists
import Singularity.Scheme.NormalizedBlowupIso

/-!
# (W0) and goodness from fraction models with a homogeneous chart

This file belongs to the class correction step DS.4c of the plan for Statement P(a) (item PC.5c.2 of issue #1432), step (DS) at the scheme level. Let `q : X_T ⟶ X_S` restrict `C` to `C₀` with `T = S ∪ {v}`, `Ξ` a stable ideal sheaf of `X_T` and `u` a point of the link of `X_T`. Suppose that at the centre `z` of every point over `û` of every normalized blowup `ρ` along `Ξ` there is a fraction model `(D, y, e)` of the stalk (`IsFracModel`) with a homogeneous chart for `π_T` whose free weights lie in `H_y`. This is the output of the construction of step (DS), whose graded chart rings need not be integrally closed, so they are fraction models rather than wall models.

Then (W0), `ClassZeroAt κ v Ξ u`, holds: every wall model of the stalk is a fraction model, and fraction models of the same stalk carry the same charts and the same `H_y` (`classZeroAt_of_exists_fracModel`). And `Ξ` is good at `u`: a normalized blowup `f` along `Ξ` exists, `û` lifts to it because `f` is an isomorphism off the support of `Ξ`, which lies in `V(π)`, and `|π|_û = e^(-1/(1 + c(u)))` is not `0` (Theorem 7.3.5(1), `BethPoint.exists_comap_eq`). The chart moved along `e` makes the centre of the lift log regular for `π_T`, so `Ξ` is good at `u` by Proposition 9.2.5(4) (`isGoodAt_iff_isLogRegular`).

## Main results

* `Singularity.LinkFrame.CubeFrame.Restricts.classZeroAt_isGoodAt_of_fracModel`: (W0) and goodness at `u` from fraction models with a homogeneous chart.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Topology
open scoped LaurentPolynomial

universe u

namespace Singularity

namespace LinkFrame.CubeFrame

variable {p : ℕ} {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}
  {C : A.CubeFrame T} {C₀ : A.CubeFrame S} {q : C.frame.X ⟶ C₀.frame.X}
  {κ : C₀.frame.X.functionField →+* C.frame.X.functionField}

/-- **(W0) and goodness from fraction models** (step (DS) of item PC.5c.2, PR 8e3). Let `q : X_T ⟶ X_S` restrict `C` to `C₀` with `T = S ∪ {v}`, `Ξ` a stable ideal sheaf of `X_T` and `u` a point of the link of `X_T`. Suppose that at the centre of every point over `û` of every normalized blowup `ρ` along `Ξ` some fraction model `(D, y, e)` of the stalk has a homogeneous chart for `π_T 𝒪_Z` whose free weights lie in `H_y`. Then `C.ClassZeroAt κ v Ξ u` holds and `Ξ` is good at `u`. -/
theorem Restricts.classZeroAt_isGoodAt_of_fracModel [Fact p.Prime] [CharP k p]
    (hk : IsFFiniteField k p) (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    {v : T} (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S)
    {Ξ : C.frame.X.IdealSheafData} (hΞ : C.frame.IsStable Ξ) {u : C.frame.Link}
    (hDS : ∀ ⦃Z : Scheme.{u}⦄ ⦃ρ : Z ⟶ C.frame.X⦄, IsNormalizedBlowup ρ Ξ →
      ∀ w' : BethPoint Z, w'.LiesOver ρ (C.rescale u) →
        ∃ (D : Subring C₀.frame.X.functionField[T;T⁻¹]) (y : Ideal D) (_ : y.IsPrime)
          (e : Localization.AtPrime y ≃+* Z.presheaf.stalk w'.centre),
          IsFracModel κ v ρ w'.centre D y e ∧
          ∃ Ch : WallQuotient.HomChart D y ((pullbackIdealAt ρ C.cubeBoundary w'.centre).comap e),
            ∀ i, Ch.dz i ∈ WallQuotient.unitDegrees D y) :
    C.ClassZeroAt κ v Ξ u ∧ C.IsGoodAt p Ξ u := by
  have : LocallyOfFiniteType C.frame.toBase := IsVariety.finiteType
  have : QuasiCompact C.frame.toBase := IsVariety.quasiCompact
  have : IsNoetherian C.frame.X := Reduction.isNoetherian_of_isVariety C.frame.toBase
  have hX := C.frame.isIntegrallyClosed
  have hπ : IsNowhereDense (C.frame.boundary.support : Set C.frame.X) :=
    isNowhereDense_support_of_invertible C.frame.boundary_invertible
  have hΞd : IsNowhereDense (Ξ.support : Set C.frame.X) := hπ.mono hΞ.2.1
  refine ⟨classZeroAt_of_exists_fracModel hq hκ hv hT hΞd hDS, ?_⟩
  -- Goodness: lift `û` to a normalized blowup along `Ξ`, where the chart gives log regularity.
  obtain ⟨Y, f, hf⟩ := exists_isNormalizedBlowup C.frame.X C.frame.toBase Ξ hΞd
  have := hf.isIso_restrict_supportCompl hX
  have := hf.isProper
  have hU : (C.frame.boundary.support : Set C.frame.X)ᶜ ⊆ (supportCompl Ξ : Set C.frame.X) :=
    Set.compl_subset_compl.2 hΞ.2.1
  have hu0 : (C.rescale u).idealNorm C.frame.boundary ≠ 0 := by
    rw [idealNorm_rescale, u.idealNorm_boundary]
    exact (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne'
  obtain ⟨w', hw'⟩ := BethPoint.exists_comap_eq f hU (C.rescale u) hu0
  have hlies : w'.LiesOver f (C.rescale u) := hw' ▸ BethPoint.liesOver_comap f w'
  obtain ⟨D, y, _, e, -, Ch, -⟩ := hDS hf w' hlies
  have hP : ((pullbackIdealAt f C.cubeBoundary w'.centre).comap e).map e =
      pullbackIdealAt f C.cubeBoundary w'.centre :=
    Ideal.map_comap_of_surjective _ e.surjective _
  exact (isGoodAt_iff_isLogRegular k hk C.frame.toBase).2
    ⟨Y, f, hf, w', hlies, ⟨Ch.chart.mapEquiv e hP⟩⟩

end LinkFrame.CubeFrame

end Singularity
