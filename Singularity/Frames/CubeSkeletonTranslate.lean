/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeSkeletonChart
import Singularity.Frames.CubeUnitBall

/-!
# Translating Gauss values across the box

Let `C` be a cube frame of `A` for `S` and `w` a valuative point of the link of `A`. For log radii
`ρ` in the box write `ζ_ρ` for the Gauss extension `C.gaussExtOf w ρ`. This file is item 7d.3b1 of
Statement P (issue #1432), the first part of the monomial clause of Theorem 7.12.

* The value at `ζ_ρ` of a Laurent polynomial `∑_i ι(g_i) t^(n_i)` with distinct exponents is the
  maximum over `i` of the value of its term at `ζ_ρ₀`, times `e^(n_i · (ρ - ρ₀))`. So a monomial
  expansion found at one radius `ρ₀` gives the values at every radius of the box.
* On a chart of a graded chart cover of a normalized blowup along a stable ideal, every section is,
  through `e : K(X_S) ≅ K(Y)`, such a Laurent polynomial: the sum of its homogeneous components.
* At a point invariant under the unit Taylor ball, every log chart at the centre of a point over the
  rescaled point has no parameters. The Taylor coefficient of a parameter `y_l` in the direction
  `Y_l` is `1`, so invariance gives `1 ≤ |y_l|`, while `y_l` lies in the maximal ideal.

## Main results

* `Singularity.LinkFrame.CubeFrame.functionFieldValuation_gaussExtOf_sum_translate`: the
  translation formula.
* `Singularity.LinkFrame.CubeFrame.symm_sectionsToFunctionField_eq_sum`: sections of a graded
  chart are Laurent polynomials in the cube coordinates.
* `Singularity.LinkFrame.CubeFrame.IsUnitBallInvariantAt.dim_eq_zero`: log charts at an invariant
  point have dimension `0`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity.LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var}

section Translate

variable (C : A.CubeFrame S) {w : A.Link} (hw : w.toBethPoint.IsValuative)

/-- **Translation of Gauss values (T).** For a Laurent polynomial `∑_i ι(g_i) t^(n_i)` with distinct
exponents and radii `ρ, ρ₀` in the box, `|∑_i ι(g_i) t^(n_i)|_{ζ_ρ}` is the maximum over `i` of
`|ι(g_i) t^(n_i)|_{ζ_ρ₀} e^(n_i · (ρ - ρ₀))`. -/
theorem functionFieldValuation_gaussExtOf_sum_translate {ρ ρ₀ : Patching.Var → ℝ}
    (hρ : ρ ∈ cubeBox S) (hρ₀ : ρ₀ ∈ cubeBox S) {ι : Type} (s : Finset ι)
    (g : ι → A.X.functionField) (n : ι → S → ℤ) (hn : Set.InjOn n s) :
    (C.gaussExtOf w ρ hρ).toBethPoint.functionFieldValuation (C.isValuative_gaussExtOf hw ρ hρ)
      (∑ i ∈ s, C.ι (g i) * ∏ v, C.coordFn v ^ n i v) =
        s.sup fun i => (C.gaussExtOf w ρ₀ hρ₀).toBethPoint.functionFieldValuation
          (C.isValuative_gaussExtOf hw ρ₀ hρ₀) (C.ι (g i) * ∏ v, C.coordFn v ^ n i v) *
            Real.toNNReal (Real.exp (∑ v, (n i v : ℝ) * (ρ v - ρ₀ v))) := by
  rw [C.functionFieldValuation_gaussExtOf_sum_of_injOn hw hρ s n hn g]
  refine Finset.sup_congr rfl fun i _ => NNReal.coe_injective ?_
  rw [NNReal.coe_mul, NNReal.coe_mul, C.functionFieldValuation_gaussExtOf_monomial hw hρ₀,
    Real.coe_toNNReal _ (Real.exp_pos _).le, Real.coe_toNNReal _ (Real.exp_pos _).le, mul_assoc,
    ← Real.exp_add, ← Finset.sum_add_distrib]
  exact congrArg (_ * ·) (congrArg Real.exp (Finset.sum_congr rfl fun v _ => by ring))

end Translate

section Chart

variable {C : A.CubeFrame S} {Ξ : C.frame.X.IdealSheafData} {hΞ : C.frame.IsStable Ξ}
  {Y : Scheme.{u}} [IsIntegral Y] {f : Y ⟶ C.frame.X} {hf : IsNormalizedBlowup f Ξ}
  {w : A.Link} (hw : w.toBethPoint.IsValuative)

include hw in
/-- **Sections of a graded chart are Laurent polynomials.** On the chart `G.V y` of a graded chart
cover of a normalized blowup along a stable ideal, the image in `K(X_S)` of every section is a
Laurent polynomial `∑_i ι(g_i) t^(n_i)` in the cube coordinates with distinct exponents: the sum of
its homogeneous components. -/
theorem symm_sectionsToFunctionField_eq_sum
    (G : GradedChartCover (blowupWeight hΞ hf) (C.frame.boundary.comap f)) (y : Y)
    (r : Γ(Y, (G.V y : Y.Opens))) :
    ∃ (s : Finset (Fin S.card → ℤ)) (g : (Fin S.card → ℤ) → A.X.functionField)
      (n : (Fin S.card → ℤ) → S → ℤ), Set.InjOn n s ∧
        (blowupFieldEquiv hΞ hf).symm (sectionsToFunctionField _ y (G.mem y) r) =
          ∑ i ∈ s, C.ι (g i) * ∏ v, C.coordFn v ^ n i v := by
  classical
  let _ := chartGrading hw G y
  choose g hg using fun i => (C.mem_cubeWeight hΞ hf).1 (mem_weightComap.1
    (DirectSum.decompose (weightComap (C.cubeWeight hΞ hf)
      (sectionsToFunctionField (G.V y : Y.Opens) y (G.mem y))) r i).2)
  have hinj : Set.InjOn (fun (i : Fin S.card → ℤ) (v : S) => i (C.order v))
      ((DirectSum.decompose (weightComap (C.cubeWeight hΞ hf)
        (sectionsToFunctionField (G.V y : Y.Opens) y (G.mem y))) r).support : Set _) :=
    fun i _ i' _ h => funext fun j => by simpa using congrFun h (C.order.symm j)
  refine ⟨(DirectSum.decompose (weightComap (C.cubeWeight hΞ hf)
    (sectionsToFunctionField (G.V y : Y.Opens) y (G.mem y))) r).support, g, _, hinj, ?_⟩
  conv_lhs => rw [← DirectSum.sum_support_decompose (weightComap (C.cubeWeight hΞ hf)
    (sectionsToFunctionField (G.V y : Y.Opens) y (G.mem y))) r]
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← hg i, RingEquiv.symm_apply_apply]

end Chart

variable {C : A.CubeFrame S}

/-- **No parameters at an invariant point.** Let `z` be invariant under the unit Taylor ball of `Ξ`.
Every log chart at the centre of a point `w'` over the rescaled point, on a normalized blowup along
`Ξ`, that has lifts of an absolute `p`-basis and a log Taylor map, has dimension `0`: the Taylor
coefficient of a parameter `y_l` in the direction `Y_l` is `1`, so invariance gives `1 ≤ |y_l|_w'`,
while `y_l` lies in the maximal ideal, so `|y_l|_w' < 1`. -/
theorem IsUnitBallInvariantAt.dim_eq_zero {p : ℕ} {Ξ : C.frame.X.IdealSheafData}
    {z : C.frame.Link} (h : C.IsUnitBallInvariantAt p Ξ z) {Y : Scheme.{u}} {f : Y ⟶ C.frame.X}
    (hf : IsNormalizedBlowup f Ξ) {w' : BethPoint Y} (hw' : w'.LiesOver f (C.rescale z))
    (Ch : LogChart (Y.presheaf.stalk w'.centre) (pullbackIdealAt f C.cubeBoundary w'.centre))
    {s : ℕ} (b : Fin s → Y.presheaf.stalk w'.centre)
    (hb : ∃ _ : ExpChar (ResidueField (Y.presheaf.stalk w'.centre)) p,
      IsAbsolutePBasis p (fun m => residue _ (b m)))
    (τ : Y.presheaf.stalk w'.centre →+*
      MvPowerSeries (Fin Ch.rank ⊕ Fin Ch.dim ⊕ Fin s) (Y.presheaf.stalk w'.centre))
    (hτ : IsLogTaylorMap Ch b τ) : Ch.dim = 0 := by
  by_contra hd
  let l : Fin Ch.dim := ⟨0, Nat.pos_of_ne_zero hd⟩
  have hc := h.2 Y f hf w' hw' Ch s b hb τ hτ (Ch.param l)
    (Finsupp.single (Sum.inr (Sum.inl l)) 1)
  simp only [hτ.map_param, map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X,
    Finsupp.single_eq_zero, one_ne_zero, ↓reduceIte, zero_add, map_one] at hc
  have hm : Ch.param l ∈ maximalIdeal (Y.presheaf.stalk w'.centre) := by
    rw [Ch.maximalIdeal_eq]
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨l, rfl⟩)
  exact absurd hc (not_le.2 (w'.lt_one _ hm))

end Singularity.LinkFrame.CubeFrame
