/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeCentreContinuity
import Singularity.Frames.CubeGaussValue
import Singularity.Frames.CubeHomogeneousLogChart

/-!
# Homogeneous log charts at the centres of the Gauss extensions

Let `C` be a cube frame of `A` for `S`, `w` a valuative point of the link of `A`, `f : Y ⟶ X_S`
the normalized blowup along a stable ideal `Ξ` and `G` a graded chart cover of `Y`. For log radii
`ρ` in the box write `ζ_ρ` for the Gauss extension `C.gaussExtOf w ρ` and `ζ̂_ρ` for its lift to
the link of `Y`. This file is item 7d.2b of Statement P (issue #1432), the skeleton chart of
Theorem 7.12.

* The prime of the centre `y` of `ζ̂_ρ` is graded by the cube weights. On the chart `G.V y` the
  value at `ζ̂_ρ` of a section `s` is the Gauss value of `e⁻¹ s`, where `e : K(X_S) ≅ K(Y)`. A section
  is the sum of its homogeneous components, which are Laurent monomials `ι(g) t^m` carried by `e`,
  and the Gauss value of such a sum is the maximum of the values of its terms. So every component
  of a section of value `< 1` has value `< 1`.
* Hence the homogeneous chart of item 7d.2a applies at `y`: a log chart with a free monoid can be
  replaced by one whose monomials, parameters and `p`-basis lifts are cube monomials
  `e(ι(g) t^n)`, and the value of each of them at every `ζ_ρ` is `|g|_w e^(n · ρ)`.

## Main results

* `Singularity.LinkFrame.CubeFrame.IsCubeMonomial.exists_gaussExtOf_value`: the value of a cube
  monomial at every Gauss extension.
* `Singularity.LinkFrame.CubeFrame.isGradedBy_centre_lift_gaussExtOf`: the centre of `ζ̂_ρ` is
  graded.
* `Singularity.LinkFrame.CubeFrame.exists_homogeneousSkeletonChart`: the homogeneous chart at the
  centre of `ζ̂_ρ`, with the values of its coordinates over the whole box.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity.LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var}
  {C : A.CubeFrame S} {Ξ : C.frame.X.IdealSheafData} {hΞ : C.frame.IsStable Ξ}
  {Y : Scheme.{u}} [IsIntegral Y] {f : Y ⟶ C.frame.X} {hf : IsNormalizedBlowup f Ξ}
  {w : A.Link} (hw : w.toBethPoint.IsValuative)

/-- A cube monomial `ξ = e(ι(g) t^n)` has value `|e⁻¹ ξ|_{ζ_ρ} = |g|_w e^(n · ρ)` at every Gauss
extension `ζ_ρ`. -/
theorem IsCubeMonomial.exists_gaussExtOf_value {ξ : Y.functionField} (h : IsCubeMonomial hΞ hf ξ) :
    ∃ (g : A.X.functionField) (n : S → ℤ),
      ξ = blowupFieldEquiv hΞ hf (C.ι g * ∏ v, C.coordFn v ^ n v) ∧
      ∀ (ρ : Patching.Var → ℝ) (hρ : ρ ∈ cubeBox S),
        ((C.gaussExtOf w ρ hρ).toBethPoint.functionFieldValuation (C.isValuative_gaussExtOf hw ρ hρ)
          ((blowupFieldEquiv hΞ hf).symm ξ) : ℝ) =
          w.toBethPoint.functionFieldValuation hw g * Real.exp (∑ v, (n v : ℝ) * ρ v) := by
  obtain ⟨g, n, rfl⟩ := h
  refine ⟨g, n, rfl, fun ρ hρ => ?_⟩
  rw [RingEquiv.symm_apply_apply]
  exact C.functionFieldValuation_gaussExtOf_monomial hw hρ g n

variable (G : GradedChartCover (blowupWeight hΞ hf) (C.frame.boundary.comap f))

include hw in
/-- **The centre of a lifted Gauss extension is graded.** The prime of the centre `y` of `ζ̂_ρ`,
the lift of `ζ_ρ` to `Y`, is graded by the cube weights on the chart `G.V y`: the homogeneous
components of a section of value `< 1` at `ζ̂_ρ` have value `< 1`, by the Gauss formula. -/
theorem isGradedBy_centre_lift_gaussExtOf {ρ : Patching.Var → ℝ} (hρ : ρ ∈ cubeBox S) {y : Y}
    (hy : (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ hρ)).centre = y) :
    IsGradedBy (C.cubeWeight hΞ hf)
      (((maximalIdeal (Y.presheaf.stalk y)).comap (Y.presheaf.germ _ y (G.mem y)).hom).toAddSubgroup.map
        (sectionsToFunctionField _ y (G.mem y)).toAddMonoidHom) := by
  classical
  -- the Gauss inequality for Laurent polynomials whose exponents are cube weights
  have key : ∀ (s : Finset (Fin S.card → ℤ)) (g : (Fin S.card → ℤ) → A.X.functionField)
      {m : Fin S.card → ℤ}, m ∈ s →
      (C.gaussExtOf w ρ hρ).toBethPoint.functionFieldValuation (C.isValuative_gaussExtOf hw ρ hρ)
        (C.ι (g m) * ∏ v, C.coordFn v ^ m (C.order v)) ≤
      (C.gaussExtOf w ρ hρ).toBethPoint.functionFieldValuation (C.isValuative_gaussExtOf hw ρ hρ)
        (∑ i ∈ s, C.ι (g i) * ∏ v, C.coordFn v ^ i (C.order v)) := fun s g m hm =>
    (C.isGaussGraded_gaussExt w _ _).functionFieldValuation_le_sum
      (C.isValuative_gaussExtOf hw ρ hρ) (C.coordFn_ne_zero hw hρ) s
      (fun i v => i (C.order v)) (fun i _ i' _ h => funext fun j => by
        simpa using congrFun h (C.order.symm j)) g hm
  subst hy
  set u := LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ hρ) with hu
  let _ := chartGrading hw G u.centre
  refine (isHomogeneous_iff_isGradedBy (iSupIndep_cubeWeight hΞ hf hw)
    (sectionsToFunctionField_injective _ _ _) (weightComap (C.cubeWeight hΞ hf)
      (sectionsToFunctionField (G.V u.centre : Y.Opens) u.centre (G.mem u.centre)))
    (fun _ _ => Iff.rfl) _).1 ?_
  intro ℓ r hr
  -- the value of a section at `ζ̂_ρ` is the Gauss value of its image in `K(X_S)`
  have hval : ∀ x : Γ(Y, (G.V u.centre : Y.Opens)),
      u.seminorm ((Y.presheaf.germ _ u.centre (G.mem u.centre)).hom x) =
        ((C.gaussExtOf w ρ hρ).toBethPoint.functionFieldValuation (C.isValuative_gaussExtOf hw ρ hρ)
          ((blowupFieldEquiv hΞ hf).symm
            (sectionsToFunctionField _ u.centre (G.mem u.centre) x)) : ℝ) := fun x => by
    rw [← C.gaussValue_of_mem (hw := hw) (hρ := hρ)]
    exact C.seminorm_germ_lift_gaussExtOf hw hΞ hf (G.mem u.centre) x hρ (G.mem u.centre)
  have hmem : ∀ x : Γ(Y, (G.V u.centre : Y.Opens)),
      x ∈ (maximalIdeal (Y.presheaf.stalk u.centre)).comap
        (Y.presheaf.germ _ u.centre (G.mem u.centre)).hom ↔
      u.seminorm ((Y.presheaf.germ _ u.centre (G.mem u.centre)).hom x) < 1 := fun x => by
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact (u.toBethPoint.seminorm_lt_one_iff _).symm
  rw [hmem, hval] at hr ⊢
  refine lt_of_le_of_lt ?_ hr
  rw [NNReal.coe_le_coe]
  -- the homogeneous components of `r` are Laurent monomials carried by `e`
  choose g hg using fun i => (C.mem_cubeWeight hΞ hf).1 (mem_weightComap.1
    (DirectSum.decompose (weightComap (C.cubeWeight hΞ hf)
      (sectionsToFunctionField (G.V u.centre : Y.Opens) u.centre (G.mem u.centre))) r i).2)
  have hsum : (blowupFieldEquiv hΞ hf).symm
      (sectionsToFunctionField _ u.centre (G.mem u.centre) r) =
      ∑ i ∈ (DirectSum.decompose (weightComap (C.cubeWeight hΞ hf)
        (sectionsToFunctionField (G.V u.centre : Y.Opens) u.centre (G.mem u.centre))) r).support,
        C.ι (g i) * ∏ v, C.coordFn v ^ i (C.order v) := by
    conv_lhs => rw [← DirectSum.sum_support_decompose (weightComap (C.cubeWeight hΞ hf)
      (sectionsToFunctionField (G.V u.centre : Y.Opens) u.centre (G.mem u.centre))) r]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← hg i, RingEquiv.symm_apply_apply]
  by_cases hℓ : ℓ ∈ (DirectSum.decompose (weightComap (C.cubeWeight hΞ hf)
      (sectionsToFunctionField (G.V u.centre : Y.Opens) u.centre (G.mem u.centre))) r).support
  · rw [← hg ℓ, RingEquiv.symm_apply_apply, hsum]
    exact key _ g hℓ
  · rw [DFinsupp.notMem_support_iff.1 hℓ, ZeroMemClass.coe_zero, map_zero, map_zero, map_zero]
    exact zero_le

include hw G in
/-- **The homogeneous skeleton chart (Theorem 7.12, item 7d.2b).** Let `y` be the centre of the
lift `ζ̂_ρ₀` of a Gauss extension to `Y`, and `Ch` a log chart for `π_S` at `y` with a free monoid.
Then there is a log chart `Ch'` at `y` with the same rank and dimension and an isomorphic monoid,
lifts `b` of a `p`-basis of the residue field and the log Taylor map `τ` of `Ch'` and `b`, such that
every monomial, parameter and `b_m` is a cube monomial `e(ι(g) t^n)` whose value at every Gauss
extension `ζ_ρ` of the box is `|g|_w e^(n · ρ)`, and the monoid of `Ch'` contains the unit
vectors. -/
theorem exists_homogeneousSkeletonChart {p : ℕ} [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p)
    {ρ₀ : Patching.Var → ℝ} (hρ₀ : ρ₀ ∈ cubeBox S) {y : Y}
    (hy : (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ₀ hρ₀)).centre = y)
    (Ch : LogChart (Y.presheaf.stalk y) (pullbackIdealAt f C.cubeBoundary y))
    (φ : Ch.monoid ≃+ (Fin Ch.rank → ℕ)) :
    ∃ (Ch' : LogChart (Y.presheaf.stalk y) (pullbackIdealAt f C.cubeBoundary y)) (s : ℕ)
      (b : Fin s → Y.presheaf.stalk y)
      (τ : Y.presheaf.stalk y →+* MvPowerSeries (Fin Ch'.rank ⊕ Fin Ch'.dim ⊕ Fin s) _),
      Ch'.rank = Ch.rank ∧ Ch'.dim = Ch.dim ∧ Nonempty (Ch'.monoid ≃+ Ch.monoid) ∧
      (∃ _ : ExpChar (ResidueField (Y.presheaf.stalk y)) p,
        IsAbsolutePBasis p (fun m => residue _ (b m))) ∧ IsLogTaylorMap Ch' b τ ∧
      (∀ j, Pi.single j (1 : ℤ) ∈ Ch'.monoid) ∧
      ∀ x ∈ Set.range Ch'.mono ∪ Set.range Ch'.param ∪ Set.range b,
        ∃ (g : A.X.functionField) (n : S → ℤ),
          algebraMap _ Y.functionField x = blowupFieldEquiv hΞ hf (C.ι g * ∏ v, C.coordFn v ^ n v) ∧
          ∀ (ρ : Patching.Var → ℝ) (hρ : ρ ∈ cubeBox S),
            ((C.gaussExtOf w ρ hρ).toBethPoint.functionFieldValuation
              (C.isValuative_gaussExtOf hw ρ hρ)
              ((blowupFieldEquiv hΞ hf).symm (algebraMap _ Y.functionField x)) : ℝ) =
              w.toBethPoint.functionFieldValuation hw g * Real.exp (∑ v, (n v : ℝ) * ρ v) := by
  obtain ⟨Ch', s, b, τ, hr, hd, hiso, hb, hτ, hmono, hparam, hbH, hstd⟩ :=
    exists_homogeneous_logChart hw G hk (isGradedBy_centre_lift_gaussExtOf hw G hρ₀ hy) Ch φ
  refine ⟨Ch', s, b, τ, hr, hd, hiso, hb, hτ, hstd, fun x hx => ?_⟩
  obtain (⟨a, rfl⟩ | ⟨l, rfl⟩) | ⟨m, rfl⟩ := hx
  · exact (hmono a).exists_gaussExtOf_value hw
  · exact (hparam l).exists_gaussExtOf_value hw
  · exact (hbH m).exists_gaussExtOf_value hw

end Singularity.LinkFrame.CubeFrame
