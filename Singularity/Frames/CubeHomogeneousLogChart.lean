/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.LogPBasisStalk
import Singularity.Frames.CubeHomogeneousChart
import Singularity.Frames.HomogeneousLogChart
import Singularity.Monomialization.PBasis.DegreeCount
import Singularity.Scheme.StalkFiniteType

/-!
# Homogeneous log charts at a point of a normalized blowup of a cube frame

Let `C` be a cube frame of `A` for `S`, `f : Y ⟶ X_S` the normalized blowup along a stable ideal
`Ξ`, `G` a graded chart cover of `Y` and `y` a point of `Y` whose prime is graded by the cube
weights. This file finishes item 7d.2a of Statement P (issue #1432), the homogeneous chart of
Theorem 7.12: a log chart at `y` for the boundary `π_S` with a free monoid can be replaced by one
with the same rank and dimension whose monomials and parameters are cube monomials, together with a
`p`-basis of the residue field lifted by cube monomials and the log Taylor map of the new chart.

The maximal ideal and the minimal primes of `π_S` at `y` are spanned by cube monomials
(`maximalIdeal_eq_span_isCubeMonomial`, `eq_span_isCubeMonomial_of_mem_minimalPrimes`), so the
chart comes from `LogChart.exists_logChart_of_free`. Every element of the stalk is a fraction of two
sections, and a section is the sum of its homogeneous components (`exists_mul_eq_isCubeMonomial`),
so the `p`-basis comes from `exists_isAbsolutePBasis_residue_of_mul_eq`, and the Taylor map from
Theorem 9.1.4 (`existsUnique_isLogTaylorMap_stalk`).

## Main results

* `Singularity.LinkFrame.CubeFrame.exists_mul_eq_isCubeMonomial`: every element of the stalk times
  a unit sum of cube monomials is a sum of cube monomials.
* `Singularity.LinkFrame.CubeFrame.exists_homogeneous_logChart`: the homogeneous chart.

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
  (G : GradedChartCover (blowupWeight hΞ hf) (C.frame.boundary.comap f))

include hw G in
/-- Every element `x` of the stalk at `y` satisfies `x b = a`, where `a` and `b` are sums of cube
monomials and `b` is a unit: `x = a / b` for sections `a`, `b` on `G.V y`, and a section is the sum
of its homogeneous components. -/
theorem exists_mul_eq_isCubeMonomial (y : Y) (x : Y.presheaf.stalk y) :
    ∃ a b, x * b = a ∧ IsUnit b ∧
      a ∈ AddSubmonoid.closure {r | IsCubeMonomial hΞ hf (algebraMap _ Y.functionField r)} ∧
      b ∈ AddSubmonoid.closure {r | IsCubeMonomial hΞ hf (algebraMap _ Y.functionField r)} := by
  classical
  let _ := chartGrading hw G y
  let _ : Algebra Γ(Y, (G.V y : Y.Opens)) (Y.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨y, G.mem y⟩
  have := (G.V y).2.isLocalization_stalk ⟨y, G.mem y⟩
  have hsum : ∀ s : Γ(Y, (G.V y : Y.Opens)), Y.presheaf.germ _ y (G.mem y) s ∈
      AddSubmonoid.closure {r | IsCubeMonomial hΞ hf (algebraMap _ Y.functionField r)} := by
    intro s
    rw [← DirectSum.sum_support_decompose (weightComap (C.cubeWeight hΞ hf)
      (sectionsToFunctionField (G.V y : Y.Opens) y (G.mem y))) s, map_sum]
    refine sum_mem fun i _ => AddSubmonoid.subset_closure ?_
    have hc := mem_weightComap.1 (DirectSum.decompose (weightComap (C.cubeWeight hΞ hf)
      (sectionsToFunctionField (G.V y : Y.Opens) y (G.mem y))) s i).2
    exact (isCubeMonomial_iff hΞ hf).2 ⟨i, hc⟩
  obtain ⟨⟨s, t⟩, rfl⟩ := IsLocalization.mk'_surjective
    ((G.V y).2.primeIdealOf ⟨y, G.mem y⟩).asIdeal.primeCompl x
  exact ⟨_, _, IsLocalization.mk'_spec _ s t, IsLocalization.map_units _ t, hsum s, hsum t⟩

include hw in
/-- **The homogeneous log chart (Theorem 7.12, item 7d.2a, free case).** Let the prime of `y` be
graded by the cube weights, and let `Ch` be a log chart for `π_S` at `y` with a free monoid. Then
there is a log chart `Ch'` for `π_S` at `y` with the same rank and dimension and an isomorphic
monoid, lifts `b` of a `p`-basis of the residue field and the log Taylor map `τ` of `Ch'` and `b`,
such that the monomials and parameters of `Ch'` and the `b_m` are cube monomials, and the monoid of
`Ch'` contains the unit vectors. -/
theorem exists_homogeneous_logChart {p : ℕ} [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p)
    {y : Y} (hy : IsGradedBy (C.cubeWeight hΞ hf)
      (((maximalIdeal (Y.presheaf.stalk y)).comap (Y.presheaf.germ _ y (G.mem y)).hom).toAddSubgroup.map
        (sectionsToFunctionField _ y (G.mem y)).toAddMonoidHom))
    (Ch : LogChart (Y.presheaf.stalk y) (pullbackIdealAt f C.cubeBoundary y))
    (φ : Ch.monoid ≃+ (Fin Ch.rank → ℕ)) :
    ∃ (Ch' : LogChart (Y.presheaf.stalk y) (pullbackIdealAt f C.cubeBoundary y)) (s : ℕ)
      (b : Fin s → Y.presheaf.stalk y)
      (τ : Y.presheaf.stalk y →+* MvPowerSeries (Fin Ch'.rank ⊕ Fin Ch'.dim ⊕ Fin s) _),
      Ch'.rank = Ch.rank ∧ Ch'.dim = Ch.dim ∧ Nonempty (Ch'.monoid ≃+ Ch.monoid) ∧
      (∃ _ : ExpChar (ResidueField (Y.presheaf.stalk y)) p,
        IsAbsolutePBasis p (fun m => residue _ (b m))) ∧ IsLogTaylorMap Ch' b τ ∧
      (∀ a, IsCubeMonomial hΞ hf (algebraMap _ Y.functionField (Ch'.mono a))) ∧
      (∀ l, IsCubeMonomial hΞ hf (algebraMap _ Y.functionField (Ch'.param l))) ∧
      (∀ m, IsCubeMonomial hΞ hf (algebraMap _ Y.functionField (b m))) ∧
      ∀ j, Pi.single j (1 : ℤ) ∈ Ch'.monoid := by
  have : LocallyOfFiniteType C.frame.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian C.frame.X := LocallyOfFiniteType.isLocallyNoetherian C.frame.toBase
  have := hf.isProper
  have := hf.isLocallyNoetherian
  have := (hf.isDomain_isIntegrallyClosed y).1
  have h1 : IsCubeMonomial hΞ hf (algebraMap (Y.presheaf.stalk y) Y.functionField 1) := by
    rw [map_one]
    exact (isCubeMonomial_iff hΞ hf).2 ⟨0, one_mem_cubeWeight hΞ hf⟩
  have hmul : ∀ a b : Y.presheaf.stalk y, IsCubeMonomial hΞ hf (algebraMap _ Y.functionField a) →
      IsCubeMonomial hΞ hf (algebraMap _ Y.functionField b) →
      IsCubeMonomial hΞ hf (algebraMap _ Y.functionField (a * b)) := by
    intro a b ha hb
    obtain ⟨m, hm⟩ := (isCubeMonomial_iff hΞ hf).1 ha
    obtain ⟨m', hm'⟩ := (isCubeMonomial_iff hΞ hf).1 hb
    rw [map_mul]
    exact (isCubeMonomial_iff hΞ hf).2 ⟨_, mul_mem_cubeWeight hΞ hf hw hm hm'⟩
  obtain ⟨Ch', hr, hd, hiso, hmono, hparam, hstd⟩ :=
    LogChart.exists_logChart_of_free (C := Ch) h1 hmul φ
    (maximalIdeal_eq_span_isCubeMonomial hw G y hy)
    fun q hq => eq_span_isCubeMonomial_of_mem_minimalPrimes hw G y hq
  -- the residue field is F-finite of characteristic `p`
  let φk : k →+* ResidueField (Y.presheaf.stalk y) := (residue _).comp
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ C.frame.toBase).appTop ≫ Y.presheaf.germ ⊤ y trivial).hom
  have hφ : φk.EssFiniteType := (essFiniteType_stalk k (f ≫ C.frame.toBase) y).comp
    (RingHom.FiniteType.of_surjective _ residue_surjective).essFiniteType
  let := φk.toAlgebra
  have : Algebra.EssFiniteType k (ResidueField (Y.presheaf.stalk y)) := by
    rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
    exact hφ
  have : CharP (ResidueField (Y.presheaf.stalk y)) p :=
    charP_of_injective_algebraMap (algebraMap k _).injective p
  obtain ⟨s, b, hbH, hb⟩ := exists_isAbsolutePBasis_residue_of_mul_eq
    (isFFiniteField_of_essFiniteType hk) (exists_mul_eq_isCubeMonomial hw G y)
  obtain ⟨τ, hτ, -⟩ := existsUnique_isLogTaylorMap_stalk k hk (f ≫ C.frame.toBase) y Ch' b hb
  exact ⟨Ch', s, b, τ, hr, hd, hiso, hb, hτ, hmono, hparam, hbH, hstd⟩

end Singularity.LinkFrame.CubeFrame
