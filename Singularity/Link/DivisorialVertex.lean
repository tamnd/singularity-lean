/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.Divisorial
import Singularity.Link.SkeletonDisjoint
import Singularity.Link.StratumPoint

/-!
# The vertices of the skeleton of an snc pair are divisorial

This file proves Example (2) after Definition 7.6.1 of Volume 10: for an snc pair `(X, π)` and a component `D_i` of the boundary with multiplicity `m_i`, the vertex `Φ_{D_i}(1/m_i)` of the skeleton is the divisorial point `w_{D_i} = exp(-ord_{D_i}/m_i)`, with `W = X`.

The generic point `η` of `D_i` is the generic point of a stratum with one component through it, and a local equation `z` of `D_i` at `η` generates the maximal ideal of the regular local ring `𝒪_{X,η}`, which has dimension `1` (`Singularity.IsLocalEquations.isRegularSystemOfParameters_of_isStratumPoint`). The monomial point `Φ_{D_i}(1/m_i)` exists (Theorem 7.5.3(1)) and, its weight being positive, it is centred at `η`. A point of the link is centred in `V(π)` and `π` is nonzero at its centre, so `w_{D_i}` exists, and it is the only point of the link centred at `η` (Definition 7.6.1). So the two points agree.

## Main results

* `Singularity.LinkPoint.centre_mem_support`, `Singularity.LinkPoint.stalkIdeal_ne_bot`: a point of `L(X, π)` is centred in `V(π)`, and `π` is nonzero at its centre.
* `Singularity.LinkPoint.isDivisorialPoint_of_isMonomialAt`: Example (2) after Definition 7.6.1, the vertex `Φ_{D_i}(1/m_i)` is the divisorial point `w_{D_i}`, centred at the generic point of `D_i`.
* `Singularity.LinkPoint.isMonomialAt_of_centre_eq`: Example (2) after Definition 7.6.1, a point of the link centred at the generic point of `D_i`, that is `w_{D_i}`, is the vertex `Φ_{D_i}(1/m_i)`.
* `Singularity.LinkPoint.exists_isDivisorialPoint_isMonomialAt`: the divisorial point `w_{D_i}` exists and is the vertex `Φ_{D_i}(1/m_i)`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

namespace LinkPoint

variable {X : Scheme.{u}} {π : X.IdealSheafData}

/-- A point of `L(X, π)` is centred in `V(π)`: away from `V(π)` the stalk of `π` is the unit ideal, of norm `1 ≠ e⁻¹`. -/
theorem centre_mem_support (w : LinkPoint X π) : w.centre ∈ π.support := by
  rw [← stalkIdeal_ne_top_iff]
  intro h
  have hw : seminormIdeal w.seminorm (stalkIdeal π w.centre) = Real.exp (-1) :=
    w.idealNorm_boundary
  rw [h, seminormIdeal_top w.le_one] at hw
  exact (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)).ne hw.symm

/-- The stalk of `π` at the centre of a point of `L(X, π)` is nonzero: the zero ideal has norm `0 ≠ e⁻¹`. -/
theorem stalkIdeal_ne_bot (w : LinkPoint X π) : stalkIdeal π w.centre ≠ ⊥ := by
  intro h
  have hw : seminormIdeal w.seminorm (stalkIdeal π w.centre) = Real.exp (-1) :=
    w.idealNorm_boundary
  rw [h, seminormIdeal_bot] at hw
  exact (Real.exp_pos _).ne hw

variable [IsLocallyNoetherian X] {η : X} {T : Finset (Set X)} {z : T → X.presheaf.stalk η}

/-- With one component `D_i` through `η`, the weight `1/m_i` is the point of the simplex `Δ_{D_i} = {α ≥ 0 : m_i α = 1}`. -/
theorem one_div_mem_stratumSimplex (hπ : IsSncPair π) (hz : IsLocalEquations π η T z)
    (hT : Fintype.card T = 1) :
    (fun i : T => 1 / (boundaryMultiplicity π η i.1 : ℝ)) ∈ stratumSimplex π η T := by
  have : Unique T := (Fintype.card_eq_one_iff_nonempty_unique.mp hT).some
  refine ⟨fun i => by positivity, ?_⟩
  rw [Fintype.sum_unique]
  exact mul_one_div_cancel (Nat.cast_ne_zero.mpr
    (Nat.one_le_iff_ne_zero.mp (hz.one_le_boundaryMultiplicity hπ _)))

/-- Example (2) after Definition 7.6.1 of Volume 10: for an snc pair, a point of the link that is the vertex `Φ_{D_i}(1/m_i)` of the skeleton, the monomial point with weight `1/m_i` in a local equation of the component `D_i` at its generic point `η`, is the divisorial point `w_{D_i} = exp(-ord_{D_i}/m_i)` of `D_i` (with `W = X`), and it is centred at `η`.

The generic point `η` of `D_i` is the generic point of a stratum with `T = {D_i}`. The weight is positive and the local equation generates the maximal ideal of `𝒪_{X,η}`, so the point is centred at `η` (`Singularity.BethPoint.IsMonomialAt.centre_eq`). The local ring `𝒪_{X,η}` is regular of dimension `|T| = 1`, so `w_{D_i}` exists (`Singularity.LinkPoint.exists_isDivisorialPoint`) and is the only point of the link centred at `η`. -/
theorem isDivisorialPoint_of_isMonomialAt (hπ : IsSncPair π) (hη : IsStratumPoint π η)
    (hz : IsLocalEquations π η T z) (hT : Fintype.card T = 1) {u : LinkPoint X π}
    (hu : u.IsMonomialAt η z fun i => 1 / (boundaryMultiplicity π η i.1 : ℝ)) :
    u.IsDivisorialPoint ∧ u.centre = η := by
  have hsys := hz.isRegularSystemOfParameters_of_isStratumPoint hπ hη
  have hpos : ∀ i : T, 0 < 1 / (boundaryMultiplicity π η i.1 : ℝ) := fun i =>
    one_div_pos.mpr (Nat.cast_pos.mpr (hz.one_le_boundaryMultiplicity hπ i))
  have hc : u.centre = η := hu.centre_eq hsys.1 hpos
  have := hπ.isRegularScheme η
  have hdim : ringKrullDim (X.presheaf.stalk η) = 1 := by
    rw [hsys.2, hT, Nat.cast_one]
  have hsupp : η ∈ π.support := hc ▸ u.centre_mem_support
  have hbot : stalkIdeal π η ≠ ⊥ := by
    rw [← hc]
    exact u.stalkIdeal_ne_bot
  obtain ⟨v, hv, hd⟩ := exists_isDivisorialPoint hdim hsupp hbot
  obtain rfl := hd.eq_of_centre_eq (hc.trans hv.symm)
  exact ⟨hd, hc⟩

/-- Example (2) after Definition 7.6.1 of Volume 10: for an snc pair over a field, the divisorial point `w_{D_i}` of a component `D_i` of the boundary, given as a point `v` of the link centred at the generic point `η` of `D_i`, is the vertex `Φ_{D_i}(1/m_i)` of the skeleton: the monomial point with weight `1/m_i` in a local equation of `D_i` at `η`.

The vertex exists by Theorem 7.5.3(1) (`Singularity.LinkPoint.exists_isMonomialAt_of_isStratumPoint_of_hom`). It is the divisorial point centred at `η` (`Singularity.LinkPoint.isDivisorialPoint_of_isMonomialAt`), which is the only point of the link centred at `η`. -/
theorem isMonomialAt_of_centre_eq {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    (hπ : IsSncPair π) (hη : IsStratumPoint π η) (hz : IsLocalEquations π η T z)
    (hT : Fintype.card T = 1) {v : LinkPoint X π} (hv : v.centre = η) :
    v.IsMonomialAt η z fun i => 1 / (boundaryMultiplicity π η i.1 : ℝ) := by
  obtain ⟨u, hu⟩ := exists_isMonomialAt_of_isStratumPoint_of_hom f hπ hη hz
    (one_div_mem_stratumSimplex hπ hz hT)
  obtain ⟨hd, hc⟩ := isDivisorialPoint_of_isMonomialAt hπ hη hz hT hu
  obtain rfl := hd.eq_of_centre_eq (hv.trans hc.symm)
  exact hu

/-- Example (2) after Definition 7.6.1 of Volume 10: for an snc pair over a field and a component `D_i` of the boundary with generic point `η`, the divisorial point `w_{D_i}` exists, is centred at `η`, and is the vertex `Φ_{D_i}(1/m_i)` of the skeleton. -/
theorem exists_isDivisorialPoint_isMonomialAt {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    (hπ : IsSncPair π) (hη : IsStratumPoint π η) (hz : IsLocalEquations π η T z)
    (hT : Fintype.card T = 1) :
    ∃ v : LinkPoint X π, v.centre = η ∧ v.IsDivisorialPoint ∧
      v.IsMonomialAt η z fun i => 1 / (boundaryMultiplicity π η i.1 : ℝ) := by
  obtain ⟨u, hu⟩ := exists_isMonomialAt_of_isStratumPoint_of_hom f hπ hη hz
    (one_div_mem_stratumSimplex hπ hz hT)
  obtain ⟨hd, hc⟩ := isDivisorialPoint_of_isMonomialAt hπ hη hz hT hu
  exact ⟨u, hc, hd, hu⟩

end LinkPoint

end Singularity
