/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.CrossingBlowup
import Singularity.Link.DivisorialVertex

/-!
# The exceptional line of the blowup of the origin in E6

This file proves Example (1) after Definition 7.6.1 of Volume 10: for `W = Bl_0 𝔸²` with exceptional line `E` and `π = (xy)`, the divisorial point `w_E` is the point `w_{1/2}` of E6, the midpoint of the skeleton. It is also the new vertex `w_{1/2} = w_E` of the skeleton of `W` in Example 7.6.7(1), with `m_E = 2`.

`W` is the toric variety of the star subdivision `Σ` of the quadrant `σ₀` at `(1, 1)` (`Singularity.CrossingBlowup.skeleton_blowup`). By Proposition 7.5.4(3), the strata of `(W, π 𝒪_W)` correspond to the nonzero cones of `Σ`, and the stratum of the ray through `(1, 1)` is the generic point `η` of a single component `E` with `v_E = (1, 1)`, since `v_E` is primitive. Its multiplicity is `m_E = ⟨(1, 1), (1, 1)⟩ = 2`. The vertex of `E` is the toric point of `v_E / m_E = (1/2, 1/2)`, which is `w_{1/2}`, and it is the divisorial point `w_E` (Example (2) after Definition 7.6.1, `Singularity.LinkPoint.isDivisorialPoint_of_isMonomialAt`).

## Main results

* `Singularity.CrossingBlowup.hull_one_one_mem`: the ray through `(1, 1)` is a cone of `Σ`.
* `Singularity.CrossingBlowup.divisorialPoint_blowup`: Example (1) after Definition 7.6.1, the exceptional line `E` of `Bl_0 𝔸²` has multiplicity `2`, and its divisorial point `w_E` exists and is `w_{1/2}`.
-/

open AlgebraicGeometry CategoryTheory
open scoped Matrix

universe u

namespace Singularity

namespace CrossingBlowup

open Toric

/-- The ray through `(1, 1)` is the cone `⟨0, (1, 1)⟩` of the star subdivision `Σ`. -/
theorem hull_one_one_mem :
    PointedCone.hull ℝ {toReal (![1, 1] : Fin 2 → ℤ)} ∈ fan.cones := by
  change _ ∈ fanCones
  rw [fanCones_eq.1]
  have hv : toReal (![1, 1] : Fin 2 → ℤ) ∈ quadrant := by
    rw [mem_quadrant]
    simp [toReal]
  refine Or.inr ⟨⊥, (Fan.faces isToricCone_orthant).bot_mem (isFace_refl quadrant), fun h => ?_,
    ⟨quadrant, isFace_refl _, bot_le, hv⟩, (bot_sup_eq _).symm⟩
  have h0 := congrFun ((Submodule.mem_bot _).1 h) 0
  simp [toReal] at h0

theorem hull_one_one_ne_bot : PointedCone.hull ℝ {toReal (![1, 1] : Fin 2 → ℤ)} ≠ ⊥ := fun h => by
  have h1 := mem_hull_singleton_self (toReal (![1, 1] : Fin 2 → ℤ))
  rw [h, Submodule.mem_bot] at h1
  have h0 := congrFun h1 0
  simp [toReal] at h0

/-- A primitive vector on the ray through `(1, 1)` is `(1, 1)`. -/
theorem eq_one_one_of_mem_hull {u : Fin 2 → ℤ} (hu : IsPrimitive u)
    (h : toReal u ∈ PointedCone.hull ℝ {toReal (![1, 1] : Fin 2 → ℤ)}) : u = ![1, 1] := by
  obtain ⟨c, hc, hcu⟩ := PointedCone.mem_hull_singleton.1 h
  have h0 : (u 0 : ℝ) = c := by simpa [toReal] using (congrFun hcu 0).symm
  have h1 : (u 1 : ℝ) = c := by simpa [toReal] using (congrFun hcu 1).symm
  have h01 : u 1 = u 0 := by exact_mod_cast h1.trans h0.symm
  have hn : (0 : ℤ) ≤ u 0 := by exact_mod_cast h0 ▸ hc
  have hu' : u = ((u 0).toNat : ℤ) • ![1, 1] := by
    rw [Int.toNat_of_nonneg hn]
    funext i
    fin_cases i
    · simp
    · simp [h01]
  have h1' := hu _ _ hu'
  rw [hu', h1', Nat.cast_one, one_smul]

variable (k : Type u) [Field k]

/-- **Example (1) after Definition 7.6.1** of Volume 10, with Example 7.6.7(1). Let `p : W = Bl_0 𝔸² → 𝔸²` be the blowup of the origin, as the toric morphism of the star subdivision of the quadrant at `(1, 1)`, and `π = (xy)`. There is a stratum point `η` of `(W, π 𝒪_W)` through which exactly one component `E` of the boundary passes, the exceptional line, with multiplicity `m_E = ord_E(xy) = 2`. The divisorial point `w_E` exists: a point of the link centred at `η`, and as a point of `L(𝔸², (xy))` it is the point `w_{1/2}` of E6, the midpoint of the skeleton.

By Proposition 7.5.4(3) (`Singularity.toricResolution`), `η` is the stratum of the ray through `(1, 1)` (`Singularity.CrossingBlowup.hull_one_one_mem`), and the vector `v_E` of each component through `η` is primitive on that ray, so it is `(1, 1)`, and `E` is the only component through `η`. Then `m_E = ⟨(1, 1), (1, 1)⟩ = 2`, and the vertex `Φ_E(1/2)` is the toric point of `(1/2, 1/2)`, which is `w_{1/2}` (`Singularity.CrossingBlowup.toricNorm_eq_segmentSeminorm`). It is the divisorial point `w_E` (`Singularity.LinkPoint.exists_isDivisorialPoint_isMonomialAt`). -/
theorem divisorialPoint_blowup :
    let p := fan.toricMorphism k quadrant (fan.le_of_support_eq support_fan)
    let π := (toricBoundary k quadrant charXY).comap p
    ∃ (η : fan.toricVariety k) (E : Set (fan.toricVariety k)), IsStratumPoint π η ∧
      componentsThrough π η = {E} ∧ boundaryMultiplicity π η E = 2 ∧
      ∃ w : LinkPoint (fan.toricVariety k) π, w.centre = η ∧ w.IsDivisorialPoint ∧
        ∀ f : toricRing k quadrant,
          BethPoint.sectionValue ⊤ (LinkPoint.comap p w).toBethPoint (toricSection k quadrant f) =
            segmentSeminorm k (1 / 2) (orthantAlgEquiv k f) := by
  intro p π
  obtain ⟨-, hsnc, v, hinj, himage, hmult, hbij, hcell, -, -⟩ := toricResolution k 2 quadrant
    isToricCone_orthant span_quadrant charXY interior_charXY fan support_fan
  obtain ⟨η, hη, hηc⟩ := hbij.surjOn ⟨hull_one_one_mem, hull_one_one_ne_bot⟩
  have hv : ∀ Z ∈ componentsThrough π η, v Z = ![1, 1] := fun Z hZ => by
    have hZv : v Z ∈ v '' boundaryComponents π := ⟨Z, hZ.1, rfl⟩
    rw [himage] at hZv
    refine eq_one_one_of_mem_hull hZv.1 ?_
    have hηc' : PointedCone.hull ℝ ((fun Z => toReal (v Z)) '' componentsThrough π η) =
        PointedCone.hull ℝ {toReal (![1, 1] : Fin 2 → ℤ)} := hηc
    rw [← hηc']
    exact Submodule.subset_span ⟨Z, hZ, rfl⟩
  obtain ⟨E, hE⟩ := hη.1
  have hcomp : componentsThrough π η = {E} := Set.eq_singleton_iff_unique_mem.2
    ⟨hE, fun Z hZ => hinj hZ.1 hE.1 ((hv Z hZ).trans (hv E hE).symm)⟩
  have hm : boundaryMultiplicity π η E = 2 := by
    have h := hmult E hE.1 η hE.2
    rw [hv E hE] at h
    have h2 : ((charXY : monoid quadrant) : Fin 2 → ℤ) ⬝ᵥ ![1, 1] = 2 := by
      simp [charXY, dotProduct, Fin.sum_univ_two]
    exact_mod_cast h.trans h2
  obtain ⟨T, z, hz⟩ := hsnc.exists_isLocalEquations η
  have hTE : T = {E} := Finset.coe_eq_singleton.1 (hz.1.trans hcomp)
  have hT : Fintype.card T = 1 := by
    rw [Fintype.card_coe, hTE, Finset.card_singleton]
  obtain ⟨w, hwc, hwd, hwm⟩ := LinkPoint.exists_isDivisorialPoint_isMonomialAt
    (fan.toSpec k) hsnc hη hz hT
  refine ⟨η, E, hη, hcomp, hm, w, hwc, hwd, fun f => ?_⟩
  have hα := LinkPoint.one_div_mem_stratumSimplex hsnc hz hT
  have hw := ((hcell η hη T z hz).2 _ hα w).1 hwm f
  refine hw.trans (Eq.trans ?_ (toricNorm_eq_segmentSeminorm (1 / 2) f))
  have : Unique T := (Fintype.card_eq_one_iff_nonempty_unique.mp hT).some
  have hiE : ∀ i : T, i.1 = E := fun ⟨i, hi⟩ => by
    rw [hTE, Finset.mem_singleton] at hi
    exact hi
  congr 1
  rw [Fintype.sum_unique, hiE, hm, hv E hE]
  funext j
  fin_cases j <;> simp [toReal]
  norm_num

end CrossingBlowup

end Singularity
