/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.MonomialChart
import Singularity.Charts.Proof.CoordinateBall
import Singularity.Charts.Translation
import Singularity.Monomialization.Chart.LocalStructure

/-!
# An étale coordinate model from a regular local chart

For Statement P (node SG0V10110G), item B4 (G11, the datum at the pushed point), on issue #1432. Let `C = (R; z; y; w)` be a regular local chart of a subfield `L` of `Ω`, with coordinates `ξ = (z, y, w)` listed in any order. This file shows that `L` has an étale coordinate model on `ξ` (`Charts.IsEtaleCoordModel`): a primitive element `θ ∈ R` and a monic `P` over `k[T_1, …, T_d]` with `L = k(ξ, θ)`, `L` separable over `k(ξ)`, `|ξ_i| ≤ 1`, `|θ| ≤ 1`, `P(ξ, θ) = 0` and `|∂_Y P(ξ, θ)| = 1`. Moreover `∂_Y P(ξ, θ)` is a unit of `R`, so the model is étale at the centre of `R`.

The element `θ` and its minimal polynomial `G` over `F = k(ξ)` come from Lemma 13.3.3(c) (`IsRegularLocalChart.exists_minpoly_root`): the coefficients of `G` lie in `k[ξ]`, `|G'(θ)| = 1`, and `R` is the local ring of `k[ξ, θ]`.

* `G` is monic with coefficients in `k[ξ]`, the image of `k[T]` under `T ↦ ξ`, so it lifts to a monic `P` over `k[T]`. Then `P(ξ, θ) = G(θ) = 0` and `∂_Y P(ξ, θ) = G'(θ)`.
* `∂_Y P(ξ, θ)` lies in `R`, as a polynomial in `ξ` and `θ`, and has absolute value `1`, so it is a unit of `R`.
* The ring `R` lies in `L`, and every element of `L` is a quotient of elements of the affine model, which lie in `R ⊆ k(ξ, θ)`. So `L = k(ξ, θ)`.
* `G` is irreducible with `G'(θ) ≠ 0`, so `G` is separable, `F(θ)` is separable over `F`, and `L = k(ξ, θ) ⊆ F(θ)`.

## Main results

* `Singularity.Monomialization.IsRegularLocalChart.exists_isEtaleCoordModel`: a regular local chart gives an étale coordinate model on its coordinates, étale at the centre of its ring.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts Polynomial

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

namespace IsRegularLocalChart

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
  (hC : IsRegularLocalChart L C)
include hC

/-- **An étale coordinate model from a chart.** A regular local chart `C` of `L`, with its coordinates listed by `e : Fin d ≃ C.Idx`, gives an étale coordinate model `(θ, P)` of `L` on the coordinates, with `θ ∈ R`, and `∂_Y P(ξ, θ)` is a unit of `R`: the model is étale at the centre of `R`. Take `θ` and its minimal polynomial `G` over `F = k(ξ)` from Lemma 13.3.3(c) and lift `G` to a monic `P` over `k[T]`. -/
theorem exists_isEtaleCoordModel {d : ℕ} (e : Fin d ≃ C.Idx) :
    ∃ θ ∈ C.ring, ∃ P : Polynomial (MvPolynomial (Fin d) k),
      IsEtaleCoordModel (fun i => ofAmbient L (C.coord (e i))) θ P ∧
      ∃ h : P.derivative.eval₂ (MvPolynomial.aeval fun i => C.coord (e i)).toRingHom θ ∈ C.ring,
        IsUnit (⟨_, h⟩ : C.ring) := by
  set F := IntermediateField.adjoin k (Set.range C.coord)
  obtain ⟨θ, hθ, hcoef, hder, hR⟩ := exists_minpoly_root hC
  have hRL : (C.ring : Set (HahnSeries ℝ κ)) ⊆ L := hC.model.localRing_subset
  have hint : IsIntegral F θ := by
    by_contra h
    rw [minpoly.eq_zero h, derivative_zero, map_zero, map_zero] at hder
    exact zero_ne_one hder
  -- `G` lifts to a monic `P` over `k[T]`
  set φ : MvPolynomial (Fin d) k →ₐ[k] HahnSeries ℝ κ := MvPolynomial.aeval fun i => C.coord (e i)
  have hS : ∀ x ∈ Algebra.adjoin k (Set.range C.coord), x ∈ Set.range φ.toRingHom := by
    intro x hx
    rw [← e.surjective.range_comp C.coord, Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨c, rfl⟩ := (AlgHom.mem_range _).1 hx
    exact ⟨c, rfl⟩
  obtain ⟨P, hP, -, hPm⟩ := lifts_and_degree_eq_and_monic (f := φ.toRingHom)
    ((lifts_iff_coeff_lifts ((minpoly F θ).map (algebraMap F (HahnSeries ℝ κ)))).2 fun n => by
      rw [coeff_map]
      exact hS _ (hcoef n))
    ((minpoly.monic hint).map (algebraMap F (HahnSeries ℝ κ)))
  have hP0 : P.eval₂ φ.toRingHom θ = 0 := by
    rw [← eval_map, hP, eval_map_algebraMap, minpoly.aeval]
  have hP1 : absVal (P.derivative.eval₂ φ.toRingHom θ) = 1 := by
    rw [← eval_map, ← derivative_map, hP, derivative_map, eval_map_algebraMap]
    exact hder
  -- `∂_Y P(ξ, θ)` is a unit of `R`
  have hφR : ∀ c, φ c ∈ C.ring := fun c => adjoin_coord_le hC (by
    rw [← e.surjective.range_comp C.coord, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨c, rfl⟩)
  have hDR : P.derivative.eval₂ φ.toRingHom θ ∈ C.ring := by
    rw [eval₂_eq_sum_range]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (hφR _) (Subalgebra.pow_mem _ hθ _)
  -- `L = k(ξ, θ)`
  have hT : ∀ x ∈ C.ring, x ∈ IntermediateField.adjoin k (insert θ (Set.range C.coord)) := by
    intro x hx
    rw [hR] at hx
    obtain ⟨a, ha, s, hs, -, rfl⟩ := hx
    exact div_mem (IntermediateField.algebra_adjoin_le_adjoin k _ ha)
      (IntermediateField.algebra_adjoin_le_adjoin k _ hs)
  have hL : L = IntermediateField.adjoin k (insert θ (Set.range C.coord)) := by
    refine le_antisymm (fun f hf => ?_) (IntermediateField.adjoin_le_iff.2
      (Set.insert_subset_iff.2 ⟨hRL hθ, Set.range_subset_iff.2 fun m => hRL (coord_mem hC m)⟩))
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hC.model.2.2.1 f hf
    exact div_mem (hT _ (mem_localRing_of_mem ha)) (hT _ (mem_localRing_of_mem hb))
  -- `L ⊆ F(θ)`, which is separable over `F`
  have hsep : IsSeparable F θ := by
    refine (separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 fun h => ?_
    rw [h, map_zero, map_zero] at hder
    exact zero_ne_one hder
  have : Algebra.IsSeparable F (IntermediateField.adjoin F {θ}) :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F _).2 hsep
  have hFθ : IntermediateField.adjoin k (insert θ (Set.range C.coord)) ≤
      (IntermediateField.adjoin F {θ}).restrictScalars k := by
    refine IntermediateField.adjoin_le_iff.2
      (Set.insert_subset_iff.2 ⟨IntermediateField.mem_adjoin_simple_self F θ, ?_⟩)
    rintro _ ⟨m, rfl⟩
    exact IntermediateField.algebraMap_mem (IntermediateField.adjoin F {θ})
      (⟨C.coord m, IntermediateField.subset_adjoin k _ ⟨m, rfl⟩⟩ : F)
  have hξ : ∀ i, ((ofAmbient L (C.coord (e i)) : L) : HahnSeries ℝ κ) = C.coord (e i) := fun i => by
    rw [ofAmbient_of_mem (hRL (coord_mem hC (e i)))]
  have hr : (Set.range fun i => C.coord (e i)) = Set.range C.coord := e.surjective.range_comp C.coord
  have hF : IntermediateField.adjoin k
      (Set.range fun i => ((ofAmbient L (C.coord (e i)) : L) : HahnSeries ℝ κ)) = F :=
    congrArg (IntermediateField.adjoin k) ((congrArg Set.range (funext hξ)).trans hr)
  refine ⟨θ, hθ, P, ?_, hDR, (isUnit_localRing_iff hC.model.2.2.2).2 hP1⟩
  simp only [IsEtaleCoordModel, hξ, hr]
  exact ⟨hPm, hL, fun f hf => by
    rw [hF]
    exact IntermediateField.isSeparable_of_mem_isSeparable F _
      ((IntermediateField.mem_restrictScalars k).1 (hFθ (hL.le hf))),
    fun i => hC.model.absVal_le_one (coord_mem hC (e i)), hC.model.absVal_le_one hθ, hP0, hP1⟩

end IsRegularLocalChart

end Singularity.Monomialization
