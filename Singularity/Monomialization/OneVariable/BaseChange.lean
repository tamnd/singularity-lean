/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.Measure

/-!
# Base change by algebraic elements

Proposition 15.1.5(d) and (e) of Volume 10 of the handbook. Each step of the one variable induction replaces the base `l` by `l(a)` for an element `a` algebraic over `l`, and often `U` by `U - a`. Enlarging the base shrinks the disc, so the potential does not grow, and translating by an element of the base moves the disc and the zeros together, so neither the potential nor the root degree sum changes.

The results hold for any subfields `F ⊆ F'` of `Ω` and any `U`; the book states them for `F = l` and `F' = l(a)`. The polynomial `ψ ∈ F[Y]` read in `F'[Y]` is `ψ.map (IntermediateField.inclusion h)`, and `ψ(Y + a)` is `ψ.comp (X + C a)`.

## Main results

* `isAlgebraic_of_mem_roots`: a root of `ψ ∈ F[Y]` in `Ω` is algebraic over `F`.
* `pot_map_inclusion_le`: Proposition 15.1.5(d), `pot(F', U, ψ) ≤ pot(F, U, ψ)` for `F ⊆ F'`.
* `disc_sub`: Proposition 15.1.5(e), `B_F(U - a) = B_F(U) - a` for `a ∈ F`.
* `pot_comp_X_add_C`: Proposition 15.1.5(e), `pot(F, U - a, ψ(Y + a)) = pot(F, U, ψ)`.
* `rootDegreeSum_comp_X_add_C`: Proposition 15.1.5(e), `rds(F, ψ(Y + a)) = rds(F, ψ)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {F F' : IntermediateField k (HahnSeries ℝ κ)} {U : HahnSeries ℝ κ}

/-- The zeros of `p(Y + b)` are the zeros of `p` moved by `-b`, with the same multiplicities. -/
theorem roots_comp_X_add_C (p : (HahnSeries ℝ κ)[X]) (b : HahnSeries ℝ κ) :
    (p.comp (X + C b)).roots = p.roots.map (· - b) := by
  have h := map_roots_comp_C_mul_X_add_C p 1 b isUnit_one
  simp only [map_one, one_mul] at h
  rw [← h, Multiset.map_map]
  simp

/-- A root of `ψ ∈ F[Y]` in `Ω` is algebraic over `F`. -/
theorem isAlgebraic_of_mem_roots {ψ : F[X]} {τ : HahnSeries ℝ κ}
    (hτ : τ ∈ (ψ.map (algebraMap F (HahnSeries ℝ κ))).roots) : IsAlgebraic F τ := by
  obtain ⟨hψ0, hroot⟩ := mem_roots'.1 hτ
  exact ⟨ψ, fun h0 => hψ0 (by rw [h0, Polynomial.map_zero]),
    by rw [aeval_def, eval₂_eq_eval_map]; exact hroot⟩

/-- Proposition 15.1.5(d): if `F ⊆ F'`, then `pot(F', U, ψ) ≤ pot(F, U, ψ)` for `ψ ∈ F[Y]` read in `F'[Y]`. -/
theorem pot_map_inclusion_le (h : F ≤ F') (ψ : F[X]) :
    pot F' U (ψ.map (IntermediateField.inclusion h)) ≤ pot F U ψ := by
  classical
  unfold pot
  rw [Polynomial.map_map]
  refine Multiset.card_le_card (Multiset.monotone_filter_right _ fun z hz => disc_anti h hz)

/-- Proposition 15.1.5(e): for `a ∈ F`, `B_F(U - a) = B_F(U) - a`. -/
theorem disc_sub {a : HahnSeries ℝ κ} (ha : a ∈ F) :
    disc F (U - a) = (· - a) '' disc F U := by
  ext z
  constructor
  · intro hz
    refine ⟨z + a, fun c hc => ?_, by ring⟩
    have := hz (c - a) (sub_mem hc ha)
    rwa [show U - a - z = U - (z + a) by ring, show U - a - (c - a) = U - c by ring] at this
  · rintro ⟨w, hw, rfl⟩ c hc
    have := hw (c + a) (add_mem hc ha)
    rwa [show U - a - (w - a) = U - w by ring, show U - a - c = U - (c + a) by ring]

/-- Proposition 15.1.5(e): for `a ∈ F`, `pot(F, U - a, ψ(Y + a)) = pot(F, U, ψ)`. -/
theorem pot_comp_X_add_C (ψ : F[X]) (a : F) :
    pot F (U - a) (ψ.comp (X + C a)) = pot F U ψ := by
  classical
  unfold pot
  rw [Polynomial.map_comp, Polynomial.map_add, map_X, map_C, roots_comp_X_add_C,
    Multiset.filter_map, Multiset.card_map]
  congr 1
  refine Multiset.filter_congr fun τ _ => ?_
  rw [Function.comp_apply, disc_sub a.2]
  exact (sub_left_injective (b := (a : HahnSeries ℝ κ))).mem_set_image

/-- Proposition 15.1.5(e): for `a ∈ l`, `rds(l, ψ(Y + a)) = rds(l, ψ)`, since `l^h(τ - a) = l^h(τ)`. -/
theorem rootDegreeSum_comp_X_add_C {l : IntermediateField k (HahnSeries ℝ κ)} (ψ : l[X])
    (a : l) : rootDegreeSum l (ψ.comp (X + C a)) = rootDegreeSum l ψ := by
  unfold rootDegreeSum
  rw [Polynomial.map_comp, Polynomial.map_add, map_X, map_C, roots_comp_X_add_C,
    Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun τ _ => ?_
  have ha : (algebraMap l (HahnSeries ℝ κ) a) =
      algebraMap (henselizationIn l) (HahnSeries ℝ κ) ⟨a, le_henselizationIn l a.2⟩ := rfl
  rw [Function.comp_apply, ha, minpoly.sub_algebraMap, natDegree_comp, natDegree_X_add_C,
    mul_one]

end Singularity.Monomialization
