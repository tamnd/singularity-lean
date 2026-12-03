/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Singularity.Surface.Regular.AnSurface
import Singularity.Algebra.GenericRegularPerfect

/-!
# The example of two models whose join is singular

This file is a part of the Lean work on Target T8. It proves box D4 of milestone S16 (#686): the algebra of Example 2.9.13 of Volume 9 of the handbook, which Example 12.5.10 works out in full. The field `k` is arbitrary, so each result holds in each characteristic.

Let `S = 𝔸² = Spec k[x, y]`, let `O = (0, 0)`, let `R = (1, 0)` and let `x₁ = x - 1`. The model `X₁` is the blowup of `S` along `(x, y)(x₁, y³)`, and the model `X₂` is the blowup of `S` along `(x, y³)(x₁, y)`. Let `Γ` be the join of `X₁` and `X₂` over `S`, and let `Y` be the blowup of `Γ` at its two singular points.

We do the computations in the function field `K = k(x, y)` (`FunctionField k`). A chart of a model is an affine open set `Spec A`, and `A` is a `k`-subalgebra of `K`. We use these elements of `K`:

* `cx k = x` and `cy k = y`,
* `r k = x / y`, the coordinate of the chart `x = y r` of the blowup of `O`,
* `tp k = y³ / x`, the coordinate `t'` of the join. It is also the coordinate `t` of the chart `y³ = x t` of `X₂`,
* `r₁ k = x / y²`. It is `r / y`, and it is also `y₃ = y / t'`.

## Main results

The charts that are polynomial rings. Each theorem says that the chart is isomorphic to `k[X₀, X₁]` as a `k`-algebra, and that it is a regular ring.

* `blowupOrigin_chartX`, `blowupOrigin_chartY`: the two charts `k[x, y/x]` and `k[y, x/y]` of the blowup of `O`. Near `O` the model `X₁` is this blowup.
* `modelOne_chartNearR`: the chart `k[x, y, x₁/y³] = k[y, u]` of `X₁` near `R`, with `x₁ = y³ u`.
* `blowupR_chartX`, `blowupR_chartY`: the two charts of the blowup of `R`. Near `R` the model `X₂` is this blowup.
* `modelTwo_chartNearO`: the chart `k[x, y, x/y³]` of `X₂` near `O`.
* `join_chartS`: the chart of `Γ` over the chart `y = x s` of `X₁`. It is the graph `k[x, s, x² s³] = k[x, s]`.
* `join_chartT`: the chart of `Γ` over the chart `x = y r` of `X₁` with `T₀ = r / y²`. It is `k[y, r, T₀] = k[y, T₀]`.
* `blowup_chartB`, `blowup_chartC`: the charts (b) and (c) of the blowup of `Γ₀ = k[y, r, t']` at the origin. They are `k[r, y/r]` and `k[t', y/t']`.
* `blowup_chartA`: the chart (a) is `k[y, r₁, r₁⁻¹]` (`blowup_chartA_eq`), the localization of the polynomial ring `k[y, r₁]` at `r₁` (`isLocalization_chartA`). It is a regular ring.

The singular points. The chart `y³ = x₁ t` of `X₁` near `R` and the chart `y³ = x t` of `X₂` near `O` are both the surface `X₀ X₁ = X₂³` in other coordinates. The chart `Γ₀` of the join is the surface `X₂² = X₀ X₁`, with `X₀ = r`, `X₁ = t'` and `X₂ = y`.

* `isRegularLocalRing_modelChart_iff`, `not_isRegularLocalRing_modelChart_origin`: at a point of `X₀ X₁ = X₂³` with coordinates in `k`, the surface is regular if and only if the point is not the origin. So `s₁` and `s₂` are the only singular points with coordinates in `k`.
* `isRegularLocalRing_joinChart_iff`, `not_isRegularLocalRing_joinChart_origin`: the same for `Γ₀`. So `γ` is the only singular point of `Γ₀` with coordinates in `k`.
* `isRegularLocalRing_modelChart_iff_ne`, `isRegularLocalRing_joinChart_iff_ne`: at each prime `q` of `k[X₀, X₁, X₂]` that contains the equation, the surface is regular at `q` if and only if `q` is not the ideal of the origin. This includes the closed points with a larger residue field and the points of dimension `1` and `2`. So the singular locus of each of these charts is the origin. The proof uses a partial derivative as a derivation (`isRegularLocalRing_anSurface_of_notMem`).
* `join_coordinates`: `x = y r`, `t' = y² / r` and `y² = r t'` in `K`. Thus `γ` maps to the origin `q` of the chart `k[y, r]` of `X₁`, which is regular (`blowupOrigin_chartY`), and to `s₂`, because the coordinates `x = y r`, `y` and `t = t'` of `X₂` vanish at `γ`.

## What is not proved

* The identification of the charts with quotients of polynomial rings is not proved. For example, the chart `k[x₁, y, y³/x₁]` of `X₁` is isomorphic to `k[x₁, y, t]/(x₁ t - y³)`, by the rule at the start of Example 12.5.10. Here the singular points and the singular loci are proved for the quotient rings.
* The schemes `X₁`, `X₂`, `Γ` and `Y`, the gluing of the charts, the morphisms between the models and the centers of the valuations are not formalized. The theorems here are the computations in the rings of the charts.

## References

* The handbook, Volume 9, Example 2.9.13 and Example 12.5.10.
-/

open MvPolynomial

namespace Singularity.T8Example

variable (k : Type*) [Field k]

/-- The function field `k(x, y)` of `S = 𝔸²`. -/
abbrev FunctionField := FractionRing (MvPolynomial (Fin 2) k)

/-- The coordinate `x` of `S`. -/
noncomputable def cx : FunctionField k := algebraMap (MvPolynomial (Fin 2) k) _ (X 0)

/-- The coordinate `y` of `S`. -/
noncomputable def cy : FunctionField k := algebraMap (MvPolynomial (Fin 2) k) _ (X 1)

/-- The coordinate `r = x / y` of the chart `x = y r` of the blowup of `O`. -/
noncomputable def r : FunctionField k := cx k / cy k

/-- The coordinate `t' = y³ / x` of the join. It is also the coordinate `t` of the chart `y³ = x t` of `X₂`. -/
noncomputable def tp : FunctionField k := cy k ^ 3 / cx k

/-- The element `r₁ = x / y² = r / y` of chart (a). It is also the element `y₃ = y / t'` of chart (c). -/
noncomputable def r₁ : FunctionField k := cx k / cy k ^ 2

/-- The element `x` of `k(x, y)` is not zero. -/
theorem cx_ne_zero : cx k ≠ 0 := by
  rw [cx, Ne, ← map_zero (algebraMap (MvPolynomial (Fin 2) k) (FunctionField k)),
    (IsFractionRing.injective (MvPolynomial (Fin 2) k) (FunctionField k)).eq_iff]
  exact X_ne_zero 0

/-- The element `y` of `k(x, y)` is not zero. -/
theorem cy_ne_zero : cy k ≠ 0 := by
  rw [cy, Ne, ← map_zero (algebraMap (MvPolynomial (Fin 2) k) (FunctionField k)),
    (IsFractionRing.injective (MvPolynomial (Fin 2) k) (FunctionField k)).eq_iff]
  exact X_ne_zero 1

/-- The element `x₁ = x - 1` is not zero. -/
theorem cx_sub_one_ne_zero : cx k - 1 ≠ 0 := by
  have h : cx k - 1 = algebraMap (MvPolynomial (Fin 2) k) (FunctionField k) (X 0 - 1) := by
    rw [map_sub, map_one, cx]
  rw [h, Ne, ← map_zero (algebraMap (MvPolynomial (Fin 2) k) (FunctionField k)),
    (IsFractionRing.injective (MvPolynomial (Fin 2) k) (FunctionField k)).eq_iff]
  intro h0
  have h1 := congrArg (eval (0 : Fin 2 → k)) h0
  rw [map_sub, eval_X, map_one, map_zero] at h1
  simp at h1

/-! ### Two generators that are algebraically independent -/

section Pair

variable {k}

/-- The range of the pair `![u, v]` is the set `{u, v}`. -/
theorem range_pair (u v : FunctionField k) : Set.range ![u, v] = {u, v} := by
  ext z
  simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩

/-- The element `u` is in `k[u, v]`. -/
theorem mem_adjoin_pair_left (u v : FunctionField k) : u ∈ Algebra.adjoin k {u, v} :=
  Algebra.subset_adjoin (Set.mem_insert u {v})

/-- The element `v` is in `k[u, v]`. -/
theorem mem_adjoin_pair_right (u v : FunctionField k) : v ∈ Algebra.adjoin k {u, v} :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem u rfl)

/-- Let `u, v ∈ k(x, y)` with `x, y ∈ k[u, v]`. Then `u` and `v` are algebraically independent over `k`. The field `k(x, y)` is algebraic over `k[u, v]`, and its transcendence degree is `2`. -/
theorem algebraicIndependent_of_mem_adjoin {u v : FunctionField k}
    (hx : cx k ∈ Algebra.adjoin k {u, v}) (hy : cy k ∈ Algebra.adjoin k {u, v}) :
    AlgebraicIndependent k ![u, v] := by
  set A := Algebra.adjoin k (Set.range ![u, v]) with hA
  have hxA : cx k ∈ A := by rwa [hA, range_pair]
  have hyA : cy k ∈ A := by rwa [hA, range_pair]
  have hpoly : ∀ p : MvPolynomial (Fin 2) k,
      algebraMap (MvPolynomial (Fin 2) k) (FunctionField k) p ∈ A := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      exact Subalgebra.algebraMap_mem A a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine mul_mem hp ?_
      fin_cases i
      · exact hxA
      · exact hyA
  have halg : Algebra.IsAlgebraic A (FunctionField k) := by
    refine ⟨fun t => ?_⟩
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) k) t
    set a' : A := ⟨_, hpoly a⟩
    set b' : A := ⟨_, hpoly b⟩
    have hb0 : algebraMap (MvPolynomial (Fin 2) k) (FunctionField k) b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    have hb' : b' ≠ 0 := fun h => hb0 (congrArg Subtype.val h)
    refine ⟨Polynomial.C b' * Polynomial.X - Polynomial.C a', fun h0 => hb' ?_, ?_⟩
    · have h1 : (Polynomial.C b' * Polynomial.X - Polynomial.C a').coeff 1 = 0 := by
        rw [h0, Polynomial.coeff_zero]
      have h2 : (Polynomial.C a').coeff 1 = 0 := by simp
      rwa [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one, h2,
        sub_zero] at h1
    · rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X]
      change algebraMap (MvPolynomial (Fin 2) k) (FunctionField k) b *
        (algebraMap (MvPolynomial (Fin 2) k) (FunctionField k) a /
          algebraMap (MvPolynomial (Fin 2) k) (FunctionField k) b) -
        algebraMap (MvPolynomial (Fin 2) k) (FunctionField k) a = 0
      rw [mul_div_cancel₀ _ hb0, sub_self]
  have hz : AlgebraicIndependent k
      (IsScalarTower.toAlgHom k (MvPolynomial (Fin 2) k) (FunctionField k) ∘ X) :=
    (MvPolynomial.algebraicIndependent_X (Fin 2) k).map'
      (IsFractionRing.injective (MvPolynomial (Fin 2) k) (FunctionField k))
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k ![u, v]
    hz.lift_cardinalMk_le_trdeg).1

/-- Let `u, v ∈ k(x, y)` with `x, y ∈ k[u, v]`. Then `k[u, v]` is a polynomial ring in two variables over `k`. -/
noncomputable def pairEquiv {u v : FunctionField k}
    (hx : cx k ∈ Algebra.adjoin k {u, v}) (hy : cy k ∈ Algebra.adjoin k {u, v}) :
    MvPolynomial (Fin 2) k ≃ₐ[k] Algebra.adjoin k ({u, v} : Set (FunctionField k)) :=
  (algebraicIndependent_of_mem_adjoin hx hy).aevalEquiv.trans
    (Subalgebra.equivOfEq _ _ (by rw [range_pair]))

/-- A chart `A = k[S] ⊆ k(x, y)` with `k[S] = k[u, v]` and `x, y ∈ k[u, v]` is a polynomial ring in two variables over `k`, and it is a regular ring. -/
theorem chart_of_adjoin_eq {S : Set (FunctionField k)} {u v : FunctionField k}
    (hS : Algebra.adjoin k S = Algebra.adjoin k {u, v})
    (hx : cx k ∈ Algebra.adjoin k {u, v}) (hy : cy k ∈ Algebra.adjoin k {u, v}) :
    Nonempty (Algebra.adjoin k S ≃ₐ[k] MvPolynomial (Fin 2) k) ∧
      IsRegularRing (Algebra.adjoin k S) := by
  rw [hS]
  refine ⟨⟨(pairEquiv hx hy).symm⟩, ?_⟩
  exact IsRegularRing.of_ringEquiv (pairEquiv hx hy).toRingEquiv

end Pair

/-! ### The charts that are polynomial rings -/

section Charts

/-- An element of `K` that is a polynomial expression in `u` and `v` is in `k[u, v]`. -/
theorem mem_adjoin_of_eq {u v w : FunctionField k} (p : MvPolynomial (Fin 2) k)
    (h : w = aeval ![u, v] p) : w ∈ Algebra.adjoin k ({u, v} : Set (FunctionField k)) := by
  rw [h, ← range_pair, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨p, rfl⟩

variable {k} in
/-- Let `S ⊆ k(x, y)` and `u, v ∈ k[S]`. If each element of `S` is in `k[u, v]`, then `k[S] = k[u, v]`. -/
theorem adjoin_eq_pair {S : Set (FunctionField k)} {u v : FunctionField k}
    (hu : u ∈ Algebra.adjoin k S) (hv : v ∈ Algebra.adjoin k S)
    (hS : ∀ w ∈ S, w ∈ Algebra.adjoin k ({u, v} : Set (FunctionField k))) :
    Algebra.adjoin k S = Algebra.adjoin k {u, v} :=
  le_antisymm (Algebra.adjoin_le hS)
    (Algebra.adjoin_le (Set.insert_subset_iff.mpr ⟨hu, Set.singleton_subset_iff.mpr hv⟩))

/-- The chart `k[x, y, y/x]` of the blowup of `O` is the polynomial ring `k[x, s]` with `s = y/x`. Near `O` the model `X₁` is this blowup, so this is the chart `y = x s` of `X₁`. -/
theorem blowupOrigin_chartX :
    Nonempty (Algebra.adjoin k {cx k, cy k, cy k / cx k} ≃ₐ[k] MvPolynomial (Fin 2) k) ∧
      IsRegularRing (Algebra.adjoin k {cx k, cy k, cy k / cx k}) := by
  have hx := cx_ne_zero k
  have hxm : cx k ∈ Algebra.adjoin k {cx k, cy k / cx k} := mem_adjoin_pair_left _ _
  have hym : cy k ∈ Algebra.adjoin k {cx k, cy k / cx k} :=
    mem_adjoin_of_eq k (X 0 * X 1) (by simp; field_simp)
  refine chart_of_adjoin_eq (adjoin_eq_pair (Algebra.subset_adjoin (by simp))
    (Algebra.subset_adjoin (by simp)) ?_) hxm hym
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro w (rfl | rfl | rfl)
  · exact hxm
  · exact hym
  · exact mem_adjoin_pair_right _ _

/-- The chart `k[x, y, r]` of the blowup of `O`, with `r = x/y`, is the polynomial ring `k[y, r]`. This is the chart `x = y r` of `X₁` near `O`. Its origin is the point `q`. -/
theorem blowupOrigin_chartY :
    Nonempty (Algebra.adjoin k {cx k, cy k, r k} ≃ₐ[k] MvPolynomial (Fin 2) k) ∧
      IsRegularRing (Algebra.adjoin k {cx k, cy k, r k}) := by
  have hy := cy_ne_zero k
  have hxm : cx k ∈ Algebra.adjoin k {cy k, r k} :=
    mem_adjoin_of_eq k (X 0 * X 1) (by simp [r]; field_simp)
  have hym : cy k ∈ Algebra.adjoin k {cy k, r k} := mem_adjoin_pair_left _ _
  refine chart_of_adjoin_eq (adjoin_eq_pair (Algebra.subset_adjoin (by simp))
    (Algebra.subset_adjoin (by simp)) ?_) hxm hym
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro w (rfl | rfl | rfl)
  · exact hxm
  · exact hym
  · exact mem_adjoin_pair_right _ _

/-- The chart `k[x, y, x₁/y³]` of the blowup of `(x₁, y³)`, with `x₁ = x - 1`, is the polynomial ring `k[y, u]` with `x₁ = y³ u`. Near `R` the model `X₁` is this blowup, so this is the regular chart of `X₁` near `R`. -/
theorem modelOne_chartNearR :
    Nonempty (Algebra.adjoin k {cx k, cy k, (cx k - 1) / cy k ^ 3} ≃ₐ[k]
        MvPolynomial (Fin 2) k) ∧
      IsRegularRing (Algebra.adjoin k {cx k, cy k, (cx k - 1) / cy k ^ 3}) := by
  have hy := cy_ne_zero k
  have hxm : cx k ∈ Algebra.adjoin k {cy k, (cx k - 1) / cy k ^ 3} :=
    mem_adjoin_of_eq k (1 + X 0 ^ 3 * X 1) (by simp; field_simp; ring)
  have hym : cy k ∈ Algebra.adjoin k {cy k, (cx k - 1) / cy k ^ 3} := mem_adjoin_pair_left _ _
  refine chart_of_adjoin_eq (adjoin_eq_pair (Algebra.subset_adjoin (by simp))
    (Algebra.subset_adjoin (by simp)) ?_) hxm hym
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro w (rfl | rfl | rfl)
  · exact hxm
  · exact hym
  · exact mem_adjoin_pair_right _ _

/-- The chart `k[x, y, y/x₁]` of the blowup of `R`, with `x₁ = x - 1`, is the polynomial ring `k[x₁, y/x₁]`. Near `R` the model `X₂` is this blowup. -/
theorem blowupR_chartX :
    Nonempty (Algebra.adjoin k {cx k, cy k, cy k / (cx k - 1)} ≃ₐ[k]
        MvPolynomial (Fin 2) k) ∧
      IsRegularRing (Algebra.adjoin k {cx k, cy k, cy k / (cx k - 1)}) := by
  have hx1 := cx_sub_one_ne_zero k
  have hxm : cx k ∈ Algebra.adjoin k {cx k - 1, cy k / (cx k - 1)} :=
    mem_adjoin_of_eq k (X 0 + 1) (by simp)
  have hym : cy k ∈ Algebra.adjoin k {cx k - 1, cy k / (cx k - 1)} :=
    mem_adjoin_of_eq k (X 0 * X 1) (by simp; field_simp)
  refine chart_of_adjoin_eq (adjoin_eq_pair (sub_mem (Algebra.subset_adjoin (by simp))
    (one_mem _)) (Algebra.subset_adjoin (by simp)) ?_) hxm hym
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro w (rfl | rfl | rfl)
  · exact hxm
  · exact hym
  · exact mem_adjoin_pair_right _ _

/-- The chart `k[x, y, x₁/y]` of the blowup of `R`, with `x₁ = x - 1`, is the polynomial ring `k[y, x₁/y]`. -/
theorem blowupR_chartY :
    Nonempty (Algebra.adjoin k {cx k, cy k, (cx k - 1) / cy k} ≃ₐ[k]
        MvPolynomial (Fin 2) k) ∧
      IsRegularRing (Algebra.adjoin k {cx k, cy k, (cx k - 1) / cy k}) := by
  have hy := cy_ne_zero k
  have hxm : cx k ∈ Algebra.adjoin k {cy k, (cx k - 1) / cy k} :=
    mem_adjoin_of_eq k (X 0 * X 1 + 1) (by simp; field_simp; ring)
  have hym : cy k ∈ Algebra.adjoin k {cy k, (cx k - 1) / cy k} := mem_adjoin_pair_left _ _
  refine chart_of_adjoin_eq (adjoin_eq_pair (Algebra.subset_adjoin (by simp))
    (Algebra.subset_adjoin (by simp)) ?_) hxm hym
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro w (rfl | rfl | rfl)
  · exact hxm
  · exact hym
  · exact mem_adjoin_pair_right _ _

/-- The chart `k[x, y, x/y³]` of the blowup of `(x, y³)` is the polynomial ring `k[y, x/y³]`. Near `O` the model `X₂` is this blowup, so this is the regular chart of `X₂` near `O`. -/
theorem modelTwo_chartNearO :
    Nonempty (Algebra.adjoin k {cx k, cy k, cx k / cy k ^ 3} ≃ₐ[k] MvPolynomial (Fin 2) k) ∧
      IsRegularRing (Algebra.adjoin k {cx k, cy k, cx k / cy k ^ 3}) := by
  have hy := cy_ne_zero k
  have hxm : cx k ∈ Algebra.adjoin k {cy k, cx k / cy k ^ 3} :=
    mem_adjoin_of_eq k (X 0 ^ 3 * X 1) (by simp; field_simp)
  have hym : cy k ∈ Algebra.adjoin k {cy k, cx k / cy k ^ 3} := mem_adjoin_pair_left _ _
  refine chart_of_adjoin_eq (adjoin_eq_pair (Algebra.subset_adjoin (by simp))
    (Algebra.subset_adjoin (by simp)) ?_) hxm hym
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro w (rfl | rfl | rfl)
  · exact hxm
  · exact hym
  · exact mem_adjoin_pair_right _ _

/-- The chart of the join `Γ` over the chart `y = x s` of `X₁`. It is the graph of `t' = x² s³`, so its ring is `k[x, s, t'] = k[x, s]`, a polynomial ring. -/
theorem join_chartS :
    Nonempty (Algebra.adjoin k {cx k, cy k / cx k, tp k} ≃ₐ[k] MvPolynomial (Fin 2) k) ∧
      IsRegularRing (Algebra.adjoin k {cx k, cy k / cx k, tp k}) := by
  have hx := cx_ne_zero k
  have hxm : cx k ∈ Algebra.adjoin k {cx k, cy k / cx k} := mem_adjoin_pair_left _ _
  have hym : cy k ∈ Algebra.adjoin k {cx k, cy k / cx k} :=
    mem_adjoin_of_eq k (X 0 * X 1) (by simp; field_simp)
  have htm : tp k ∈ Algebra.adjoin k {cx k, cy k / cx k} :=
    mem_adjoin_of_eq k (X 0 ^ 2 * X 1 ^ 3) (by simp [tp]; field_simp)
  refine chart_of_adjoin_eq (adjoin_eq_pair (Algebra.subset_adjoin (by simp))
    (Algebra.subset_adjoin (by simp)) ?_) hxm hym
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro w (rfl | rfl | rfl)
  · exact hxm
  · exact mem_adjoin_pair_right _ _
  · exact htm

/-- The chart of the join `Γ` over the chart `x = y r` of `X₁` on which `T₁ ≠ 0`, with `T₀ = r / y²`. Its ring is `k[y, r, T₀] = k[y, T₀]`, a polynomial ring. -/
theorem join_chartT :
    Nonempty (Algebra.adjoin k {cy k, r k, r k / cy k ^ 2} ≃ₐ[k] MvPolynomial (Fin 2) k) ∧
      IsRegularRing (Algebra.adjoin k {cy k, r k, r k / cy k ^ 2}) := by
  have hy := cy_ne_zero k
  have hxm : cx k ∈ Algebra.adjoin k {cy k, r k / cy k ^ 2} :=
    mem_adjoin_of_eq k (X 0 ^ 3 * X 1) (by simp [r]; field_simp)
  have hym : cy k ∈ Algebra.adjoin k {cy k, r k / cy k ^ 2} := mem_adjoin_pair_left _ _
  have hrm : r k ∈ Algebra.adjoin k {cy k, r k / cy k ^ 2} :=
    mem_adjoin_of_eq k (X 0 ^ 2 * X 1) (by simp; field_simp)
  refine chart_of_adjoin_eq (adjoin_eq_pair (Algebra.subset_adjoin (by simp))
    (Algebra.subset_adjoin (by simp)) ?_) hxm hym
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro w (rfl | rfl | rfl)
  · exact hym
  · exact hrm
  · exact mem_adjoin_pair_right _ _

/-- Chart (b) of the blowup of `Γ₀ = k[y, r, t']` at its origin `γ`. It is `Γ₀[𝔪/r] = k[y, r, t', y/r, t'/r]`, and it is the polynomial ring `k[r, y₂]` with `y₂ = y/r`. -/
theorem blowup_chartB :
    Nonempty (Algebra.adjoin k {cy k, r k, tp k, cy k / r k, tp k / r k} ≃ₐ[k]
        MvPolynomial (Fin 2) k) ∧
      IsRegularRing (Algebra.adjoin k {cy k, r k, tp k, cy k / r k, tp k / r k}) := by
  have hx := cx_ne_zero k
  have hy := cy_ne_zero k
  have hxm : cx k ∈ Algebra.adjoin k {r k, cy k / r k} :=
    mem_adjoin_of_eq k (X 0 ^ 2 * X 1) (by simp [r]; field_simp)
  have hym : cy k ∈ Algebra.adjoin k {r k, cy k / r k} :=
    mem_adjoin_of_eq k (X 0 * X 1) (by simp [r]; field_simp)
  refine chart_of_adjoin_eq (adjoin_eq_pair (Algebra.subset_adjoin (by simp))
    (Algebra.subset_adjoin (by simp)) ?_) hxm hym
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro w (rfl | rfl | rfl | rfl | rfl)
  · exact hym
  · exact mem_adjoin_pair_left _ _
  · exact mem_adjoin_of_eq k (X 0 * X 1 ^ 2) (by simp [r, tp]; field_simp)
  · exact mem_adjoin_pair_right _ _
  · exact mem_adjoin_of_eq k (X 1 ^ 2) (by simp [r, tp]; field_simp)

/-- Chart (c) of the blowup of `Γ₀ = k[y, r, t']` at its origin `γ`. It is `Γ₀[𝔪/t'] = k[y, r, t', y/t', r/t']`, and it is the polynomial ring `k[t', y₃]` with `y₃ = y/t'`. -/
theorem blowup_chartC :
    Nonempty (Algebra.adjoin k {cy k, r k, tp k, cy k / tp k, r k / tp k} ≃ₐ[k]
        MvPolynomial (Fin 2) k) ∧
      IsRegularRing (Algebra.adjoin k {cy k, r k, tp k, cy k / tp k, r k / tp k}) := by
  have hx := cx_ne_zero k
  have hy := cy_ne_zero k
  have hxm : cx k ∈ Algebra.adjoin k {tp k, cy k / tp k} :=
    mem_adjoin_of_eq k (X 0 ^ 2 * X 1 ^ 3) (by simp [tp]; field_simp)
  have hym : cy k ∈ Algebra.adjoin k {tp k, cy k / tp k} :=
    mem_adjoin_of_eq k (X 0 * X 1) (by simp [tp]; field_simp)
  refine chart_of_adjoin_eq (adjoin_eq_pair (Algebra.subset_adjoin (by simp))
    (Algebra.subset_adjoin (by simp)) ?_) hxm hym
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro w (rfl | rfl | rfl | rfl | rfl)
  · exact hym
  · exact mem_adjoin_of_eq k (X 0 * X 1 ^ 2) (by simp [r, tp]; field_simp)
  · exact mem_adjoin_pair_left _ _
  · exact mem_adjoin_pair_right _ _
  · exact mem_adjoin_of_eq k (X 1 ^ 2) (by simp [r, tp]; field_simp)

/-! ### Chart (a): a localization of a polynomial ring -/

/-- The element `r₁ = x / y²` is not zero. -/
theorem r₁_ne_zero : r₁ k ≠ 0 := div_ne_zero (cx_ne_zero k) (pow_ne_zero 2 (cy_ne_zero k))

/-- Chart (a) of the blowup of `Γ₀ = k[y, r, t']` at its origin `γ` is `Γ₀[𝔪/y] = k[y, r, t', r/y, t'/y]`. It is `k[y, r₁, r₁⁻¹]` with `r₁ = r/y`, because `t'/y = r₁⁻¹`. -/
theorem blowup_chartA_eq :
    Algebra.adjoin k {cy k, r k, tp k, r k / cy k, tp k / cy k} =
      Algebra.adjoin k {cy k, r₁ k, (r₁ k)⁻¹} := by
  have hx := cx_ne_zero k
  have hy := cy_ne_zero k
  have h1 : cy k ∈ Algebra.adjoin k {cy k, r₁ k, (r₁ k)⁻¹} :=
    Algebra.subset_adjoin (Set.mem_insert _ _)
  have h2 : r₁ k ∈ Algebra.adjoin k {cy k, r₁ k, (r₁ k)⁻¹} :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have h3 : (r₁ k)⁻¹ ∈ Algebra.adjoin k {cy k, r₁ k, (r₁ k)⁻¹} :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have hr : r k / cy k = r₁ k := by simp only [r, r₁]; field_simp
  have ht : tp k / cy k = (r₁ k)⁻¹ := by simp only [tp, r₁]; field_simp
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    refine ⟨h1, ?_, ?_, hr ▸ h2, ht ▸ h3⟩
    · rw [← mul_div_cancel₀ (r k) hy, hr]
      exact mul_mem h1 h2
    · rw [← mul_div_cancel₀ (tp k) hy, ht]
      exact mul_mem h1 h3
  · simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    refine ⟨Algebra.subset_adjoin (by simp), ?_, ?_⟩
    · rw [← hr]
      exact Algebra.subset_adjoin (by simp)
    · rw [← ht]
      exact Algebra.subset_adjoin (by simp)

/-- The ring `k[y, r₁]` is a polynomial ring in two variables, so it is regular. -/
theorem chartA_poly :
    Nonempty (Algebra.adjoin k {cy k, r₁ k} ≃ₐ[k] MvPolynomial (Fin 2) k) ∧
      IsRegularRing (Algebra.adjoin k {cy k, r₁ k}) := by
  have hy := cy_ne_zero k
  exact chart_of_adjoin_eq rfl
    (mem_adjoin_of_eq k (X 0 ^ 2 * X 1) (by simp [r₁]; field_simp)) (mem_adjoin_pair_left _ _)

/-- The ring `k[y, r₁]` is contained in `k[y, r₁, r₁⁻¹]`. -/
theorem chartA_le :
    Algebra.adjoin k {cy k, r₁ k} ≤ Algebra.adjoin k {cy k, r₁ k, (r₁ k)⁻¹} :=
  Algebra.adjoin_mono (Set.insert_subset_insert
    (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))

/-- The ring `k[y, r₁, r₁⁻¹]` is an algebra over `k[y, r₁]` by the inclusion. -/
noncomputable instance chartAAlgebra :
    Algebra (Algebra.adjoin k {cy k, r₁ k}) (Algebra.adjoin k {cy k, r₁ k, (r₁ k)⁻¹}) :=
  (Subalgebra.inclusion (chartA_le k)).toRingHom.toAlgebra

/-- The element `r₁` of `k[y, r₁]`. -/
noncomputable def r₁A : Algebra.adjoin k {cy k, r₁ k} := ⟨r₁ k, mem_adjoin_pair_right _ _⟩

/-- Each element `w` of `k[y, r₁, r₁⁻¹]` has `w r₁ⁿ ∈ k[y, r₁]` for some `n`. -/
theorem exists_mul_pow_mem {w : FunctionField k}
    (hw : w ∈ Algebra.adjoin k {cy k, r₁ k, (r₁ k)⁻¹}) :
    ∃ n : ℕ, w * r₁ k ^ n ∈ Algebra.adjoin k {cy k, r₁ k} := by
  have hr := mem_adjoin_pair_right (k := k) (cy k) (r₁ k)
  induction hw using Algebra.adjoin_induction with
  | mem w hw =>
    rcases hw with rfl | rfl | rfl
    · exact ⟨0, by rw [pow_zero, mul_one]; exact mem_adjoin_pair_left _ _⟩
    · exact ⟨0, by rw [pow_zero, mul_one]; exact hr⟩
    · exact ⟨1, by rw [pow_one, inv_mul_cancel₀ (r₁_ne_zero k)]; exact one_mem _⟩
  | algebraMap c =>
    exact ⟨0, by rw [pow_zero, mul_one]; exact Subalgebra.algebraMap_mem _ c⟩
  | add a b _ _ ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    refine ⟨m + n, ?_⟩
    have h : (a + b) * r₁ k ^ (m + n) = a * r₁ k ^ m * r₁ k ^ n + b * r₁ k ^ n * r₁ k ^ m := by
      ring
    rw [h]
    exact add_mem (mul_mem hm (pow_mem hr n)) (mul_mem hn (pow_mem hr m))
  | mul a b _ _ ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    refine ⟨m + n, ?_⟩
    have h : a * b * r₁ k ^ (m + n) = a * r₁ k ^ m * (b * r₁ k ^ n) := by ring
    rw [h]
    exact mul_mem hm hn

/-- Chart (a) `k[y, r₁, r₁⁻¹]` is the localization of the polynomial ring `k[y, r₁]` at `r₁`. -/
theorem isLocalization_chartA :
    IsLocalization (Submonoid.powers (r₁A k)) (Algebra.adjoin k {cy k, r₁ k, (r₁ k)⁻¹}) := by
  have hinv : (r₁ k)⁻¹ ∈ Algebra.adjoin k {cy k, r₁ k, (r₁ k)⁻¹} :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    change IsUnit (algebraMap _ _ (r₁A k ^ n))
    rw [map_pow]
    refine IsUnit.pow n (IsUnit.of_mul_eq_one ⟨(r₁ k)⁻¹, hinv⟩ (Subtype.ext ?_))
    exact mul_inv_cancel₀ (r₁_ne_zero k)
  · intro z
    obtain ⟨n, hn⟩ := exists_mul_pow_mem k z.2
    exact ⟨(⟨_, hn⟩, ⟨r₁A k ^ n, n, rfl⟩), Subtype.ext rfl⟩
  · intro a b h
    exact ⟨1, by simpa using Subalgebra.inclusion_injective (chartA_le k) h⟩

/-- Chart (a) of the blowup of `Γ₀` at `γ` is a regular ring: it is a localization of the polynomial ring `k[y, r₁]`. -/
theorem blowup_chartA :
    IsRegularRing (Algebra.adjoin k {cy k, r k, tp k, r k / cy k, tp k / cy k}) := by
  rw [blowup_chartA_eq]
  have := (chartA_poly k).2
  have := isLocalization_chartA k
  exact Singularity.Algebra.isRegularRing_of_isLocalization (Submonoid.powers (r₁A k))

end Charts

/-! ### The singular points -/

section Singular

variable {k}

/-- Let `n ≥ 2` and let `p` be a point of `X₀ X₁ = X₂ⁿ`. Then `p₀ ≠ 0` or `p₁ ≠ 0` if and only if `p ≠ 0`. -/
theorem ne_zero_iff_of_mul_eq_pow {n : ℕ} (hn : 2 ≤ n) (p : Fin 3 → k)
    (hp : p 0 * p 1 = p 2 ^ n) : (p 0 ≠ 0 ∨ p 1 ≠ 0 ∨ n = 1) ↔ p ≠ 0 := by
  constructor
  · rintro (h | h | h) rfl
    · exact h rfl
    · exact h rfl
    · omega
  · intro hne
    by_contra hcon
    simp only [not_or, not_not] at hcon
    obtain ⟨h0, h1, -⟩ := hcon
    apply hne
    have h2 : p 2 = 0 := by
      rw [h0, zero_mul] at hp
      exact (pow_eq_zero_iff (by omega)).mp hp.symm
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

/-- The singular chart of `X₁` near `R` and the singular chart of `X₂` near `O`. In the coordinates `X₀ = x₁`, `X₁ = t`, `X₂ = y` the chart of `X₁` is the surface `x₁ t = y³`, and in the coordinates `X₀ = x`, `X₁ = t`, `X₂ = y` the chart of `X₂` is the surface `x t = y³`. At a point `p` with coordinates in `k`, the surface `X₀ X₁ = X₂³` is regular if and only if `p` is not the origin. So the points `s₁` and `s₂` are the only singular points with coordinates in `k`, in each characteristic. -/
theorem isRegularLocalRing_modelChart_iff (p : Fin 3 → k) (hp : p 0 * p 1 = p 2 ^ 3) :
    IsRegularLocalRing (Localization.AtPrime (pointIdeal p) ⧸
      Ideal.span {(algebraMap (MvPolynomial (Fin 3) k) (Localization.AtPrime (pointIdeal p))
        (X 0 * X 1 - X 2 ^ 3))}) ↔ p ≠ 0 :=
  (Singularity.Algebra.isRegularLocalRing_anSurface_iff three_ne_zero p hp).trans
    (ne_zero_iff_of_mul_eq_pow (by norm_num) p hp)

/-- The points `s₁` and `s₂` are singular: the surface `X₀ X₁ = X₂³` is not regular at the origin. -/
theorem not_isRegularLocalRing_modelChart_origin :
    ¬ IsRegularLocalRing (Localization.AtPrime (pointIdeal (0 : Fin 3 → k)) ⧸
      Ideal.span {(algebraMap (MvPolynomial (Fin 3) k)
        (Localization.AtPrime (pointIdeal (0 : Fin 3 → k))) (X 0 * X 1 - X 2 ^ 3))}) := fun h =>
  (isRegularLocalRing_modelChart_iff 0 (by simp) |>.mp h) rfl

/-- The chart `Γ₀` of the join. In the coordinates `X₀ = r`, `X₁ = t'`, `X₂ = y` it is the surface `y² = r t'`. At a point `p` with coordinates in `k`, it is regular if and only if `p` is not the origin. So the point `γ` is the only singular point of `Γ₀` with coordinates in `k`, in each characteristic, also in characteristic `2`. -/
theorem isRegularLocalRing_joinChart_iff (p : Fin 3 → k) (hp : p 2 ^ 2 = p 0 * p 1) :
    IsRegularLocalRing (Localization.AtPrime (pointIdeal p) ⧸
      Ideal.span {(algebraMap (MvPolynomial (Fin 3) k) (Localization.AtPrime (pointIdeal p))
        (X 2 ^ 2 - X 0 * X 1))}) ↔ p ≠ 0 := by
  have h : (X 2 ^ 2 - X 0 * X 1 : MvPolynomial (Fin 3) k) = -(X 0 * X 1 - X 2 ^ 2) := by ring
  rw [h, map_neg, Ideal.span_singleton_neg]
  exact (Singularity.Algebra.isRegularLocalRing_anSurface_iff two_ne_zero p hp.symm).trans
    (ne_zero_iff_of_mul_eq_pow le_rfl p hp.symm)

/-- The point `γ` is singular: the surface `y² = r t'` is not regular at the origin. -/
theorem not_isRegularLocalRing_joinChart_origin :
    ¬ IsRegularLocalRing (Localization.AtPrime (pointIdeal (0 : Fin 3 → k)) ⧸
      Ideal.span {(algebraMap (MvPolynomial (Fin 3) k)
        (Localization.AtPrime (pointIdeal (0 : Fin 3 → k))) (X 2 ^ 2 - X 0 * X 1))}) := fun h =>
  (isRegularLocalRing_joinChart_iff 0 (by simp) |>.mp h) rfl

/-- The partial derivative of `X₀ X₁ - X₂ⁿ` in `X₀` is `X₁`. -/
theorem pderiv_zero_anSurface (n : ℕ) :
    pderiv 0 (X 0 * X 1 - X 2 ^ n : MvPolynomial (Fin 3) k) = X 1 := by
  rw [map_sub, Derivation.leibniz, pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Singularity.Algebra.pderiv_X_pow_of_ne (by decide : (2 : Fin 3) ≠ 0), smul_zero, smul_eq_mul,
    mul_one, zero_add, sub_zero]

/-- The partial derivative of `X₀ X₁ - X₂ⁿ` in `X₁` is `X₀`. -/
theorem pderiv_one_anSurface (n : ℕ) :
    pderiv 1 (X 0 * X 1 - X 2 ^ n : MvPolynomial (Fin 3) k) = X 0 := by
  rw [map_sub, Derivation.leibniz, pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Singularity.Algebra.pderiv_X_pow_of_ne (by decide : (2 : Fin 3) ≠ 1), smul_zero, smul_eq_mul,
    mul_one, add_zero, sub_zero]

/-- Let `q` be a prime of `k[X₀, X₁, X₂]` that contains `F = X₀ X₁ - X₂ⁿ`. If `X₀ ∉ q` or `X₁ ∉ q`, then the surface `F = 0` is regular at `q`. The proof uses the derivation `∂/∂X₁` or `∂/∂X₀` (`Singularity.Algebra.isRegularLocalRing_quotient_of_derivation`). The prime `q` can be each prime, not only the ideal of a point with coordinates in `k`. -/
theorem isRegularLocalRing_anSurface_of_notMem (n : ℕ) (q : Ideal (MvPolynomial (Fin 3) k))
    [q.IsPrime] (hF : X 0 * X 1 - X 2 ^ n ∈ q) (hq : X 0 ∉ q ∨ X 1 ∉ q) :
    IsRegularLocalRing (Localization.AtPrime q ⧸
      Ideal.span {(algebraMap (MvPolynomial (Fin 3) k) (Localization.AtPrime q)
        (X 0 * X 1 - X 2 ^ n))}) := by
  have key : ∀ i : Fin 3, pderiv i (X 0 * X 1 - X 2 ^ n : MvPolynomial (Fin 3) k) ∉ q →
      IsRegularLocalRing (Localization.AtPrime q ⧸
        Ideal.span {(algebraMap (MvPolynomial (Fin 3) k) (Localization.AtPrime q)
          (X 0 * X 1 - X 2 ^ n))}) := by
    intro i hi
    have h := Singularity.Algebra.isRegularLocalRing_quotient_of_derivation (pderiv i) q hF hi
    rwa [Ideal.map_span, Set.image_singleton] at h
  rcases hq with h | h
  · exact key 1 (by rwa [pderiv_one_anSurface])
  · exact key 0 (by rwa [pderiv_zero_anSurface])

/-- Let `q` be a prime of `k[X₀, X₁, X₂]` that contains `X₀ X₁ - X₂ⁿ`. If `X₀ ∈ q` and `X₁ ∈ q`, then `X₂ ∈ q`, so `q` is the ideal of the origin. -/
theorem notMem_or_notMem_of_ne_pointIdeal (n : ℕ) (q : Ideal (MvPolynomial (Fin 3) k))
    [hq : q.IsPrime] (hF : X 0 * X 1 - X 2 ^ n ∈ q) (hne : q ≠ pointIdeal 0) :
    X 0 ∉ q ∨ X 1 ∉ q := by
  by_contra hcon
  simp only [not_or, not_not] at hcon
  obtain ⟨h0, h1⟩ := hcon
  have h2 : X 2 ∈ q := by
    have h := q.sub_mem (q.mul_mem_right (X 1) h0) hF
    rw [sub_sub_cancel] at h
    exact hq.mem_of_pow_mem n h
  apply hne
  have hle : pointIdeal (0 : Fin 3 → k) ≤ q := by
    rw [pointIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [Pi.zero_apply, map_zero, sub_zero, SetLike.mem_coe]
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  exact (Ideal.IsMaximal.eq_of_le inferInstance hq.ne_top hle).symm

/-- The singular charts of `X₁` and `X₂` at each prime. Let `q` be a prime of `k[X₀, X₁, X₂]` that contains `X₀ X₁ - X₂³`. Then the surface `X₀ X₁ = X₂³` is regular at `q` if and only if `q` is not the ideal of the origin. So the singular locus of the chart is the point `s₁` (for `X₁`) or `s₂` (for `X₂`), also at the closed points with a larger residue field and at the points of dimension `1` and `2`. -/
theorem isRegularLocalRing_modelChart_iff_ne (q : Ideal (MvPolynomial (Fin 3) k)) [q.IsPrime]
    (hF : X 0 * X 1 - X 2 ^ 3 ∈ q) :
    IsRegularLocalRing (Localization.AtPrime q ⧸
      Ideal.span {(algebraMap (MvPolynomial (Fin 3) k) (Localization.AtPrime q)
        (X 0 * X 1 - X 2 ^ 3))}) ↔ q ≠ pointIdeal 0 := by
  constructor
  · rintro h rfl
    exact not_isRegularLocalRing_modelChart_origin h
  · intro hne
    exact isRegularLocalRing_anSurface_of_notMem 3 q hF
      (notMem_or_notMem_of_ne_pointIdeal 3 q hF hne)

/-- The chart `Γ₀` of the join at each prime. Let `q` be a prime of `k[X₀, X₁, X₂]` that contains `X₂² - X₀ X₁`. Then the surface `X₂² = X₀ X₁` is regular at `q` if and only if `q` is not the ideal of the origin. So the singular locus of `Γ₀` is the point `γ`. -/
theorem isRegularLocalRing_joinChart_iff_ne (q : Ideal (MvPolynomial (Fin 3) k)) [q.IsPrime]
    (hF : X 2 ^ 2 - X 0 * X 1 ∈ q) :
    IsRegularLocalRing (Localization.AtPrime q ⧸
      Ideal.span {(algebraMap (MvPolynomial (Fin 3) k) (Localization.AtPrime q)
        (X 2 ^ 2 - X 0 * X 1))}) ↔ q ≠ pointIdeal 0 := by
  constructor
  · rintro h rfl
    exact not_isRegularLocalRing_joinChart_origin h
  · intro hne
    have h : (X 2 ^ 2 - X 0 * X 1 : MvPolynomial (Fin 3) k) = -(X 0 * X 1 - X 2 ^ 2) := by ring
    rw [h, neg_mem_iff] at hF
    rw [h, map_neg, Ideal.span_singleton_neg]
    exact isRegularLocalRing_anSurface_of_notMem 2 q hF
      (notMem_or_notMem_of_ne_pointIdeal 2 q hF hne)

variable (k) in
/-- The coordinates of the join `Γ` near `γ`. In `k(x, y)` we have `x = y r`, `t' = y² / r` and `y² = r t'`. The element `t'` is also the coordinate `t = y³ / x` of `X₂`. So at `γ`, where `y = r = t' = 0`, the coordinates `x`, `y`, `t` of `X₂` vanish, and `γ` maps to `s₂`. Also `γ` maps to the origin `q` of the chart `k[y, r]` of `X₁`, which is regular by `blowupOrigin_chartY`. -/
theorem join_coordinates :
    cx k = cy k * r k ∧ tp k = cy k ^ 2 / r k ∧ cy k ^ 2 = r k * tp k := by
  have hx := cx_ne_zero k
  have hy := cy_ne_zero k
  refine ⟨?_, ?_, ?_⟩ <;> simp only [r, tp] <;> field_simp

end Singular

end Singularity.T8Example
