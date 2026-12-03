/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Alteration.NodeBlowup.Scheme
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# The blowup of the node over the base

This file proves the part of Volume 8, Proposition 2.4.3 of the handbook that is about the family: the local form of the four charts of the blowup of the node over the base, the flatness of the blowup over the base ring, the exceptional locus and the inverse image of `Z` in each chart. This is step B2.2 of the milestone issue tamnd/singularity#9. We use the ring `P = R[u, v, t₁, t₂] / (u v - t₁ t₂ c)` of `Singularity/Alteration/NodeBlowup/FirstCharts.lean`, the blowup `nodeBlowupScheme c` of `Spec P` along `I = (u, v, t₁, t₂)` and its four charts of `Singularity/Alteration/NodeBlowup/Scheme.lean`.

The node of a family over a ring `B` is the ring `B[x, y] / (x y - h)` for an element `h` of `B`. The substitution `x = Y` and `y = Y + X` identifies it with `B[X][Y] / (Y² + X Y - h)`, and the polynomial `Y² + X Y - h` is monic in `Y`. So the node of a family is a free `B`-module, and in particular it is flat over `B`.

The charts `u` and `v` of the blowup are polynomial rings in three variables over `R`, so they are smooth over `R`. The charts `t₁` and `t₂` are the ring `Q = R[u', v', t, t'] / (u' v' - t' c)`. Over the new base `B = R[t, t']` the ring `Q` is the node of a family with `h = t' c`. In the handbook, `c = t₃ ⋯ t_μ`, so the equation of the chart has one factor less than the equation of `P`. This is the statement of the handbook that the chart `t₁` is the model of part 2 of Situation B with `μ - 1` factors. The map `Spec Q → Spec R[t, t']` is flat. With the flatness of the four charts over `R`, the blowup of the node is flat over `Spec R`.

In each chart the ideal `I` of the center generates a principal ideal: it is `(u)`, `(v)`, `(t)` and `(t)` in the four charts, and the generator is a nonzerodivisor. So the exceptional locus is cut out by one equation. The closed set `Z` of the handbook is `t₁ t₂ d = 0`, with `d = t₃ ⋯ t_r`. Its inverse image in the chart `u` is `u t₁' t₂' d = 0`, and in the chart `t₁` it is `t t' d = 0`, as closed sets, that is, up to the radical of the ideals.

## Main results

* `Singularity.Algebra.NodeFamilyRing h`: the node `B[x, y] / (x y - h)` of a family over `B`.
* `Singularity.Algebra.nodeFamilyAdjoinRootEquiv h`: the node of a family is `B[X][Y] / (Y² + X Y - h)`.
* `Singularity.Algebra.nodeFamilyRing_free`, `Singularity.Algebra.nodeFamilyRing_flat`: the node of a family is free and flat over `B`.
* `Singularity.Algebra.nodeBlowupQFamilyEquiv c`: the ring `Q` of the charts `t₁` and `t₂` is the node of a family over `R[t, t']` with `h = t' c`, by `Singularity.Algebra.nodeBlowupQFamilyEquiv_symm_algebraMap`.
* `Singularity.Algebra.nodeBlowupQBaseHom_flat`: the map `R[t, t'] → Q` is flat.
* `Singularity.Algebra.nodeBlowupSchemeChartT_flat`, `Singularity.Algebra.nodeBlowupSchemeChartT₂_flat`: the open sets `D₊(t₁ t)` and `D₊(t₂ t)` of the blowup are flat over `Spec R[t, t']`.
* `Singularity.Algebra.nodeBlowupSchemeChartU_smooth`, `Singularity.Algebra.nodeBlowupSchemeChartV_smooth`: the open sets `D₊(u t)` and `D₊(v t)` of the blowup are smooth over `Spec R`.
* `Singularity.Algebra.nodeBlowupSchemeToBase_flat`: the blowup of the node is flat over `Spec R`.
* `Singularity.Algebra.nodeBlowupUBackHom_map_center` and the three other theorems `_map_center`: the exceptional locus in each chart is cut out by one equation.
* `Singularity.Algebra.nodeBlowupUBackHom_map_Z` and the three other theorems `_map_Z`: the inverse image of `Z` in each chart, up to the radical.

## What is not proved

We do not prove that the blowup is a semistable family of curves over a base scheme. Mathlib has no definition of a semistable curve over a base scheme (Volume 8, Definition 2.1.1), and no theory of curves with ordinary double points. Also, the blowup `X'` of the node is not a family of curves over the old base `Spec R[t₁, t₂]`: in the chart `u` the map to this base is `t₁ = u t₁'` and `t₂ = u t₂'`, and the fibre over `t₁ = t₂ = 0` contains the plane `u = 0`, of dimension 2 over `Spec R`. So the correct statement is the local one of the handbook and of [dJ96, 4.26]: each chart is smooth, or it is the node of a family over a new base with one factor less in the equation. We prove this local statement and the flatness. We do not glue the new bases of the charts `t₁` and `t₂` into one base scheme. We do not identify `P` with the ring `k[u, v, t₁, ..., t_m] / (u v - t₁ ⋯ t_μ)` of the handbook; this is the regrouping `c = t₃ ⋯ t_μ` over `R = k[t₃, ..., t_m]`. We do not prove the statements on the singular locus of the chart `t₁` for `μ ≥ 3` (Volume 8, Proposition 2.4.4).

## References

* [dJ96] A. J. de Jong, Smoothness, semi-stability and alterations, Publications Mathématiques de l'IHÉS 83 (1996), 4.26.
* [Sta] The Stacks project, Tag 00HB (flat modules) and Tag 00TA (smooth ring maps).
-/

universe u

namespace Singularity.Algebra

open MvPolynomial AlgebraicGeometry CategoryTheory

/-! ### Two ideal lemmas -/

section Ideal

/-- If the image of one generator of an ideal is `x`, and `x` divides the images of all the generators, then the image of the ideal is the principal ideal `(x)`. -/
theorem map_span_range_eq_span_singleton {A S ι F : Type*} [CommRing A] [CommRing S]
    [FunLike F A S] [RingHomClass F A S] (f : F) (g : ι → A) (x : S) (i₀ : ι)
    (h₀ : f (g i₀) = x) (h : ∀ i, x ∣ f (g i)) :
    (Ideal.span (Set.range g)).map f = Ideal.span {x} := by
  rw [Ideal.map_span, ← Set.range_comp]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.mem_span_singleton.mpr (h i)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span ⟨i₀, h₀⟩

/-- Two principal ideals `(a)` and `(b)` have the same radical if `b` divides `a` and `a` divides `b²`. -/
theorem radical_span_singleton_eq_of_dvd {A : Type*} [CommRing A] {a b : A} (hab : b ∣ a)
    (hba : a ∣ b ^ 2) : (Ideal.span {a}).radical = (Ideal.span {b}).radical := by
  apply le_antisymm
  · rw [Ideal.radical_le_radical_iff, Ideal.span_singleton_le_iff_mem]
    exact Ideal.le_radical (Ideal.mem_span_singleton.mpr hab)
  · rw [Ideal.radical_le_radical_iff, Ideal.span_singleton_le_iff_mem]
    exact ⟨2, Ideal.mem_span_singleton.mpr hba⟩

end Ideal

/-! ### The node of a family -/

section NodeFamily

/-- The two variables `x, y` of the node of a family. -/
inductive NodeFamilyVar
  | x
  | y

variable {B : Type*} [CommRing B] (h : B)

/-- The ideal `(x y - h)` of `B[x, y]`. -/
noncomputable def nodeFamilyIdeal : Ideal (MvPolynomial NodeFamilyVar B) :=
  Ideal.span {X .x * X .y - C h}

/-- The node of a family over `B`: the ring `B[x, y] / (x y - h)`. -/
abbrev NodeFamilyRing := MvPolynomial NodeFamilyVar B ⧸ nodeFamilyIdeal h

/-- The coordinate functions `x, y` of the node of a family. -/
noncomputable def nodeFamilyX (i : NodeFamilyVar) : NodeFamilyRing h :=
  Ideal.Quotient.mk _ (X i)

theorem nodeFamilyX_rel :
    nodeFamilyX h .x * nodeFamilyX h .y = algebraMap B (NodeFamilyRing h) h := by
  rw [← sub_eq_zero, nodeFamilyX, nodeFamilyX, ← Ideal.Quotient.mk_algebraMap, algebraMap_eq,
    ← map_mul, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

/-- The polynomial `Y² + X Y - h` in `Y` over `B[X]`. -/
noncomputable def nodeFamilyPoly : Polynomial (Polynomial B) :=
  Polynomial.X ^ 2 + Polynomial.C Polynomial.X * Polynomial.X - Polynomial.C (Polynomial.C h)

/-- The polynomial `Y² + X Y - h` is monic in `Y`. -/
theorem nodeFamilyPoly_monic : (nodeFamilyPoly h).Monic := by
  rw [nodeFamilyPoly, add_sub_assoc]
  apply Polynomial.monic_X_pow_add
  calc (Polynomial.C Polynomial.X * Polynomial.X - Polynomial.C (Polynomial.C h)).degree
      ≤ max (Polynomial.C Polynomial.X * Polynomial.X).degree
          (Polynomial.C (Polynomial.C h)).degree := Polynomial.degree_sub_le _ _
    _ ≤ 1 := max_le (Polynomial.degree_C_mul_X_le _) (Polynomial.degree_C_le.trans zero_le_one)
    _ < ((2 : ℕ) : WithBot ℕ) := by exact_mod_cast Nat.one_lt_two

/-- The root `Y` of `Y² + X Y - h` satisfies `Y (Y + X) = h`. -/
theorem nodeFamilyRoot_rel :
    AdjoinRoot.root (nodeFamilyPoly h) *
        (AdjoinRoot.root (nodeFamilyPoly h) + AdjoinRoot.of (nodeFamilyPoly h) Polynomial.X) =
      algebraMap B (AdjoinRoot (nodeFamilyPoly h)) h := by
  have h0 : (Polynomial.X ^ 2 + Polynomial.C Polynomial.X * Polynomial.X -
      Polynomial.C (Polynomial.C h)).eval₂ (AdjoinRoot.of (nodeFamilyPoly h))
      (AdjoinRoot.root (nodeFamilyPoly h)) = 0 :=
    AdjoinRoot.eval₂_root (nodeFamilyPoly h)
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_X_pow, Polynomial.eval₂_C, Polynomial.eval₂_X] at h0
  rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply, Polynomial.algebraMap_eq]
  linear_combination h0

/-- The images `x ↦ Y` and `y ↦ Y + X` in `B[X][Y] / (Y² + X Y - h)`. -/
noncomputable def nodeFamilyAdjoinRootImage : NodeFamilyVar → AdjoinRoot (nodeFamilyPoly h)
  | .x => AdjoinRoot.root (nodeFamilyPoly h)
  | .y => AdjoinRoot.root (nodeFamilyPoly h) + AdjoinRoot.of (nodeFamilyPoly h) Polynomial.X

/-- The map `B[x, y] / (x y - h) → B[X][Y] / (Y² + X Y - h)` with `x ↦ Y` and `y ↦ Y + X`. -/
noncomputable def nodeFamilyToAdjoinRoot :
    NodeFamilyRing h →ₐ[B] AdjoinRoot (nodeFamilyPoly h) :=
  Ideal.Quotient.liftₐ _ (aeval (nodeFamilyAdjoinRootImage h)) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, mul_eq_zero_of_right]
    rw [map_sub, map_mul, aeval_X, aeval_X, aeval_C]
    simp only [nodeFamilyAdjoinRootImage]
    rw [nodeFamilyRoot_rel, sub_self])

theorem nodeFamilyToAdjoinRoot_X (i : NodeFamilyVar) :
    nodeFamilyToAdjoinRoot h (nodeFamilyX h i) = nodeFamilyAdjoinRootImage h i :=
  aeval_X _ i

/-- The map `B[X][Y] / (Y² + X Y - h) → B[x, y] / (x y - h)` with `X ↦ y - x` and `Y ↦ x`. -/
noncomputable def nodeFamilyOfAdjoinRoot :
    AdjoinRoot (nodeFamilyPoly h) →ₐ[B] NodeFamilyRing h :=
  AdjoinRoot.liftAlgHom (nodeFamilyPoly h)
    (Polynomial.aeval (nodeFamilyX h .y - nodeFamilyX h .x)) (nodeFamilyX h .x) (by
      simp only [nodeFamilyPoly, Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
        Polynomial.eval₂_X_pow, Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.coe_coe,
        Polynomial.aeval_X, Polynomial.aeval_C]
      linear_combination nodeFamilyX_rel h)

theorem nodeFamilyOfAdjoinRoot_root :
    nodeFamilyOfAdjoinRoot h (AdjoinRoot.root (nodeFamilyPoly h)) = nodeFamilyX h .x :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem nodeFamilyOfAdjoinRoot_of_X :
    nodeFamilyOfAdjoinRoot h (AdjoinRoot.of (nodeFamilyPoly h) Polynomial.X) =
      nodeFamilyX h .y - nodeFamilyX h .x := by
  rw [nodeFamilyOfAdjoinRoot, AdjoinRoot.liftAlgHom_of, Polynomial.aeval_X]

theorem nodeFamilyOfAdjoinRoot_comp :
    (nodeFamilyOfAdjoinRoot h).comp (nodeFamilyToAdjoinRoot h) = AlgHom.id B (NodeFamilyRing h) := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  change nodeFamilyOfAdjoinRoot h (nodeFamilyToAdjoinRoot h (nodeFamilyX h i)) = nodeFamilyX h i
  rw [nodeFamilyToAdjoinRoot_X]
  cases i with
  | x => exact nodeFamilyOfAdjoinRoot_root h
  | y =>
    simp only [nodeFamilyAdjoinRootImage]
    rw [map_add, nodeFamilyOfAdjoinRoot_root, nodeFamilyOfAdjoinRoot_of_X, add_sub_cancel]

theorem nodeFamilyToAdjoinRoot_comp :
    (nodeFamilyToAdjoinRoot h).comp (nodeFamilyOfAdjoinRoot h) =
      AlgHom.id B (AdjoinRoot (nodeFamilyPoly h)) := by
  apply AdjoinRoot.algHom_ext'
  · apply Polynomial.algHom_ext
    change nodeFamilyToAdjoinRoot h
        (nodeFamilyOfAdjoinRoot h (AdjoinRoot.of (nodeFamilyPoly h) Polynomial.X)) =
      AdjoinRoot.of (nodeFamilyPoly h) Polynomial.X
    rw [nodeFamilyOfAdjoinRoot_of_X, map_sub, nodeFamilyToAdjoinRoot_X, nodeFamilyToAdjoinRoot_X]
    simp only [nodeFamilyAdjoinRootImage]
    exact add_sub_cancel_left _ _
  · change nodeFamilyToAdjoinRoot h (nodeFamilyOfAdjoinRoot h (AdjoinRoot.root _)) =
      AdjoinRoot.root (nodeFamilyPoly h)
    rw [nodeFamilyOfAdjoinRoot_root, nodeFamilyToAdjoinRoot_X]
    rfl

/-- The node of a family `B[x, y] / (x y - h)` is isomorphic to `B[X][Y] / (Y² + X Y - h)` as a `B`-algebra, by `x ↦ Y` and `y ↦ Y + X`. -/
noncomputable def nodeFamilyAdjoinRootEquiv :
    NodeFamilyRing h ≃ₐ[B] AdjoinRoot (nodeFamilyPoly h) :=
  AlgEquiv.ofAlgHom (nodeFamilyToAdjoinRoot h) (nodeFamilyOfAdjoinRoot h)
    (nodeFamilyToAdjoinRoot_comp h) (nodeFamilyOfAdjoinRoot_comp h)

/-- The node of a family `B[x, y] / (x y - h)` is a free `B`-module. -/
theorem nodeFamilyRing_free : Module.Free B (NodeFamilyRing h) := by
  have : Module.Free (Polynomial B) (AdjoinRoot (nodeFamilyPoly h)) :=
    (nodeFamilyPoly_monic h).free_adjoinRoot
  have : Module.Free B (AdjoinRoot (nodeFamilyPoly h)) := Module.Free.trans (S := Polynomial B)
  exact Module.Free.of_equiv (nodeFamilyAdjoinRootEquiv h).symm.toLinearEquiv

/-- The node of a family `B[x, y] / (x y - h)` is flat over `B`. -/
theorem nodeFamilyRing_flat : Module.Flat B (NodeFamilyRing h) := by
  have := nodeFamilyRing_free h
  infer_instance

end NodeFamily

/-! ### The charts `t₁` and `t₂` as the node of a family over a new base -/

section ChartT

/-- The two variables `t, t'` of the new base of the charts `t₁` and `t₂`. -/
inductive NodeBlowupBaseVar
  | t
  | s

variable {R : Type u} [CommRing R] (c d : R)

variable (R) in
/-- The new base `R[t, t']` of the charts `t₁` and `t₂`. -/
abbrev NodeBlowupBase := MvPolynomial NodeBlowupBaseVar R

/-- The element `t' c` of the new base. -/
noncomputable abbrev nodeBlowupBaseEq : NodeBlowupBase R :=
  X .s * C c

/-- The images `t ↦ t` and `t' ↦ t'` of the coordinates of the new base in `Q`. -/
noncomputable def nodeBlowupQBaseImage : NodeBlowupBaseVar → NodeBlowupQ c
  | .t => nodeBlowupQX c none
  | .s => nodeBlowupQX c (some .s₂)

/-- The map `R[t, t'] → Q` of the new base to the ring `Q = R[u', v', t, t'] / (u' v' - t' c)` of the charts `t₁` and `t₂`. -/
noncomputable def nodeBlowupQBaseHom : NodeBlowupBase R →ₐ[R] NodeBlowupQ c :=
  aeval (nodeBlowupQBaseImage c)

theorem nodeBlowupQBaseHom_X (i : NodeBlowupBaseVar) :
    nodeBlowupQBaseHom c (X i) = nodeBlowupQBaseImage c i :=
  aeval_X _ i

theorem nodeBlowupQBaseHom_baseEq :
    nodeBlowupQBaseHom c (nodeBlowupBaseEq c) =
      nodeBlowupQX c (some .s₂) * algebraMap R (NodeBlowupQ c) c := by
  simp only [nodeBlowupBaseEq, nodeBlowupQBaseHom, map_mul, aeval_X, aeval_C,
    nodeBlowupQBaseImage]

theorem nodeBlowupFamily_algebraMap_C (r : R) :
    algebraMap (NodeBlowupBase R) (NodeFamilyRing (nodeBlowupBaseEq c)) (C r) =
      algebraMap R (NodeFamilyRing (nodeBlowupBaseEq c)) r := by
  rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

theorem nodeBlowupFamily_rel :
    nodeFamilyX (nodeBlowupBaseEq c) .x * nodeFamilyX (nodeBlowupBaseEq c) .y =
      algebraMap (NodeBlowupBase R) (NodeFamilyRing (nodeBlowupBaseEq c)) (X .s) *
        algebraMap R (NodeFamilyRing (nodeBlowupBaseEq c)) c := by
  rw [nodeFamilyX_rel, ← nodeBlowupFamily_algebraMap_C, ← map_mul]

/-- The images of the coordinates `u', v', t, t'` of `Q` in the node of a family over `R[t, t']` with `h = t' c`. -/
noncomputable def nodeBlowupQFamilyImage : NodeBlowupQVar → NodeFamilyRing (nodeBlowupBaseEq c)
  | none => algebraMap (NodeBlowupBase R) _ (X .t)
  | some .u => nodeFamilyX _ .x
  | some .v => nodeFamilyX _ .y
  | some .s₂ => algebraMap (NodeBlowupBase R) _ (X .s)

/-- The map `Q → R[t, t'][x, y] / (x y - t' c)` with `u' ↦ x` and `v' ↦ y`. -/
noncomputable def nodeBlowupQToFamily : NodeBlowupQ c →ₐ[R] NodeFamilyRing (nodeBlowupBaseEq c) :=
  Ideal.Quotient.liftₐ _ (aeval (nodeBlowupQFamilyImage c)) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, mul_eq_zero_of_right]
    simp only [map_sub, map_mul, aeval_X, aeval_C, nodeBlowupQFamilyImage]
    rw [nodeBlowupFamily_rel, sub_self])

theorem nodeBlowupQToFamily_X (i : NodeBlowupQVar) :
    nodeBlowupQToFamily c (nodeBlowupQX c i) = nodeBlowupQFamilyImage c i :=
  aeval_X _ i

/-- The images `x ↦ u'` and `y ↦ v'` in `Q`. -/
noncomputable def nodeBlowupQFamilyBack : NodeFamilyVar → NodeBlowupQ c
  | .x => nodeBlowupQX c (some .u)
  | .y => nodeBlowupQX c (some .v)

/-- The map `R[t, t'][x, y] → Q` with `x ↦ u'` and `y ↦ v'`, over the map `R[t, t'] → Q`. -/
noncomputable def nodeBlowupQFamilyBackPoly :
    MvPolynomial NodeFamilyVar (NodeBlowupBase R) →ₐ[R] NodeBlowupQ c :=
  { eval₂Hom (nodeBlowupQBaseHom c).toRingHom (nodeBlowupQFamilyBack c) with
    commutes' := fun r => by
      show eval₂ (nodeBlowupQBaseHom c).toRingHom (nodeBlowupQFamilyBack c)
        (algebraMap R (MvPolynomial NodeFamilyVar (NodeBlowupBase R)) r) =
          algebraMap R (NodeBlowupQ c) r
      rw [MvPolynomial.algebraMap_apply, eval₂_C]
      exact (nodeBlowupQBaseHom c).commutes r }

/-- The map `R[t, t'][x, y] / (x y - t' c) → Q` with `x ↦ u'` and `y ↦ v'`. -/
noncomputable def nodeBlowupQOfFamily : NodeFamilyRing (nodeBlowupBaseEq c) →ₐ[R] NodeBlowupQ c :=
  Ideal.Quotient.liftₐ _ (nodeBlowupQFamilyBackPoly c) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, mul_eq_zero_of_right]
    show eval₂ (nodeBlowupQBaseHom c).toRingHom (nodeBlowupQFamilyBack c)
      (X NodeFamilyVar.x * X NodeFamilyVar.y - C (nodeBlowupBaseEq c)) = 0
    rw [eval₂_sub, eval₂_mul, eval₂_X, eval₂_X, eval₂_C]
    change nodeBlowupQX c (some .u) * nodeBlowupQX c (some .v) -
      nodeBlowupQBaseHom c (nodeBlowupBaseEq c) = 0
    rw [nodeBlowupQBaseHom_baseEq, nodeBlowupQX_rel, sub_self])

theorem nodeBlowupQOfFamily_X (i : NodeFamilyVar) :
    nodeBlowupQOfFamily c (nodeFamilyX _ i) = nodeBlowupQFamilyBack c i :=
  eval₂_X _ _ i

theorem nodeBlowupQOfFamily_algebraMap (b : NodeBlowupBase R) :
    nodeBlowupQOfFamily c (algebraMap (NodeBlowupBase R) _ b) = nodeBlowupQBaseHom c b := by
  rw [← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]
  exact eval₂_C _ _ _

theorem nodeBlowupQOfFamily_comp :
    (nodeBlowupQOfFamily c).comp (nodeBlowupQToFamily c) = AlgHom.id R (NodeBlowupQ c) := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  change nodeBlowupQOfFamily c (nodeBlowupQToFamily c (nodeBlowupQX c i)) = nodeBlowupQX c i
  rw [nodeBlowupQToFamily_X]
  rcases i with _ | (_ | _ | _)
  · exact (nodeBlowupQOfFamily_algebraMap c _).trans (nodeBlowupQBaseHom_X c _)
  · exact nodeBlowupQOfFamily_X c .x
  · exact nodeBlowupQOfFamily_X c .y
  · exact (nodeBlowupQOfFamily_algebraMap c _).trans (nodeBlowupQBaseHom_X c _)

theorem nodeBlowupQToFamily_comp :
    (nodeBlowupQToFamily c).comp (nodeBlowupQOfFamily c) =
      AlgHom.id R (NodeFamilyRing (nodeBlowupBaseEq c)) := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext'
  · apply MvPolynomial.algHom_ext
    intro i
    change nodeBlowupQToFamily c (nodeBlowupQOfFamily c (algebraMap (NodeBlowupBase R) _ (X i))) =
      algebraMap (NodeBlowupBase R) (NodeFamilyRing (nodeBlowupBaseEq c)) (X i)
    rw [nodeBlowupQOfFamily_algebraMap, nodeBlowupQBaseHom_X]
    rcases i with _ | _
    · exact nodeBlowupQToFamily_X c none
    · exact nodeBlowupQToFamily_X c (some .s₂)
  · intro i
    change nodeBlowupQToFamily c (nodeBlowupQOfFamily c (nodeFamilyX _ i)) = nodeFamilyX _ i
    rw [nodeBlowupQOfFamily_X]
    rcases i with _ | _
    · exact nodeBlowupQToFamily_X c (some .u)
    · exact nodeBlowupQToFamily_X c (some .v)

/-- Volume 8, Proposition 2.4.3, part 2 of the handbook, the chart `t₁` over the new base. The ring `Q = R[u', v', t, t'] / (u' v' - t' c)` of the charts `t₁` and `t₂` is the node `B[x, y] / (x y - t' c)` of a family over the new base `B = R[t, t']`, by `u' ↦ x` and `v' ↦ y`. -/
noncomputable def nodeBlowupQFamilyEquiv :
    NodeBlowupQ c ≃ₐ[R] NodeFamilyRing (nodeBlowupBaseEq c) :=
  AlgEquiv.ofAlgHom (nodeBlowupQToFamily c) (nodeBlowupQOfFamily c)
    (nodeBlowupQToFamily_comp c) (nodeBlowupQOfFamily_comp c)

/-- The isomorphism `nodeBlowupQFamilyEquiv c` is a map over the new base `R[t, t']`. -/
theorem nodeBlowupQFamilyEquiv_symm_algebraMap (b : NodeBlowupBase R) :
    (nodeBlowupQFamilyEquiv c).symm (algebraMap (NodeBlowupBase R) _ b) =
      nodeBlowupQBaseHom c b :=
  nodeBlowupQOfFamily_algebraMap c b

/-- Volume 8, Proposition 2.4.3 of the handbook, the chart `t₁` is flat over the new base. The map `R[t, t'] → Q` is flat. -/
theorem nodeBlowupQBaseHom_flat : (nodeBlowupQBaseHom c).toRingHom.Flat := by
  have e : (nodeBlowupQBaseHom c).toRingHom =
      (nodeBlowupQFamilyEquiv c).symm.toRingEquiv.toRingHom.comp
        (algebraMap (NodeBlowupBase R) (NodeFamilyRing (nodeBlowupBaseEq c))) :=
    RingHom.ext fun b => (nodeBlowupQFamilyEquiv_symm_algebraMap c b).symm
  rw [e]
  exact RingHom.Flat.comp
    (RingHom.flat_algebraMap_iff.mpr (nodeFamilyRing_flat (nodeBlowupBaseEq c)))
    (RingHom.Flat.of_bijective (nodeBlowupQFamilyEquiv c).symm.toRingEquiv.bijective)

/-- The ring `Q` of the charts `t₁` and `t₂` is a free `R`-module. -/
theorem nodeBlowupQ_free : Module.Free R (NodeBlowupQ c) := by
  have := nodeFamilyRing_free (nodeBlowupBaseEq c)
  have : Module.Free R (NodeFamilyRing (nodeBlowupBaseEq c)) :=
    Module.Free.trans (S := NodeBlowupBase R)
  exact Module.Free.of_equiv (nodeBlowupQFamilyEquiv c).symm.toLinearEquiv

/-- Volume 8, Proposition 2.4.3, part 2 of the handbook, as schemes. The open set `D₊(t₁ t)` of the blowup of the node is flat over the new base `Spec R[t, t']`, through `D₊(t₁ t) ≅ Spec Q`. -/
theorem nodeBlowupSchemeChartT_flat :
    AlgebraicGeometry.Flat ((nodeBlowupSchemeChartTIso c).hom ≫
      Spec.map (CommRingCat.ofHom (nodeBlowupQBaseHom c).toRingHom)) := by
  have : AlgebraicGeometry.Flat (Spec.map (CommRingCat.ofHom (nodeBlowupQBaseHom c).toRingHom)) :=
    AlgebraicGeometry.Flat.SpecMap_iff.mpr (nodeBlowupQBaseHom_flat c)
  infer_instance

/-- Volume 8, Proposition 2.4.3, part 2 of the handbook, as schemes. The open set `D₊(t₂ t)` of the blowup of the node is flat over the new base `Spec R[t, t']`, through `D₊(t₂ t) ≅ Spec Q`. -/
theorem nodeBlowupSchemeChartT₂_flat :
    AlgebraicGeometry.Flat ((nodeBlowupSchemeChartT₂Iso c).hom ≫
      Spec.map (CommRingCat.ofHom (nodeBlowupQBaseHom c).toRingHom)) := by
  have : AlgebraicGeometry.Flat (Spec.map (CommRingCat.ofHom (nodeBlowupQBaseHom c).toRingHom)) :=
    AlgebraicGeometry.Flat.SpecMap_iff.mpr (nodeBlowupQBaseHom_flat c)
  infer_instance

end ChartT

/-! ### The blowup of the node over `Spec R` -/

section Base

variable {R : Type u} [CommRing R] (c : R)

instance : Finite NodeBlowupUVar :=
  Finite.of_surjective ![NodeBlowupUVar.u, .s₁, .s₂] (by
    intro y
    cases y
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩])

instance : Finite NodeBlowupVVar :=
  Finite.of_surjective ![NodeBlowupVVar.v, .s₁, .s₂] (by
    intro y
    cases y
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩])

/-- The four ring charts of the blowup of the node are free `R`-modules. -/
theorem nodeBlowupChart_free (i : NodeBlowupVar) : Module.Free R (nodeBlowupChart c i) := by
  cases i with
  | u => exact Module.Free.of_equiv (nodeBlowupChartUEquiv c).toLinearEquiv
  | v => exact Module.Free.of_equiv (nodeBlowupChartVEquiv c).toLinearEquiv
  | t₁ =>
    have := nodeBlowupQ_free c
    exact Module.Free.of_equiv (nodeBlowupChartTEquiv c).toLinearEquiv
  | t₂ =>
    have := nodeBlowupQ_free c
    exact Module.Free.of_equiv (nodeBlowupChartT₂Equiv c).toLinearEquiv

/-- The structure map of the blowup of the node to `Spec R`: the map `Proj S → Spec P` followed by `Spec P → Spec R`. -/
noncomputable def nodeBlowupSchemeToBase : nodeBlowupScheme c ⟶ Spec (CommRingCat.of R) :=
  nodeBlowupSchemeToSpec c ≫ Spec.map (CommRingCat.ofHom (algebraMap R (NodeBlowupRing c)))

/-- The chart of the blowup of the node, followed by the structure map to `Spec R`, is `Spec` of the algebra map of the ring chart. -/
theorem nodeBlowupSchemeChartι_toBase (i : NodeBlowupVar) :
    nodeBlowupSchemeChartι c i ≫ nodeBlowupSchemeToBase c =
      Spec.map (CommRingCat.ofHom (algebraMap R (nodeBlowupChart c i))) := by
  rw [nodeBlowupSchemeToBase, ← Category.assoc, nodeBlowupSchemeChartι_toSpec, ← Spec.map_comp]
  congr 1

/-- The open set `D₊(x t)` of the blowup, followed by the structure map to `Spec R`, is `Spec` of the algebra map of the ring chart, up to the isomorphism `nodeBlowupSchemeChartIso c i`. -/
theorem nodeBlowupSchemeChartIso_inv_toBase (i : NodeBlowupVar) :
    (nodeBlowupSchemeChartIso c i).inv ≫ (nodeBlowupSchemeChartOpen c i).ι ≫
        nodeBlowupSchemeToBase c =
      Spec.map (CommRingCat.ofHom (algebraMap R (nodeBlowupChart c i))) := by
  rw [← Category.assoc, nodeBlowupSchemeChartIso_inv_ι, nodeBlowupSchemeChartι_toBase]

set_option backward.isDefEq.respectTransparency false in
/-- Volume 8, Proposition 2.4.3, part 1 of the handbook, as schemes. The open set `D₊(u t)` of the blowup of the node is smooth over `Spec R`. -/
theorem nodeBlowupSchemeChartU_smooth :
    AlgebraicGeometry.Smooth ((nodeBlowupSchemeChartOpen c .u).ι ≫ nodeBlowupSchemeToBase c) := by
  refine (MorphismProperty.cancel_left_of_respectsIso @AlgebraicGeometry.Smooth.{u}
    (nodeBlowupSchemeChartIso c .u).inv _).mp ?_
  rw [nodeBlowupSchemeChartIso_inv_toBase,
    HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth.{u})]
  have : Algebra.Smooth R (nodeBlowupChart c .u) := Algebra.Smooth.of_equiv (nodeBlowupChartUEquiv c)
  exact RingHom.smooth_algebraMap.mpr inferInstance

set_option backward.isDefEq.respectTransparency false in
/-- Volume 8, Proposition 2.4.3, part 1 of the handbook, as schemes. The open set `D₊(v t)` of the blowup of the node is smooth over `Spec R`. -/
theorem nodeBlowupSchemeChartV_smooth :
    AlgebraicGeometry.Smooth ((nodeBlowupSchemeChartOpen c .v).ι ≫ nodeBlowupSchemeToBase c) := by
  refine (MorphismProperty.cancel_left_of_respectsIso @AlgebraicGeometry.Smooth.{u}
    (nodeBlowupSchemeChartIso c .v).inv _).mp ?_
  rw [nodeBlowupSchemeChartIso_inv_toBase,
    HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth.{u})]
  have : Algebra.Smooth R (nodeBlowupChart c .v) := Algebra.Smooth.of_equiv (nodeBlowupChartVEquiv c)
  exact RingHom.smooth_algebraMap.mpr inferInstance

set_option backward.isDefEq.respectTransparency false in
/-- Volume 8, Proposition 2.4.3 of the handbook, flatness. The blowup of the node is flat over `Spec R`: each of the four charts is `Spec` of a free `R`-module. -/
theorem nodeBlowupSchemeToBase_flat : AlgebraicGeometry.Flat (nodeBlowupSchemeToBase c) := by
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @AlgebraicGeometry.Flat.{u})
    (nodeBlowupSchemeChartOpen c)
    (iSup_nodeBlowupSchemeChartOpen_eq_top c) fun i => ?_
  refine (MorphismProperty.cancel_left_of_respectsIso @AlgebraicGeometry.Flat.{u}
    (nodeBlowupSchemeChartIso c i).inv _).mp ?_
  rw [nodeBlowupSchemeChartIso_inv_toBase, AlgebraicGeometry.Flat.SpecMap_iff]
  have := nodeBlowupChart_free c i
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

end Base

/-! ### The exceptional locus and the inverse image of `Z` -/

section Exceptional

variable {R : Type u} [CommRing R] (c d : R)

/-- Volume 8, Proposition 2.4.3 of the handbook, the exceptional locus in the chart `u`. The ideal `I = (u, v, t₁, t₂)` generates the principal ideal `(u)` of `R[u, t₁', t₂']`. -/
theorem nodeBlowupUBackHom_map_center :
    (nodeBlowupCenter c).map (nodeBlowupUBackHom c) = Ideal.span {X .u} := by
  refine map_span_range_eq_span_singleton _ _ _ .u (nodeBlowupUBackHom_X c .u) fun i => ?_
  rw [nodeBlowupUBackHom_X]
  cases i with
  | u => exact dvd_rfl
  | v => exact ⟨X .s₁ * X .s₂ * C c, by simp only [nodeBlowupUBack]; ring⟩
  | t₁ => exact ⟨X .s₁, rfl⟩
  | t₂ => exact ⟨X .s₂, rfl⟩

/-- Volume 8, Proposition 2.4.3 of the handbook, the exceptional locus in the chart `v`. The ideal `I = (u, v, t₁, t₂)` generates the principal ideal `(v)` of `R[v, t₁', t₂']`. -/
theorem nodeBlowupVBackHom_map_center :
    (nodeBlowupCenter c).map (nodeBlowupVBackHom c) = Ideal.span {X .v} := by
  refine map_span_range_eq_span_singleton _ _ _ .v (nodeBlowupVBackHom_X c .v) fun i => ?_
  rw [nodeBlowupVBackHom_X]
  cases i with
  | u => exact ⟨X .s₁ * X .s₂ * C c, by simp only [nodeBlowupVBack]; ring⟩
  | v => exact dvd_rfl
  | t₁ => exact ⟨X .s₁, rfl⟩
  | t₂ => exact ⟨X .s₂, rfl⟩

/-- Volume 8, Proposition 2.4.3 of the handbook, the exceptional locus in the chart `t₁`. The ideal `I = (u, v, t₁, t₂)` generates the principal ideal `(t)` of `Q`, where `t` is the image of `t₁`. The element `t` is a nonzerodivisor of `Q` by `Singularity.Algebra.nodeBlowupQ_t₁_isRegular`. -/
theorem nodeBlowupTBackHom_map_center :
    (nodeBlowupCenter c).map (nodeBlowupTBackHom c) = Ideal.span {nodeBlowupQX c none} := by
  refine map_span_range_eq_span_singleton _ _ _ .t₁ (nodeBlowupTBackHom_X c .t₁) fun i => ?_
  rw [nodeBlowupTBackHom_X]
  cases i with
  | u => exact ⟨nodeBlowupQX c (some .u), rfl⟩
  | v => exact ⟨nodeBlowupQX c (some .v), rfl⟩
  | t₁ => exact dvd_rfl
  | t₂ => exact ⟨nodeBlowupQX c (some .s₂), rfl⟩

/-- Volume 8, Proposition 2.4.3 of the handbook, the exceptional locus in the chart `t₂`. The ideal `I = (u, v, t₁, t₂)` generates the principal ideal `(t)` of `Q`, where `t` is the image of `t₂`. -/
theorem nodeBlowupT₂BackHom_map_center :
    (nodeBlowupCenter c).map (nodeBlowupT₂BackHom c) = Ideal.span {nodeBlowupQX c none} := by
  refine map_span_range_eq_span_singleton _ _ _ .t₂ (nodeBlowupT₂BackHom_X c .t₂) fun i => ?_
  rw [nodeBlowupT₂BackHom_X]
  cases i with
  | u => exact ⟨nodeBlowupQX c (some .u), rfl⟩
  | v => exact ⟨nodeBlowupQX c (some .v), rfl⟩
  | t₁ => exact ⟨nodeBlowupQX c (some .s₂), rfl⟩
  | t₂ => exact dvd_rfl

/-- The ideal `(t₁ t₂ d)` of `P` of the closed set `Z`. In the handbook `d = t₃ ⋯ t_r`. -/
noncomputable def nodeBlowupZIdeal : Ideal (NodeBlowupRing c) :=
  Ideal.span {nodeBlowupX c .t₁ * nodeBlowupX c .t₂ * algebraMap R (NodeBlowupRing c) d}

/-- Volume 8, Proposition 2.4.3, part 1 of the handbook, the inverse image of `Z` in the chart `u`. It is the closed set `u t₁' t₂' d = 0`: the two ideals have the same radical. -/
theorem nodeBlowupUBackHom_map_Z :
    ((nodeBlowupZIdeal c d).map (nodeBlowupUBackHom c)).radical =
      (Ideal.span {X .u * X .s₁ * X .s₂ * C d}).radical := by
  rw [nodeBlowupZIdeal, Ideal.map_span, Set.image_singleton, map_mul, map_mul, AlgHom.commutes,
    nodeBlowupUBackHom_X, nodeBlowupUBackHom_X]
  apply radical_span_singleton_eq_of_dvd
  · exact ⟨X .u, by simp only [nodeBlowupUBack, algebraMap_eq]; ring⟩
  · exact ⟨X .s₁ * X .s₂ * C d, by simp only [nodeBlowupUBack, algebraMap_eq]; ring⟩

/-- Volume 8, Proposition 2.4.3, part 1 of the handbook, the inverse image of `Z` in the chart `v`. It is the closed set `v t₁' t₂' d = 0`. -/
theorem nodeBlowupVBackHom_map_Z :
    ((nodeBlowupZIdeal c d).map (nodeBlowupVBackHom c)).radical =
      (Ideal.span {X .v * X .s₁ * X .s₂ * C d}).radical := by
  rw [nodeBlowupZIdeal, Ideal.map_span, Set.image_singleton, map_mul, map_mul, AlgHom.commutes,
    nodeBlowupVBackHom_X, nodeBlowupVBackHom_X]
  apply radical_span_singleton_eq_of_dvd
  · exact ⟨X .v, by simp only [nodeBlowupVBack, algebraMap_eq]; ring⟩
  · exact ⟨X .s₁ * X .s₂ * C d, by simp only [nodeBlowupVBack, algebraMap_eq]; ring⟩

/-- Volume 8, Proposition 2.4.3, part 2 of the handbook, the inverse image of `Z` in the chart `t₁`. It is the closed set `t t' d = 0` of `Spec Q`, with `t = t₁` and `t' = t₂/t₁`. -/
theorem nodeBlowupTBackHom_map_Z :
    ((nodeBlowupZIdeal c d).map (nodeBlowupTBackHom c)).radical =
      (Ideal.span {(nodeBlowupQX c none * nodeBlowupQX c (some .s₂) *
        algebraMap R (NodeBlowupQ c) d)}).radical := by
  rw [nodeBlowupZIdeal, Ideal.map_span, Set.image_singleton, map_mul, map_mul, AlgHom.commutes,
    nodeBlowupTBackHom_X, nodeBlowupTBackHom_X]
  apply radical_span_singleton_eq_of_dvd
  · exact ⟨nodeBlowupQX c none, by simp only [nodeBlowupTBack]; ring⟩
  · exact ⟨nodeBlowupQX c (some .s₂) * algebraMap R (NodeBlowupQ c) d, by
      simp only [nodeBlowupTBack]; ring⟩

/-- Volume 8, Proposition 2.4.3, part 2 of the handbook, the inverse image of `Z` in the chart `t₂`. It is the closed set `t t' d = 0` of `Spec Q`, with `t = t₂` and `t' = t₁/t₂`. -/
theorem nodeBlowupT₂BackHom_map_Z :
    ((nodeBlowupZIdeal c d).map (nodeBlowupT₂BackHom c)).radical =
      (Ideal.span {(nodeBlowupQX c none * nodeBlowupQX c (some .s₂) *
        algebraMap R (NodeBlowupQ c) d)}).radical := by
  rw [nodeBlowupZIdeal, Ideal.map_span, Set.image_singleton, map_mul, map_mul, AlgHom.commutes,
    nodeBlowupT₂BackHom_X, nodeBlowupT₂BackHom_X]
  apply radical_span_singleton_eq_of_dvd
  · exact ⟨nodeBlowupQX c none, by simp only [nodeBlowupT₂Back]; ring⟩
  · exact ⟨nodeBlowupQX c (some .s₂) * algebraMap R (NodeBlowupQ c) d, by
      simp only [nodeBlowupT₂Back]; ring⟩

end Exceptional

end Singularity.Algebra
