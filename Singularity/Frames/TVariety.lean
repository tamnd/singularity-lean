/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.GradedPair

/-!
# T-varieties and graded pairs

This file states Definition 11.1.1 of Volume 10 of the handbook as two structures of their own: a `T`-variety (`TVariety`) and a graded pair (`GradedPair`), with the effective dimension `n(X) = trdeg_k K^T` and the torus rank `j(X) = rk M_X`.

A `T`-variety is a normal variety `X` over `k` with an action of the split torus `T = Spec k[ℤ^r]` such that `X` is covered by `T`-stable affine open sets. As for link frames (`Singularity.Statements.Frame`), the structure records the action as the weight decomposition of the function field `K`: subgroups `K_ℓ` with `K_ℓ K_m ⊆ K_{ℓ+m}`, `K_ℓ⁻¹ ⊆ K_{-ℓ}`, `k ⊆ K_0` and independent sum, and for each point `x` an affine open set `U_x ∋ x` whose ring of sections, a subring of `K`, is the sum of its intersections with the `K_ℓ`. The module docstring of `Singularity.Statements.Frame` explains why this is the same data as an action. For the semi-invariants of a torus coaction these conditions are proved in `Singularity.Frames.Coaction`, and Lemma 11.1.2 in that form in `Singularity.Frames.WeightLatticeCoaction`.

A graded pair `(X, π)` is a `T`-variety with a nonzero ideal sheaf `π` that is stable under the torus, such that `X` is regular off the support of `π`. Unlike the boundary of a link frame, `π` need not be invertible, and a graded pair carries no chain.

A link frame `A = (X, π, c)` has an underlying graded pair (`LinkFrame.toGradedPair`): its boundary is not zero, since it is invertible (`LinkFrame.boundary_ne_bot`). The invariants `n` and `j` and the torus stable ideal sheaves of the graded pair are those of the frame (`LinkFrame.n_toGradedPair`, `LinkFrame.j_toGradedPair`, `LinkFrame.isInvariant_toGradedPair_iff`). So the results on `n(A)` and `j(A)` for link frames, such as Lemma 11.1.2(4) (`LinkFrame.trdeg_eq`), are results on the graded pair of the frame.

## Main definitions

* `Singularity.TVariety k`: a `T`-variety over `k` (Definition 11.1.1).
* `Singularity.TVariety.n` and `Singularity.TVariety.j`: the effective dimension `n(X)` and the torus rank `j(X)`.
* `Singularity.TVariety.IsInvariant`: an ideal sheaf stable under the torus.
* `Singularity.GradedPair k`: a graded pair `(X, π)` over `k` (Definition 11.1.1).
* `Singularity.LinkFrame.toTVariety` and `Singularity.LinkFrame.toGradedPair`: the `T`-variety and the graded pair of a link frame.

## Main results

* `Singularity.TVariety.isWeightFamily`: the `K_ℓ` of a `T`-variety form a weight family, so the results of `Singularity.Frames.GradedPair` for weight families apply to them.
* `Singularity.LinkFrame.boundary_ne_bot`: the boundary of a link frame is not zero.
* `Singularity.LinkFrame.n_toGradedPair` and `Singularity.LinkFrame.j_toGradedPair`: `n` and `j` of the graded pair of a link frame are `n(A)` and `j(A)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- A `T`-variety over `k` (Definition 11.1.1): a normal integral variety `X` over `k` with an action of the split torus `T = Spec k[ℤ^r]` such that `X` is covered by `T`-stable affine open sets. The action is recorded as the weight decomposition `K_ℓ` of the function field `K`, the semi-invariant rational functions of weight `ℓ`, and as a cover of `X` by affine open sets `U_x ∋ x` whose rings of sections are graded by the `K_ℓ` (see the module docstring of `Singularity.Statements.Frame`). -/
structure TVariety (k : Type u) [Field k] where
  /-- The variety. -/
  X : Scheme.{u}
  /-- The structure morphism to `Spec k`. -/
  toBase : X ⟶ Spec (.of k)
  [isVariety : IsVariety X toBase]
  [isIntegral : IsIntegral X]
  isIntegrallyClosed : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)
  /-- The rank `r` of the torus. -/
  rank : ℕ
  /-- The semi-invariant rational functions `K_ℓ` of weight `ℓ`. -/
  weight : (Fin rank → ℤ) → AddSubgroup X.functionField
  mul_mem_weight : ∀ ℓ m a b, a ∈ weight ℓ → b ∈ weight m → a * b ∈ weight (ℓ + m)
  inv_mem_weight : ∀ ℓ a, a ∈ weight ℓ → a⁻¹ ∈ weight (-ℓ)
  base_mem_weight : ∀ c : k, toFunctionField toBase c ∈ weight 0
  independent : iSupIndep weight
  /-- The torus stable affine open set `U_x` around `x`. -/
  stableOpen : X → X.affineOpens
  mem_stableOpen : ∀ x, x ∈ (stableOpen x : X.Opens)
  graded : ∀ x, IsGradedBy weight
    (sectionsToFunctionField (stableOpen x : X.Opens) x (mem_stableOpen x)).range.toAddSubgroup

namespace TVariety

variable {k : Type u} [Field k] (V : TVariety k)

attribute [instance] TVariety.isVariety TVariety.isIntegral

/-- The field `K^T = K_0` of invariant rational functions. -/
def invariantField : Subfield V.X.functionField where
  carrier := V.weight 0
  mul_mem' ha hb := by simpa using V.mul_mem_weight 0 0 _ _ ha hb
  one_mem' := by simpa using V.base_mem_weight 1
  add_mem' := (V.weight 0).add_mem
  zero_mem' := (V.weight 0).zero_mem
  neg_mem' := (V.weight 0).neg_mem
  inv_mem' a ha := by simpa using V.inv_mem_weight 0 a ha

/-- The field `K^T` is an extension of `k`. -/
noncomputable instance : Algebra k V.invariantField :=
  ((toFunctionField V.toBase).codRestrict V.invariantField V.base_mem_weight).toAlgebra

/-- The effective dimension `n(X) = trdeg_k K^T` (Definition 11.1.1). -/
noncomputable def n : ℕ :=
  (Algebra.trdeg k V.invariantField).toNat

/-- The torus rank `j(X)`: the rank of the subgroup `M_X` of `ℤ^r` generated by the weights `ℓ` with `K_ℓ ≠ 0` (Definition 11.1.1). -/
noncomputable def j : ℕ :=
  Module.finrank ℤ (Submodule.span ℤ {ℓ : Fin V.rank → ℤ | V.weight ℓ ≠ ⊥})

/-- The ideal sheaf `J` is stable under the torus: its sections on each torus stable affine open set `U_x` form a graded ideal. -/
def IsInvariant (J : V.X.IdealSheafData) : Prop :=
  ∀ x, IsGradedBy V.weight ((J.ideal (V.stableOpen x)).toAddSubgroup.map
    (sectionsToFunctionField (V.stableOpen x : V.X.Opens) x (V.mem_stableOpen x)).toAddMonoidHom)

/-- The weight subgroups `K_ℓ` of a `T`-variety form a weight family (Lemma 11.1.2(1)). -/
theorem isWeightFamily : IsWeightFamily V.weight where
  mul_mem := V.mul_mem_weight _ _ _ _
  inv_mem := V.inv_mem_weight _ _
  one_mem := by simpa using V.base_mem_weight 1

end TVariety

/-- A graded pair `(X, π)` over `k` (Definition 11.1.1): a `T`-variety `X` with a nonzero ideal sheaf `π` that is stable under the torus, such that `X` is regular off the support of `π`. -/
structure GradedPair (k : Type u) [Field k] where
  /-- The `T`-variety `X`. -/
  toTVariety : TVariety k
  /-- The ideal sheaf `π`. -/
  boundary : toTVariety.X.IdealSheafData
  boundary_ne_bot : boundary ≠ ⊥
  boundary_invariant : toTVariety.IsInvariant boundary
  regular_off_boundary : (boundary.support : Set toTVariety.X)ᶜ ⊆ regularLocus toTVariety.X

namespace GradedPair

variable {k : Type u} [Field k] (P : GradedPair k)

/-- The effective dimension `n(X)` of the `T`-variety of a graded pair. -/
noncomputable abbrev n : ℕ :=
  P.toTVariety.n

/-- The torus rank `j(X)` of the `T`-variety of a graded pair. -/
noncomputable abbrev j : ℕ :=
  P.toTVariety.j

end GradedPair

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame k)

/-- The `T`-variety of a link frame `A = (X, π, c)`: the variety `X` with its torus action. -/
def toTVariety : TVariety k where
  X := A.X
  toBase := A.toBase
  isVariety := A.isVariety
  isIntegral := A.isIntegral
  isIntegrallyClosed := A.isIntegrallyClosed
  rank := A.rank
  weight := A.weight
  mul_mem_weight := A.mul_mem_weight
  inv_mem_weight := A.inv_mem_weight
  base_mem_weight := A.base_mem_weight
  independent := A.independent
  stableOpen := A.stableOpen
  mem_stableOpen := A.mem_stableOpen
  graded := A.graded

/-- The boundary `π` of a link frame is not zero: it is invertible, so its stalk at the generic point is generated by a non-zero-divisor. -/
theorem boundary_ne_bot : A.boundary ≠ ⊥ := by
  intro h
  obtain ⟨a, ha, h'⟩ := A.boundary_invertible (genericPoint A.X)
  rw [h, stalkIdeal_bot, eq_comm, Ideal.span_singleton_eq_bot] at h'
  exact zero_notMem_nonZeroDivisors (h' ▸ ha)

/-- The graded pair `(X, π)` of a link frame `A = (X, π, c)`. -/
def toGradedPair : GradedPair k where
  toTVariety := A.toTVariety
  boundary := A.boundary
  boundary_ne_bot := A.boundary_ne_bot
  boundary_invariant := A.boundary_graded
  regular_off_boundary := A.regular_off_boundary

/-- The effective dimension of the graded pair of a link frame is `n(A)`. -/
theorem n_toGradedPair : A.toGradedPair.n = A.n :=
  rfl

/-- The torus rank of the graded pair of a link frame is `j(A)`. -/
theorem j_toGradedPair : A.toGradedPair.j = A.j :=
  rfl

/-- An ideal sheaf on `X` is stable under the torus of the graded pair of a link frame if and only if it is stable under the torus of the frame. -/
theorem isInvariant_toGradedPair_iff (J : A.X.IdealSheafData) :
    A.toGradedPair.toTVariety.IsInvariant J ↔ A.IsInvariant J :=
  Iff.rfl

end LinkFrame

end Singularity
