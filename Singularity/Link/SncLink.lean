/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.FieldTheory.Perfect
import Singularity.Link.Compact
import Singularity.Link.DualComplex
import Singularity.Link.Skeleton

/-!
# Links of snc pairs

This file states Theorem 7.5.3 and Theorem 7.5.5 of Volume 10 for an snc pair `(X, π)` with `X` separated and of finite type over a field `k`.

Theorem 7.5.3 says that each cell `Φ_S : Δ_S → L(X, π)` is a homeomorphism onto a closed subset, that the images of the open cells partition the skeleton, which is closed and homeomorphic to the dual complex of the boundary, that the retraction `r` of Definition 7.5.2 exists, is continuous and is the identity on the skeleton, that `|f|_w ≤ |f|_{r(w)}` on the local ring at the centre of `w`, with equality on the components of the boundary, and that the fibre of `r` over a point with rationally independent weights at a closed stratum is a single point.

The book derives the existence of the points `Φ_S(α)` from Theorem 7.2.3. Its parts (1) and (2) are proved for a regular local ring in `Singularity/Link/MonomialValuation.lean` (`monomialAbsoluteValue`), so `|·|_α` is a real valuation of `𝒪_{X,η_S}`. It gives a point of the link when `π` is generated at `η_S` by `∏ z_i^{m_i}` (`LinkPoint.exists_isMonomialAt` in `Singularity/Link/MonomialPoint.lean`). Local equations at the generic point of every stratum satisfy this, so each point `Φ_S(α)` exists (`LinkPoint.exists_isMonomialAt_of_isStratumPoint_of_hom` in `Singularity/Link/StratumPoint.lean`), and `Φ_S` is a closed embedding (`LinkPoint.exists_isClosedEmbedding_stratumSimplex` in `Singularity/Link/StratumCell.lean`), and the open cells are disjoint (`LinkPoint.eq_of_isMonomialAt_of_isStratumPoint` in `Singularity/Link/SkeletonDisjoint.lean`). The theorem is proved in `Singularity/Link/SncLinkProof.lean` (`Singularity.sncLinkTheorem`). The statement asserts the points: the cell map `Φ_S` and the retraction `r` are part of the conclusion, characterized by `BethPoint.IsMonomialAt` and `LinkPoint.IsRetraction`. The last claim of Theorem 7.5.3(1) is that the skeleton is homeomorphic to the dual complex of `D` (`Singularity.DualComplex`, defined in `Singularity/Link/DualComplex.lean`), by a homeomorphism that sends the point `α` of `Δ_S` to `Φ_S(α)`. It follows from the other claims of (1) as in the book (`LinkPoint.exists_homeomorph_dualComplex` in `Singularity/Link/DualComplexSkeleton.lean`).

Theorem 7.5.5 is the theorem of Thuillier that the skeleton is a strong deformation retract of the link. It is cited in the book and not used in any proof.

## Main definitions

* `Singularity.SncLinkTheorem`: Theorem 7.5.3.
* `Singularity.SncLinkDeformationRetract`: Theorem 7.5.5.
-/

open AlgebraicGeometry CategoryTheory Topology

universe u

namespace Singularity

/-- Theorem 7.5.3 (links of snc pairs). Let `(X, π)` be an snc pair with `X` separated and of finite type over a field `k`.

1. For a stratum with generic point `η` and local equations `z`, there is a map `Φ_S : Δ_S → L(X, π)` with `Φ_S(α)` the monomial point with weights `α`, and it is a closed embedding. Each point of the skeleton is `Φ_S(α)` with all coordinates of `α` positive for exactly one stratum. The skeleton is closed, and there is a homeomorphism from the dual complex of the boundary onto the skeleton that sends the point `α` of the simplex `Δ_S` to `Φ_S(α)`.
2. There is a map `r` with `r(w)` the retraction of `w` (Definition 7.5.2); it is continuous and `r(u) = u` on the skeleton.
3. The centre of `r(w)` is a generization of the centre of `w`, and `|f|_w ≤ |f|_{r(w)}` for `f` in the local ring at the centre of `w`. Hence `|J|_w ≤ |J|_{r(w)}` for every ideal sheaf `J`, with equality for the ideals of the components of the boundary.
4. If `x` is a closed point that is a stratum and `α ∈ Δ_S` has coordinates linearly independent over `ℚ`, then the fibre of `r` over `Φ_S(α)` is the single point `Φ_S(α)`. -/
def SncLinkTheorem : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [QuasiCompact f] [IsSeparated f] (π : X.IdealSheafData), IsSncPair π →
    (∀ (η : X) (T : Finset (Set X)) (z : T → X.presheaf.stalk η), IsStratumPoint π η →
      IsLocalEquations π η T z → ∃ Φ : stratumSimplex π η T → LinkPoint X π,
        (∀ α, (Φ α).IsMonomialAt η z α.1) ∧ IsClosedEmbedding Φ) ∧
    (∀ u ∈ skeleton π, ∃! η, IsStratumPoint π η ∧ ∃ (T : Finset (Set X))
      (z : T → X.presheaf.stalk η), IsLocalEquations π η T z ∧
        ∃ α ∈ stratumSimplex π η T, (∀ i, 0 < α i) ∧ u.IsMonomialAt η z α) ∧
    IsClosed (skeleton π) ∧
    (∃ Ψ : DualComplex π ≃ₜ skeleton π, ∀ (η : X) (hη : IsStratumPoint π η)
      (α : dualCell π η) (T : Finset (Set X)) (z : T → X.presheaf.stalk η),
        IsLocalEquations π η T z →
          (Ψ (DualComplex.mk π η hη α) : LinkPoint X π).IsMonomialAt η z
            fun i => (α : Set X → ℝ) i.1) ∧
    ∃ r : LinkPoint X π → LinkPoint X π, (∀ w : LinkPoint X π, w.IsRetraction (r w)) ∧
      Continuous r ∧
      (∀ u ∈ skeleton π, r u = u) ∧
      (∀ w, ∃ h : (r w).centre ⤳ w.centre, ∀ a,
        w.seminorm a ≤ (r w).seminorm ((X.presheaf.stalkSpecializes h).hom a)) ∧
      (∀ w J, w.idealNorm J ≤ (r w).idealNorm J) ∧
      (∀ w, ∀ Z ∈ boundaryComponents π, (r w).componentWeight Z = w.componentWeight Z) ∧
      ∀ (x : X) (T : Finset (Set X)) (z : T → X.presheaf.stalk x), IsStratumPoint π x →
        IsClosed {x} → IsLocalEquations π x T z → ∀ α ∈ stratumSimplex π x T,
          LinearIndependent ℚ α → ∀ u w : LinkPoint X π, u.IsMonomialAt x z α →
            (r w = u ↔ w = u)

/-- Theorem 7.5.5 (Thuillier, [Thu07]). Let `k` be a perfect field and `(X, π)` an snc pair with `X` separated and of finite type over `k`. There is a continuous map `H : [0, 1] × L(X, π) → L(X, π)` with `H(0, w) = w`, `H(1, w)` the retraction of `w` (Definition 7.5.2), and `H(t, u) = u` for every `t` and every `u` in the skeleton. So the skeleton is a strong deformation retract of the link.

This is a cited result. The book cites [Thu07] for it, gives no proof, and does not use it in any proof. So the package states it and does not prove it. -/
def SncLinkDeformationRetract : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] (π : X.IdealSheafData), IsSncPair π →
    ∃ H : unitInterval × LinkPoint X π → LinkPoint X π, Continuous H ∧ (∀ w, H (0, w) = w) ∧
      (∀ w : LinkPoint X π, w.IsRetraction (H (1, w))) ∧ ∀ t, ∀ u ∈ skeleton π, H (t, u) = u

end Singularity
