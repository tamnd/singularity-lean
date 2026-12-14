/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.GaussLink
import Singularity.Control.TaylorValueTransfer

/-!
# Control passes to a good product

This file proves item (M) of the plan for P2 on issue #1432 (comment 7607033464), for a scheme of finite type over an F-finite field of characteristic `p`. Let `I` and `K` be admissible ideal sheaves and `w` a point of the link. If `I K` is good at `w` and `I ▷_w J`, then `I K ▷_w J`.

The proof has two steps.

* `I K ▷_w I`. `I K` is good at `w`, so `I K ▷_w I K` (Proposition 9.2.5(5), `controlsAt_self_of_isGoodAt`). By Proposition 9.2.5(1) (`GaussPointOnLink.controlsAt_mul_iff`) this splits into `I K ▷_w I` and `I K ▷_w K`. In the language of the book: on the normalized blowup along `I K` the factor `I` becomes invertible, its generator at the centre is a boundary section (Lemma 9.1.8), and its Taylor coefficient ideal is itself.
* Transitivity of control (Proposition 9.3.7, `controlsAt_trans_of_finiteType`) applied to `I K ▷_w I` and `I ▷_w J`.

Goodness of `I` is not needed, only goodness of the product. The cube frame form is `LinkFrame.CubeFrame.controlsAt_mul_of_isGoodAt` in `Singularity.Frames.CubeProductControl`.

## Main results

* `controlsAt_mul_left_of_isGoodAt`: `I K ▷_w I` when `I K` is good at `w`.
* `controlsAt_mul_of_isGoodAt`: if `I K` is good at `w` and `I ▷_w J`, then `I K ▷_w J`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

variable {X : Scheme.{u}} {p : ℕ}

/-- A good product controls its factor: if `I` and `K` are admissible and `I K` is good at `w`, then `I K ▷_w I`. `I K ▷_w I K` by Proposition 9.2.5(5) (`controlsAt_self_of_isGoodAt`), and Proposition 9.2.5(1) (`GaussPointOnLink.controlsAt_mul_iff`) splits it. -/
theorem controlsAt_mul_left_of_isGoodAt [Fact p.Prime] [IsLocallyNoetherian X] {π : X.IdealSheafData}
    (G : GaussPointOnLink p π) (hp : ∀ x : X, (p : X.presheaf.stalk x) = 0)
    {I K : X.IdealSheafData} (hI : IsAdmissible π I) (hK : IsAdmissible π K)
    {w : LinkPoint X π} (hw : IsGoodAt p π (I * K) w.toBethPoint) :
    ControlsAt p π (I * K) I w.toBethPoint := by
  have hIK : IsAdmissible π (I * K) :=
    (idealSheaf_support_mul_subset I K).trans (Set.union_subset hI hK)
  exact ((G.controlsAt_mul_iff hIK hI hK).1 (controlsAt_self_of_isGoodAt hp hIK hw)).1

/-- Item (M) of the plan for P2 (issue #1432): control passes to a good product. Let `X` be an integral normal Noetherian scheme of finite type over an F-finite field `k` of characteristic `p`, `π` an ideal sheaf with nowhere dense support, and `I`, `K` admissible. If `I K` is good at `w` and `I ▷_w J`, then `I K ▷_w J`. By `controlsAt_mul_left_of_isGoodAt`, `I K ▷_w I`, and transitivity of control (Proposition 9.3.7, `controlsAt_trans_of_finiteType`) gives the claim. -/
theorem controlsAt_mul_of_isGoodAt [Fact p.Prime] [IsIntegral X] [IsNoetherian X]
    (hnormal : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    {π : X.IdealSheafData} (hπ : IsNowhereDense (π.support : Set X)) (k : Type u) [Field k]
    [CharP k p] (hk : IsFFiniteField k p) (h : X ⟶ Spec (.of k)) [LocallyOfFiniteType h]
    [QuasiCompact h] (G : GaussPointOnLink p π) {I K J : X.IdealSheafData}
    (hI : IsAdmissible π I) (hK : IsAdmissible π K) {w : LinkPoint X π}
    (hw : IsGoodAt p π (I * K) w.toBethPoint) (hIJ : ControlsAt p π I J w.toBethPoint) :
    ControlsAt p π (I * K) J w.toBethPoint :=
  controlsAt_trans_of_finiteType hnormal hπ k hk h
    ((idealSheaf_support_mul_subset I K).trans (Set.union_subset hI hK)) hI
    (controlsAt_mul_left_of_isGoodAt G (natCast_eq_zero_stalk k h) hI hK hw) hIJ

end Singularity
