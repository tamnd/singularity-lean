/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Patching
import Singularity.Statements.PropertyR

/-!
# The patching system of a link frame

This file states what Lean knows of the patching system `G(A)` of a link frame `A` (Definition 11.3.1): its base level `L_∅`, the log functions and models on it, and the reading of (R2) as P4. It also states P4 and P8 at one point of `L_∅`.

## Main definitions

* `Patching.PatchingSystem.LocalBoxAt G w`: P4 of Definition 10.1.9 at the point `w` of `L_∅`.
* `Patching.PatchingSystem.ChartsNearFibreAt G w`: P8 of Definition 10.1.9 at the point `w` of `L_∅`.
* `LinkFrame.FrameSystem p A`: a patching system that is the patching system of `A` on `L_∅`.

## The choices

Definition 11.3.1 builds `G(A)` from the cube frames `A_S`: `L_S` is the link set of `A_S`, the log functions on `L_S` are the functions `q log |J|` with `q > 0` rational and `J` a stable ideal of `A_S`, the models are the stable ideals of `A_S`, `λ_I = log |I|`, `Vis_I(q log |J|)` is the set of points `w` with `I ▷_w J`, and the radius relation is the stable chart relation. Lean does not build `G(A)` yet. The cube frames enter it through the boundary of `A_S`, and the book now takes `π ∏_{v ∈ S} t_v` with control at the rescaled point, while `LinkFrame.CubeFrame` takes the pullback of `π`.

So `FrameSystem p A` is any patching system that agrees with Definition 11.3.1 on `L_∅`, where `A_∅ = A`. It records a homeomorphism of `L_∅` with the link `L(A)`, a stable ideal for each model of `M_∅` with every stable ideal reached, the log functions `q log |J|`, the log function `log |I|` of a model and the visible sets `I ▷ J`. On the levels `L_S` with `S` not empty it records one thing: P4 at a point is (R2) at that point read through Definition 11.3.1 (Proposition 11.4.1). The book says that the good locus of `Ξ` is `Val(Ξ)`, that `W ▷_z J` is `z ∈ Vis_W(λ)`, and that the radius relation is the stable chart relation; the field `localBoxAt` states the outcome of this reading.
-/

open Topology

universe u v

namespace Singularity

namespace Patching

namespace PatchingSystem

variable (G : PatchingSystem.{u, v})

/-- P4 (local box condition) of Definition 10.1.9 at the point `w` of `L_∅`. The hypothesis `localBox` of `Hypotheses` is this condition at every point. -/
def LocalBoxAt (w : G.L ∅) : Prop :=
  ∀ (i : ℕ) (Ξ : G.M (cubeVars i)) (f : G.L ∅ → ℝ), f ∈ G.Φ ∅ →
    ∀ (Q : Set (Fin i → ℝ)) (B : Box), IsCompact Q → Q.Nonempty →
    (∀ r ∈ Q, ∀ l, -1 < r l ∧ r l < 0) →
    (∀ z : G.L (cubeVars i), G.base z ∈ G.levelFibre w → G.cubeCoords i z ∈ Q →
      z ∈ interior (G.Val Ξ)) →
    ∃ (U : Finset Var) (c : Var → ℝ) (W : G.M (cubeVars i ∪ U)),
      (∀ u ∈ U, u.IsAux) ∧ (∀ u ∈ U, -u.bound < c u ∧ c u < 0) ∧
      ∀ z : G.L (cubeVars i ∪ U), G.base z ∈ G.levelFibre w →
        (∀ u ∈ U, G.coord _ u z = c u) →
        (∀ l < i, G.coord _ (Var.cube l) z ∈ Set.Icc (B.lo l) (B.hi l)) →
        z ∈ G.Vis W (fun z => f (G.base z)) ∧
          (G.cubeCoords i z ∈ Q → G.radius (G.res Finset.subset_union_left Ξ) W z)

/-- P8 (charts near level fibres) of Definition 10.1.9 at the point `w` of `L_∅`: for every log function `f` on `L_∅` some model sees `f` on a neighbourhood of the level fibre of `w`. -/
def ChartsNearFibreAt (w : G.L ∅) : Prop :=
  ∀ f ∈ G.Φ ∅, ∃ s : G.M ∅, G.levelFibre w ⊆ interior (G.Vis s f)

end PatchingSystem

end Patching

namespace LinkFrame

variable {k : Type u} [Field k]

/-- A patching system that is the patching system of the link frame `A` on `L_∅` (Definition 11.3.1), for the characteristic `p` of control.

* `link`: `L_∅` is the link `L(A)`.
* `ideal`: each model of `M_∅` is a stable ideal of `A`, and every stable ideal is a model.
* `mem_Φ_iff`: the log functions on `L_∅` are the functions `q log |J|` with `q > 0` rational and `J` stable.
* `logFn_eq`: the log function of a model `I` is `log |I|`.
* `vis_eq`: a model `I` sees `log |J|` at `w` if and only if `I ▷_w J`.
* `localBoxAt`: (R2) at a point of the link gives P4 at that point. -/
structure FrameSystem (p : ℕ) (A : LinkFrame.{u} k) where
  /-- The patching system. -/
  sys : Patching.PatchingSystem.{u, u}
  /-- The identification of `L_∅` with the link of `A`. -/
  link : sys.L ∅ ≃ₜ A.Link
  /-- The stable ideal of a model of `M_∅`. -/
  ideal : sys.M ∅ → A.X.IdealSheafData
  isStable_ideal : ∀ s, A.IsStable (ideal s)
  exists_ideal : ∀ I, A.IsStable I → ∃ s, ideal s = I
  mem_Φ_iff : ∀ f : sys.L ∅ → ℝ, f ∈ sys.Φ ∅ ↔ ∃ (q : ℚ) (J : A.X.IdealSheafData), 0 < q ∧
    A.IsStable J ∧ f = fun z => (q : ℝ) * Real.log ((link z).idealNorm J)
  logFn_eq : ∀ s z, sys.logFn s z = Real.log ((link z).idealNorm (ideal s))
  vis_eq : ∀ s J, A.IsStable J → sys.Vis s (fun z => Real.log ((link z).idealNorm J)) =
    {z | ControlsAt p A.boundary (ideal s) J (link z).toBethPoint}
  localBoxAt : ∀ w : A.Link, A.ChartsOverBoxesAt p w → sys.LocalBoxAt (link.symm w)

end LinkFrame

end Singularity
