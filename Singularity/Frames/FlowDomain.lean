/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.StableIdeals

/-!
# Flow domains of a link frame

Each flow `θ_i` of a link frame carries an open domain `LinkFrame.flowDomain i`, which is all of `X`
unless a construction says otherwise. This file proves the basic facts about the flow seen at a point
(`LinkFrame.flowAt`) and the frames whose flows are all defined on all of `X`
(`LinkFrame.HasGlobalChain`), both defined in `Singularity.Statements.Frame`.

## Main results

* `LinkFrame.flowAt_of_mem`, `LinkFrame.flowAt_of_not_mem`: the two values of `flowAt`.
* `LinkFrame.HasGlobalChain.flowAt_eq`: for a frame with a global chain, `flowAt z` is the chain.
* `LinkFrame.hasGlobalChain_of_chainLength_eq_zero`: a frame with the empty chain has a global
  chain.
* `LinkFrame.flow_boundary_of_mem`, `LinkFrame.IsStable.normLE_coeff_of_mem`: condition (C3) and the
  bound of a stable ideal at a point of the link whose centre lies in the domain of the flow.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry PowerSeries

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- At a point of the domain of `θ_i`, the flow seen at the point is `θ_i`. -/
theorem flowAt_of_mem {z : A.X} {i : Fin A.chainLength} (h : z ∈ A.flowDomain i) :
    A.flowAt z i = A.flow i := by
  rw [flowAt, if_pos h]

/-- Off the domain of `θ_i`, the flow seen at the point is the constant embedding. -/
theorem flowAt_of_not_mem {z : A.X} {i : Fin A.chainLength} (h : z ∉ A.flowDomain i) :
    A.flowAt z i = PowerSeries.C := by
  rw [flowAt, if_neg h]

/-- For a frame with a global chain, every point lies in the domain of every flow. -/
theorem HasGlobalChain.mem_flowDomain (hA : A.HasGlobalChain) (i : Fin A.chainLength) (z : A.X) :
    z ∈ A.flowDomain i := by
  rw [hA i]
  exact Set.mem_univ z

/-- For a frame with a global chain, the flows seen at any point are the flows of the chain. -/
theorem HasGlobalChain.flowAt_eq (hA : A.HasGlobalChain) (z : A.X) : A.flowAt z = A.flow :=
  funext fun i => flowAt_of_mem (hA.mem_flowDomain i z)

/-- A frame with the empty chain has a global chain. -/
theorem hasGlobalChain_of_chainLength_eq_zero (h : A.chainLength = 0) : A.HasGlobalChain :=
  fun i => (Fin.cast h i).elim0

/-- Condition (C3) of the frame at a point of the link whose centre lies in the domain of `θ_i`:
`|θ_{i,m}(g)|_w Λ_i^m ≤ |π|_w` for every germ `g` of `π` at the centre of `w` and every `m ≥ 1`. -/
theorem flow_boundary_of_mem (i : Fin A.chainLength) (w : A.Link)
    (_hw : w.centre ∈ A.flowDomain i) {g : A.X.presheaf.stalk w.centre}
    (hg : g ∈ stalkIdeal A.boundary w.centre) (m : ℕ) (hm : 0 < m) :
    w.NormLE (coeff m (A.flow i (algebraMap _ _ g))) (w.idealNorm A.boundary / A.radius i ^ m) :=
  A.flow_boundary i w g hg m hm

/-- The bound of a stable ideal `J` at a point `w` of the link whose centre lies in the domain of
`θ_i`: `|θ_{i,m}(f)|_w Λ_i^m ≤ |J|_w` for every germ `f` of `J` at the centre of `w` and every
`m ≥ 0`. -/
theorem IsStable.normLE_coeff_of_mem {J : A.X.IdealSheafData} (hJ : A.IsStable J)
    (i : Fin A.chainLength) (w : A.Link) (_hw : w.centre ∈ A.flowDomain i)
    {f : A.X.presheaf.stalk w.centre} (hf : f ∈ stalkIdeal J w.centre) (m : ℕ) :
    w.NormLE (coeff m (A.flow i (algebraMap _ _ f))) (w.idealNorm J / A.radius i ^ m) :=
  hJ.normLE_coeff i w hf m

end LinkFrame

end Singularity
