/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CriticalRadius
import Singularity.Frames.OrbitRankMono

/-!
# Appending several flows to the chain of a frame

Let `A` be a link frame of Volume 10 of the handbook and `θ_1, ..., θ_r` Hasse-Schmidt maps of `K` with radii `ρ_1, ..., ρ_r > 0`, each with a character (C1) and with (C3) for the boundary at every point of the link. Appending them to the chain of `A` gives a frame `A.appendFlows θ ρ` with the same variety, boundary and grading (Definition 11.1.2). This generalizes `LinkFrame.snocFlow`, which appends one flow. In step 3 of Question 11.4.6 the ball family is appended to the chain of the tube frame in this way (item PC.9c of the plan for Statement P, issue #1432).

The codimension of the new frame at `z` is the codimension of Definition 11.1.10 computed with the longer chain, `codimWith A (Fin.append A.flow θ) z`. So it is at most the codimension of `A`, and at most the codimension of `A` minus one at a point where the new flows raise the orbit rank, as clause (R3) asks.

## Main definitions

* `LinkFrame.appendFlows`: the frame `A` with the flows `θ` of radii `ρ` appended to its chain.

## Main results

* `LinkFrame.codim_appendFlows`: its codimension is `codimWith A (Fin.append A.flow θ)`.
* `LinkFrame.codimWith_append_le_codim_sub_one`: if the flows `θ` raise the orbit rank at `z`, the codimension at `z` drops by one.
* `LinkFrame.codim_appendFlows_le`, `LinkFrame.codim_appendFlows_le_codim_sub_one`: the same for the codimension of `A.appendFlows θ ρ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry PowerSeries

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k) {r : ℕ}
  (θ : Fin r → (A.X.functionField →+* PowerSeries A.X.functionField)) (ρ : Fin r → ℝ)
  (hρ : ∀ i, 0 < ρ i) (hθ : ∀ i g, constantCoeff (θ i g) = g)
  (hC1 : ∀ i, ∃ χ : Fin A.rank → ℤ, ∀ ℓ g (m : ℕ), g ∈ A.weight ℓ →
    coeff m (θ i g) ∈ A.weight (ℓ + (m : ℤ) • χ))
  (hC3 : ∀ i z, FlowBounded (θ i) (ρ i) A.boundary z)

/-- The frame `A` with the flows `θ` of radii `ρ` appended to its chain, when each `θ i` is a Hasse-Schmidt map (constant term the identity), has a character (C1) and satisfies (C3) for `ρ i` at every point of the link. -/
noncomputable def appendFlows : LinkFrame.{u} k :=
  { A with
    chainLength := A.chainLength + r
    flow := Fin.append A.flow θ
    radius := Fin.append A.radius ρ
    flowDomain := Fin.append A.flowDomain fun _ => Set.univ
    isOpen_flowDomain := Fin.addCases (fun i => by simpa using A.isOpen_flowDomain i)
      fun _ => by simp
    radius_pos := Fin.addCases (fun i => by simpa using A.radius_pos i)
      fun i => by simpa using hρ i
    constantCoeff_flow := Fin.addCases (fun i g => by simpa using A.constantCoeff_flow i g)
      fun i g => by simpa using hθ i g
    flow_weight := Fin.addCases (fun i => by simpa using A.flow_weight i)
      fun i => by simpa using hC1 i
    flow_boundary := OnDomain.of_mem <| Fin.addCases (fun i w hw => by
        simpa using A.flow_boundary.apply (i := i) (w := w)
          ((inDom_preimage (f := id) (D := A.flowDomain) (Fin.append_left _ _ i)).1 hw))
      fun i z _ g hg m hm => by simpa using hC3 i z g hg m hm }

@[simp]
theorem appendFlows_flow :
    (A.appendFlows θ ρ hρ hθ hC1 hC3).flow = Fin.append A.flow θ :=
  rfl

@[simp]
theorem appendFlows_radius :
    (A.appendFlows θ ρ hρ hθ hC1 hC3).radius = Fin.append A.radius ρ :=
  rfl

/-- The codimension of `A` with the flows `θ` appended is the codimension of `A` for the longer chain. -/
theorem codim_appendFlows (z : A.X) :
    (A.appendFlows θ ρ hρ hθ hC1 hC3).codim z = A.codimWith (Fin.append A.flow θ) z :=
  rfl

variable {A} in
/-- If the flows `θ` raise the orbit rank at `z`, as clause (R3) asks, then the codimension at `z` for the chain extended by `θ` is at most the codimension of `A` at `z` minus one. -/
theorem codimWith_append_le_codim_sub_one {z : A.X}
    (h : A.orbitRank A.flow z < A.orbitRank (Fin.append A.flow θ) z) :
    A.codimWith (Fin.append A.flow θ) z ≤ A.codim z - 1 := by
  unfold codimWith codim
  omega

/-- Appending flows does not raise the codimension. -/
theorem codim_appendFlows_le (z : A.X) :
    (A.appendFlows θ ρ hρ hθ hC1 hC3).codim z ≤ A.codim z :=
  A.codimWith_append_le_codim θ z

/-- If the appended flows raise the orbit rank at `z`, the codimension at `z` drops by one. -/
theorem codim_appendFlows_le_codim_sub_one {z : A.X}
    (h : A.orbitRank A.flow z < A.orbitRank (Fin.append A.flow θ) z) :
    (A.appendFlows θ ρ hρ hθ hC1 hC3).codim z ≤ A.codim z - 1 :=
  codimWith_append_le_codim_sub_one θ h

end LinkFrame

end Singularity
