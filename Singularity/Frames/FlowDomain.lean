/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Frame

/-!
# Flow domains of a link frame

Each flow `θ_i` of a link frame carries an open domain `LinkFrame.flowDomain i`, which is all of `X`
unless a construction says otherwise. This file proves the basic facts about the flow seen at a point
(`LinkFrame.flowAt`) and the frames whose flows are all defined on all of `X`
(`LinkFrame.HasGlobalChain`), and the interface of the domain switches `InDom`, `OnDomain` and
`LinkFrame.chainAt`, all defined in `Singularity.Statements.Frame`. The kernel lemmas
`inDom_of_mem`, `inDom_of_eq_univ`, `inDom_preimage`, `inDom_snoc_castSucc`, `inDom_snoc_last`, `isOpen_setOf_inDom`, `onDomain_iff`,
`LinkFrame.chainAt_apply_of_inDom` and `LinkFrame.chainAt_apply_of_not_inDom` are the only proofs
that look inside a switch.

## Main results

* `OnDomain.apply`, `OnDomain.of_mem` and the other `OnDomain` lemmas: conditions where the flow
  is read.
* `LinkFrame.IsStable.bound`: the bound of a stable ideal where the flow is read.
* `LinkFrame.constantCoeff_chainAt`: the chain read at a point fixes constant terms.
* `LinkFrame.flowAt_of_mem`, `LinkFrame.flowAt_of_not_mem`: the two values of `flowAt`.
* `LinkFrame.HasGlobalChain.flowAt_eq`: for a frame with a global chain, `flowAt z` is the chain.
* `LinkFrame.hasGlobalChain_of_chainLength_eq_zero`: a frame with the empty chain has a global
  chain.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry PowerSeries

universe u

namespace Singularity

section Kernel

variable {X : Type*} {n : ℕ} {D : Fin n → Set X} {i : Fin n} {z : X}

/-- A flow is read on its domain. -/
theorem inDom_of_mem (_h : z ∈ D i) : InDom D i z := trivial

/-- A flow with domain everything is read everywhere. -/
theorem inDom_of_eq_univ (_h : D i = Set.univ) : InDom D i z := trivial

/-- A flow with domain `f⁻¹(D i)` is read at `y` if and only if the flow `i` is read at `f y`. -/
theorem inDom_preimage {Y : Type*} {n' : ℕ} {D' : Fin n' → Set Y} {i' : Fin n'} {f : Y → X}
    (_h : D' i' = f ⁻¹' D i) {y : Y} : InDom D' i' y ↔ InDom D i (f y) := Iff.rfl

/-- The first `n` flows of a chain extended by one flow with domain `X` are read where the old flows are. -/
theorem inDom_snoc_castSucc :
    InDom (Fin.snoc (α := fun _ => Set X) D Set.univ) i.castSucc z ↔ InDom D i z :=
  Iff.rfl

/-- The flow added with domain `X` is read everywhere. -/
theorem inDom_snoc_last : InDom (Fin.snoc (α := fun _ => Set X) D Set.univ) (Fin.last n) z :=
  trivial

/-- A flow with an open domain is read on an open set. -/
theorem isOpen_setOf_inDom [TopologicalSpace X] (_hD : IsOpen (D i)) :
    IsOpen {z | InDom D i z} := isOpen_univ

end Kernel

section KernelLink

variable {X : Scheme.{u}} {π : X.IdealSheafData} {n : ℕ} {D : Fin n → Set X}
  {P : Fin n → LinkPoint X π → Prop}

/-- A condition holds on the domain iff it holds at every `w` at whose centre the flow is read. -/
theorem onDomain_iff : OnDomain D P ↔ ∀ i w, InDom D i w.centre → P i w :=
  ⟨fun h i w _ => h i w, fun h i w => h i w trivial⟩

end KernelLink

namespace OnDomain

variable {X : Scheme.{u}} {π : X.IdealSheafData} {n : ℕ} {D : Fin n → Set X}
  {P P' Q : Fin n → LinkPoint X π → Prop}

/-- A condition on the domain holds at a point at whose centre the flow is read. -/
theorem apply (h : OnDomain D P) {i : Fin n} {w : LinkPoint X π} (hw : InDom D i w.centre) :
    P i w := onDomain_iff.1 h i w hw

/-- A condition that holds wherever the flow is read holds on the domain. -/
theorem of_mem (h : ∀ i w, InDom D i w.centre → P i w) : OnDomain D P := onDomain_iff.2 h

/-- A condition that holds everywhere holds on the domain. -/
theorem of_forall (h : ∀ i w, P i w) : OnDomain D P := of_mem fun i w _ => h i w

/-- A condition on the domain implies, where the flow is read, a weaker one. -/
theorem mono_mem (h : OnDomain D P) (hQ : ∀ i w, InDom D i w.centre → P i w → Q i w) :
    OnDomain D Q := of_mem fun i w hw => hQ i w hw (h.apply hw)

/-- Two conditions on the domain imply, where the flow is read, a third one. -/
theorem mono₂_mem (h : OnDomain D P) (h' : OnDomain D P')
    (hQ : ∀ i w, InDom D i w.centre → P i w → P' i w → Q i w) : OnDomain D Q :=
  of_mem fun i w hw => hQ i w hw (h.apply hw) (h'.apply hw)

/-- A condition on the domain pulls back along maps of links and indices that respect reading. -/
theorem comap {X' : Scheme.{u}} {π' : X'.IdealSheafData} {n' : ℕ} {D' : Fin n' → Set X'}
    {Q : Fin n' → LinkPoint X' π' → Prop} (φ : LinkPoint X' π' → LinkPoint X π)
    (σ : Fin n' → Fin n) (hD : ∀ i w, InDom D' i w.centre → InDom D (σ i) (φ w).centre)
    (h : OnDomain D P) (hQ : ∀ i w, InDom D' i w.centre → P (σ i) (φ w) → Q i w) :
    OnDomain D' Q := of_mem fun i w hw => hQ i w hw (h.apply (hD i w hw))

end OnDomain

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

/-- The flow `θ_i` is read at `z` exactly when `z` lies in `Dom i`. -/
theorem mem_dom_iff {i : Fin A.chainLength} {z : A.X} : z ∈ A.Dom i ↔ InDom A.flowDomain i z :=
  Iff.rfl

variable (A) in
/-- The points at which a flow is read form an open set. -/
theorem isOpen_dom (i : Fin A.chainLength) : IsOpen (A.Dom i) :=
  isOpen_setOf_inDom (A.isOpen_flowDomain i)

/-- A flow read at a point is read at every generization of it. -/
theorem mem_dom_of_specializes {i : Fin A.chainLength} {x y : A.X} (h : x ⤳ y)
    (hy : y ∈ A.Dom i) : x ∈ A.Dom i :=
  h.mem_open (A.isOpen_dom i) hy

/-- Where `θ_i` is read, the `i`-th flow of `chainAt z` is `θ_i`. -/
theorem chainAt_apply_of_inDom {i : Fin A.chainLength} {z : A.X} (_h : InDom A.flowDomain i z) :
    A.chainAt z i = A.flow i := rfl

/-- Where `θ_i` is not read, the `i`-th flow of `chainAt z` is the constant embedding. -/
theorem chainAt_apply_of_not_inDom {i : Fin A.chainLength} {z : A.X}
    (h : ¬InDom A.flowDomain i z) : A.chainAt z i = PowerSeries.C := (h trivial).elim

/-- The flows of the chain read at a point fix constant terms. -/
theorem constantCoeff_chainAt (z : A.X) (i : Fin A.chainLength) (g : A.X.functionField) :
    constantCoeff (A.chainAt z i g) = g := by
  by_cases h : InDom A.flowDomain i z
  · rw [chainAt_apply_of_inDom h, A.constantCoeff_flow]
  · rw [chainAt_apply_of_not_inDom h, constantCoeff_C]

/-- The bound of a stable ideal `J` at a point of the link whose centre lies in `Dom i`, `m ≥ 1`. -/
theorem IsStable.bound {J : A.X.IdealSheafData} (hJ : A.IsStable J) {i : Fin A.chainLength}
    {w : A.Link} (hw : w.centre ∈ A.Dom i) {f : A.X.presheaf.stalk w.centre}
    (hf : f ∈ stalkIdeal J w.centre) {m : ℕ} (hm : 0 < m) :
    w.NormLE (coeff m (A.flow i (algebraMap _ _ f))) (w.idealNorm J / A.radius i ^ m) :=
  hJ.2.2.apply (mem_dom_iff.1 hw) f hf m hm

end LinkFrame

end Singularity
