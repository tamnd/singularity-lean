/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.PowerSeries.Basic
import Singularity.Statements.Control

/-!
# Graded pairs, link frames and stable ideals

This file states the frames of Chapter 11: graded pairs (Definition 11.1.1), link frames and their stable ideals (Definition 11.1.4), and level fibres (Definition 11.1.6).

## Main definitions

* `toFunctionField f`: the map from `k` to the function field of an integral scheme `X` over `k`.
* `LinkFrame k md`: a link frame `A = (X, π, c)` over `k` of mode `md` (`inert` if not given): a normal integral variety with an action of a split torus, an invertible invariant boundary ideal `π` outside of which `X` is regular, and a chain `c` of flows with radii.
* `LinkFrame.n A` and `LinkFrame.j A`: the effective dimension `n(A) = trdeg_k K^T` and the torus rank `j(A) = rk M_X`.
* `LinkFrame.IsInvariant A J`: the ideal sheaf `J` is stable under the torus.
* `LinkFrame.IsStable A J`: `J` is a stable ideal of `A`.
* `DomMode`: the domain mode of a frame. A frame of mode `inert`, the default, reads every flow at every point. A frame of mode `real` reads the flow `θ_i` only on its domain.
* `InDom D i z md` and `OnDomain D P md`: the flow `θ_i` is read at `z`, and a condition holds at every point of the link where it is read, in the mode `md`. `LinkFrame.Dom A i` and `LinkFrame.AllDom A`: the points where `θ_i` is read, and every flow is read everywhere.
* `LinkFrame.chainAt A z`: the chain as the frame reads it at `z`. `LinkFrame.flowAt A z` and `LinkFrame.HasGlobalChain A`: the flows seen through their domains, and every domain is all of `X`.
* `LinkFrame.levelFibre A w`: the level fibre `Fib(w)`.
* `LinkFrame.IsTrivial A`: `A` has the trivial torus and the trivial chain.

## The choices

The torus is `T = Spec k[Λ]` with `Λ = ℤ^r`. A `T`-variety is a normal variety `X` with an action of `T` such that `X` is covered by `T`-stable affine open sets, and on such an open set `Spec A` the action is a grading `A = ⨁ A_ℓ`. The structure does not record the action as a morphism `T × X ⟶ X`. It records the weight decomposition of the function field `K`: subgroups `K_ℓ` with `K_ℓ K_m ⊆ K_{ℓ+m}`, `K_ℓ⁻¹ ⊆ K_{-ℓ}`, `k ⊆ K_0` and independent sum; and for each point `x` an affine open set `U_x ∋ x` whose ring of sections, a subring of `K`, is the sum of its intersections with the `K_ℓ`. This is the same data. An action gives it: `K_ℓ` is the set of semi-invariant rational functions of weight `ℓ`. Conversely the gradings of the `U_x` give actions of `T` on the `U_x` over `k`; two of them agree on a dense open subset of `T × (U_x ∩ U_y)`, because they induce the same grading of `K`, so they agree on `T × (U_x ∩ U_y)` since `X` is separated, and they glue to an action of `T` on `X`. The `K_ℓ` are then the semi-invariant rational functions: a quotient `a / b` of homogeneous sections lies in `K_{ℓ+m} K_{-m} ⊆ K_ℓ`, and an element `q ∈ K_ℓ` with `q = a / b` has `q b_m = a_{ℓ+m}` for every weight `m`, by independence.

Part 1 of Lemma 11.1.2 (`K_ℓ K_m ⊆ K_{ℓ+m}`, `K_ℓ⁻¹ ⊆ K_{-ℓ}` and `k ⊆ K^T`) and the directness of the sum of the `K_ℓ` (part 2) are the fields `mul_mem_weight`, `inv_mem_weight`, `base_mem_weight` and `independent`. They are part of the definition, not lemmas, because the structure has no torus coaction `α^* : K → Frac(K[ℤ^r])`, from which the book derives them. Each frame that the library builds proves them: the trivial frame `LinkFrame.trivialFrame` (`Singularity.Frames.TrivialFrames`), where `r = 0` and `K_0 = K`, and the cube frame `LinkFrame.cubeLinkFrame` (`Singularity.Frames.CubeFrameExists`), through `LinkFrame.mul_mem_cubeWeight`, `LinkFrame.inv_mem_cubeWeight`, `LinkFrame.toFunctionField_mem_cubeWeight` and `LinkFrame.iSupIndep_cubeWeight` (`Singularity.Frames.CubeWeight`). The other parts of Lemma 11.1.2 are proved from these fields in `Singularity.Frames.GradedPair`.

An ideal sheaf `J` is invariant if its sections on each `U_x` form a graded ideal. The book also allows stable ideals on `T`-stable open subsets of normalized blowups of `X`. Global property (R) and the level fibre only use stable ideals on `X`, so this file states stable ideals on `X` only.

A chain is a list of ring maps `θ_i : K → K⟦T⟧` with radii `Λ_i > 0`. The book asks that `θ_i` has constant term the identity, is `T`-equivariant up to a character, maps `π` into `π K⟦T⟧`, and normalizes the later flows of the chain. The sources describe chains in words only, and the book calls its formulation a proposal (Section 11.1 and the doubtful points of Part III). The structure below states conditions (C1) and (C3) of Definition 11.1.4, from which (C2) follows, and makes these choices.

1. Equivariance up to a character `χ_i ∈ Λ` (C1) means that `T` acts on the variable `T` with weight `χ_i`: the coefficient `θ_{i,m}` maps `K_ℓ` into `K_{ℓ + m χ_i}`.
2. Boundedness (C2) is `|θ_{i,m}(g)|_w Λ_i^m ≤ 1` for every point `w` of the link, every `g` in the local ring at its centre and `m ≥ 1`. It says that the unit ideal is stable. It is not a field: it follows from (C3), because `π` is invertible and `|π|_w = e^(-1) > 0` on the link. If `a` generates `π` at the centre, then `a θ_m(g) = θ_m(a g) - ∑_{b ≥ 1} θ_b(a) θ_{m-b}(g)`, and induction on `m` gives the bound (`LinkFrame.flow_bounded` in `Frames/StableIdeals.lean`).
3. Compatibility with `π` (C3) is stated as stability of `π` itself: `|θ_{i,m}(g)|_w Λ_i^m ≤ |π|_w` for every point `w` of the link and every germ `g` of `π` at its centre. The literal condition `θ_i(π) ⊆ π K⟦T⟧` is empty at the generic point, where `π K = K`.
4. The condition that `θ_i` normalizes `θ_{i'}` for `i < i'` is not stated. The sources do not define it. So the frames of this file are more general than the frames of the book whenever the chain is not trivial. For the trivial chain, which is the case of Chapter 12, nothing changes.

Stability of `J` asks `|θ_{i,m}(f)|_w Λ_i^m ≤ |J|_w` for every point `w` of the link, every germ `f` of `J` at the centre and `m ≥ 1`. The coefficient `θ_{i,m}(f)` is a rational function, so the inequality is `BethPoint.NormLE`. At a point that is not valuative it asks in addition that the coefficient lies in the local ring of the generic point of the support of `w`.

The condition `π 𝒪 ⊆ √J` is stated on supports: the support of `J` is contained in the support of `π`.

The invariants `n(A) = trdeg_k K_0` and `j(A) = rk M_X`, where `M_X` is the subgroup of `Λ` generated by the weights `ℓ` with `K_ℓ ≠ 0`, are natural numbers: `K` is finitely generated over `k`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing PowerSeries Topology

universe u

namespace Singularity

section FunctionField

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The map from `k` to the function field of an integral scheme `X` over `k`: the composite of `k ≅ Γ(Spec k, ⊤)`, the pullback of global sections along `f`, and the germ at the generic point. -/
noncomputable def toFunctionField (f : X ⟶ Spec (.of k)) [IsIntegral X] : k →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom

/-- The map from the sections of `X` on `U` to the function field, through the stalk at a point `x ∈ U`. It does not depend on `x`. -/
noncomputable def sectionsToFunctionField [IsIntegral X] (U : X.Opens) (x : X) (hx : x ∈ U) :
    Γ(X, U) →+* X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).comp (X.presheaf.germ U x hx).hom

/-- The additive subgroup `S` of `K` is graded by the subgroups `K_ℓ`: it is the sum of its intersections with the `K_ℓ`. -/
def IsGradedBy {Λ K : Type*} [AddCommGroup K] (weight : Λ → AddSubgroup K) (S : AddSubgroup K) :
    Prop :=
  S = ⨆ ℓ, S ⊓ weight ℓ

end FunctionField

/-- The domain mode of a frame. In the mode `inert` the frame reads every flow at every point and
the domains play no role. In the mode `real` the frame reads the flow `θ_i` only on its domain. -/
inductive DomMode
  /-- Every flow is read at every point. -/
  | inert
  /-- The flow `θ_i` is read only on its domain. -/
  | real

/-- The flow `θ_i` of a chain with domains `D` is read at the point `z`, in the mode `md`. In the
mode `inert` every point is read. In the mode `real` the points of `D i` are read. -/
@[reducible] def InDom {X : Type*} {n : ℕ} (D : Fin n → Set X) (i : Fin n) (z : X)
    (md : DomMode := .inert) : Prop :=
  match md with
  | .inert => True
  | .real => z ∈ D i

/-- The condition `P i w` holds for every flow `θ_i` of a chain with domains `D` and every point `w`
of the link at which `θ_i` is read (`InDom`), in the mode `md`. -/
@[reducible] def OnDomain {X : Scheme.{u}} {π : X.IdealSheafData} {n : ℕ} (D : Fin n → Set X)
    (P : Fin n → LinkPoint X π → Prop) (md : DomMode := .inert) : Prop :=
  match md with
  | .inert => ∀ i w, P i w
  | .real => ∀ i w, InDom D i w.centre .real → P i w

/-- A link frame `A = (X, π, c)` over `k` of mode `md` (Definitions 11.1.1 and 11.1.4).

* `X` is a normal integral variety over `k` with an action of the split torus `T = Spec k[ℤ^r]`, given by the weight decomposition `K_ℓ` of the function field `K` and by a cover of `X` by affine open sets `U_x ∋ x` whose rings of sections are graded.
* The boundary `π` is an invertible ideal sheaf, stable under the torus, and `X` is regular outside its support.
* The chain `c` is a family of ring maps `θ_i : K → K⟦T⟧` with radii `Λ_i > 0`. Each `θ_i` has constant term the identity, maps `K_ℓ` into `K_{ℓ + m χ_i}` in degree `m` for a character `χ_i` (C1), and satisfies, for every point `w` of the link `L(X, π)` at which `θ_i` is read and every `m ≥ 1`, `|θ_{i,m}(g)|_w Λ_i^m ≤ |π|_w` for every germ `g` of `π` at the centre of `w` (C3). Condition (C2), `|θ_{i,m}(g)|_w Λ_i^m ≤ 1` for every `g` in the local ring at the centre of `w`, follows from (C3) and is not a field. Each flow `θ_i` carries an open domain, all of `X` by default; condition (C3) is read on it (`OnDomain`) in the mode `md`. In the default mode `inert` it is read at every point.

The condition of the book that `θ_i` normalizes the later flows is not part of the structure (see the module docstring). -/
structure LinkFrame (k : Type u) [Field k] (md : DomMode := .inert) where
  /-- The variety. -/
  X : Scheme.{u}
  /-- The structure morphism to `Spec k`. -/
  toBase : X ⟶ Spec (.of k)
  [isVariety : IsVariety X toBase]
  [isIntegral : IsIntegral X]
  isIntegrallyClosed : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)
  /-- The boundary ideal sheaf `π`. -/
  boundary : X.IdealSheafData
  boundary_invertible : ∀ x : X, ∃ a ∈ nonZeroDivisors (X.presheaf.stalk x),
    stalkIdeal boundary x = Ideal.span {a}
  regular_off_boundary : (boundary.support : Set X)ᶜ ⊆ regularLocus X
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
  boundary_graded : ∀ x, IsGradedBy weight ((boundary.ideal (stableOpen x)).toAddSubgroup.map
    (sectionsToFunctionField (stableOpen x : X.Opens) x (mem_stableOpen x)).toAddMonoidHom)
  /-- The length `r` of the chain. -/
  chainLength : ℕ
  /-- The flows `θ_i` of the chain. -/
  flow : Fin chainLength → (X.functionField →+* PowerSeries X.functionField)
  /-- The radii `Λ_i` of the chain. -/
  radius : Fin chainLength → ℝ
  radius_pos : ∀ i, 0 < radius i
  /-- The open set on which the flow `θ_i` is a flow of the frame (its chart). It is all of `X`
  unless a construction says otherwise. -/
  flowDomain : Fin chainLength → Set X := fun _ => Set.univ
  isOpen_flowDomain : ∀ i, IsOpen (flowDomain i) := by intro; exact isOpen_univ
  constantCoeff_flow : ∀ i g, constantCoeff (flow i g) = g
  flow_weight : ∀ i, ∃ χ : Fin rank → ℤ, ∀ ℓ g (m : ℕ), g ∈ weight ℓ →
    coeff m (flow i g) ∈ weight (ℓ + (m : ℤ) • χ)
  flow_boundary : OnDomain flowDomain (fun i (w : LinkPoint X boundary) =>
    ∀ g ∈ stalkIdeal boundary w.centre, ∀ m : ℕ, 0 < m →
      w.NormLE (coeff m (flow i (algebraMap _ _ g))) (w.idealNorm boundary / radius i ^ m)) md

namespace LinkFrame

variable {k : Type u} [Field k] {md : DomMode} (A : LinkFrame k md)

attribute [instance] LinkFrame.isVariety LinkFrame.isIntegral

/-- The field `K^T = K_0` of invariant rational functions. -/
def invariantField : Subfield A.X.functionField where
  carrier := A.weight 0
  mul_mem' ha hb := by simpa using A.mul_mem_weight 0 0 _ _ ha hb
  one_mem' := by simpa using A.base_mem_weight 1
  add_mem' := (A.weight 0).add_mem
  zero_mem' := (A.weight 0).zero_mem
  neg_mem' := (A.weight 0).neg_mem
  inv_mem' a ha := by simpa using A.inv_mem_weight 0 a ha

/-- The field `K^T` is an extension of `k`. -/
noncomputable instance : Algebra k A.invariantField :=
  ((toFunctionField A.toBase).codRestrict A.invariantField A.base_mem_weight).toAlgebra

/-- The effective dimension `n(A) = trdeg_k K^T` (Definition 11.1.1). -/
noncomputable def n : ℕ :=
  (Algebra.trdeg k A.invariantField).toNat

/-- The torus rank `j(A)`: the rank of the subgroup `M_X` of `ℤ^r` generated by the weights `ℓ` with `K_ℓ ≠ 0` (Definition 11.1.1). -/
noncomputable def j : ℕ :=
  Module.finrank ℤ (Submodule.span ℤ {ℓ : Fin A.rank → ℤ | A.weight ℓ ≠ ⊥})

/-- The link `L(A) = L(X, π)` of the frame. It does not depend on the torus or the chain. -/
abbrev Link : Type u :=
  LinkPoint A.X A.boundary

/-- The ideal sheaf `J` is stable under the torus: its sections on each torus stable affine open set `U_x` form a graded ideal. -/
def IsInvariant (J : A.X.IdealSheafData) : Prop :=
  ∀ x, IsGradedBy A.weight ((J.ideal (A.stableOpen x)).toAddSubgroup.map
    (sectionsToFunctionField (A.stableOpen x : A.X.Opens) x (A.mem_stableOpen x)).toAddMonoidHom)

/-- The ideal sheaf `J` on `X` is a stable ideal of `A` (Definition 11.1.4): it is invariant under the torus, its support is contained in the support of `π`, and `|θ_{i,m}(f)|_w Λ_i^m ≤ |J|_w` for every flow `θ_i` of the chain, every point `w` of the link at which `θ_i` is read, every germ `f` of `J` at the centre of `w` and every `m ≥ 1`. -/
def IsStable (J : A.X.IdealSheafData) : Prop :=
  A.IsInvariant J ∧ (J.support : Set A.X) ⊆ A.boundary.support ∧
    OnDomain A.flowDomain (fun i (w : A.Link) => ∀ f ∈ stalkIdeal J w.centre, ∀ m : ℕ, 0 < m →
      w.NormLE (coeff m (A.flow i (algebraMap _ _ f))) (w.idealNorm J / A.radius i ^ m)) md

/-- The set of points at which the frame reads its flow `θ_i` (`InDom`). -/
def Dom (i : Fin A.chainLength) : Set A.X :=
  {z | InDom A.flowDomain i z md}

/-- The frame reads every flow at every point. -/
def AllDom : Prop :=
  ∀ i, A.Dom i = Set.univ

/-- The flow `θ_i` seen at `z`: the flow `θ_i` if `z` lies in its domain `flowDomain i`, and the
constant embedding `K → K⟦T⟧` otherwise. It reads the domain `flowDomain i` itself, not `Dom i`. -/
noncomputable def flowAt (z : A.X) (i : Fin A.chainLength) :
    A.X.functionField →+* PowerSeries A.X.functionField :=
  open Classical in if z ∈ A.flowDomain i then A.flow i else PowerSeries.C

/-- The flows of the chain as the frame reads them at the point `z`: the flows themselves in the
mode `inert`, and the flows seen through their domains (`flowAt`) in the mode `real`. -/
noncomputable def chainAt (z : A.X) :
    Fin A.chainLength → (A.X.functionField →+* PowerSeries A.X.functionField) :=
  match md with
  | .inert => A.flow
  | .real => A.flowAt z

/-- The frame has a global chain: every flow `θ_i` has domain all of `X`. -/
def HasGlobalChain : Prop :=
  ∀ i, A.flowDomain i = Set.univ

/-- The level fibre `Fib(w)` (Definition 11.1.6): the points `w'` of the link at which every stable ideal of `A` has the same norm as at `w`. -/
def levelFibre (w : A.Link) : Set A.Link :=
  {w' | ∀ J, A.IsStable J → w'.idealNorm J = w.idealNorm J}

/-- The frame has the trivial torus and the trivial chain. The trivial frames of a pair (Definition 12.1.1) are of this form. -/
def IsTrivial : Prop :=
  A.rank = 0 ∧ A.chainLength = 0

end LinkFrame

end Singularity
