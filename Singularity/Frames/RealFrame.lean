/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.FramePatchingCodim
import Singularity.Statements.LinkInputsFlat

/-!
# Frames of the mode `real` from frames of the mode `inert`

A frame of the mode `inert` reads every flow at every point (`DomMode`). This file reads it as a frame of the mode `real` whose flow domains are all of `X`.

## Main definitions and results

* `LinkFrame.toReal A`, a coercion, with `CubeFrame.toReal` and `FrameSystem.toReal`.
* `LinkFrame.isStable_toReal`, `codimLE_toReal` and `hasGlobalR_of_toReal`: `A` and `A.toReal` have the same stable ideals and codimension bounds, and global property (R) of `A.toReal` gives it for `A`.
* `framePatchingCodimOver_of_inert` and `framePatchingCodimFlatOver_of_inert`: the restated Statement P, with and without Statement C♭, over the frames of the mode `inert` (`FramePatchingCodimInertOver`, `FramePatchingCodimFlatInertOver`) implies the same statement over the frames of the mode `real`.
* `linkFrame_eq_inert`, `isStable_iff_of_inert` and `chainAt_eq_of_inert`: the default mode is `inert`, and there the definitions read every flow at every point. The codimension data of `Singularity/Statements/Codim.lean` and `Singularity/Statements/LinkCodim.lean` does not read the flow domains, so it is the same for `A` and `A.toReal` (the examples below).
-/

open AlgebraicGeometry PowerSeries

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k]

/-- The frame `A` of the mode `inert` as a frame of the mode `real`: every flow domain is all of `X`. -/
abbrev toReal (A : LinkFrame.{u} k) : LinkFrame.{u} k .real where
  X := A.X
  toBase := A.toBase
  isVariety := A.isVariety
  isIntegral := A.isIntegral
  isIntegrallyClosed := A.isIntegrallyClosed
  boundary := A.boundary
  boundary_invertible := A.boundary_invertible
  regular_off_boundary := A.regular_off_boundary
  rank := A.rank
  weight := A.weight
  mul_mem_weight := A.mul_mem_weight
  inv_mem_weight := A.inv_mem_weight
  base_mem_weight := A.base_mem_weight
  independent := A.independent
  stableOpen := A.stableOpen
  mem_stableOpen := A.mem_stableOpen
  graded := A.graded
  boundary_graded := A.boundary_graded
  chainLength := A.chainLength
  flow := A.flow
  radius := A.radius
  radius_pos := A.radius_pos
  flowDomain := fun _ => Set.univ
  isOpen_flowDomain := fun _ => isOpen_univ
  constantCoeff_flow := A.constantCoeff_flow
  flow_weight := A.flow_weight
  flow_boundary := fun i w _ => A.flow_boundary i w

/-- A frame of the mode `inert` is a frame of the mode `real` with every flow domain all of `X`. -/
instance : Coe (LinkFrame.{u} k) (LinkFrame.{u} k .real) :=
  ⟨toReal⟩

/-- A frame of the mode `real` that satisfies (C3) at every point, as a frame of the mode `inert`. -/
def ofReal (A : LinkFrame.{u} k .real) (hb : ∀ i (w : LinkPoint A.X A.boundary),
    ∀ g ∈ stalkIdeal A.boundary w.centre, ∀ m : ℕ, 0 < m →
      w.NormLE (coeff m (A.flow i (algebraMap _ _ g))) (w.idealNorm A.boundary / A.radius i ^ m)) :
    LinkFrame.{u} k where
  X := A.X
  toBase := A.toBase
  isVariety := A.isVariety
  isIntegral := A.isIntegral
  isIntegrallyClosed := A.isIntegrallyClosed
  boundary := A.boundary
  boundary_invertible := A.boundary_invertible
  regular_off_boundary := A.regular_off_boundary
  rank := A.rank
  weight := A.weight
  mul_mem_weight := A.mul_mem_weight
  inv_mem_weight := A.inv_mem_weight
  base_mem_weight := A.base_mem_weight
  independent := A.independent
  stableOpen := A.stableOpen
  mem_stableOpen := A.mem_stableOpen
  graded := A.graded
  boundary_graded := A.boundary_graded
  chainLength := A.chainLength
  flow := A.flow
  radius := A.radius
  radius_pos := A.radius_pos
  flowDomain := A.flowDomain
  isOpen_flowDomain := A.isOpen_flowDomain
  constantCoeff_flow := A.constantCoeff_flow
  flow_weight := A.flow_weight
  flow_boundary := hb

/-- A frame of the mode `real` with every flow domain all of `X` comes from a frame of the mode
`inert`. -/
theorem toReal_ofReal (A : LinkFrame.{u} k .real) (hb) (h : ∀ i, A.flowDomain i = Set.univ) :
    (A.ofReal hb).toReal = A := by
  cases A
  dsimp only [toReal, ofReal]
  congr
  funext i
  exact (h i).symm

/-- A trivial frame has no flows. -/
theorem false_of_isTrivial {md : DomMode} (A : LinkFrame.{u} k md) (h : A.IsTrivial)
    (i : Fin A.chainLength) : False := by
  have h2 := h.2
  have h3 := i.2
  omega

theorem n_toReal (A : LinkFrame.{u} k) : A.toReal.n = A.n := rfl

theorem j_toReal (A : LinkFrame.{u} k) : A.toReal.j = A.j := rfl

/-- The frames `A` and `A.toReal` have the same stable ideals. -/
theorem isStable_toReal (A : LinkFrame.{u} k) (J : A.X.IdealSheafData) :
    A.toReal.IsStable J ↔ A.IsStable J :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun i w => h3 i w trivial⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun i w _ => h3 i w⟩⟩

/-- The frame `A.toReal` reads the chain of `A` at every point. -/
theorem chainAt_toReal (A : LinkFrame.{u} k) (z : A.X) : A.toReal.chainAt z = A.flow := by
  funext i
  simp [chainAt, flowAt]

/-- The frames `A` and `A.toReal` have the same codimension at points of the link. -/
theorem codimLE_toReal (A : LinkFrame.{u} k) (m : ℕ) : A.toReal.CodimLE m ↔ A.CodimLE m := by
  unfold CodimLE CodimLEAt normalizedExpansion
  simp only [chainAt_toReal]
  rfl

/-- Global property (R) of `A.toReal` gives global property (R) of `A`. -/
theorem hasGlobalR_of_toReal {p : ℕ} (A : LinkFrame.{u} k) (h : A.toReal.HasGlobalR p) :
    A.HasGlobalR p := by
  intro J a b I₀ hJ ha hb hI x' x hx' hxx hN
  obtain ⟨I, hIs, hc, N, hN1, hN2, hN3⟩ :=
    h J a b I₀ ((isStable_toReal A J).2 hJ) ((isStable_toReal A a).2 ha)
      ((isStable_toReal A b).2 hb) ((isStable_toReal A I₀).2 hI) x' x hx' hxx hN
  exact ⟨I, (isStable_toReal A I).1 hIs, hc, N, hN1, hN2, hN3⟩

/-- The default mode of a frame is `inert`. -/
theorem linkFrame_eq_inert : LinkFrame.{u} k = LinkFrame.{u} k .inert := rfl

/-- In the mode `inert`, a stable ideal satisfies its bound for every flow at every point. -/
theorem isStable_iff_of_inert (A : LinkFrame.{u} k) (J : A.X.IdealSheafData) :
    A.IsStable J ↔ (A.IsInvariant J ∧ (J.support : Set A.X) ⊆ A.boundary.support ∧
      ∀ i (w : A.Link), ∀ f ∈ stalkIdeal J w.centre, ∀ m : ℕ, 0 < m →
        w.NormLE (coeff m (A.flow i (algebraMap _ _ f))) (w.idealNorm J / A.radius i ^ m)) :=
  Iff.rfl

/-- In the mode `inert`, the chain read at a point is the chain. -/
theorem chainAt_eq_of_inert (A : LinkFrame.{u} k) (z : A.X) : A.chainAt z = A.flow := rfl

example (A : LinkFrame.{u} k) (z : A.X) : A.toReal.boundaryUnits z = A.boundaryUnits z := rfl

example (A : LinkFrame.{u} k) (z : A.X) : A.toReal.codim z = A.codim z := rfl

example (A : LinkFrame.{u} k) : A.toReal.mu = A.mu := rfl

example (A : LinkFrame.{u} k) (z : A.X) : A.toReal.codimLoc z = A.codimLoc z := rfl

example (A : LinkFrame.{u} k) (τ) : A.toReal.IsTorusExpansion τ ↔ A.IsTorusExpansion τ := Iff.rfl

example (A : LinkFrame.{u} k) (τ f) : A.toReal.expansion τ f = A.expansion τ f := rfl

example (A : LinkFrame.{u} k) (z : A.X) (a) :
    A.toReal.IsBoundaryMonomialAt z a ↔ A.IsBoundaryMonomialAt z a := Iff.rfl

/-- A cube frame of `A` read over `A.toReal`: its frame is read in the mode `real` too. -/
def CubeFrame.toReal {A : LinkFrame.{u} k} {S : Finset Patching.Var} (C : A.CubeFrame S) :
    A.toReal.CubeFrame S where
  frame := C.frame.toReal
  proj := C.proj
  coord := C.coord
  isIso_homOfVector := C.isIso_homOfVector
  proj_toBase := C.proj_toBase
  stalkIdeal_boundary := C.stalkIdeal_boundary
  ι := C.ι
  ι_comp_algebraMap := C.ι_comp_algebraMap
  stableOpen_eq := C.stableOpen_eq
  weightEquiv := C.weightEquiv
  mem_weight_iff := C.mem_weight_iff
  chainLength_eq := C.chainLength_eq
  order := C.order
  flow_map := C.flow_map
  flow_coord := C.flow_coord
  radius_eq := C.radius_eq
  translation_map := C.translation_map
  translation_coord := C.translation_coord
  translation_radius := C.translation_radius
  closure_eq_top := C.closure_eq_top
  domain_map _ _ := Set.preimage_univ.symm
  domain_new _ _ := rfl

/-- The patching system of `A` read over `A.toReal`. -/
def FrameSystem.toReal {p : ℕ} {A : LinkFrame.{u} k} (G : A.FrameSystem p) :
    A.toReal.FrameSystem p where
  sys := G.sys
  link := G.link
  ideal := G.ideal
  isStable_ideal s := (isStable_toReal A _).2 (G.isStable_ideal s)
  exists_ideal I hI := G.exists_ideal I ((isStable_toReal A I).1 hI)
  mem_Φ_iff f := (G.mem_Φ_iff f).trans
    ⟨fun ⟨q, J, h1, h2, h3⟩ => ⟨q, J, h1, (isStable_toReal A J).2 h2, h3⟩,
      fun ⟨q, J, h1, h2, h3⟩ => ⟨q, J, h1, (isStable_toReal A J).1 h2, h3⟩⟩
  logFn_eq := G.logFn_eq
  vis_eq s J hJ := G.vis_eq s J ((isStable_toReal A J).1 hJ)
  cube S := (G.cube S).toReal
  cubeMap h := G.cubeMap h
  restricts_cubeMap h := G.restricts_cubeMap h
  cubeLink S := G.cubeLink S
  cubeLink_proj h z := G.cubeLink_proj h z
  link_proj z := G.link_proj z
  coord_eq hv z := G.coord_eq hv z
  cubeIdeal s := G.cubeIdeal s
  isStable_cubeIdeal {S} s := (isStable_toReal (G.cube S).frame _).2 (G.isStable_cubeIdeal s)
  exists_cubeIdeal {S} I hI := G.exists_cubeIdeal I ((isStable_toReal (G.cube S).frame I).1 hI)
  stalkIdeal_cubeIdeal_res h s z := G.stalkIdeal_cubeIdeal_res h s z
  mem_Φ_iff_cube {S} f := (G.mem_Φ_iff_cube f).trans
    ⟨fun ⟨q, J, h1, h2, h3⟩ => ⟨q, J, h1, (isStable_toReal (G.cube S).frame J).2 h2, h3⟩,
      fun ⟨q, J, h1, h2, h3⟩ => ⟨q, J, h1, (isStable_toReal (G.cube S).frame J).1 h2, h3⟩⟩
  logFn_eq_cube s z := G.logFn_eq_cube s z
  vis_eq_cube {S} s J hJ := G.vis_eq_cube s J ((isStable_toReal (G.cube S).frame J).1 hJ)
  radius_iff s t z := G.radius_iff s t z

/-- The class of the frames `B.toReal` for the frames `B` of a class `𝒜` of the mode `inert`
contains the trivial frames if `𝒜` does, has the codimension bounds of `𝒜`, and carries the
patching systems of `𝒜` with their clauses. -/
theorem exists_real_class {p n : ℕ} {𝒜 : LinkFrame.{u} k → Prop}
    (htriv : ∀ A, A.IsTrivial → 𝒜 A) (hcod : ∀ A, 𝒜 A → ∃ m, A.CodimLE m)
    (hsys : ∀ A, 𝒜 A → A.n ≤ n → ∃ G : A.FrameSystem p,
      G.sys.Gluing ∧ G.sys.SliceGluing ∧ ∀ m, G.CodimClauses 𝒜 m) :
    ∃ 𝒜' : LinkFrame.{u} k .real → Prop, (∀ A, A.IsTrivial → 𝒜' A) ∧
      (∀ A, 𝒜' A → ∃ m, A.CodimLE m) ∧
      ∀ A, 𝒜' A → A.n ≤ n → ∃ G : A.FrameSystem p,
        G.sys.Gluing ∧ G.sys.SliceGluing ∧ ∀ m, G.CodimClauses 𝒜' m := by
  refine ⟨fun B => ∃ B0, 𝒜 B0 ∧ B = B0.toReal, ?_, ?_, ?_⟩
  · intro A hA
    have hb : ∀ i (w : LinkPoint A.X A.boundary),
        ∀ g ∈ stalkIdeal A.boundary w.centre, ∀ m : ℕ, 0 < m →
          w.NormLE (coeff m (A.flow i (algebraMap _ _ g))) (w.idealNorm A.boundary / A.radius i ^ m) :=
      fun i => (false_of_isTrivial A hA i).elim
    exact ⟨A.ofReal hb, htriv _ hA, (toReal_ofReal A hb fun i => (false_of_isTrivial A hA i).elim).symm⟩
  · rintro _ ⟨B0, hB0, rfl⟩
    obtain ⟨m, hm⟩ := hcod B0 hB0
    exact ⟨m, (codimLE_toReal B0 m).2 hm⟩
  · rintro _ ⟨B0, hB0, rfl⟩ hn
    obtain ⟨G, hG1, hG2, hG3⟩ := hsys B0 hB0 hn
    refine ⟨G.toReal, hG1, hG2, fun m hm hS => hG3 m ((codimLE_toReal B0 m).1 hm) ?_⟩
    intro B hB hord
    refine hasGlobalR_of_toReal B (hS B.toReal ⟨B, hB, rfl⟩ ?_)
    simpa only [n_toReal, j_toReal, codimLE_toReal] using hord

end LinkFrame

/-- The restated Statement `P_n(k)` over the frames of the mode `inert`, which read every flow at
every point: the body of `FramePatchingCodimOver` with a class of frames of the mode `inert`. -/
def FramePatchingCodimInertOver (p n : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] :
    Prop :=
  IsFFiniteField k p → LinkInputsOver p k n → ∃ 𝒜 : LinkFrame.{u} k → Prop,
    (∀ A, A.IsTrivial → 𝒜 A) ∧ (∀ A, 𝒜 A → ∃ m, A.CodimLE m) ∧
    ∀ A, 𝒜 A → A.n ≤ n → ∃ G : A.FrameSystem p,
      G.sys.Gluing ∧ G.sys.SliceGluing ∧ ∀ m, G.CodimClauses 𝒜 m

/-- The restated Statement `P_n(k)` with Statement C♭ over the frames of the mode `inert`: the body
of `FramePatchingCodimFlatOver` with a class of frames of the mode `inert`. -/
def FramePatchingCodimFlatInertOver (p n : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] :
    Prop :=
  IsFFiniteField k p → LinkInputsFlatOver p k n → ∃ 𝒜 : LinkFrame.{u} k → Prop,
    (∀ A, A.IsTrivial → 𝒜 A) ∧ (∀ A, 𝒜 A → ∃ m, A.CodimLE m) ∧
    ∀ A, 𝒜 A → A.n ≤ n → ∃ G : A.FrameSystem p,
      G.sys.Gluing ∧ G.sys.SliceGluing ∧ ∀ m, G.CodimClauses 𝒜 m

/-- The restated Statement P over the frames of the mode `inert` implies the restated Statement P. -/
theorem framePatchingCodimOver_of_inert {p n : ℕ} [Fact p.Prime] {k : Type u} [Field k]
    [CharP k p] (h : FramePatchingCodimInertOver p n k) : FramePatchingCodimOver p n k := by
  intro hF hL
  obtain ⟨𝒜, htriv, hcod, hsys⟩ := h hF hL
  exact LinkFrame.exists_real_class htriv hcod hsys

/-- The restated Statement P with Statement C♭ over the frames of the mode `inert` implies the
restated Statement P with Statement C♭. -/
theorem framePatchingCodimFlatOver_of_inert {p n : ℕ} [Fact p.Prime] {k : Type u} [Field k]
    [CharP k p] (h : FramePatchingCodimFlatInertOver p n k) : FramePatchingCodimFlatOver p n k := by
  intro hF hL
  obtain ⟨𝒜, htriv, hcod, hsys⟩ := h hF hL
  exact LinkFrame.exists_real_class htriv hcod hsys

end Singularity
