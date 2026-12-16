/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BlowupFrameChain
import Singularity.Frames.ClassCorrection
import Singularity.Frames.FixedBoundaryPowFrames
import Singularity.Frames.FrameCoords
import Singularity.Frames.TubeFrame
import Singularity.Frames.WallTranslationBoundary

/-!
# The cube region frame

This file is part of item PC.9 of Statement P on issue #1432. Let `C` be a cube frame of `A` for a finite set `S` of patching variables, with coordinates `t_v`, and let `f : Y ⟶ X_S` be the normalized blowup along the region ideal `∏_{v ∈ S} ((t_v) + π^(N_v))`. The points of `Y` at which every `t_v` generates its factor `(t_v) + π^(N_v)` form a torus stable open set of the frame on `Y`. Restricting the frame on `Y` to it gives the cube region frame.

## The proof

The factor `(t_v) + π^(N_v)` and the ideal `(t_v)` are invariant, so their inverse images are invariant on the frame of `Y`. The set is the set of points at which the inverse images have the same stalks for every `v`. Around each of its points, walls of the pairs of inverse images, one after the other, give a torus stable open set inside it. The generic point of `Y` lies in it, since there every `t_v` is a unit.

## Main results

* `LinkFrame.StableOpen.exists_le_forall_stalkIdeal_eq`: a torus stable open neighbourhood on which finitely many pairs of invariant ideal sheaves have the same stalks.
* `LinkFrame.CubeFrame.regionOpenSet`, `LinkFrame.CubeFrame.mem_regionOpenSet_iff`: the open set.
* `LinkFrame.CubeFrame.regionOpen`: the open set as a torus stable open set.
* `LinkFrame.CubeFrame.regionFrame`, `LinkFrame.CubeFrame.fixesBoundaryPow_regionFrame`: the cube region frame, which fixes the powers of its boundary when `A` does.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- **A torus stable open set from torus stable open neighbourhoods.** A nonempty open set `U` in which each point `y` has a torus stable open neighbourhood `W_y ⊆ U`, with the charts of the `W_y`. -/
def StableOpen.ofLocal (U : A.X.Opens) (hne : (U : Set A.X).Nonempty)
    (W : ∀ y ∈ U, A.StableOpen) (hmem : ∀ y hy, y ∈ (W y hy).U) (hle : ∀ y hy, (W y hy).U ≤ U) :
    A.StableOpen where
  U := U
  nonempty := hne
  chart y hy := (W y hy).chart y (hmem y hy)
  chart_le y hy := ((W y hy).chart_le y _).trans (hle y hy)
  mem_chart y hy := (W y hy).mem_chart y _
  graded y hy := (W y hy).graded y _
  graded_of_isInvariant J hJ y hy := (W y hy).graded_of_isInvariant J hJ y _

/-- **Several walls.** Let `I_i` and `J_i` be invariant ideal sheaves for `i` in a finite set `s`, with `I_i` and `J_i` having the same stalk at a point `y` of `O`. Then `y` has a torus stable open neighbourhood inside `O` on which `I_i` and `J_i` have the same stalks for every `i ∈ s`. It is the wall of the last pair inside the neighbourhood for the others. -/
theorem StableOpen.exists_le_forall_stalkIdeal_eq (O : A.StableOpen) {ι : Type*} (s : Finset ι)
    {I J : ι → A.X.IdealSheafData} (hI : ∀ i, A.IsInvariant (I i))
    (hJ : ∀ i, A.IsInvariant (J i)) {y : A.X} (hy : y ∈ O.U)
    (h : ∀ i ∈ s, stalkIdeal (I i) y = stalkIdeal (J i) y) :
    ∃ W : A.StableOpen, y ∈ W.U ∧ W.U ≤ O.U ∧
      ∀ z ∈ W.U, ∀ i ∈ s, stalkIdeal (I i) z = stalkIdeal (J i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨O, hy, le_rfl, fun _ _ _ hi => by simp at hi⟩
  | insert a s ha ih =>
    obtain ⟨W, hyW, hWO, hW⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hw : y ∈ wallLocus W (I a) (J a) := ⟨hyW, h a (Finset.mem_insert_self a s)⟩
    refine ⟨W.wall (hI a) (hJ a) ⟨y, hw⟩, hw, (W.wall_le _ _ _).trans hWO, fun z hz i hi => ?_⟩
    have hz' : z ∈ wallLocus W (I a) (J a) := hz
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hz'.2
    · exact hW z hz'.1 i hi

namespace CubeFrame

variable {S : Finset Patching.Var} (C : A.CubeFrame S) {Y : Scheme.{u}} {f : Y ⟶ C.frame.X}
  [IsIntegral Y]

/-- The region ideal `∏_{v ∈ S} ((t_v) + π^(N_v))` of a cube frame. -/
noncomputable def regionIdeal : C.frame.X.IdealSheafData :=
  ∏ v : S, C.coordIdeal v

/-- The region ideal is stable, as a product of stable ideals. -/
theorem isStable_regionIdeal : C.frame.IsStable C.regionIdeal :=
  IsStable.prod _ fun v _ => C.isStable_coordIdeal v

variable (hint : ∀ i, ∃ N, C.frame.IsIntegralFlow i N) (hf : IsNormalizedBlowup f C.regionIdeal)

/-- The inverse images of `(t_v) + π^(N_v)` and of `(t_v)` are invariant on the frame of the normalized blowup. -/
theorem isInvariant_comap_coordIdeal (v : S) :
    (C.frame.blowupFrame hint C.isStable_regionIdeal hf).IsInvariant ((C.coordIdeal v).comap f) ∧
      (C.frame.blowupFrame hint C.isStable_regionIdeal hf).IsInvariant
        ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {C.coord v})).comap f) :=
  ⟨(isStable_comap_blowupFrame hint _ hf (C.isStable_coordIdeal v)).1,
    isInvariant_comap_blowupFrameOf hint _ hf _ (C.isInvariant_ofIdealTop_coord v)⟩

omit [IsIntegral Y] in
/-- At `y ∈ Y`, the inverse image of `(t_v)` is generated by `t_v`. -/
theorem stalkIdeal_comap_ofIdealTop_coord (v : S) (y : Y) :
    stalkIdeal ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {C.coord v})).comap f) y =
      Ideal.span {Y.presheaf.germ ⊤ y trivial (f.appTop (C.coord v))} := by
  rw [stalkIdeal_comap, pullbackIdealAt, stalkIdeal_ofIdealTop_span_singleton, Ideal.map_span,
    Set.image_singleton]
  exact congrArg (fun a => Ideal.span {a}) (Scheme.Hom.germ_stalkMap_apply f ⊤ y trivial _)

/-- At `y ∈ Y` with `t_v` generating the inverse image of `(t_v) + π^(N_v)` for every `v`, a torus stable open neighbourhood of `y` on which this holds at every point. -/
theorem exists_stableOpen_regionOpen {y : Y}
    (hy : ∀ v : S, stalkIdeal ((C.coordIdeal v).comap f) y =
      stalkIdeal ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {C.coord v})).comap f) y) :
    ∃ W : (C.frame.blowupFrame hint C.isStable_regionIdeal hf).StableOpen, y ∈ W.U ∧
      ∀ z ∈ W.U, ∀ v : S, stalkIdeal ((C.coordIdeal v).comap f) z =
        stalkIdeal ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {C.coord v})).comap f) z := by
  obtain ⟨W, hyW, -, hW⟩ := (StableOpen.top _).exists_le_forall_stalkIdeal_eq Finset.univ
    (fun v => (C.isInvariant_comap_coordIdeal hint hf v).1)
    (fun v => (C.isInvariant_comap_coordIdeal hint hf v).2) (y := y) trivial fun v _ => hy v
  exact ⟨W, hyW, fun z hz v => hW z hz v (Finset.mem_univ v)⟩

/-- **The open set of the cube region**: the points of the normalized blowup at which every `t_v` generates its factor `(t_v) + π^(N_v)`. -/
noncomputable def regionOpenSet : Y.Opens where
  carrier := {y | ∀ v : S, stalkIdeal ((C.coordIdeal v).comap f) y =
    stalkIdeal ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {C.coord v})).comap f) y}
  is_open' := isOpen_iff_forall_mem_open.2 fun _ hy => by
    obtain ⟨W, hyW, hW⟩ := C.exists_stableOpen_regionOpen hint hf hy
    refine ⟨_, ?_, W.U.isOpen, hyW⟩
    exact fun z hz => hW z hz

theorem mem_regionOpenSet_iff (y : Y) :
    y ∈ C.regionOpenSet hint hf ↔ ∀ v : S, stalkIdeal ((C.coordIdeal v).comap f) y =
      Ideal.span {Y.presheaf.germ ⊤ y trivial (f.appTop (C.coord v))} := by
  simp only [← stalkIdeal_comap_ofIdealTop_coord]
  rfl

include hf in
/-- At every point of `Y` the germ of `t_v` is nonzero: at the generic point it is the image of a coordinate under the isomorphism of function fields, and germs on an integral scheme are injective. -/
theorem germ_appTop_coord_ne_zero (y : Y) (v : S) :
    Y.presheaf.germ ⊤ y trivial (f.appTop (C.coord v)) ≠ 0 := by
  have hne0 := C.stalkMap_germ_coord_ne_zero f
    (blowupFieldEquiv C.isStable_regionIdeal hf : C.frame.X.functionField →+* Y.functionField)
    (blowupFieldEquiv_algebraMap C.isStable_regionIdeal hf) (genericPoint Y) v
  intro h
  have h0 : f.appTop (C.coord v) = 0 := germ_injective_of_isIntegral Y (U := ⊤) y trivial
    (h.trans (Y.presheaf.germ ⊤ y trivial).hom.map_zero.symm)
  refine hne0 ((Scheme.Hom.germ_stalkMap_apply f ⊤ _ trivial _).trans ?_)
  show Y.presheaf.germ ⊤ (genericPoint Y) trivial (f.appTop (C.coord v)) = 0
  rw [h0]
  exact (Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom.map_zero

/-- The generic point of `Y` lies in the open set of the cube region: there every `t_v` is a unit. -/
theorem genericPoint_mem_regionOpenSet : genericPoint Y ∈ C.regionOpenSet hint hf := by
  show ∀ v : S, _
  intro v
  have hu : IsUnit (Y.presheaf.germ ⊤ (genericPoint Y) trivial (f.appTop (C.coord v))) :=
    isUnit_iff_ne_zero (G₀ := Y.functionField).2 (C.germ_appTop_coord_ne_zero hf _ v)
  have h1 := C.stalkIdeal_comap_ofIdealTop_coord (f := f) v (genericPoint Y)
  rw [Ideal.span_singleton_eq_top.2 hu] at h1
  rw [h1, eq_top_iff, ← h1, stalkIdeal_comap, stalkIdeal_comap]
  exact Ideal.map_mono (stalkIdeal_mono le_sup_left _)

/-- **The cube region as a torus stable open set** of the frame on the normalized blowup, with the walls of `exists_stableOpen_regionOpen` as neighbourhoods. -/
noncomputable def regionOpen : (C.frame.blowupFrame hint C.isStable_regionIdeal hf).StableOpen :=
  StableOpen.ofLocal (C.regionOpenSet hint hf) ⟨_, C.genericPoint_mem_regionOpenSet hint hf⟩
    (fun _ hy => (C.exists_stableOpen_regionOpen hint hf hy).choose)
    (fun _ hy => (C.exists_stableOpen_regionOpen hint hf hy).choose_spec.1)
    fun _ hy z hz => (C.exists_stableOpen_regionOpen hint hf hy).choose_spec.2 z hz

@[simp]
theorem regionOpen_U : (C.regionOpen hint hf).U = C.regionOpenSet hint hf :=
  rfl

/-- **The cube region frame** `A_S♮`: the frame on the normalized blowup along the region ideal, restricted to the open set of the cube region. -/
noncomputable def regionFrame : LinkFrame.{u} k :=
  (C.frame.blowupFrame hint C.isStable_regionIdeal hf).restrictOpen (C.regionOpen hint hf)

/-- **INV(ii') on the region frame.** If `A` fixes the powers of its boundary then so does the cube region frame. -/
theorem fixesBoundaryPow_regionFrame (hA : A.FixesBoundaryPow) :
    (C.regionFrame hint hf).FixesBoundaryPow :=
  fixesBoundaryPow_restrictOpen (fixesBoundaryPow_blowupFrame (C.fixesBoundaryPow hA) hint _ hf) _

end CubeFrame

end LinkFrame

end Singularity
