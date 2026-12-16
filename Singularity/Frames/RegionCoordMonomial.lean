/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CodimWitnessPER
import Singularity.Frames.CubeRegionMonomial
import Singularity.Frames.WitnessMapFrames

/-!
# The cube coordinates as boundary monomials, and their pullbacks

This file is part of item PC.9 of Statement P on issue #1432. On the cube region frame, the coordinate `t_v` is an element `regionCoord v` of the function field, and every germ with that image is a boundary monomial (`Singularity.LinkFrame.CubeFrame.isBoundaryMonomialAt_regionFrame`). Boundary monomials pull back to boundary monomials along the frame on a normalized blowup and along the restriction to a torus stable open set (`Singularity.LinkFrame.IsBoundaryMonomialAt.blowupFrame`, `Singularity.LinkFrame.IsBoundaryMonomialAt.restrictOpen`).

## The proof

Being a boundary monomial depends only on the image in the function field, and the germ of the section `t_v` at any point has image `regionCoord v`, so the first claim is `Singularity.LinkFrame.CubeFrame.isBoundaryMonomialAt_coord_regionFrame`. The pullbacks are `Singularity.LinkFrame.WitnessMap.isBoundaryMonomialAt` for the witness maps of a blowup frame and of a restriction.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- Being a boundary monomial at `z` depends only on the image of the germ in the function field. -/
theorem isBoundaryMonomialAt_of_algebraMap_eq {z : A.X} {a b : A.X.presheaf.stalk z}
    (hab : algebraMap _ A.X.functionField a = algebraMap _ A.X.functionField b)
    (h : A.IsBoundaryMonomialAt z a) : A.IsBoundaryMonomialAt z b := by
  obtain ⟨u, hu, hua⟩ := h
  exact ⟨u, hu, hua.trans hab⟩

/-- **Boundary monomials pull back to the frame on a normalized blowup.** -/
theorem IsBoundaryMonomialAt.blowupFrame {J : A.X.IdealSheafData} {Y : Scheme.{u}}
    {f : Y ⟶ A.X} [IsIntegral Y] (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) (hJ : A.IsStable J)
    (hf : IsNormalizedBlowup f J) {y : Y} {n : A.X.presheaf.stalk (f y)}
    (h : A.IsBoundaryMonomialAt (f y) n) :
    (A.blowupFrame hint hJ hf).IsBoundaryMonomialAt y ((f.stalkMap y).hom n) :=
  (blowupFrame_witnessMap hint hJ hf y).isBoundaryMonomialAt h

/-- **Boundary monomials pull back to a torus stable open set.** -/
theorem IsBoundaryMonomialAt.restrictOpen (W : A.StableOpen) {z : W.U.toScheme}
    {n : A.X.presheaf.stalk (W.U.ι z)} (h : A.IsBoundaryMonomialAt (W.U.ι z) n) :
    (A.restrictOpen W).IsBoundaryMonomialAt z ((W.U.ι.stalkMap z).hom n) :=
  (W.witnessMap z).isBoundaryMonomialAt h

namespace CubeFrame

variable {S : Finset Patching.Var} (C : A.CubeFrame S) {Y : Scheme.{u}} {f : Y ⟶ C.frame.X}
  [IsIntegral Y] (hint : ∀ i, ∃ N, C.frame.IsIntegralFlow i N)
  (hf : IsNormalizedBlowup f C.regionIdeal)

/-- The coordinate `t_v` as an element of the function field of the cube region frame. -/
noncomputable def regionCoord (v : S) : (C.regionFrame hint hf).X.functionField :=
  (C.regionFrame hint hf).X.presheaf.germ ⊤ (genericPoint _) trivial
    ((C.regionOpen hint hf).U.ι.appTop (f.appTop (C.coord v)))

/-- **On the region frame every germ with image `t_v` is a boundary monomial.** -/
theorem isBoundaryMonomialAt_regionFrame (z : (C.regionFrame hint hf).X) (v : S)
    (g : (C.regionFrame hint hf).X.presheaf.stalk z)
    (hgv : algebraMap _ _ g = C.regionCoord hint hf v) :
    (C.regionFrame hint hf).IsBoundaryMonomialAt z g := by
  have : Nonempty (⊤ : (C.regionFrame hint hf).X.Opens) := ⟨⟨z, trivial⟩⟩
  refine isBoundaryMonomialAt_of_algebraMap_eq ?_ (C.isBoundaryMonomialAt_coord_regionFrame hint hf z v)
  rw [hgv]
  exact Scheme.algebraMap_germ_eq_germToFunctionField (X := (C.regionFrame hint hf).X) (U := ⊤)
    trivial _

end CubeFrame

end LinkFrame

end Singularity
