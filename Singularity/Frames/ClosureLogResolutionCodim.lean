/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ClosureLogResolution
import Singularity.Frames.CodimWitnessPER
import Singularity.Frames.CubeRestrict
import Singularity.Frames.CubeTransport
import Singularity.Frames.WitnessMapFrames

/-!
# The codimension of the frame of the closure log resolution

For Statement P (node SG0V10110G), leaf L10 of the closure frames, on issue #1432. Let `g : Y ⟶ X` be a stable log resolution of `J (b + π^M)`, let `A₂` be the frame on `Y` and let `A_V` be its restriction to the open set `V` where `π^M 𝒪_Y ≤ b 𝒪_Y`. A bound on the codimension of `A` passes to `A_V`, at a point and on the whole link.

## The proof

The frame `A_V` has the effective dimension and the torus rank of `A`, so by Lemma 11.1.2(4) its function field has the same transcendence degree over `k`. For a point `z` of `V` the witness map from `A` at `g z` to `A₂` at `z`, followed by the witness map from `A₂` at `z` to its restriction, is a witness map from `A` to `A_V`. Along a witness map with no growth of the transcendence degree the codimension at a point does not grow.

For the whole link, a point `w` of the link of `A_V` restricts along `V ⟶ Y ⟶ X` to a point of `X^beth`. The boundary of `A_V` is the inverse image of the boundary of `A`, so the restriction has `|π| = e^(-1)` and lies in the link of `A`. Its centre is the image of the centre of `w`, and the bound at a point applies there.

## Main results

* `LinkFrame.IsStableLogResolution.trdeg_localFrame`: the function fields of `A_V` and of `A` have the same transcendence degree over `k`.
* `LinkFrame.IsStableLogResolution.localWitnessMap`: the witness map from `A` to `A_V` at a point of `V`.
* `LinkFrame.IsStableLogResolution.codimLEAtPoint_localFrame`: the codimension of `A_V` at a point of `V` is at most that of `A` at its image.
* `LinkFrame.IsStableLogResolution.codimLE_localFrame`: the codimension of `A_V` is at most that of `A`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}
  {J b I : A.X.IdealSheafData} {M : ℕ} {Y : Scheme.{u}} {g : Y ⟶ A.X}
  (hLR : A.IsStableLogResolution (J * (b ⊔ A.boundary ^ M)) I g)
include hLR

/-- **The transcendence degree of `A_V`.** The frames `A_V` and `A` have the same effective dimension and the same torus rank, so their function fields have the same transcendence degree over `k`. -/
theorem IsStableLogResolution.trdeg_localFrame (hint : ∀ i, ∃ N, A.IsIntegralFlow i N)
    (hbinv : A.IsInvariant b) (hb0 : ∃ x, x ∉ b.support) :
    (@Algebra.trdeg k (hLR.localFrame hint hbinv hb0).X.functionField _ _
        (hLR.localFrame hint hbinv hb0).algebraFunctionField).toNat =
      (@Algebra.trdeg k A.X.functionField _ _ A.algebraFunctionField).toNat := by
  rw [(hLR.localFrame hint hbinv hb0).trdeg_eq, A.trdeg_eq, hLR.n_localFrame,
    hLR.j_localFrame]

/-- **The witness map from `A` to `A_V`** at a point `z` of `V`: the witness map from `A` at `g z` to the frame `A₂` on `Y` at `z`, followed by the witness map from `A₂` to its restriction to `V`. -/
noncomputable def IsStableLogResolution.localWitnessMap (hint : ∀ i, ∃ N, A.IsIntegralFlow i N)
    (hbinv : A.IsInvariant b) (hb0 : ∃ x, x ∉ b.support)
    (z : (hLR.localOpen hint hbinv hb0).U.toScheme) :
    A.WitnessMap (hLR.localFrame hint hbinv hb0)
      (g ((hLR.localOpen hint hbinv hb0).U.ι z)) z :=
  haveI := hLR.isIntegral
  (StableOpen.witnessMap (hLR.localOpen hint hbinv hb0) z).comp
    (blowupFrame_witnessMap hint hLR.isStable hLR.isNormalizedBlowup
      ((hLR.localOpen hint hbinv hb0).U.ι z))

/-- **The codimension of `A_V` at a point.** If the codimension of `A` at the image of a point `z` of `V` is at most `m`, so is the codimension of `A_V` at `z`. -/
theorem IsStableLogResolution.codimLEAtPoint_localFrame (hA : A.ChainConditions)
    (hbinv : A.IsInvariant b) (hb0 : ∃ x, x ∉ b.support) {m : ℕ}
    (z : (hLR.localOpen hA.integral hbinv hb0).U.toScheme)
    (h : A.CodimLEAtPoint (g ((hLR.localOpen hA.integral hbinv hb0).U.ι z)) m) :
    (hLR.localFrame hA.integral hbinv hb0).CodimLEAtPoint z m :=
  (hLR.localWitnessMap hA.integral hbinv hb0 z).codimLEAtPoint
    (hLR.chainConditions_localFrame hA hbinv hb0) (c := 0) h
    (hLR.trdeg_localFrame hA.integral hbinv hb0).le

/-- **The codimension of `A_V`.** If the codimension of `A` is at most `m`, so is the codimension of `A_V`: a point `w` of its link restricts along `V ⟶ Y ⟶ X` to a point of the link of `A`, whose centre is the image of the centre of `w`. -/
theorem IsStableLogResolution.codimLE_localFrame (hA : A.ChainConditions)
    (hbinv : A.IsInvariant b) (hb0 : ∃ x, x ∉ b.support) {m : ℕ} (h : A.CodimLE m) :
    (hLR.localFrame hA.integral hbinv hb0).CodimLE m := by
  intro w
  let ι := (hLR.localOpen hA.integral hbinv hb0).U.ι
  have hst : ∀ x, stalkIdeal (hLR.localFrame hA.integral hbinv hb0).boundary x =
      pullbackIdealAt (ι ≫ g) A.boundary x := fun x =>
    (stalkIdeal_comap (A.boundary.comap g) ι x).trans
      (pullbackIdealAt_comp_eq (stalkIdeal_comap A.boundary g) ι x).symm
  let w₀ : A.Link :=
    { toBethPoint := w.toBethPoint.comap (ι ≫ g)
      idealNorm_boundary :=
        ((w.toBethPoint.liesOver_comap _).norm_pullbackIdealAt A.boundary).symm.trans
        ((congrArg w.toBethPoint.norm (hst w.centre).symm).trans w.idealNorm_boundary) }
  have hc : w₀.centre = g (ι w.centre) := Scheme.Hom.comp_apply _ _ _
  exact hLR.codimLEAtPoint_localFrame hA hbinv hb0 w.centre (hc ▸ h w₀)

end LinkFrame

end Singularity
