/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BlowupFrame
import Singularity.Frames.CubeGaussContinuity
import Singularity.Link.AffineLink
import Singularity.Link.Blowup
import Singularity.Link.Tubes

/-!
# Continuity of the Gauss extensions on a normalized blowup

This file is the continuity half of Lemma 7.10 of Volume 10, a step of item PC.7a.4 of Statement P (the proof of P4 for the patching system `G(A)`). Let `C` be a cube frame for the variables `S` over the frame `A`, let `w` be a valuative point of the link of `A`, and let `f : Y ⟶ X_S` be the normalized blowup of `X_S` along a stable ideal `Ξ` of the frame of `C`. For log radii `ρ` in the box `cubeBox S`, write `ζ_ρ` for the Gauss extension `C.gaussExtOf w ρ` and `ζ̂_ρ` for its lift to the link of `Y`.

* The map `ρ ↦ ζ_ρ` is continuous on the box. The topology of the link is induced by the norms `|J|`. All centres of the `ζ_ρ` lie in one torus stable affine open set `U`, the inverse image of the one at the centre of `w`. So `|J|_{ζ_ρ}` is the maximum of `|g|_{ζ_ρ}` over finitely many generators `g` of `J(U)`, and each of these is continuous in `ρ` by elementwise continuity (`continuousOn_gaussValue`).
* The normalized blowup is a model of the link (`isModel_of_isStable`), so the lift `ζ_ρ ↦ ζ̂_ρ` is the inverse of the homeomorphism of Theorem 7.3.5 and is continuous. Hence `ρ ↦ |I|_{ζ̂_ρ}` is continuous on the box for every ideal sheaf `I` on `Y`.
* The open locus. For an open set `V` of `Y` the radii with the centre of `ζ̂_ρ` in `V` form a closed set. On it the norm of a section `g` of `𝒪_Y` over `V` is `|e⁻¹ g|_{ζ_ρ}`, where `e : K(X_S) ≅ K(Y)` is the isomorphism of function fields. So it is continuous there.

Stability of `Ξ` is used only as a hypothesis, and only through its support clause `hΞ.2.1`, the inclusion `V(Ξ) ⊆ V(π)`. That clause makes `f` a model of the link and the isomorphism `e` exist. The invariance and the flow bound of `IsStable` are not used.

## Main results

* `Singularity.LinkFrame.isModel_of_isStable`: the normalized blowup along a stable ideal is a model.
* `Singularity.IsModel.continuous_lift`: the lift to a model is continuous.
* `Singularity.LinkFrame.CubeFrame.continuous_gaussExtOf`: `ρ ↦ ζ_ρ` is continuous on the box.
* `Singularity.LinkFrame.CubeFrame.continuousOn_idealNorm_lift_gaussExtOf`: `ρ ↦ |I|_{ζ̂_ρ}` is continuous on the box.
* `Singularity.LinkFrame.CubeFrame.isClosed_setOf_centre_lift_mem`: the radii with centre of `ζ̂_ρ` in an open set form a closed set.
* `Singularity.LinkFrame.CubeFrame.seminorm_germ_lift_gaussExtOf`: there the norm of a section over the open set is a Gauss value on `X_S`.
* `Singularity.LinkFrame.CubeFrame.continuousOn_sectionValue_lift_gaussExtOf`: hence it is continuous there.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Topology

universe u

namespace Singularity

namespace BethPoint

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

/-- The valuation of a point is invariant under rewriting the point. -/
theorem functionFieldValuation_congr {w w' : BethPoint X} (h : w = w') (hw : w.IsValuative)
    (hw' : w'.IsValuative) (q : X.functionField) :
    w.functionFieldValuation hw q = w'.functionFieldValuation hw' q := by
  subst h
  rfl

/-- Let `f : Y ⟶ X` be a map of integral schemes and `e : K(X) → K(Y)` a map of fields that extends the map of local rings at the centre of a point `v` of `Y`. If the restriction of `v` to `X` is valuative and `b` in the local ring of `Y` has image `e q` in `K(Y)`, then `|q|` at the restriction is `|b|_v`. Write `q = a / s` with `a`, `s` in the local ring of `X`; then `b f^* s = f^* a`. -/
theorem functionFieldValuation_comap_eq (f : Y ⟶ X) (v : BethPoint Y)
    (hv : (v.comap f).IsValuative) (e : X.functionField →+* Y.functionField)
    (he : ∀ a, e (algebraMap (X.presheaf.stalk (f v.centre)) X.functionField a) =
      algebraMap _ Y.functionField ((f.stalkMap v.centre).hom a))
    (q : X.functionField) (b : Y.presheaf.stalk v.centre)
    (hb : algebraMap _ Y.functionField b = e q) :
    ((v.comap f).functionFieldValuation hv q : ℝ) = v.seminorm b := by
  obtain ⟨a, s, hs, rfl⟩ :=
    IsFractionRing.div_surjective (A := X.presheaf.stalk (v.comap f).centre) q
  have hsv : v.seminorm ((f.stalkMap v.centre).hom s) ≠ 0 := fun h =>
    nonZeroDivisors.ne_zero hs (hv s h)
  have hab : b * (f.stalkMap v.centre).hom s = (f.stalkMap v.centre).hom a := by
    refine IsFractionRing.injective (Y.presheaf.stalk v.centre) Y.functionField ?_
    rw [map_mul, hb, ← he s, ← he a, ← map_mul]
    exact congrArg e (div_mul_cancel₀ _ ((map_ne_zero_iff _
      (IsFractionRing.injective _ X.functionField)).2 (nonZeroDivisors.ne_zero hs)))
  rw [map_div₀, NNReal.coe_div, functionFieldValuation_algebraMap,
    functionFieldValuation_algebraMap]
  exact (div_eq_iff hsv).2 ((congrArg v.seminorm hab).symm.trans (map_mul v.seminorm _ _))

end BethPoint

namespace IsModel

variable {X Y : Scheme.{u}} {p : Y ⟶ X} {π : X.IdealSheafData}

/-- The lift `L(X, π) → L(Y, π 𝒪_Y)` to a model is continuous: it is the inverse of the homeomorphism of Theorem 7.3.5. -/
theorem continuous_lift [CompactSpace X] [IsLocallyNoetherian X] (hp : IsModel p π) :
    Continuous (LinkPoint.lift hp) := by
  have h : LinkPoint.lift hp = hp.comapHomeomorph.symm := funext fun w =>
    hp.comapHomeomorph.injective <| by
      rw [hp.comapHomeomorph.apply_symm_apply, comapHomeomorph_apply, LinkPoint.comap_lift]
  rw [h]
  exact hp.comapHomeomorph.symm.continuous

end IsModel

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- The normalized blowup of `X` along a stable ideal is a model of the link of `A`. Only the support clause `V(J) ⊆ V(π)` of stability is used: the boundary is invertible, so its support has empty interior, and `X` is regular off it. -/
theorem isModel_of_isStable {Y : Scheme.{u}} {f : Y ⟶ A.X} {J : A.X.IdealSheafData}
    (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J) : IsModel f A.boundary := by
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.toBase
  exact hf.isModel (fun _ hx => hJ.2.1 hx)
    (A.boundary.support.isClosed.isNowhereDense_iff.1
      (isNowhereDense_support_of_invertible A.boundary_invertible))
    (Set.compl_subset_comm.1 A.regular_off_boundary)

end LinkFrame

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var} (C : A.CubeFrame S)

/-- The centre of every Gauss extension of `w` lies in the torus stable affine open set at a point `z` over the centre of `w`, the inverse image of the one at the centre of `w`. -/
theorem centre_gaussExtOf_mem {w : A.Link} {z : C.frame.X} (hz : C.proj z = w.centre)
    (ρ : Patching.Var → ℝ) (hρ : ∀ v ∈ S, -v.bound ≤ ρ v ∧ ρ v < 0) :
    (C.gaussExtOf w ρ hρ).centre ∈ (C.frame.stableOpen z : C.frame.X.Opens) := by
  obtain ⟨h, -⟩ := C.gaussExt_liesOver w (fun v => ρ v) fun v => hρ v v.2
  rw [C.stableOpen_eq z]
  have h' : C.proj (C.gaussExtOf w ρ hρ).centre = w.centre := h
  show C.proj (C.gaussExtOf w ρ hρ).centre ∈ (A.stableOpen (C.proj z) : A.X.Opens)
  rw [hz, h']
  exact A.mem_stableOpen w.centre

/-- Lemma 7.10, continuity of the Gauss extensions: `ρ ↦ ζ_ρ` is continuous on the box. For an ideal sheaf `J`, `|J|_{ζ_ρ}` is the maximum of `|g|_{ζ_ρ}` over finitely many generators `g` of `J(U)` on one affine open set `U` that contains all the centres. -/
theorem continuous_gaussExtOf {w : A.Link} (hw : w.toBethPoint.IsValuative) :
    Continuous fun ρ : cubeBox S => C.gaussExtOf w ρ ρ.2 := by
  have : LocallyOfFiniteType C.frame.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian C.frame.X := LocallyOfFiniteType.isLocallyNoetherian C.frame.toBase
  have hind : IsInducing fun (u : C.frame.Link) (J : C.frame.X.IdealSheafData) => u.idealNorm J :=
    ⟨rfl⟩
  refine hind.continuous_iff.2 (continuous_pi fun J => continuous_iff_continuousAt.2 fun ρ₀ => ?_)
  show ContinuousAt (fun ρ : cubeBox S => (C.gaussExtOf w ρ ρ.2).idealNorm J) ρ₀
  obtain ⟨hz, -⟩ := C.gaussExt_liesOver w (fun v => ρ₀.1 v) fun v => ρ₀.2 v v.2
  have hz' : C.proj (C.gaussExtOf w ρ₀ ρ₀.2).centre = w.centre := hz
  generalize (C.gaussExtOf w ρ₀ ρ₀.2).centre = z at hz'
  have hU := fun ρ : cubeBox S => C.centre_gaussExtOf_mem hz' ρ ρ.2
  obtain ⟨s, hne, hs⟩ := BethPoint.exists_idealNorm_eq_sup' (C.frame.stableOpen z) J
  have hcont : Continuous fun ρ : cubeBox S => s.sup' hne fun g =>
      C.gaussValue hw (sectionsToFunctionField _ z (C.frame.mem_stableOpen z) g) ρ :=
    Continuous.finset_sup'_apply hne fun g _ =>
      continuousOn_iff_continuous_domRestrict.1 (C.continuousOn_gaussValue (hw := hw)
        (f := sectionsToFunctionField _ z (C.frame.mem_stableOpen z) g))
  refine (hcont.congr fun ρ => ?_).continuousAt
  rw [hs (C.gaussExtOf w ρ ρ.2).toBethPoint (hU ρ)]
  refine Finset.sup'_congr hne rfl fun g _ => ?_
  rw [C.gaussValue_of_mem (hw := hw) (hρ := ρ.2), BethPoint.sectionValue_of_mem (hU ρ)]
  exact BethPoint.functionFieldValuation_sectionsToFunctionField _ _ _ (hU ρ) g

variable {w : A.Link} (hw : w.toBethPoint.IsValuative) {Y : Scheme.{u}} {f : Y ⟶ C.frame.X}
  {Ξ : C.frame.X.IdealSheafData} (hΞ : C.frame.IsStable Ξ) (hf : IsNormalizedBlowup f Ξ)

include hw in
open Classical in
/-- Lemma 7.10, continuity: for an ideal sheaf `I` on the normalized blowup `Y` along a stable ideal, `ρ ↦ |I|_{ζ̂_ρ}` is continuous on the box, where `ζ̂_ρ` is the lift of the Gauss extension `ζ_ρ` to the link of `Y`. -/
theorem continuousOn_idealNorm_lift_gaussExtOf (I : Y.IdealSheafData) :
    ContinuousOn (fun ρ => if hρ : ρ ∈ cubeBox S then
      (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ hρ)).idealNorm I
      else 0) (cubeBox S) := by
  have : LocallyOfFiniteType C.frame.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian C.frame.X := LocallyOfFiniteType.isLocallyNoetherian C.frame.toBase
  rw [continuousOn_iff_continuous_domRestrict]
  refine ((LinkPoint.continuous_idealNorm I).comp ((IsModel.continuous_lift
    (C.frame.isModel_of_isStable hΞ hf)).comp (C.continuous_gaussExtOf hw))).congr fun ρ => ?_
  show _ = if hρ : ρ.1 ∈ cubeBox S then
    (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ.1 hρ)).idealNorm I else 0
  rw [dite_eq_left ρ.2]
  rfl

include hw in
/-- The radii in the box at which the centre of the lift `ζ̂_ρ` lies in an open set `V` of `Y` form a closed set. -/
theorem isClosed_setOf_centre_lift_mem (V : Y.Opens) :
    IsClosed {ρ : cubeBox S |
      (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ ρ.2)).centre ∈ V} := by
  have : LocallyOfFiniteType C.frame.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian C.frame.X := LocallyOfFiniteType.isLocallyNoetherian C.frame.toBase
  have := (C.frame.isModel_of_isStable hΞ hf).isProper
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  exact (LinkPoint.isClosed_tube_of_isOpen V.isOpen).preimage
    ((IsModel.continuous_lift _).comp (C.continuous_gaussExtOf hw))

/-- On the open locus: if the centre of `ζ̂_ρ` lies in an open set `V` of `Y`, then the norm at `ζ̂_ρ` of a section `g` of `𝒪_Y` over `V` is the Gauss value at `ρ` of `e⁻¹ g`, for the isomorphism `e : K(X_S) ≅ K(Y)`. -/
theorem seminorm_germ_lift_gaussExtOf [IsIntegral Y] {V : Y.Opens} {y₀ : Y} (hy₀ : y₀ ∈ V)
    (g : Γ(Y, V)) {ρ : Patching.Var → ℝ} (hρ : ρ ∈ cubeBox S)
    (hc : (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ hρ)).centre ∈ V) :
    (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ hρ)).seminorm
        (Y.presheaf.germ V _ hc g) =
      C.gaussValue hw ((blowupFieldEquiv hΞ hf).symm (sectionsToFunctionField V y₀ hy₀ g)) ρ := by
  set u := LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ hρ)
  have hu : u.toBethPoint.comap f = (C.gaussExtOf w ρ hρ).toBethPoint :=
    congrArg LinkPoint.toBethPoint (LinkPoint.comap_lift _ _)
  have hv : (u.toBethPoint.comap f).IsValuative := hu ▸ C.isValuative_gaussExtOf hw ρ hρ
  have : Nonempty V := ⟨⟨y₀, hy₀⟩⟩
  rw [C.gaussValue_of_mem (hw := hw) (hρ := hρ), ← BethPoint.functionFieldValuation_congr hu hv]
  refine (BethPoint.functionFieldValuation_comap_eq f u.toBethPoint hv
    (blowupFieldEquiv hΞ hf : C.frame.X.functionField →+* Y.functionField)
    (blowupFieldEquiv_algebraMap hΞ hf u.centre) _ _ ?_).symm
  rw [RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply, sectionsToFunctionField_apply,
    ← sectionsToFunctionField_apply V u.centre hc]
  rfl

include hw in
/-- On the open locus the norm `ρ ↦ |g|_{ζ̂_ρ}` of a section `g` of `𝒪_Y` over an open set `V` is continuous: it agrees with a Gauss value on `X_S`. -/
theorem continuousOn_sectionValue_lift_gaussExtOf [IsIntegral Y] (V : Y.Opens) (g : Γ(Y, V)) :
    ContinuousOn (fun ρ : cubeBox S => BethPoint.sectionValue V
      (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ ρ.2)).toBethPoint g)
      {ρ : cubeBox S |
        (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ ρ.2)).centre ∈ V} := by
  intro ρ₀ hρ₀
  rw [Set.mem_ofPred_eq] at hρ₀
  have h := continuousOn_iff_continuous_domRestrict.1 (C.continuousOn_gaussValue (hw := hw)
    (f := (blowupFieldEquiv hΞ hf).symm (sectionsToFunctionField V _ hρ₀ g)))
  refine (h.continuousAt.continuousWithinAt).congr (fun ρ hρ => ?_) ?_
  · rw [Set.mem_ofPred_eq] at hρ
    rw [BethPoint.sectionValue_of_mem hρ]
    exact C.seminorm_germ_lift_gaussExtOf hw hΞ hf hρ₀ g ρ.2 hρ
  · rw [BethPoint.sectionValue_of_mem hρ₀]
    exact C.seminorm_germ_lift_gaussExtOf hw hΞ hf hρ₀ g ρ₀.2 hρ₀

end LinkFrame.CubeFrame

end Singularity
