/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.MaxGaussKernel
import Singularity.Link.ModelRatio

/-!
# The flows preserve the local ring at the kernel point

This file is the first half of leaf L3 of the closure frame plan for item PC.8 of Statement P on issue #1432. Let `m` be a point of the link with centre `c` and kernel point `ξ`, so that `ξ` specializes to `c`. The flows `θ_i` of the frame act on the function field `K`. We show that they preserve the local ring `𝒪_ξ`, and its maximal ideal when `m` is maximal in its level fibre.

An element `b` of the local ring at `c` has `|b|_m = 0` exactly when its image in `𝒪_ξ` is not a unit: on an affine open set around `c` this is the description of the kernel point by basic open sets. So a rational function `a / b` with `|b|_m > 0`, an element of `ratSubring`, lies in `𝒪_ξ`, and in its maximal ideal when moreover `|a|_m = 0`. By (C2) the coefficients of `θ_i(g)`, for `g` in the local ring at `c`, lie in `ratSubring`, and at a maximal point they have seminorm `0` when `|g|_m = 0`. The local ring `𝒪_ξ` is the localization of the sections of the chart `U_c` at the prime of `ξ`, and `coeffsIn_of_mul_unit` divides by the denominator.

Finally the kernel point is not on the boundary, since `|π|_m = e⁻¹ ≠ 0`.

## Main results

* `Singularity.BethPoint.seminorm_eq_zero_iff_stalkSpecializes_mem`: `|b|_w = 0` exactly when the image of `b` at the kernel point lies in the maximal ideal.
* `Singularity.BethPoint.exists_algebraMap_eq_of_mem_ratSubring`: an element of `ratSubring` lies in the local ring at the kernel point.
* `Singularity.LinkFrame.coeffsIn_top_flow_kernelPoint`: the flows preserve the local ring at the kernel point.
* `Singularity.LinkFrame.IsMaximalInFibre.coeffsIn_maximalIdeal_flow`: at a maximal point the flows preserve its maximal ideal.
* `Singularity.LinkFrame.kernelPoint_notMem_boundary`: the kernel point is not on the boundary.
-/

open AlgebraicGeometry CategoryTheory PowerSeries

universe u

namespace Singularity

namespace BethPoint

section Stalk

variable {X : Scheme.{u}} (w : BethPoint X)

/-- **Germs of seminorm `0`.** For `b` in the local ring at the centre, `|b|_w = 0` exactly when the image of `b` in the local ring at the kernel point lies in the maximal ideal. On an affine open set `V` around the centre, `b` is the germ of a section `t`, and both sides say that the kernel point is not in the basic open set of `t`. -/
theorem seminorm_eq_zero_iff_stalkSpecializes_mem (b : X.presheaf.stalk w.centre) :
    w.seminorm b = 0 ↔ (X.presheaf.stalkSpecializes w.kernelPoint_specializes).hom b ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk w.kernelPoint) := by
  obtain ⟨U, hcU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf b
  obtain ⟨_, ⟨V, hV, rfl⟩, hcV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hcU U.isOpen
  have hcV' : w.centre ∈ V := hcV
  rw [← X.presheaf.germ_res_apply (homOfLE hVU) w.centre hcV' s,
    stalkSpecializes_germ_apply hcV' w.kernelPoint_specializes, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, ← Scheme.mem_basicOpen _ _ _ (w.kernelPoint_mem hV hcV'),
    w.kernelPoint_mem_basicOpen_iff hV hcV', not_not]

end Stalk

variable {Y : Scheme.{u}} [IsIntegral Y] (w : BethPoint Y)

/-- The image in the function field does not change along the specialization of stalks from the centre to the kernel point. -/
theorem algebraMap_stalkSpecializes_kernelPoint (b : Y.presheaf.stalk w.centre) :
    algebraMap _ Y.functionField
        ((Y.presheaf.stalkSpecializes w.kernelPoint_specializes).hom b) =
      algebraMap _ Y.functionField b := by
  change (Y.presheaf.stalkSpecializes _).hom
      ((Y.presheaf.stalkSpecializes w.kernelPoint_specializes).hom b) =
    (Y.presheaf.stalkSpecializes _).hom b
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, TopCat.Presheaf.stalkSpecializes_comp]

/-- If `q b = a` with `|b|_w > 0`, then `q` is the image of an element `F` of the local ring at the kernel point, namely `a / b`, and `F` lies in the maximal ideal when `|a|_w = 0`. The image of `b` is a unit by `seminorm_eq_zero_iff_stalkSpecializes_mem`. -/
theorem exists_algebraMap_eq_of_mul_eq {q : Y.functionField} {a b : Y.presheaf.stalk w.centre}
    (hb : 0 < w.seminorm b)
    (hq : q * algebraMap _ Y.functionField b = algebraMap _ Y.functionField a) :
    ∃ F : Y.presheaf.stalk w.kernelPoint, algebraMap _ Y.functionField F = q ∧
      (w.seminorm a = 0 → F ∈ IsLocalRing.maximalIdeal _) := by
  have hu : IsUnit ((Y.presheaf.stalkSpecializes w.kernelPoint_specializes).hom b) := by
    by_contra h
    exact hb.ne' ((w.seminorm_eq_zero_iff_stalkSpecializes_mem b).2
      ((IsLocalRing.mem_maximalIdeal _).2 h))
  refine ⟨(Y.presheaf.stalkSpecializes w.kernelPoint_specializes).hom a * ↑hu.unit⁻¹, ?_,
    fun ha => Ideal.mul_mem_right _ _ ((w.seminorm_eq_zero_iff_stalkSpecializes_mem a).1 ha)⟩
  rw [map_mul, algebraMap_stalkSpecializes_kernelPoint, ← hq, mul_assoc,
    ← w.algebraMap_stalkSpecializes_kernelPoint b, ← map_mul, IsUnit.mul_val_inv, map_one,
    mul_one]

/-- **Rational functions at `w` are regular at the kernel point.** An element `a / b` of `ratSubring`, with `|b|_w > 0`, is the image of an element of the local ring at the kernel point. -/
theorem exists_algebraMap_eq_of_mem_ratSubring {q : Y.functionField} (hq : q ∈ w.ratSubring) :
    ∃ F : Y.presheaf.stalk w.kernelPoint, algebraMap _ Y.functionField F = q := by
  obtain ⟨a, b, hb, e⟩ := hq
  obtain ⟨F, hF, -⟩ := w.exists_algebraMap_eq_of_mul_eq hb e
  exact ⟨F, hF⟩

/-- An element of `ratSubring` of seminorm `0` is the image of an element of the maximal ideal of the local ring at the kernel point: if `q = a / b`, then `|a|_w = |q|_w |b|_w = 0`. -/
theorem exists_algebraMap_eq_of_ratSeminorm_eq_zero {q : w.ratSubring}
    (hq : w.ratSeminorm q = 0) :
    ∃ F ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk w.kernelPoint),
      algebraMap _ Y.functionField F = q := by
  obtain ⟨a, b, hb, e⟩ := (w.mem_ratSubring).1 q.2
  obtain ⟨F, hF, hm⟩ := w.exists_algebraMap_eq_of_mul_eq hb e
  have ha : w.seminorm a = 0 := by
    change w.ratValue q = 0 at hq
    rwa [w.ratValue_eq hb e, div_eq_zero_iff, or_iff_left hb.ne'] at hq
  exact ⟨F, hm ha, hF⟩

end BethPoint

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- For `g` in the local ring at the centre of `m`, the coefficients of `θ_i(g)` lie in the local ring at the kernel point: they lie in `ratSubring` by (C2). -/
theorem coeffsIn_top_flow_of_centre (m : A.Link) (i : Fin A.chainLength)
    (g : A.X.presheaf.stalk m.centre) :
    CoeffsIn (⊤ : Ideal (A.X.presheaf.stalk m.kernelPoint))
      (A.flow i (algebraMap _ A.X.functionField g)) := fun n => by
  obtain ⟨F, hF⟩ := m.exists_algebraMap_eq_of_mem_ratSubring (coeff_flow_mem_ratSubring m i g n)
  exact ⟨F, Submodule.mem_top, hF⟩

/-- Let `J` be an ideal of the sections of `U_c` such that `θ_i(s)` has coefficients in the ideal `I` of the local ring at the kernel point for every `s ∈ J`. Then so does `θ_i(F)` for every `F` in the image of `J`: the local ring is the localization of the sections at the prime of `ξ`, so `F = s / t` with `s ∈ J` and `t` a unit at `ξ`, and `coeffsIn_of_mul_unit` divides by `t`. -/
theorem coeffsIn_flow_of_mem_map (m : A.Link) (i : Fin A.chainLength)
    {J : Ideal Γ(A.X, A.stableOpen m.centre)} {I : Ideal (A.X.presheaf.stalk m.kernelPoint)}
    (hJ : ∀ s ∈ J, CoeffsIn I (A.flow i (algebraMap _ A.X.functionField
      ((A.X.presheaf.germ _ m.centre (A.mem_stableOpen m.centre)).hom s))))
    {F : A.X.presheaf.stalk m.kernelPoint}
    (hF : F ∈ J.map (A.X.presheaf.germ _ m.kernelPoint (A.kernelPoint_mem_stableOpen m)).hom) :
    CoeffsIn I (A.flow i (algebraMap _ A.X.functionField F)) := by
  have hξ := A.kernelPoint_mem_stableOpen m
  let _ := TopCat.Presheaf.algebra_section_stalk A.X.presheaf ⟨m.kernelPoint, hξ⟩
  have := (A.stableOpen m.centre).2.isLocalization_stalk ⟨m.kernelPoint, hξ⟩
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, e⟩ := (IsLocalization.mem_map_algebraMap_iff
    (M := (A.kernelSectionIdeal m).primeCompl) (S := A.X.presheaf.stalk m.kernelPoint)).1 hF
  have hgerm : ∀ s, algebraMap _ A.X.functionField
      ((A.X.presheaf.germ _ m.kernelPoint hξ).hom s) =
        algebraMap _ A.X.functionField
          ((A.X.presheaf.germ _ m.centre (A.mem_stableOpen m.centre)).hom s) :=
    fun s => DFunLike.congr_fun
      (sectionsToFunctionField_eq_of_mem _ hξ (A.mem_stableOpen m.centre)) s
  refine coeffsIn_of_mul_unit (IsFractionRing.injective _ _) _ (A.constantCoeff_flow i)
    (IsLocalization.map_units _ (⟨b, hb⟩ : (A.kernelSectionIdeal m).primeCompl)) e ?_ ?_
  · change CoeffsIn I (A.flow i (algebraMap _ A.X.functionField
      ((A.X.presheaf.germ _ m.kernelPoint hξ).hom a)))
    rw [hgerm]
    exact hJ a ha
  · change CoeffsIn ⊤ (A.flow i (algebraMap _ A.X.functionField
      ((A.X.presheaf.germ _ m.kernelPoint hξ).hom b)))
    rw [hgerm]
    exact coeffsIn_top_flow_of_centre m i _

/-- **The flows preserve the local ring at the kernel point.** For `F` in the local ring at the kernel point of `m`, the coefficients of `θ_i(F)` lie in that local ring. -/
theorem coeffsIn_top_flow_kernelPoint (m : A.Link) (i : Fin A.chainLength)
    (F : A.X.presheaf.stalk m.kernelPoint) :
    CoeffsIn (⊤ : Ideal (A.X.presheaf.stalk m.kernelPoint))
      (A.flow i (algebraMap _ A.X.functionField F)) :=
  coeffsIn_flow_of_mem_map m i (J := ⊤) (fun s _ => coeffsIn_top_flow_of_centre m i _)
    (by rw [Ideal.map_top]; exact Submodule.mem_top)

/-- **The kernel point is not on the boundary.** Since `|π|_m = e⁻¹ ≠ 0`, the kernel point of a point `m` of the link is not in the support of `π`. -/
theorem kernelPoint_notMem_boundary (m : A.Link) : m.kernelPoint ∉ A.boundary.support := by
  rw [← m.idealNorm_eq_zero_iff_kernelPoint_mem, m.idealNorm_boundary]
  exact (Real.exp_pos _).ne'

namespace IsMaximalInFibre

variable {m : A.Link} (hm : IsMaximalInFibre m)
include hm

/-- At a maximal point, for `g` in the local ring at the centre with `|g|_m = 0`, the coefficients of `θ_i(g)` lie in the maximal ideal of the local ring at the kernel point: they have seminorm `0` (`ratSeminorm_flowRatCoeff_eq_zero`). -/
theorem coeffsIn_maximalIdeal_flow_of_centre (i : Fin A.chainLength)
    {g : A.X.presheaf.stalk m.centre} (hg : m.seminorm g = 0) :
    CoeffsIn (IsLocalRing.maximalIdeal (A.X.presheaf.stalk m.kernelPoint))
      (A.flow i (algebraMap _ A.X.functionField g)) := fun n =>
  m.exists_algebraMap_eq_of_ratSeminorm_eq_zero (hm.ratSeminorm_flowRatCoeff_eq_zero i hg n)

/-- **At a maximal point the flows preserve the maximal ideal at the kernel point.** An element of the maximal ideal is `s / t` with `s` in the prime `Q` of the kernel point and `t ∉ Q`. The germ of `s` at the centre has seminorm `0`, so the coefficients of `θ_i(s)` lie in the maximal ideal (`coeffsIn_maximalIdeal_flow_of_centre`), and `coeffsIn_flow_of_mem_map` divides by `t`. -/
theorem coeffsIn_maximalIdeal_flow (i : Fin A.chainLength) {F : A.X.presheaf.stalk m.kernelPoint}
    (hF : F ∈ IsLocalRing.maximalIdeal _) :
    CoeffsIn (IsLocalRing.maximalIdeal (A.X.presheaf.stalk m.kernelPoint))
      (A.flow i (algebraMap _ A.X.functionField F)) := by
  have hξ := A.kernelPoint_mem_stableOpen m
  let _ := TopCat.Presheaf.algebra_section_stalk A.X.presheaf ⟨m.kernelPoint, hξ⟩
  have := (A.stableOpen m.centre).2.isLocalization_stalk ⟨m.kernelPoint, hξ⟩
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (A.kernelSectionIdeal m)
    (A.X.presheaf.stalk m.kernelPoint)] at hF
  exact coeffsIn_flow_of_mem_map m i (J := A.kernelSectionIdeal m)
    (fun s hs => hm.coeffsIn_maximalIdeal_flow_of_centre i
      ((A.mem_kernelSectionIdeal_iff m s).1 hs)) hF

end IsMaximalInFibre

end LinkFrame

end Singularity
