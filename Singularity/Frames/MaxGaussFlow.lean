/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ChainConditionsClosure
import Singularity.Frames.MaxGaussKernel
import Singularity.Link.ModelRatio

/-!
# The flows induced at the kernel point of a maximal point

This file is leaf L3 of the closure frame plan for item PC.8 of Statement P on issue #1432. Let `m` be a point of the link with centre `c` and kernel point `ξ`, so that `ξ` specializes to `c`. The flows `θ_i` of the frame act on the function field `K`. We show that they preserve the local ring `𝒪_ξ`, and its maximal ideal when `m` is maximal in its level fibre.

An element `b` of the local ring at `c` has `|b|_m = 0` exactly when its image in `𝒪_ξ` is not a unit: on an affine open set around `c` this is the description of the kernel point by basic open sets. So a rational function `a / b` with `|b|_m > 0`, an element of `ratSubring`, lies in `𝒪_ξ`, and in its maximal ideal when moreover `|a|_m = 0`. By (C2) the coefficients of `θ_i(g)`, for `g` in the local ring at `c`, lie in `ratSubring`, and at a maximal point they have seminorm `0` when `|g|_m = 0`. The local ring `𝒪_ξ` is the localization of the sections of the chart `U_c` at the prime of `ξ`, and `coeffsIn_of_mul_unit` divides by the denominator.

So `θ_i` restricts to a ring map `Θ_i : 𝒪_ξ → 𝒪_ξ⟦T⟧`. At a maximal point, for a surjective ring map `φ` from `𝒪_ξ` onto a field `L`, the kernel of `φ` is the maximal ideal, and `Θ_i` descends to a ring map `θ^L_i : L → L⟦T⟧` with constant coefficient the identity. It is determined by a scaled clause: for `a, g ∈ 𝒪_ξ`, the element `a^(N n) θ_{i,n}(g)` of `K` is the image of some `h ∈ 𝒪_ξ` with `φ(a)^(N n) θ^L_{i,n}(φ(g)) = φ(h)`, and any other ring map with this property for `φ(a) ≠ 0` is `θ^L_i`. If `θ_i` is a coaction of a group law `X + Y + c X Y` with `c` regular at `ξ`, so is `θ^L_i`.

Finally the kernel point is not on the boundary, since `|π|_m = e⁻¹ ≠ 0`.

## Main results

* `Singularity.BethPoint.seminorm_eq_zero_iff_stalkSpecializes_mem`: `|b|_w = 0` exactly when the image of `b` at the kernel point lies in the maximal ideal.
* `Singularity.BethPoint.exists_algebraMap_eq_of_mem_ratSubring`: an element of `ratSubring` lies in the local ring at the kernel point.
* `Singularity.LinkFrame.coeffsIn_top_flow_kernelPoint`: the flows preserve the local ring at the kernel point.
* `Singularity.LinkFrame.IsMaximalInFibre.coeffsIn_maximalIdeal_flow`: at a maximal point the flows preserve its maximal ideal.
* `Singularity.LinkFrame.kernelPoint_notMem_boundary`: the kernel point is not on the boundary.
* `Singularity.LinkFrame.IsMaximalInFibre.kernelFlow`: the flow induced on a field quotient of the local ring at the kernel point.
* `Singularity.LinkFrame.IsMaximalInFibre.kernelFlow_unique`: the induced flow is determined by the scaled clause.
* `Singularity.LinkFrame.IsMaximalInFibre.isGroupLawCoaction_kernelFlow`: the induced flow is a coaction of the induced group law.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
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

/-- The series over the local ring `𝒪_ξ` at the kernel point are isomorphic to their image in `K⟦T⟧`, since `𝒪_ξ → K` is injective. -/
noncomputable def kernelSeriesEquiv (m : A.Link) :
    PowerSeries (A.X.presheaf.stalk m.kernelPoint) ≃+*
      (PowerSeries.map (algebraMap (A.X.presheaf.stalk m.kernelPoint) A.X.functionField)).range :=
  RingEquiv.ofBijective
    (PowerSeries.map (algebraMap (A.X.presheaf.stalk m.kernelPoint)
      A.X.functionField)).rangeRestrict
    ⟨fun _ _ h => PowerSeries.map_injective _ (IsFractionRing.injective _ _)
      (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩

/-- The flow `θ_i` on `𝒪_ξ`, with values in the image of `𝒪_ξ⟦T⟧` (`coeffsIn_top_flow_kernelPoint`). -/
noncomputable def kernelFlowRange (m : A.Link) (i : Fin A.chainLength) :
    A.X.presheaf.stalk m.kernelPoint →+*
      (PowerSeries.map (algebraMap (A.X.presheaf.stalk m.kernelPoint) A.X.functionField)).range :=
  ((A.flow i).comp (algebraMap (A.X.presheaf.stalk m.kernelPoint) A.X.functionField)).codRestrict
    _ fun F => coeffsIn_top_iff.1 (coeffsIn_top_flow_kernelPoint m i F)

/-- **The flow on the local ring at the kernel point.** The coefficients of `θ_i(F)` lie in the local ring `𝒪_ξ` at the kernel point for `F ∈ 𝒪_ξ` (`coeffsIn_top_flow_kernelPoint`), and `𝒪_ξ → K` is injective, so `θ_i` restricts to a ring map `Θ_i : 𝒪_ξ → 𝒪_ξ⟦T⟧`. -/
noncomputable def kernelFlowLift (m : A.Link) (i : Fin A.chainLength) :
    A.X.presheaf.stalk m.kernelPoint →+* PowerSeries (A.X.presheaf.stalk m.kernelPoint) :=
  (kernelSeriesEquiv m).symm.toRingHom.comp (kernelFlowRange m i)

/-- The image of `Θ_i(F)` in `K⟦T⟧` is `θ_i(F)`. -/
theorem map_kernelFlowLift (m : A.Link) (i : Fin A.chainLength)
    (F : A.X.presheaf.stalk m.kernelPoint) :
    PowerSeries.map (algebraMap _ A.X.functionField) (kernelFlowLift m i F) =
      A.flow i (algebraMap _ A.X.functionField F) :=
  congrArg Subtype.val ((kernelSeriesEquiv m).apply_symm_apply (kernelFlowRange m i F))

theorem algebraMap_coeff_kernelFlowLift (m : A.Link) (i : Fin A.chainLength)
    (F : A.X.presheaf.stalk m.kernelPoint) (n : ℕ) :
    algebraMap _ A.X.functionField (coeff n (kernelFlowLift m i F)) =
      coeff n (A.flow i (algebraMap _ A.X.functionField F)) := by
  rw [← map_kernelFlowLift, coeff_map]

/-- The constant coefficient of `Θ_i(F)` is `F`, by `constantCoeff_flow`. -/
theorem constantCoeff_kernelFlowLift (m : A.Link) (i : Fin A.chainLength)
    (F : A.X.presheaf.stalk m.kernelPoint) : constantCoeff (kernelFlowLift m i F) = F :=
  IsFractionRing.injective _ A.X.functionField (by
    rw [← coeff_zero_eq_constantCoeff_apply, algebraMap_coeff_kernelFlowLift,
      coeff_zero_eq_constantCoeff_apply, A.constantCoeff_flow])

/-- **`Θ_i` is a coaction.** If `θ_i` is a coaction of `X + Y + c X Y` with `c` the image of `c₀ ∈ 𝒪_ξ`, then `Θ_i` satisfies the coaction identity for `c₀`, since both sides have the same image in `K`. -/
theorem coeff_kernelFlowLift_coeff (m : A.Link) (i : Fin A.chainLength)
    {c : A.X.functionField} (hθ : IsGroupLawCoaction (A.flow i) c)
    {c₀ : A.X.presheaf.stalk m.kernelPoint} (hc : algebraMap _ A.X.functionField c₀ = c)
    (g : A.X.presheaf.stalk m.kernelPoint) (p q : ℕ) :
    coeff p (kernelFlowLift m i (coeff q (kernelFlowLift m i g))) =
      ∑ n ∈ Finset.range (p + q + 1), coeff n (kernelFlowLift m i g) *
        ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C c₀ * MvPolynomial.X 0 *
          MvPolynomial.X 1 : MvPolynomial (Fin 2) _) ^ n).coeff
          (Finsupp.single 0 p + Finsupp.single 1 q) := by
  subst hc
  refine IsFractionRing.injective _ A.X.functionField ?_
  rw [algebraMap_coeff_kernelFlowLift, algebraMap_coeff_kernelFlowLift, hθ, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, algebraMap_coeff_kernelFlowLift, coeff_groupLaw_map]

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

/-- At a maximal point, `Θ_i` sends the maximal ideal of `𝒪_ξ` to series with coefficients in it. -/
theorem coeff_kernelFlowLift_mem (i : Fin A.chainLength) {F : A.X.presheaf.stalk m.kernelPoint}
    (hF : F ∈ IsLocalRing.maximalIdeal _) (n : ℕ) :
    coeff n (kernelFlowLift m i F) ∈ IsLocalRing.maximalIdeal _ := by
  obtain ⟨y, hy, e⟩ := hm.coeffsIn_maximalIdeal_flow i hF n
  rw [← algebraMap_coeff_kernelFlowLift] at e
  rwa [← IsFractionRing.injective _ A.X.functionField e]

variable {L : Type*} [Field L] (i : Fin A.chainLength)
  (φ : A.X.presheaf.stalk m.kernelPoint →+* L) (hφ : Function.Surjective φ)

/-- **The flow induced on a residue field of the kernel point.** For a surjective ring map `φ` from `𝒪_ξ` onto a field `L`, the kernel of `φ` is the maximal ideal, which `Θ_i` preserves at a maximal point. So `Θ_i` descends to a ring map `θ^L_i : L → L⟦T⟧` with `θ^L_i ∘ φ = φ ∘ Θ_i`. -/
noncomputable def kernelFlow : L →+* PowerSeries L :=
  RingHom.liftOfSurjective φ hφ ⟨(PowerSeries.map φ).comp (kernelFlowLift m i), fun x hx => by
    have hk := IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective φ hφ)
    rw [hk] at hx
    rw [RingHom.mem_ker, RingHom.comp_apply]
    ext n
    rw [coeff_map, map_zero, ← RingHom.mem_ker, hk]
    exact hm.coeff_kernelFlowLift_mem i hx n⟩

theorem kernelFlow_apply (F : A.X.presheaf.stalk m.kernelPoint) :
    hm.kernelFlow i φ hφ (φ F) = PowerSeries.map φ (kernelFlowLift m i F) :=
  RingHom.liftOfSurjective_comp_apply φ hφ _ F

/-- The constant coefficient of `θ^L_i` is the identity. -/
theorem constantCoeff_kernelFlow (x : L) : constantCoeff (hm.kernelFlow i φ hφ x) = x := by
  obtain ⟨F, rfl⟩ := hφ x
  rw [kernelFlow_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_kernelFlowLift]

/-- **The scaled clause.** For `a, g ∈ 𝒪_ξ` and all `N, n` there is `h ∈ 𝒪_ξ` with `a^(N n) θ_{i,n}(g) = h` in `K` and `φ(a)^(N n) θ^L_{i,n}(φ(g)) = φ(h)`. -/
theorem coeff_kernelFlow_scaled (a g : A.X.presheaf.stalk m.kernelPoint) (N n : ℕ) :
    ∃ h : A.X.presheaf.stalk m.kernelPoint,
      algebraMap _ A.X.functionField a ^ (N * n) * coeff n (A.flow i (algebraMap _ _ g)) =
          algebraMap _ A.X.functionField h ∧
        φ a ^ (N * n) * coeff n (hm.kernelFlow i φ hφ (φ g)) = φ h :=
  ⟨a ^ (N * n) * coeff n (kernelFlowLift m i g),
    by rw [map_mul, map_pow, algebraMap_coeff_kernelFlowLift],
    by rw [kernelFlow_apply, coeff_map, map_mul, map_pow]⟩

/-- **Uniqueness.** If `φ(a) ≠ 0`, a ring map `θ' : L → L⟦T⟧` that satisfies the scaled clause for `a` and some `N` is `θ^L_i`: the two elements `h` agree in `𝒪_ξ`, and `φ(a)^(N n)` cancels in the field `L`. -/
theorem kernelFlow_unique {a : A.X.presheaf.stalk m.kernelPoint} (ha : φ a ≠ 0) {N : ℕ}
    {θ' : L →+* PowerSeries L}
    (hθ' : ∀ (g : A.X.presheaf.stalk m.kernelPoint) (n : ℕ),
      ∃ h : A.X.presheaf.stalk m.kernelPoint,
      algebraMap _ A.X.functionField a ^ (N * n) * coeff n (A.flow i (algebraMap _ _ g)) =
          algebraMap _ A.X.functionField h ∧ φ a ^ (N * n) * coeff n (θ' (φ g)) = φ h) :
    θ' = hm.kernelFlow i φ hφ := by
  refine RingHom.ext fun x => ?_
  obtain ⟨g, rfl⟩ := hφ x
  ext n
  obtain ⟨h, h1, h2⟩ := hθ' g n
  obtain ⟨h', h1', h2'⟩ := hm.coeff_kernelFlow_scaled i φ hφ a g N n
  exact mul_left_cancel₀ (pow_ne_zero _ ha) (h2.trans ((congrArg φ
    (IsFractionRing.injective _ A.X.functionField (h1.symm.trans h1'))).trans h2'.symm))

/-- **The induced flow is a coaction.** If `θ_i` is a coaction of `X + Y + c X Y` with `c` the image of `c₀ ∈ 𝒪_ξ`, then `θ^L_i` is a coaction of `X + Y + φ(c₀) X Y`. -/
theorem isGroupLawCoaction_kernelFlow {c : A.X.functionField}
    (hθ : IsGroupLawCoaction (A.flow i) c) {c₀ : A.X.presheaf.stalk m.kernelPoint}
    (hc : algebraMap _ A.X.functionField c₀ = c) :
    IsGroupLawCoaction (hm.kernelFlow i φ hφ) (φ c₀) := by
  intro x p q
  obtain ⟨g, rfl⟩ := hφ x
  rw [kernelFlow_apply, coeff_map, kernelFlow_apply, coeff_map,
    coeff_kernelFlowLift_coeff m i hθ hc, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, coeff_map, coeff_groupLaw_map]

end IsMaximalInFibre

end LinkFrame

end Singularity
