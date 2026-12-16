/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeRegionExpansion
import Singularity.Frames.WitnessMapFrames

/-!
# The coordinates give unit series on the cube region frame

This file is part of item PC.9 of the route for Statement P on issue #1432 (step R3a). Along a witness map the normalized expansion of a coordinate `t_v` of a cube frame is still `1 + X_v + (a^(N_v) / t_v) Y_v`, with the variables renamed. On the cube region frame `a^(N_v) / t_v` lies in the local ring for every `a` in the boundary, since there `t_v` generates an ideal containing `π^(N_v)`. So the normalized expansion of `t_v` is a unit series there.

## Main results

* `Singularity.LinkFrame.CubeFrame.normalizedExpansion_coord_map`: the normalized expansion of `t_v` along a witness map.
* `Singularity.LinkFrame.CubeFrame.regionWitnessMap`: the witness map from the cube frame to the cube region frame.
* `Singularity.LinkFrame.CubeFrame.isUnitSeriesAt_regionFrame`: the normalized expansion of `t_v` is a unit series on the cube region frame.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var}

namespace CubeFrame

variable (C : A.CubeFrame S) {eS : S ↪ Fin C.frame.rank}
  (hS : ∀ a, C.weightEquiv.symm (0, a) = Function.extend eS a 0)
  {τ : C.frame.X.functionField →+* MvPowerSeries (Fin C.frame.rank) C.frame.X.functionField}
  (hτ : C.frame.IsTorusExpansion τ)

variable {A' : LinkFrame.{u} k} {y : C.frame.X} {z' : A'.X} (M : C.frame.WitnessMap A' y z')
  {τ' : A'.X.functionField →+* MvPowerSeries (Fin A'.rank) A'.X.functionField}
  (hτ' : A'.IsTorusExpansion τ')

include hS hτ hτ' in
/-- **Along a witness map** the normalized expansion of the image of `t_v` is `1 + X_v + (a^(N_v) / t_v) Y_v` with the variables renamed. -/
theorem normalizedExpansion_coord_map (v : S) (a : C.frame.X.presheaf.stalk y) :
    A'.normalizedExpansion τ' (M.φ a) (M.φ (C.frame.X.presheaf.germ ⊤ y trivial (C.coord v))) 1 =
      1 + MvPowerSeries.X (M.eTC (Sum.inl (eS v))) +
        MvPowerSeries.C (M.ι (algebraMap _ C.frame.X.functionField a) ^ ⌈(v : Patching.Var).bound⌉₊ *
          (M.ι (C.coordField v))⁻¹) * MvPowerSeries.X (M.eTC (Sum.inr (C.transIdx v))) := by
  rw [← map_one M.φ, M.normalizedExpansion_map hτ hτ', C.normalizedExpansion_coord hS hτ v a]
  simp only [map_add, map_one, map_mul, MvPowerSeries.map_X, MvPowerSeries.map_C,
    MvPowerSeries.rename_X, MvPowerSeries.rename_C, map_pow, map_inv₀]

/-- A series `1 + X_s + c X_s'` with `c` the image of a germ is a unit series. -/
theorem isUnitSeriesAt_one_add_X {B : LinkFrame.{u} k} {z : B.X} (s s' : Fin B.rank ⊕ Fin B.chainLength)
    (g : B.X.presheaf.stalk z) :
    B.IsUnitSeriesAt z (1 + MvPowerSeries.X s +
      MvPowerSeries.C (algebraMap _ B.X.functionField g) * MvPowerSeries.X s') := by
  have h : 1 + MvPowerSeries.X s +
      MvPowerSeries.C (algebraMap _ B.X.functionField g) * MvPowerSeries.X s' =
      MvPowerSeries.map (algebraMap _ B.X.functionField)
        (1 + MvPowerSeries.X s + MvPowerSeries.C g * MvPowerSeries.X s') := by
    simp only [map_add, map_one, map_mul, MvPowerSeries.map_X, MvPowerSeries.map_C]
  rw [h]
  refine ⟨fun d => ⟨_, (MvPowerSeries.coeff_map _ d _).symm⟩, 0, _, ?_,
    (MvPowerSeries.coeff_map _ 0 _).symm⟩
  simp

variable {Y : Scheme.{u}} {f : Y ⟶ C.frame.X} [IsIntegral Y]
  (hint : ∀ i, ∃ N, C.frame.IsIntegralFlow i N) (hf : IsNormalizedBlowup f C.regionIdeal)

/-- **The witness map from the cube frame to the cube region frame** at a point `z`: the witness map to the frame on the normalized blowup, followed by the witness map to its restriction. -/
noncomputable def regionWitnessMap (z : (C.regionFrame hint hf).X) :
    C.frame.WitnessMap (C.regionFrame hint hf) (f ((C.regionOpen hint hf).U.ι z)) z :=
  (StableOpen.witnessMap (C.regionOpen hint hf) z).comp
    (blowupFrame_witnessMap hint C.isStable_regionIdeal hf ((C.regionOpen hint hf).U.ι z))

/-- The witness map to the region frame sends the germ of `t_v` to the germ of its pullback. -/
theorem regionWitnessMap_φ_germ (z : (C.regionFrame hint hf).X) (v : S) :
    (C.regionWitnessMap hint hf z).φ
        (C.frame.X.presheaf.germ ⊤ (f ((C.regionOpen hint hf).U.ι z)) trivial (C.coord v)) =
      (C.regionFrame hint hf).X.presheaf.germ ⊤ z trivial
        ((C.regionOpen hint hf).U.ι.appTop (f.appTop (C.coord v))) := by
  exact (congrArg ((C.regionOpen hint hf).U.ι.stalkMap z).hom
    (Scheme.Hom.germ_stalkMap_apply f ⊤ ((C.regionOpen hint hf).U.ι z) trivial (C.coord v))).trans
    (Scheme.Hom.germ_stalkMap_apply (C.regionOpen hint hf).U.ι ⊤ z trivial (f.appTop (C.coord v)))

include hS hτ in
/-- **On the cube region frame the normalized expansion of `t_v` is a unit series.** For `a` in the boundary of the cube frame, the coefficient `a^(N_v) / t_v` lies in the local ring of the region frame, since there `t_v` generates an ideal that contains `π^(N_v)`. -/
theorem isUnitSeriesAt_regionFrame {τ' : (C.regionFrame hint hf).X.functionField →+*
      MvPowerSeries (Fin (C.regionFrame hint hf).rank) (C.regionFrame hint hf).X.functionField}
    (hτ' : (C.regionFrame hint hf).IsTorusExpansion τ') (z : (C.regionFrame hint hf).X) (v : S)
    {a : C.frame.X.presheaf.stalk (f ((C.regionOpen hint hf).U.ι z))}
    (ha : a ∈ stalkIdeal C.frame.boundary (f ((C.regionOpen hint hf).U.ι z))) :
    (C.regionFrame hint hf).IsUnitSeriesAt z ((C.regionFrame hint hf).normalizedExpansion τ'
      ((C.regionWitnessMap hint hf z).φ a) ((C.regionFrame hint hf).X.presheaf.germ ⊤ z trivial
        ((C.regionOpen hint hf).U.ι.appTop (f.appTop (C.coord v)))) 1) := by
  have hb : (blowupFrame_witnessMap hint C.isStable_regionIdeal hf
      ((C.regionOpen hint hf).U.ι z)).φ a ∈ stalkIdeal
        (C.frame.blowupFrame hint C.isStable_regionIdeal hf).boundary ((C.regionOpen hint hf).U.ι z) := by
    rw [(blowupFrame_witnessMap hint C.isStable_regionIdeal hf _).boundary_map]
    exact Ideal.mem_map_of_mem _ ha
  have hy : (C.regionOpen hint hf).U.ι z ∈ C.regionOpenSet hint hf := z.2
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1
    (C.pow_boundary_le_span_coord hint hf hy v (Ideal.pow_mem_pow hb _))
  obtain ⟨g', hg'⟩ : ∃ g' : (C.regionFrame hint hf).X.presheaf.stalk z,
      (C.regionWitnessMap hint hf z).φ a ^ ⌈(v : Patching.Var).bound⌉₊ =
        g' * (C.regionFrame hint hf).X.presheaf.germ ⊤ z trivial
          ((C.regionOpen hint hf).U.ι.appTop (f.appTop (C.coord v))) := by
    refine ⟨((C.regionOpen hint hf).U.ι.stalkMap z).hom g, ?_⟩
    have h1 := (map_pow ((C.regionOpen hint hf).U.ι.stalkMap z).hom
      ((blowupFrame_witnessMap hint C.isStable_regionIdeal hf ((C.regionOpen hint hf).U.ι z)).φ a)
        ⌈(v : Patching.Var).bound⌉₊).symm.trans
      ((congrArg ((C.regionOpen hint hf).U.ι.stalkMap z).hom hg.symm).trans
        (map_mul ((C.regionOpen hint hf).U.ι.stalkMap z).hom g _))
    exact h1.trans (congrArg (((C.regionOpen hint hf).U.ι.stalkMap z).hom g * ·)
      (Scheme.Hom.germ_stalkMap_apply (C.regionOpen hint hf).U.ι ⊤ z trivial _))
  have hn : (C.regionWitnessMap hint hf z).ι (C.coordField v) = algebraMap _ _
      ((C.regionFrame hint hf).X.presheaf.germ ⊤ z trivial
        ((C.regionOpen hint hf).U.ι.appTop (f.appTop (C.coord v)))) := by
    have : Nonempty (⊤ : C.frame.X.Opens) := ⟨⟨f ((C.regionOpen hint hf).U.ι z), trivial⟩⟩
    rw [← C.regionWitnessMap_φ_germ hint hf z v, ← (C.regionWitnessMap hint hf z).ι_algebraMap]
    exact congrArg _ (Scheme.algebraMap_germ_eq_germToFunctionField _ _ (C.coord v)).symm
  have hn0 : algebraMap _ (C.regionFrame hint hf).X.functionField
      ((C.regionFrame hint hf).X.presheaf.germ ⊤ z trivial
        ((C.regionOpen hint hf).U.ι.appTop (f.appTop (C.coord v)))) ≠ 0 := by
    rw [← hn]
    exact (map_ne_zero _).2 (C.coordField_ne_zero v)
  rw [← C.regionWitnessMap_φ_germ hint hf z v,
    C.normalizedExpansion_coord_map hS hτ (C.regionWitnessMap hint hf z) hτ' v a,
    (C.regionWitnessMap hint hf z).ι_algebraMap, hn, ← map_pow, hg', map_mul (algebraMap _ _),
    mul_inv_cancel_right₀ hn0]
  exact isUnitSeriesAt_one_add_X _ _ _

end CubeFrame

end LinkFrame

end Singularity
