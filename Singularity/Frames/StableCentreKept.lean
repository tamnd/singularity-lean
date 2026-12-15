/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.DirectionData
import Singularity.Frames.StableCentre

/-!
# The kept clause at a stable centre

This file is part of item PC.9 of Statement P on issue #1432 (Volume 10, Definition 14.4 and Proposition 7.11). Let `C` be a cube frame and `R` a stable centre of `C` (`CubeFrame.IsStableCentre`): the local ring at a point `y` of the normalized blowup `f : Y ⟶ X` along a stable ideal, carried to `K(X)`. Its ring dominates the local ring at `f y` (`stalkRing_le_map_blowupFieldEquiv`), so the image `g` of a generator of the boundary at `f y` is a boundary generator at `R` (`CubeFrame.IsBoundaryGenAt`).

`R` is kept by the flows with `g` (`CubeFrame.IsKeptRing`): `g ≠ 0`; every flow `θ_i` integral of level `N` sends `q ∈ R` to a series with `g^(N m) θ_{i,m}(q) ∈ R`; if `g^n = h x` with `h, x ∈ R`, the rescaled flow of `x` is `x u` with `u` a series over `R` of constant coefficient `1`; the axes of every torus expansion keep `R`; and for `x` as before every axis sends `x` to `x u` with `u` of the same kind. These are the theorems of `Singularity.Frames.StableCentre`, carried back along `e : K(X) ≅ K(Y)`.

The generator `g` is part of the conclusion. To take any boundary generator at `R` as a hypothesis, one would need that a local subring of `K(X)` dominates the local ring of at most one point of the separated scheme `X`. For a monomial coordinate `x` of a kept chart, the hypothesis `g^n = h x` is the clause of `CubeFrame.IsKeptChart` at the point that comes with `g`.

## Main definitions

* `Singularity.LinkFrame.CubeFrame.IsBoundaryGenAt`: `g` is the image of a generator of the boundary at a point whose local ring `R` dominates.
* `Singularity.LinkFrame.CubeFrame.IsKeptRing`: `R` is kept by the flows and the torus, with a boundary generator `g`.

## Main results

* `Singularity.LinkFrame.stalkRing_le_map_blowupFieldEquiv`: the carried local ring at `y` dominates the local ring at `f y`.
* `Singularity.LinkFrame.CubeFrame.IsStableCentre.isKeptRing`: a stable centre is kept.
* `Singularity.LinkFrame.CubeFrame.DirectionData.isKeptRing_sharp`, `Singularity.LinkFrame.CubeFrame.DirectionData.isKeptRing_cell`: the rings of the charts of direction data are kept.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry PowerSeries

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {J : A.X.IdealSheafData} {Y : Scheme.{u}}
  {f : Y ⟶ A.X} [IsIntegral Y]

/-- An element of `K(X)` lies in the local ring at `y` carried along `e` exactly when `e` maps it into the local ring at `y`. -/
theorem mem_map_stalkRing_iff (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J) (y : Y)
    (q : A.X.functionField) :
    q ∈ ((stalkRing y).map (blowupFieldEquiv hJ hf).symm.toRingHom).toSubring ↔
      blowupFieldEquiv hJ hf q ∈ (algebraMap (Y.presheaf.stalk y) Y.functionField).range := by
  simp only [LocalSubring.map_toSubring, stalkRing, LocalSubring.range_toSubring, Subring.mem_map,
    RingHom.mem_range]
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨b, by simp⟩
  · rintro ⟨b, hb⟩
    exact ⟨_, ⟨b, rfl⟩, by simp [hb]⟩

/-- **The carried local ring at `y` dominates the local ring at `f y`.** The inclusion holds since `e` extends the map of local rings at `y`, and it is local since that map is local and `𝒪_{Y,y} → K(Y)` is injective. -/
theorem stalkRing_le_map_blowupFieldEquiv (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J)
    (y : Y) : stalkRing (f y) ≤ (stalkRing y).map (blowupFieldEquiv hJ hf).symm.toRingHom := by
  have hinj := IsFractionRing.injective (Y.presheaf.stalk y) Y.functionField
  have hsub : (stalkRing (f y)).toSubring ≤
      ((stalkRing y).map (blowupFieldEquiv hJ hf).symm.toRingHom).toSubring := by
    rintro _ ⟨a, rfl⟩
    rw [mem_map_stalkRing_iff, blowupFieldEquiv_algebraMap]
    exact ⟨_, rfl⟩
  refine ⟨hsub, ⟨fun u hu => ?_⟩⟩
  obtain ⟨a, ha⟩ : ∃ a, algebraMap (A.X.presheaf.stalk (f y)) A.X.functionField a = u := u.2
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  obtain ⟨b, hb⟩ := (mem_map_stalkRing_iff hJ hf y v).1 v.2
  have h1 : (u : A.X.functionField) * v = 1 := congrArg Subtype.val hv
  have h2 : algebraMap _ Y.functionField ((f.stalkMap y).hom a * b) = 1 := by
    rw [map_mul, hb, ← blowupFieldEquiv_algebraMap hJ hf y, ← map_mul, ha, h1, map_one]
  have hunit : IsUnit a := isUnit_of_map_unit (f.stalkMap y).hom a
    (isUnit_iff_exists_inv.2 ⟨b, hinj (by rw [h2, map_one])⟩)
  let φ := (algebraMap (A.X.presheaf.stalk (f y)) A.X.functionField).codRestrict
    (stalkRing (f y)).toSubring fun c => ⟨c, rfl⟩
  have hφ : φ a = u := Subtype.ext ha
  rw [← hφ]
  exact hunit.map φ

namespace CubeFrame

variable {S : Finset Patching.Var} (C : A.CubeFrame S)

/-- `g` is a boundary generator at the local subring `R`: the image of a generator `g₀` of the boundary `π` at a point `x` whose local ring `R` dominates. -/
def IsBoundaryGenAt (R : LocalSubring C.frame.X.functionField) (g : C.frame.X.functionField) :
    Prop :=
  ∃ (x : C.frame.X) (g₀ : C.frame.X.presheaf.stalk x), stalkRing x ≤ R ∧
    stalkIdeal C.frame.boundary x = Ideal.span {g₀} ∧ algebraMap _ _ g₀ = g

/-- **`R` is kept by the flows of `C`** (item PC.9, Definition 14.4), with a boundary generator `g ≠ 0` at `R`: every flow `θ_i` integral of level `N` and read at the points that `R` dominates has `g^(N m) θ_{i,m}(q) ∈ R` for `q ∈ R`; if `g^n = h x` with `h, x ∈ R`, then `∑ g^(N m) θ_{i,m}(x) T^m = x u` with `u` a series over `R` of constant coefficient `1`; the axes of every torus expansion keep `R`; and if `g^n = h x` as before, every axis of every torus expansion sends `x` to `x u` with `u` a series over `R` of constant coefficient `1` (lemma (d) of the sub-ball form of 7.15(b)). -/
def IsKeptRing (R : LocalSubring C.frame.X.functionField) : Prop :=
  ∃ g, C.IsBoundaryGenAt R g ∧ g ≠ 0 ∧
    (∀ i N, C.frame.IsIntegralFlow i N → (∀ z, stalkRing z ≤ R → z ∈ C.frame.Dom i) →
      ∀ q ∈ R.toSubring, ∀ m,
      g ^ (N * m) * coeff m (C.frame.flow i q) ∈ R.toSubring) ∧
    (∀ i N, C.frame.IsIntegralFlow i N → (∀ z, stalkRing z ≤ R → z ∈ C.frame.Dom i) →
      ∀ x ∈ R.toSubring, ∀ n, ∀ h ∈ R.toSubring,
      g ^ n = h * x → ∃ u : PowerSeries C.frame.X.functionField,
        (∀ m, coeff m u ∈ R.toSubring) ∧ constantCoeff u = 1 ∧
          PowerSeries.rescale (g ^ N) (C.frame.flow i x) = PowerSeries.C x * u) ∧
    (∀ τ, C.frame.IsTorusExpansion τ → ∀ j, ∀ q ∈ R.toSubring, ∀ m,
      coeff m ((torusAxis j).comp τ q) ∈ R.toSubring) ∧
    ∀ τ, C.frame.IsTorusExpansion τ → ∀ j, ∀ x ∈ R.toSubring, ∀ n, ∀ h ∈ R.toSubring,
      g ^ n = h * x → ∃ u : PowerSeries C.frame.X.functionField,
        (∀ m, coeff m u ∈ R.toSubring) ∧ constantCoeff u = 1 ∧
          (torusAxis j).comp τ x = PowerSeries.C x * u

variable {C}

/-- **A stable centre is kept** (item PC.9, Definition 14.4; for `N = 0`, the members of the chain of unit radius). Let `R` be the local ring at `y` of the normalized blowup along a stable ideal, carried to `K(X)`, and `g` the image of a generator of the boundary at `f y`. Then `R` dominates the local ring at `f y`, and the theorems of `Singularity.Frames.StableCentre` give the kept clause with `g`. -/
theorem IsStableCentre.isKeptRing {R : LocalSubring C.frame.X.functionField}
    (hR : C.IsStableCentre R) : C.IsKeptRing R := by
  obtain ⟨J, hJ, Y, _, f, hf, y, rfl⟩ := hR
  have hinj := IsFractionRing.injective (Y.presheaf.stalk y) Y.functionField
  have hmem := mem_map_stalkRing_iff hJ hf y
  have hof : ∀ q, q ∈ ((stalkRing y).map (blowupFieldEquiv hJ hf).symm.toRingHom).toSubring →
      ∃ F, q = (blowupFieldEquiv hJ hf).symm (algebraMap _ Y.functionField F) := fun q hq => by
    obtain ⟨F, hF⟩ := (hmem q).1 hq
    exact ⟨F, by rw [hF, RingEquiv.symm_apply_apply]⟩
  have hto : ∀ F, (blowupFieldEquiv hJ hf).symm (algebraMap _ Y.functionField F) ∈
      ((stalkRing y).map (blowupFieldEquiv hJ hf).symm.toRingHom).toSubring := fun F =>
    (hmem _).2 ⟨F, by rw [RingEquiv.apply_symm_apply]⟩
  obtain ⟨g₀, -, hg₀⟩ := C.frame.boundary_invertible (f y)
  have hg₀0 := ne_zero_of_stalkIdeal_boundary_eq hg₀
  -- `g^n = h x` puts the image of `g₀` in `√(x)`
  have hrad : ∀ (x h' : Y.presheaf.stalk y) (n : ℕ),
      algebraMap _ C.frame.X.functionField g₀ ^ n =
        (blowupFieldEquiv hJ hf).symm (algebraMap _ Y.functionField h') *
          (blowupFieldEquiv hJ hf).symm (algebraMap _ Y.functionField x) →
      (f.stalkMap y).hom g₀ ∈ (Ideal.span {x}).radical := fun x h' n hgn => by
    refine ⟨n, Ideal.mem_span_singleton'.2 ⟨h', hinj ?_⟩⟩
    have := congrArg (blowupFieldEquiv hJ hf) hgn
    rw [map_pow, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
      blowupFieldEquiv_algebraMap] at this
    rw [map_mul, map_pow, this]
  -- a series `x V` with `V(0) = 1` over `𝒪_{Y,y}`, carried back to `K(X)`
  have hunit : ∀ (x : Y.presheaf.stalk y) (V : PowerSeries (Y.presheaf.stalk y))
      (s : PowerSeries C.frame.X.functionField), constantCoeff V = 1 →
      PowerSeries.map (blowupFieldEquiv hJ hf : C.frame.X.functionField →+* Y.functionField) s =
        PowerSeries.C (algebraMap _ Y.functionField x) *
          PowerSeries.map (algebraMap (Y.presheaf.stalk y) Y.functionField) V →
      ∃ u : PowerSeries C.frame.X.functionField,
        (∀ m, coeff m u ∈ ((stalkRing y).map (blowupFieldEquiv hJ hf).symm.toRingHom).toSubring) ∧
          constantCoeff u = 1 ∧
          s = PowerSeries.C ((blowupFieldEquiv hJ hf).symm (algebraMap _ Y.functionField x)) * u :=
      fun x V s hV0 hV => by
    refine ⟨PowerSeries.map ((blowupFieldEquiv hJ hf).symm : Y.functionField →+* _)
      (PowerSeries.map (algebraMap _ Y.functionField) V), fun m => ?_, ?_, ?_⟩
    · rw [coeff_map, coeff_map]
      exact hto _
    · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_map,
        coeff_zero_eq_constantCoeff_apply, hV0, map_one, map_one]
    · ext m
      apply (blowupFieldEquiv hJ hf).injective
      have := congrArg (coeff m) hV
      simp only [coeff_map, coeff_C_mul, RingHom.coe_coe] at this
      rw [this]
      simp only [coeff_C_mul, coeff_map, map_mul, RingHom.coe_coe, RingEquiv.apply_symm_apply]
  have hle := stalkRing_le_map_blowupFieldEquiv hJ hf y
  refine ⟨algebraMap _ _ g₀, ⟨f y, g₀, hle, hg₀, rfl⟩,
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hg₀0, ?_, ?_, ?_, ?_⟩
  · intro i N hN hd q hq m
    obtain ⟨F, rfl⟩ := hof q hq
    exact (hmem _).2 (hN.blowupFieldEquiv_coeff_rescale_flow_mem hJ hf y (hd _ hle) hg₀ F m)
  · intro i N hN hd q hq n h hh hgn
    obtain ⟨x, rfl⟩ := hof q hq
    obtain ⟨h', rfl⟩ := hof h hh
    obtain ⟨V, hV0, hV⟩ := hN.exists_map_rescale_flow_eq_mul hJ hf y (hd _ hle) hg₀
      (hrad x h' n hgn)
    exact hunit x V _ hV0 hV
  · intro τ hτ j q hq m
    obtain ⟨F, rfl⟩ := hof q hq
    exact (hmem _).2 (hτ.blowupFieldEquiv_coeff_axis_mem j hJ hf y F m)
  · intro τ hτ j q hq n h hh hgn
    obtain ⟨x, rfl⟩ := hof q hq
    obtain ⟨h', rfl⟩ := hof h hh
    have hx : pullbackIdealAt f C.frame.boundary y ≤ (Ideal.span {x}).radical := by
      rw [pullbackIdealAt, hg₀, Ideal.map_span, Set.image_singleton,
        Ideal.span_singleton_le_iff_mem]
      exact hrad x h' n hgn
    obtain ⟨V, hV0, hV⟩ := hτ.exists_map_axis_eq_mul j hJ hf y hx
    exact hunit x V _ hV0 hV

/-- The ring of the chart `C♯` of direction data is kept. -/
theorem DirectionData.isKeptRing_sharp {w : A.Link} {ρ : Patching.Var → ℝ}
    {hρ : ∀ v ∈ S, -v.bound ≤ ρ v ∧ ρ v < 0} (D : C.DirectionData w ρ hρ) :
    C.IsKeptRing D.sharp.ring :=
  D.sharp_kept.1.isKeptRing

/-- The rings of the cell charts `σ_γ` of direction data are kept. -/
theorem DirectionData.isKeptRing_cell {w : A.Link} {ρ : Patching.Var → ℝ}
    {hρ : ∀ v ∈ S, -v.bound ≤ ρ v ∧ ρ v < 0} (D : C.DirectionData w ρ hρ) (γ : D.Cell) :
    C.IsKeptRing (D.cell γ).ring :=
  (D.cell_kept γ).1.isKeptRing

end CubeFrame

end LinkFrame

end Singularity
