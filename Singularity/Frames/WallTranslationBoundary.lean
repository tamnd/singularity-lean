/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.BoundarySection
import Singularity.Control.TaylorData
import Singularity.Frames.WallStableGauss

/-!
# Taylor maps at boundary sections

This file proves the input of the first case of part (A) of item PC.4s.3c of issue #1432 (comment 7649392215). In that case the slope `λ` of the rescaled translation is `r / s`, where `r` and `s` are boundary sections at the point `z`, and the comparison of Taylor coefficients (`TaylorData.coeff_mem_span_coeff`) asks that a Taylor map `τ` sends `r` to `r U` and `s` to `s V` with `U` and `V` units. The slope of the rescaled flow `∑ G^(N m) θ_m T^m` is `G^N / t_v`, where `G` is the image of a generator of the boundary `π` and `t_v` is a coordinate of the cube frame, and both are boundary sections for the cube boundary `π_S = π ∏ t_v`.

**Units times monomials** (`TaylorData.IsTaylorMap.exists_oneUnits_unit_mul_mono`). If `x = u e^a` with `u` a unit, then `τ(x) = τ(u) e^a ∏ (1 + X_i)^(a_i) = x U` with `U = u⁻¹ τ(u) ∏ (1 + X_i)^(a_i)`, a unit with constant coefficient `1`.

**Boundary sections** (`LogChart.exists_oneUnits_of_le_radical`). If `P ⊆ √(g)` for the ideal `P` of a log chart in prime characteristic, then `g = u e^a` by Lemma 9.1.8 (`LogChart.exists_eq_unit_mul_mono`), so `τ(g) = g U`. This holds for every `g` with `P ⊆ √(g)`; no other property of `g` is used, and the case of a unit `g` is included.

**The cube boundary** (`LinkFrame.CubeFrame.exists_oneUnits_rescale`). The ideal `π_S 𝒪_{Z,z} = G ∏ t_v 𝒪_{Z,z}` lies in `G 𝒪_{Z,z}` and in `t_v 𝒪_{Z,z}`, so `G^N` and `t_v` are boundary sections, and `t_v ≠ 0` in `𝒪_{Z,z}` when `ρ` is compatible with a map of function fields.

## Main results

* `Singularity.TaylorData.IsTaylorMap.exists_oneUnits_unit_mul_mono`: `τ(u e^a) = u e^a U`.
* `Singularity.LogChart.exists_oneUnits_of_le_radical`: `τ(g) = g U` for a boundary section `g`.
* `Singularity.LinkFrame.CubeFrame.pullbackIdealAt_cubeBoundary_le_radical_coord`: the coordinate `t_v` is a boundary section for `π_S 𝒪_{Z,z}`.
* `Singularity.LinkFrame.CubeFrame.stalkMap_germ_coord_ne_zero`: `t_v ≠ 0` in `𝒪_{Z,z}`.
* `Singularity.LinkFrame.CubeFrame.exists_oneUnits_rescale`: `τ(G^N) = G^N U` and `τ(t_v) = t_v V`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

namespace TaylorData

variable {R : Type*} [CommRing R] {D : TaylorData R} {τ : R →+* MvPowerSeries D.Vars R}

/-- **Units times monomials.** A Taylor map sends `x = u e^a`, with `u` a unit, to `x U` with `U` a unit of constant coefficient `1`. -/
theorem IsTaylorMap.exists_oneUnits_unit_mul_mono (hτ : D.IsTaylorMap τ) (u : Rˣ) (a : D.monoid) :
    ∃ U ∈ oneUnits D.Vars R, τ (u * D.mono a) =
      MvPowerSeries.C ((u : R) * D.mono a) * (U : MvPowerSeries D.Vars R) := by
  have h : MvPowerSeries.C (u : R) * MvPowerSeries.C ((u⁻¹ : Rˣ) : R) =
      (1 : MvPowerSeries D.Vars R) := by
    rw [← map_mul, Units.mul_inv, map_one]
  refine ⟨Units.map (MvPowerSeries.C : R →+* MvPowerSeries D.Vars R) u⁻¹ *
    Units.map τ u * monoUnit Sum.inl (a : Fin D.rank → ℤ), MonoidHom.mem_ker.mpr (Units.ext ?_), ?_⟩
  · simp only [Units.coe_map, Units.val_mul, Units.val_one, MonoidHom.coe_ofClass, map_mul,
      MvPowerSeries.constantCoeff_C, hτ.constantCoeff_eq, constantCoeff_monoUnit, mul_one,
      Units.inv_mul]
  · simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, map_mul, hτ.map_mono]
    linear_combination (-(τ u * MvPowerSeries.C (D.mono a) *
      ((monoUnit Sum.inl (a : Fin D.rank → ℤ) : (MvPowerSeries D.Vars R)ˣ) :
        MvPowerSeries D.Vars R))) * h

/-- `τ(x) = x U` gives `τ(x^n) = x^n U^n`. -/
theorem exists_oneUnits_pow {σ : Type*} {φ : R →+* MvPowerSeries σ R} {x : R}
    (h : ∃ U ∈ oneUnits σ R, φ x = MvPowerSeries.C x * (U : MvPowerSeries σ R)) (n : ℕ) :
    ∃ U ∈ oneUnits σ R, φ (x ^ n) = MvPowerSeries.C (x ^ n) * (U : MvPowerSeries σ R) := by
  obtain ⟨U, hU, hx⟩ := h
  exact ⟨U ^ n, pow_mem hU n, by rw [map_pow, hx, mul_pow, map_pow, Units.val_pow_eq_pow_val]⟩

end TaylorData

namespace LogChart

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {P : Ideal R}
  {C : LogChart R P} {s : ℕ} {b : Fin s → R} {τ : R →+* MvPowerSeries (C.TaylorVars s) R}

/-- **Boundary sections.** In prime characteristic `p`, a log Taylor map sends every `g` with `P ⊆ √(g)` to `g U` with `U` a unit of constant coefficient `1`. -/
theorem exists_oneUnits_of_le_radical {p : ℕ} [Fact p.Prime] (hp : (p : R) = 0)
    (hτ : IsLogTaylorMap C b τ) {g : R} (hP : P ≤ (Ideal.span {g}).radical) :
    ∃ U ∈ oneUnits (C.TaylorVars s) R, τ g = MvPowerSeries.C g * (U : MvPowerSeries _ R) := by
  obtain ⟨u, a, rfl⟩ := C.exists_eq_unit_mul_mono hp hP
  exact hτ.isTaylorMap.exists_oneUnits_unit_mul_mono u a

end LogChart

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {Z : Scheme.{u}}

/-- The coordinate `t_v` is a boundary section for the cube boundary: the ideal `π_S 𝒪_{Z,z} = G ∏ t_w 𝒪_{Z,z}` lies in `t_v 𝒪_{Z,z}`. -/
theorem CubeFrame.pullbackIdealAt_cubeBoundary_le_radical_coord {S : Finset Patching.Var}
    (C : A.CubeFrame S) (ρ : Z ⟶ C.frame.X) (z : Z) (v : S) :
    pullbackIdealAt ρ C.cubeBoundary z ≤ (Ideal.span {((ρ.stalkMap z).hom
      (C.frame.X.presheaf.germ ⊤ (ρ z) trivial (C.coord v)))}).radical := by
  rw [CubeFrame.cubeBoundary, pullbackIdealAt, stalkIdeal_mul, Ideal.map_mul,
    stalkIdeal_ofIdealTop_span_singleton, Ideal.map_span, Set.image_singleton]
  have h : (ρ.stalkMap z).hom (C.frame.X.presheaf.germ ⊤ (ρ z) trivial (C.coord v)) ∣
      (ρ.stalkMap z).hom (C.frame.X.presheaf.germ ⊤ (ρ z) trivial (∏ w, C.coord w)) := by
    rw [map_prod, map_prod]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ v)
  refine le_trans Ideal.mul_le_right ?_
  exact (Ideal.span_singleton_le_span_singleton.mpr h).trans Ideal.le_radical

/-- `t_v ≠ 0` in `𝒪_{Z,z}` when `Z` is integral and `ρ` is compatible with a map `ι` of function fields. -/
theorem CubeFrame.stalkMap_germ_coord_ne_zero [IsIntegral Z] {S : Finset Patching.Var}
    (C : A.CubeFrame S) (ρ : Z ⟶ C.frame.X) (ι : C.frame.X.functionField →+* Z.functionField)
    (hι : ∀ z f, ι (algebraMap (C.frame.X.presheaf.stalk (ρ z)) _ f) =
      algebraMap _ Z.functionField ((ρ.stalkMap z).hom f)) (z : Z) (v : S) :
    (ρ.stalkMap z).hom (C.frame.X.presheaf.germ ⊤ (ρ z) trivial (C.coord v)) ≠ 0 := fun h ↦ by
  refine C.germ_coord_ne_zero v (ρ z) (IsFractionRing.injective _ C.frame.X.functionField
    (ι.injective ?_))
  rw [hι, h, map_zero, map_zero, map_zero]

/-- **The input of the first case** (item PC.4s.3c (A)). Let `ρ : Z ⟶ X_S` and `z ∈ Z`, let `L` be a log chart of `𝒪_{Z,z}` for the cube boundary `π_S 𝒪_{Z,z}` in prime characteristic `p`, and `τ` a log Taylor map for `L` and elements `b`. Let `G` be the image of a generator `g` of the boundary `π` at `ρ z` and `t_v` the image of a coordinate of the cube frame. Then `τ(G^N) = G^N U` and `τ(t_v) = t_v V` with `U` and `V` units of constant coefficient `1`. -/
theorem CubeFrame.exists_oneUnits_rescale {S : Finset Patching.Var} (C : A.CubeFrame S)
    (ρ : Z ⟶ C.frame.X) (z : Z) [IsNoetherianRing (Z.presheaf.stalk z)] {p : ℕ} [Fact p.Prime]
    (hp : (p : Z.presheaf.stalk z) = 0)
    (L : LogChart (Z.presheaf.stalk z) (pullbackIdealAt ρ C.cubeBoundary z)) {n : ℕ}
    {b : Fin n → Z.presheaf.stalk z}
    {τ : Z.presheaf.stalk z →+* MvPowerSeries (L.TaylorVars n) (Z.presheaf.stalk z)}
    (hτ : IsLogTaylorMap L b τ) {g : C.frame.X.presheaf.stalk (ρ z)}
    (hg : stalkIdeal C.frame.boundary (ρ z) = Ideal.span {g}) (N : ℕ) (v : S) :
    (∃ U ∈ oneUnits (L.TaylorVars n) (Z.presheaf.stalk z), τ ((ρ.stalkMap z).hom g ^ N) =
      MvPowerSeries.C ((ρ.stalkMap z).hom g ^ N) * (U : MvPowerSeries _ _)) ∧
    ∃ V ∈ oneUnits (L.TaylorVars n) (Z.presheaf.stalk z),
      τ ((ρ.stalkMap z).hom (C.frame.X.presheaf.germ ⊤ (ρ z) trivial (C.coord v))) =
        MvPowerSeries.C ((ρ.stalkMap z).hom (C.frame.X.presheaf.germ ⊤ (ρ z) trivial (C.coord v))) *
          (V : MvPowerSeries _ _) :=
  ⟨TaylorData.exists_oneUnits_pow (LogChart.exists_oneUnits_of_le_radical hp hτ
      (C.pullbackIdealAt_cubeBoundary_le_radical ρ z hg)) N,
    LogChart.exists_oneUnits_of_le_radical hp hτ (C.pullbackIdealAt_cubeBoundary_le_radical_coord ρ z v)⟩

end LinkFrame

end Singularity
