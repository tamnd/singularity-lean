/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.AwayOfField
import Singularity.Frames.TorusStalk

/-!
# The torus expansion on the subring `𝒪_{X,y}[1/a]`

This file is part of item PC.9 of the route for Statement P (node SG0V10110G) on issue #1432, step L7: the subring
`S = 𝒪_{X,y}[1/a]` of `K(X)` (`Singularity.awayOfField`), for a generator `a` of the boundary `π` at a point `y`,
is the ring that the witness maps of a closure frame read the torus and the flows on. Here the torus expansion `τ`
maps `S` into `S⟦X⟧`: every coefficient of `τ(s)` lies in `S` for `s ∈ S`
(`Singularity.LinkFrame.IsTorusExpansion.coeff_mem_awayOfField`). This is the torus clause of a witness map on the
subring `S`.

## The proof

Write `s = b / a ^ n` with `b` a germ at `y`. The coefficients of `τ(b)` are germs
(`Singularity.LinkFrame.IsTorusExpansion.exists_coeff_stalk`), and `τ(a) = a V` with `V` a unit series with germ
coefficients (`Singularity.LinkFrame.IsTorusExpansion.exists_isUnit_eq_C_mul_map`). So `τ(a⁻¹) = a⁻¹ V⁻¹` has its
coefficients in `S`, and so does `τ(s) = τ(b) τ(a⁻¹) ^ n`, since the series with coefficients in `S` are closed
under products.

## Main results

* `Singularity.LinkFrame.IsTorusExpansion.coeff_mem_awayOfField`: the torus expansion maps `𝒪_{X,y}[1/a]` into
  `𝒪_{X,y}[1/a]⟦X⟧`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry

universe u

namespace Singularity

section Series

variable {σ K T : Type*} [CommRing K] [SetLike T K] [SubringClass T K] {S : T}

/-- The series with coefficients in a subring `S` are closed under products. -/
private theorem coeff_mul_mem {F G : MvPowerSeries σ K} (hF : ∀ d, MvPowerSeries.coeff d F ∈ S)
    (hG : ∀ d, MvPowerSeries.coeff d G ∈ S) (d : σ →₀ ℕ) : MvPowerSeries.coeff d (F * G) ∈ S := by
  classical
  rw [MvPowerSeries.coeff_mul]
  exact sum_mem fun p _ => mul_mem (hF p.1) (hG p.2)

/-- The series with coefficients in a subring `S` are closed under powers. -/
private theorem coeff_pow_mem {F : MvPowerSeries σ K} (hF : ∀ d, MvPowerSeries.coeff d F ∈ S) (n : ℕ)
    (d : σ →₀ ℕ) : MvPowerSeries.coeff d (F ^ n) ∈ S := by
  classical
  induction n generalizing d with
  | zero =>
    rw [pow_zero, MvPowerSeries.coeff_one]
    split_ifs
    · exact one_mem S
    · exact zero_mem S
  | succ n ih =>
    rw [pow_succ]
    exact coeff_mul_mem ih hF d

end Series

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}
  {τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField}

/-- **The torus expansion maps `𝒪_{X,y}[1/a]` into `𝒪_{X,y}[1/a]⟦X⟧`.** If `a` generates the boundary at `y` and
`s ∈ 𝒪_{X,y}[1/a]`, every coefficient of `τ(s)` lies in `𝒪_{X,y}[1/a]`: for `s = b / a ^ n`, the coefficients of
`τ(b)` are germs, and `τ(a⁻¹) = a⁻¹ V⁻¹` for the unit series `V` with germ coefficients and `τ(a) = a V`. -/
theorem IsTorusExpansion.coeff_mem_awayOfField (hτ : A.IsTorusExpansion τ) {y : A.X}
    {a : A.X.presheaf.stalk y} (ha : stalkIdeal A.boundary y = Ideal.span {a}) (ha0 : a ≠ 0)
    {s : A.X.functionField} (hs : s ∈ awayOfField A.X.functionField a ha0) (d : Fin A.rank →₀ ℕ) :
    MvPowerSeries.coeff d (τ s) ∈ awayOfField A.X.functionField a ha0 := by
  obtain ⟨b, n, rfl⟩ := mem_awayOfField.1 hs
  obtain ⟨V, hV, hτa⟩ := hτ.exists_isUnit_eq_C_mul_map ha
  have hK : algebraMap _ A.X.functionField a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ha0
  -- `τ(a⁻¹)` is the inverse `a⁻¹ V⁻¹` of `τ(a) = a V`
  have hinv : τ (algebraMap _ A.X.functionField a)⁻¹ =
      MvPowerSeries.C (algebraMap _ A.X.functionField a)⁻¹ *
        MvPowerSeries.map (algebraMap _ A.X.functionField)
          (↑hV.unit⁻¹ : MvPowerSeries (Fin A.rank) (A.X.presheaf.stalk y)) := by
    have h1 : τ (algebraMap _ A.X.functionField a)⁻¹ * τ (algebraMap _ A.X.functionField a) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hK, map_one]
    have h2 : τ (algebraMap _ A.X.functionField a) *
        (MvPowerSeries.C (algebraMap _ A.X.functionField a)⁻¹ *
          MvPowerSeries.map (algebraMap _ A.X.functionField)
            (↑hV.unit⁻¹ : MvPowerSeries (Fin A.rank) (A.X.presheaf.stalk y))) = 1 := by
      rw [hτa, mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ hK, ← map_mul, IsUnit.mul_val_inv, map_one,
        map_one, one_mul]
    exact left_inv_eq_right_inv h1 h2
  -- the series with coefficients in `S` that enter `τ(s) = τ(b) τ(a⁻¹) ^ n`
  have hb : ∀ d, MvPowerSeries.coeff d (τ (algebraMap _ A.X.functionField b)) ∈
      awayOfField A.X.functionField a ha0 := fun d => by
    obtain ⟨g, e⟩ := hτ.exists_coeff_stalk b d
    rw [← e]
    exact Subalgebra.algebraMap_mem _ g
  have hC : ∀ d, MvPowerSeries.coeff d (MvPowerSeries.C (algebraMap _ A.X.functionField a)⁻¹ :
      MvPowerSeries (Fin A.rank) A.X.functionField) ∈ awayOfField A.X.functionField a ha0 := fun d => by
    classical
    rw [MvPowerSeries.coeff_C]
    split_ifs
    · exact inv_algebraMap_mem_awayOfField
    · exact zero_mem _
  have hW : ∀ d, MvPowerSeries.coeff d (MvPowerSeries.map (algebraMap _ A.X.functionField)
      (↑hV.unit⁻¹ : MvPowerSeries (Fin A.rank) (A.X.presheaf.stalk y))) ∈
        awayOfField A.X.functionField a ha0 := fun d => by
    rw [MvPowerSeries.coeff_map]
    exact Subalgebra.algebraMap_mem _ _
  rw [← inv_pow, map_mul, map_pow, hinv]
  exact coeff_mul_mem hb (coeff_pow_mem (coeff_mul_mem hC hW) n) d

end LinkFrame

end Singularity
