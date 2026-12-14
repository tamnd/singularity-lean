/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Noetherian
import Singularity.Scheme.StalkIdeal

/-!
# The colon of two ideal sheaves

On a locally Noetherian scheme `X`, the colon `(J : L)` of two ideal sheaves has the sections `g` on an affine open `U` with `g L(U) ⊆ J(U)`. The sections of `L` on `U` are finitely generated, and localization commutes with the colon by a finitely generated ideal, so these sections form an ideal sheaf, and its stalk at `x` is the colon of the stalks.

We also record that in a local domain an ideal with a principal nonzero product with another ideal is principal.

## Main definitions

* `AlgebraicGeometry.Scheme.IdealSheafData.colon`: the ideal sheaf `(J : L)`.

## Main results

* `Singularity.map_colon_algebraMap_of_fg`: localization commutes with the colon by a finitely generated ideal.
* `Singularity.stalkIdeal_colon`: the stalk of `(J : L)` is the colon of the stalks.
* `Singularity.exists_eq_span_singleton_of_mul_eq`: in a local domain, if `I I' = (a)` with `a ≠ 0`, then `I` is principal.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- Localization commutes with the colon `(I : L)` by a finitely generated ideal `L`. -/
theorem map_colon_algebraMap_of_fg {R : Type*} [CommRing R] (M : Submonoid R) (S : Type*)
    [CommRing S] [Algebra R S] [IsLocalization M S] (I L : Ideal R) (hL : L.FG) :
    (I.colon (L : Set R)).map (algebraMap R S) =
      (I.map (algebraMap R S)).colon (L.map (algebraMap R S) : Set S) := by
  classical
  obtain ⟨s, rfl⟩ := hL
  rw [Ideal.colon_span, Ideal.map_span, Ideal.colon_span]
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun r hr => ?_) fun y hy => ?_
  · rw [Ideal.mem_comap, Submodule.mem_colon]
    rintro _ ⟨x, hx, rfl⟩
    have h := (Submodule.mem_colon.1 hr) x hx
    rw [smul_eq_mul] at h ⊢
    rw [← map_mul]
    exact Ideal.mem_map_of_mem _ h
  · obtain ⟨r, m, rfl⟩ := IsLocalization.exists_mk'_eq M y
    have hx : ∀ x ∈ s, ∃ n : M, (n : R) * (x * r) ∈ I := by
      intro x hx
      have h := (Submodule.mem_colon.1 hy) _ ⟨x, hx, rfl⟩
      rw [smul_eq_mul, mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul,
        IsLocalization.mk'_mem_map_algebraMap_iff] at h
      obtain ⟨n, hn, h⟩ := h
      exact ⟨⟨n, hn⟩, h⟩
    choose! n hn using hx
    rw [IsLocalization.mk'_mem_map_algebraMap_iff]
    refine ⟨∏ x ∈ s, (n x : R), Submonoid.prod_mem M fun x _ => (n x).2, ?_⟩
    rw [Submodule.mem_colon]
    intro x hx
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun x => (n x : R)) hx
    rw [smul_eq_mul, hc]
    have h := I.mul_mem_left c (hn x hx)
    convert h using 1
    ring

/-- In a local domain, if `I I' = (a)` with `a ≠ 0`, then `I` is principal. Some product `x y` with `x ∈ I` and `y ∈ I'` is `a` times a unit, since otherwise `(a) ⊆ a 𝔪`; then `I = (x)`. -/
theorem exists_eq_span_singleton_of_mul_eq {R : Type*} [CommRing R] [IsLocalRing R] [IsDomain R]
    {I I' : Ideal R} {a : R} (ha : a ≠ 0) (h : I * I' = Ideal.span {a}) :
    ∃ s, I = Ideal.span {s} := by
  have key : ∃ x ∈ I, ∃ y ∈ I', ∃ u : R, IsUnit u ∧ x * y = a * u := by
    by_contra hne
    push Not at hne
    have hle : I * I' ≤ Ideal.span {a} * IsLocalRing.maximalIdeal R := by
      refine Ideal.mul_le.2 fun x hx y hy => ?_
      have hxy : x * y ∈ Ideal.span {a} := h ▸ Ideal.mul_mem_mul hx hy
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 hxy
      rw [Ideal.mem_span_singleton_mul]
      refine ⟨u, (IsLocalRing.mem_maximalIdeal u).2 fun hu' => ?_, by rw [← hu, mul_comm]⟩
      exact hne x hx y hy u hu' (by rw [← hu, mul_comm])
    obtain ⟨z, hz, hza⟩ := Ideal.mem_span_singleton_mul.1 (hle (h ▸ Ideal.mem_span_singleton_self a))
    have hz1 : z = 1 := mul_left_cancel₀ ha (hza.trans (mul_one a).symm)
    exact (IsLocalRing.mem_maximalIdeal z).1 hz (hz1 ▸ isUnit_one)
  obtain ⟨x, hx, y, hy, u, ⟨v, rfl⟩, hxy⟩ := key
  refine ⟨x, le_antisymm (fun r hr => ?_) ((Ideal.span_singleton_le_iff_mem I).2 hx)⟩
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (h ▸ Ideal.mul_mem_mul hr hy)
  have hrv : r * v = x * b := by
    refine mul_left_cancel₀ ha ?_
    calc a * (r * v) = r * (x * y) := by rw [hxy]; ring
      _ = x * (b * a) := by rw [hb]; ring
      _ = a * (x * b) := by ring
  rw [Ideal.mem_span_singleton']
  refine ⟨b * ↑v⁻¹, ?_⟩
  calc b * ↑v⁻¹ * x = r * v * ↑v⁻¹ := by rw [hrv]; ring
    _ = r := by rw [mul_assoc, Units.mul_inv, mul_one]

end Singularity

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- The ideal sheaf `(J : L)` on a locally Noetherian scheme: its sections on an affine open `U` are the `g` with `g L(U) ⊆ J(U)`. -/
noncomputable def colon [IsLocallyNoetherian X] (J L : X.IdealSheafData) : X.IdealSheafData where
  ideal U := (J.ideal U).colon (L.ideal U : Set Γ(X, U))
  map_ideal_basicOpen U f := by
    let : Algebra Γ(X, U) Γ(X, X.affineBasicOpen f) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom.toAlgebra
    have : IsLocalization.Away f Γ(X, X.basicOpen f) :=
      U.2.isLocalization_of_eq_basicOpen _ _ rfl
    have := IsLocallyNoetherian.component_noetherian U
    rw [← J.map_ideal_basicOpen U f, ← L.map_ideal_basicOpen U f]
    exact Singularity.map_colon_algebraMap_of_fg (.powers f) _ _ _ (IsNoetherian.noetherian _)

theorem mem_colon [IsLocallyNoetherian X] {J L : X.IdealSheafData} {U : X.affineOpens}
    {g : Γ(X, U)} : g ∈ (J.colon L).ideal U ↔ ∀ h ∈ L.ideal U, g * h ∈ J.ideal U := by
  change g ∈ (J.ideal U).colon (L.ideal U : Set Γ(X, U)) ↔ _
  rw [Submodule.mem_colon]
  rfl

/-- `(J : L) L ⊆ J`. -/
theorem colon_mul_le [IsLocallyNoetherian X] (J L : X.IdealSheafData) : J.colon L * L ≤ J :=
  le_def.2 fun U => by
    rw [ideal_mul, Pi.mul_apply, Ideal.mul_le]
    exact fun g hg h hh => mem_colon.1 hg h hh

/-- `I ⊆ (J : L)` when `I L ⊆ J`. -/
theorem le_colon [IsLocallyNoetherian X] {I J L : X.IdealSheafData} (h : I * L ≤ J) :
    I ≤ J.colon L :=
  le_def.2 fun U g hg => mem_colon.2 fun l hl => by
    have := le_def.1 h U
    rw [ideal_mul, Pi.mul_apply] at this
    exact this (Ideal.mul_mem_mul hg hl)

end AlgebraicGeometry.Scheme.IdealSheafData

namespace Singularity

variable {X : Scheme.{u}}

/-- The stalk of the colon `(J : L)` at `x` is the colon of the stalks of `J` and `L`. -/
theorem stalkIdeal_colon [IsLocallyNoetherian X] (J L : X.IdealSheafData) (x : X) :
    stalkIdeal (J.colon L) x = (stalkIdeal J x).colon (stalkIdeal L x : Set _) := by
  obtain ⟨U, hx⟩ := exists_affineOpens_mem x
  rw [stalkIdeal_eq_map_germ _ U hx, stalkIdeal_eq_map_germ J U hx, stalkIdeal_eq_map_germ L U hx]
  let _ : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) (U.2.primeIdealOf ⟨x, hx⟩).asIdeal :=
    U.2.isLocalization_stalk ⟨x, hx⟩
  have := IsLocallyNoetherian.component_noetherian U
  exact map_colon_algebraMap_of_fg (U.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    (X.presheaf.stalk x) _ _ (IsNoetherian.noetherian _)

end Singularity
