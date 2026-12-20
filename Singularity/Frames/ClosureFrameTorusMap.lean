/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.AwayOfFieldTorusCoeff
import Singularity.Frames.ChainConditionsClosure
import Singularity.Frames.CodimWitnessMapSub
import Singularity.Frames.Hartogs.Translate

/-!
# The torus expansion of a closure frame along the extended map of local rings

This file is part of item PC.9 of the route for Statement P (node SG0V10110G) on issue #1432, step L7. Let `Z` be a
closure frame of `A`, let `z` be a point of `Z` over `y` in `X`, and let `a` generate the boundary of `X` at `y`.
When the map of local rings `𝒪_{X,y} → K(Z)` does not kill `a`, it extends to a ring map `ρ` on
`S = 𝒪_{X,y}[1/a]`. The torus expansion `τ` of `A` maps `S` into `S⟦X⟧`, and we show that the torus expansion `τ'` of
`Z` satisfies `τ'(ρ s) = ρ(τ s)` with the variables renamed along `rank Z = rank A`.

Both sides are ring maps on `S`, which is a localization of `𝒪_{X,y}`, which is in turn a localization of the sections
on the stable open of `y`. So it suffices to compare them on these sections. They are sums of weight vectors, and on a
germ `g` of weight `ℓ` both sides solve the same equation `F · ∏ (1 + X_i)^(ℓ_i⁻) = ρ(g) · ∏ (1 + X_i)^(ℓ_i⁺)`, in which
the product on the left is a unit.

## Main results

* `Singularity.LinkFrame.ClosureFrame.liftAwayOfFieldS`: the extension `ρ` of the map of local rings to `S`.
* `Singularity.LinkFrame.ClosureFrame.torus_map_liftAwayOfField`: the torus expansion of `ρ(s)` is that of `s`,
  mapped by `ρ`, with the variables renamed.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame

section Restrict

variable {K σ : Type*} [Field K] (S : Subring K)

private theorem map_subtype_toSubringSeries (F : MvPowerSeries σ K)
    (h : ∀ d, MvPowerSeries.coeff d F ∈ S) :
    MvPowerSeries.map S.subtype (toSubringSeries S F h) = F :=
  MvPowerSeries.ext fun d => by
    rw [MvPowerSeries.coeff_map, coeff_toSubringSeries]
    rfl

/-- A ring map `τ : K → K⟦X⟧` with `τ(S) ⊆ S⟦X⟧`, as a ring map `S → S⟦X⟧`. -/
private noncomputable def restrictMvSeries (τ : K →+* MvPowerSeries σ K)
    (h : ∀ (g : S) d, MvPowerSeries.coeff d (τ g) ∈ S) : S →+* MvPowerSeries σ S where
  toFun g := toSubringSeries S (τ g) (h g)
  map_one' := Hartogs.map_subtype_injective S <| by
    rw [map_subtype_toSubringSeries, map_one]
    exact map_one τ
  map_mul' x y := Hartogs.map_subtype_injective S <| by
    rw [map_mul, map_subtype_toSubringSeries, map_subtype_toSubringSeries,
      map_subtype_toSubringSeries, MulMemClass.coe_mul]
    exact map_mul τ _ _
  map_zero' := Hartogs.map_subtype_injective S <| by
    rw [map_subtype_toSubringSeries, map_zero]
    exact map_zero τ
  map_add' x y := Hartogs.map_subtype_injective S <| by
    rw [map_add, map_subtype_toSubringSeries, map_subtype_toSubringSeries,
      map_subtype_toSubringSeries, AddMemClass.coe_add]
    exact map_add τ _ _

private theorem map_subtype_restrictMvSeries (τ : K →+* MvPowerSeries σ K)
    (h : ∀ (g : S) d, MvPowerSeries.coeff d (τ g) ∈ S) (g : S) :
    MvPowerSeries.map S.subtype (restrictMvSeries S τ h g) = τ g :=
  map_subtype_toSubringSeries S _ _

end Restrict

namespace ClosureFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} (C : A.ClosureFrame)

/-- The extension `ρ : 𝒪_{X,y}[1/a] → K(Z)` of the map of local rings at a point `z` of `Z` over `y`, when it does
not kill `a`. -/
noncomputable def liftAwayOfFieldS (z : C.frame.X)
    {a : A.X.presheaf.stalk ((C.ν ≫ C.ideal.subschemeι) z)} (ha0 : a ≠ 0) (hne : C.germMap z a ≠ 0) :
    (awayOfField A.X.functionField a ha0).toSubring →+* C.frame.X.functionField :=
  liftAwayOfField A.X.functionField a ha0 (C.germMap z) hne

/-- `ρ` sends a germ to its image under the map of local rings. -/
theorem liftAwayOfFieldS_algebraMap (z : C.frame.X)
    {a : A.X.presheaf.stalk ((C.ν ≫ C.ideal.subschemeι) z)} (ha0 : a ≠ 0) (hne : C.germMap z a ≠ 0)
    (g : A.X.presheaf.stalk ((C.ν ≫ C.ideal.subschemeι) z)) :
    C.liftAwayOfFieldS z ha0 hne ⟨algebraMap _ A.X.functionField g, Subalgebra.algebraMap_mem _ g⟩ =
      C.germMap z g :=
  liftAwayOfField_algebraMap g

/-- **The torus expansion along `ρ`.** For `s ∈ S = 𝒪_{X,y}[1/a]`, the torus expansion of `ρ(s)` in `Z` is the
torus expansion of `s`, which has coefficients in `S`, mapped by `ρ` with the variables renamed along
`rank Z = rank A`. -/
theorem torus_map_liftAwayOfField (z : C.frame.X)
    {a : A.X.presheaf.stalk ((C.ν ≫ C.ideal.subschemeι) z)}
    (ha : stalkIdeal A.boundary ((C.ν ≫ C.ideal.subschemeι) z) = Ideal.span {a}) (ha0 : a ≠ 0)
    (hne : C.germMap z a ≠ 0)
    {τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField}
    {τ' : C.frame.X.functionField →+* MvPowerSeries (Fin C.frame.rank) C.frame.X.functionField}
    (hτ : A.IsTorusExpansion τ) (hτ' : C.frame.IsTorusExpansion τ')
    (s : (awayOfField A.X.functionField a ha0).toSubring) :
    τ' (C.liftAwayOfFieldS z ha0 hne s) =
      MvPowerSeries.rename (finCongr C.rank_eq.symm).toEmbedding
        (MvPowerSeries.map (C.liftAwayOfFieldS z ha0 hne)
          (toSubringSeries (awayOfField A.X.functionField a ha0).toSubring (τ s)
            (hτ.coeff_mem_awayOfField ha ha0 s.2))) := by
  let y := (C.ν ≫ C.ideal.subschemeι) z
  let S := (awayOfField A.X.functionField a ha0).toSubring
  set e := (finCongr C.rank_eq.symm).toEmbedding
  set ρ := C.liftAwayOfFieldS z ha0 hne
  have hT : ∀ (g : S) d, MvPowerSeries.coeff d (τ g) ∈ S :=
    fun g => hτ.coeff_mem_awayOfField ha ha0 g.2
  let Φ : awayOfField A.X.functionField a ha0 →+* _ := τ'.comp ρ
  let Ψ : awayOfField A.X.functionField a ha0 →+* _ :=
    (MvPowerSeries.rename e).toRingHom.comp ((MvPowerSeries.map ρ).comp (restrictMvSeries S τ hT))
  -- the two sides agree on a germ of weight `ℓ`
  have hW : ∀ ℓ (g : A.X.presheaf.stalk y), algebraMap _ A.X.functionField g ∈ A.weight ℓ →
      Φ (algebraMap _ _ g) = Ψ (algebraMap _ _ g) := by
    intro ℓ g hg
    let gS : S := ⟨algebraMap _ A.X.functionField g, Subalgebra.algebraMap_mem _ g⟩
    have h1 := hτ' _ _ (C.weight_stalkMap z ℓ g hg)
    have e1 : ∏ j, (1 + MvPowerSeries.X j : MvPowerSeries (Fin C.frame.rank) C.frame.X.functionField) ^
        (-(ℓ ∘ Fin.cast C.rank_eq) j).toNat = ∏ i, (1 + MvPowerSeries.X (e i)) ^ (-ℓ i).toNat :=
      ((finCongr C.rank_eq.symm).prod_comp _).symm
    have e2 : ∏ j, (1 + MvPowerSeries.X j : MvPowerSeries (Fin C.frame.rank) C.frame.X.functionField) ^
        ((ℓ ∘ Fin.cast C.rank_eq) j).toNat = ∏ i, (1 + MvPowerSeries.X (e i)) ^ (ℓ i).toNat :=
      ((finCongr C.rank_eq.symm).prod_comp _).symm
    rw [e1, e2] at h1
    have h2 : restrictMvSeries S τ hT gS * ∏ i, (1 + MvPowerSeries.X i) ^ (-ℓ i).toNat =
        MvPowerSeries.C gS * ∏ i, (1 + MvPowerSeries.X i) ^ (ℓ i).toNat :=
      Hartogs.map_subtype_injective S <| by
        simp only [map_mul, map_prod, map_pow, map_add, map_one, MvPowerSeries.map_X,
          MvPowerSeries.map_C, map_subtype_restrictMvSeries]
        exact hτ ℓ _ hg
    have h3 := congrArg (fun F => MvPowerSeries.rename e (MvPowerSeries.map ρ F)) h2
    simp only [map_mul, map_prod, map_pow, map_add, map_one, MvPowerSeries.map_X,
      MvPowerSeries.rename_X, MvPowerSeries.map_C, MvPowerSeries.rename_C] at h3
    have hU : IsUnit (∏ i, (1 + MvPowerSeries.X (e i) :
        MvPowerSeries (Fin C.frame.rank) C.frame.X.functionField) ^ (-ℓ i).toNat) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff]
      simp
    have hρ : ρ gS = C.germMap z g := liftAwayOfField_algebraMap g
    rw [hρ] at h3
    show τ' (ρ gS) = MvPowerSeries.rename e (MvPowerSeries.map ρ (restrictMvSeries S τ hT gS))
    rw [hρ]
    exact hU.mul_left_injective (h1.trans h3.symm)
  -- so they agree on the sections over the stable open of `y`, which are sums of weight vectors
  have hsec : ∀ x ∈ ⨆ ℓ, (sectionsToFunctionField (A.stableOpen y : A.X.Opens) y
      (A.mem_stableOpen y)).range.toAddSubgroup ⊓ A.weight ℓ,
      ∃ hx : x ∈ awayOfField A.X.functionField a ha0, Φ ⟨x, hx⟩ = Ψ ⟨x, hx⟩ := by
    intro x hx
    refine AddSubgroup.iSup_induction _ hx (C := fun x => ∃ hx : x ∈ awayOfField A.X.functionField a ha0,
      Φ ⟨x, hx⟩ = Ψ ⟨x, hx⟩) (fun ℓ x hx => ?_) ⟨zero_mem _, (map_zero Φ).trans (map_zero Ψ).symm⟩
      fun x x' ⟨hx, h⟩ ⟨hx', h'⟩ => ⟨add_mem hx hx', show Φ (⟨x, hx⟩ + ⟨x', hx'⟩) = Ψ (⟨x, hx⟩ + ⟨x', hx'⟩) by
        rw [map_add, map_add, h, h']⟩
    obtain ⟨⟨t, rfl⟩, hxℓ⟩ := AddSubgroup.mem_inf.1 hx
    exact ⟨Subalgebra.algebraMap_mem _ _, hW ℓ ((A.X.presheaf.germ _ y (A.mem_stableOpen y)).hom t) hxℓ⟩
  -- `S` is a localization of `𝒪_{X,y}`, a localization of the sections over the stable open
  suffices h : Φ = Ψ from RingHom.congr_fun h s
  refine IsLocalization.ringHom_ext (Submonoid.powers a) ?_
  let _ := TopCat.Presheaf.algebra_section_stalk A.X.presheaf ⟨y, A.mem_stableOpen y⟩
  have := (A.stableOpen y).2.isLocalization_stalk ⟨y, A.mem_stableOpen y⟩
  refine IsLocalization.ringHom_ext
    ((A.stableOpen y).2.primeIdealOf ⟨y, A.mem_stableOpen y⟩).asIdeal.primeCompl ?_
  refine RingHom.ext fun t => ?_
  obtain ⟨_, h⟩ := hsec (sectionsToFunctionField _ y (A.mem_stableOpen y) t) ((A.graded y).le ⟨t, rfl⟩)
  exact h

end ClosureFrame

end LinkFrame

end Singularity
