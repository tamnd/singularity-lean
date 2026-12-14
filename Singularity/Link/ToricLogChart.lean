/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.ChartEquiv
import Singularity.Link.ToricIdealSheaf
import Singularity.Link.ToricResolutionSnc
import Singularity.Scheme.ToricLogChart

/-!
# Proposition 6.4.4(7): the log chart of a toric variety at a point

Proposition 6.4.4(7) of Volume 10 of the handbook. Let `Σ` be a fan, `k` a field and `x` a point of `X_Σ` with smallest cone `τ_x` (Proposition 6.4.4(5), `Singularity.Fan.exists_orbitCone`). Then the local ring `𝒪_{X_Σ,x}` has a log chart (Definition 6.3.3) for the boundary `π`, the ideal sheaf of the complement of the torus, whose monoid has rank `r - rank L`, with `L = S_{τ_x} ∩ (-S_{τ_x})` the lattice of `τ_x^⊥` (`Singularity.Fan.exists_logChart_boundary_orbitCone`). This rank is `dim τ_x`, and the monoid is free if and only if `τ_x` is regular. As in the book, the chart is `q ↦ χ^q` on `Q = S_{τ_x} ∩ M''` for any complement `M''` of `L` in `M`, that is `M'' = (N'')^⊥` for a complement `N''` of `N_{τ_x}` in `N` (`Singularity.Fan.exists_logChart_boundary_of_isCompl`).

## The proof

Write `x` as a prime `𝔭` of `k[S_τ]`, `τ = τ_x`. Since `x` lies in the orbit closure `V(τ)`, `𝔭` contains the ideal `I_τ` of the orbit. Let `m_0` be a lattice point in the interior of `τ^∨`. Then `τ ∩ m_0^⊥ = 0`, so the chart `U_τ` meets the torus in `D(χ^{m_0})` (`Singularity.Fan.preimage_ι_torus`), and the stalk of `π` at `x` has the same radical as `(χ^{m_0})`. The log chart of `k[S_τ]_𝔭` for this ideal (`Singularity.Toric.exists_logChart_localization_of_isCompl`) is transported to `𝒪_{X_Σ,x}` along the isomorphism of local rings (`Singularity.LogChart.mapEquiv`). If its monoid is free, then `k[S_τ]_𝔭` is regular (`Singularity.LogChart.isRegularLocalRing_of_free`), so `τ` is regular (`Singularity.Toric.isRegular_of_isRegularLocalRing_of_orbitIdeal_le`).

## Main results

* `Singularity.LogChart.exists_mapEquiv_monomial`: a chart given by a basis and a monomial map, transported along a ring isomorphism.
* `Singularity.Fan.exists_logChart_boundary_of_isCompl`: Proposition 6.4.4(7) at a point of `U_τ ∩ V(τ)`, with the chart `q ↦ χ^q`.
* `Singularity.Fan.exists_logChart_boundary_orbitCone`: Proposition 6.4.4(7).
-/

open AlgebraicGeometry

universe u

namespace Singularity

/-- A log chart whose monoid is cut out of `ℤ^r` through a basis `e` of a submodule `M''`, with monomials given by a function `χ`, gives the same kind of chart after transport along a ring isomorphism `ψ` (`Singularity.LogChart.mapEquiv`), with monomials `ψ ∘ χ`. -/
theorem LogChart.exists_mapEquiv_monomial {r : ℕ} {R R' : Type*} [CommRing R] [IsLocalRing R]
    [CommRing R'] [IsLocalRing R'] {P : Ideal R} {P' : Ideal R'} (ψ : R ≃+* R') (hP : P.map ψ = P')
    (M'' : Submodule ℤ (Fin r → ℤ)) (S : AddSubmonoid (Fin r → ℤ)) (χ : ∀ m, m ∈ S → R) (n : ℕ)
    (Reg : Prop)
    (h : ∃ (C : LogChart R P) (e : (Fin C.rank → ℤ) ≃ₗ[ℤ] M''),
      (∀ a, a ∈ C.monoid ↔ (e a : Fin r → ℤ) ∈ S) ∧
      (∀ a : C.monoid, ∃ h : (e a : Fin r → ℤ) ∈ S, C.mono a = χ (e a) h) ∧
      C.rank + n = r ∧ (Nonempty (C.monoid ≃+ (Fin C.rank → ℕ)) ↔ Reg)) :
    ∃ (C : LogChart R' P') (e : (Fin C.rank → ℤ) ≃ₗ[ℤ] M''),
      (∀ a, a ∈ C.monoid ↔ (e a : Fin r → ℤ) ∈ S) ∧
      (∀ a : C.monoid, ∃ h : (e a : Fin r → ℤ) ∈ S, C.mono a = ψ (χ (e a) h)) ∧
      C.rank + n = r ∧ (Nonempty (C.monoid ≃+ (Fin C.rank → ℕ)) ↔ Reg) := by
  obtain ⟨C, e, he, hmono, hC, hiff⟩ := h
  refine ⟨C.mapEquiv ψ hP, e, he, fun a => ?_, hC, hiff⟩
  obtain ⟨h, ha⟩ := hmono a
  refine ⟨h, ?_⟩
  exact congrArg ψ ha

namespace Fan

open Toric

variable {r : ℕ} (k : Type u) [Field k]

/-- **Proposition 6.4.4(7)** of Volume 10, with the chart of the book. Let `Σ` be a fan, `k` a field, `τ` a cone of `Σ`, `y` a point of `U_τ` in the orbit closure `V(τ)`, and `M''` a direct complement in `M = ℤ^r` of the lattice `L = S_τ ∩ (-S_τ)` of `τ^⊥`, that is `M'' = (N'')^⊥` for a complement `N''` of `N_τ`. Then the local ring of `X_Σ` at `y` has a log chart for the boundary `π` whose monoid is `Q = S_τ ∩ M''`, written in a basis `e` of `M''`, and whose monomials are `q ↦ χ^q`. Its rank is `r - rank L = dim τ`, and `Q ≅ ℕ^{rank}` if and only if `τ` is regular. -/
theorem exists_logChart_boundary_of_isCompl (F : Fan r) (τ : F.cones)
    (y : toricScheme k (τ : PointedCone ℝ (Fin r → ℝ)))
    (hle : orbitIdeal k (τ : PointedCone ℝ (Fin r → ℝ)) τ ≤ y.asIdeal)
    (M'' : Submodule ℤ (Fin r → ℤ))
    (hM : IsCompl M'' (unitLattice (τ : PointedCone ℝ (Fin r → ℝ))).toIntSubmodule) :
    ∃ (C : LogChart ((F.toricVariety k).presheaf.stalk (F.ι k τ y))
        (stalkIdeal (F.boundary k) (F.ι k τ y))) (e : (Fin C.rank → ℤ) ≃ₗ[ℤ] M''),
      (∀ a, a ∈ C.monoid ↔ (e a : Fin r → ℤ) ∈ monoid (τ : PointedCone ℝ (Fin r → ℝ))) ∧
      (∀ a : C.monoid, ∃ h : (e a : Fin r → ℤ) ∈ monoid (τ : PointedCone ℝ (Fin r → ℝ)),
        C.mono a = (F.stalkEquiv k τ y).symm
          ((toricScheme k (τ : PointedCone ℝ (Fin r → ℝ))).presheaf.germ ⊤ y trivial
            (toricSection k (τ : PointedCone ℝ (Fin r → ℝ))
              (AddMonoidAlgebra.single (⟨e a, h⟩ : monoid (τ : PointedCone ℝ (Fin r → ℝ)))
                (1 : k))))) ∧
      C.rank + Module.finrank ℤ
        (unitLattice (τ : PointedCone ℝ (Fin r → ℝ))).toIntSubmodule = r ∧
      (Nonempty (C.monoid ≃+ (Fin C.rank → ℕ)) ↔
        Toric.IsRegular (τ : PointedCone ℝ (Fin r → ℝ))) := by
  have : y.asIdeal.IsPrime := y.2
  -- an interior point `m_0` of `τ^∨`
  have hτ : IsToricCone (τ : PointedCone ℝ (Fin r → ℝ)) := F.isFan.2.1 τ τ.2
  obtain ⟨m₀, hm₀⟩ := exists_mem_interior_dual hτ
  have hm₀' : m₀ ∈ monoid (τ : PointedCone ℝ (Fin r → ℝ)) :=
    show toReal m₀ ∈ dual (τ : PointedCone ℝ (Fin r → ℝ)) from interior_subset hm₀
  have h0 : ∀ u, u ∈ (⊥ : PointedCone ℝ (Fin r → ℝ)) ↔
      u ∈ (τ : PointedCone ℝ (Fin r → ℝ)) ∧ toReal m₀ ⬝ᵥ u = 0 := fun u => by
    rw [Submodule.mem_bot]
    constructor
    · rintro rfl
      exact ⟨(τ : PointedCone ℝ (Fin r → ℝ)).zero_mem, dotProduct_zero _⟩
    · rintro ⟨hu, h⟩
      by_contra hne
      exact (dotProduct_pos_of_mem_interior hm₀ hu hne).ne' h
  let θ := F.stalkEquiv k τ y
  let ψ : (toricScheme k (τ : PointedCone ℝ (Fin r → ℝ))).presheaf.stalk y ≃+*
      Localization.AtPrime y.asIdeal :=
    (Spec.stalkIso (.of (toricRing k (τ : PointedCone ℝ (Fin r → ℝ)))) y).commRingCatIsoToRingEquiv
  have hψ : ∀ f : toricRing k (τ : PointedCone ℝ (Fin r → ℝ)), ψ.symm (algebraMap _ _ f) =
      (toricScheme k (τ : PointedCone ℝ (Fin r → ℝ))).presheaf.germ ⊤ y trivial
        (toricSection k _ f) := fun f => by
    have h := congr($(Spec.algebraMap_stalkIso_inv
      (R := .of (toricRing k (τ : PointedCone ℝ (Fin r → ℝ)))) (x := y)).hom f)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h
    exact h
  -- the chart `U_τ` meets the boundary in `V(χ^{m_0})`
  have hJ : ((F.boundary k).comap (F.ι k τ)).radical =
      (toricBoundary k _ ⟨m₀, hm₀'⟩).radical := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support,
      ← Scheme.IdealSheafData.vanishingIdeal_support]
    congr 1
    refine TopologicalSpace.Closeds.ext ?_
    rw [Scheme.IdealSheafData.support_comap]
    change F.ι k τ ⁻¹' ((F.boundary k).support : Set (F.toricVariety k)) = _
    rw [boundary, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    change F.ι k τ ⁻¹' (F.torus k : Set (F.toricVariety k))ᶜ = _
    rw [Set.preimage_compl, preimage_ι_torus k F τ hm₀' h0, ← supportCompl_toricBoundary]
    exact compl_compl _
  have hT : stalkIdeal (toricBoundary k _ ⟨m₀, hm₀'⟩) y =
      Ideal.span {ψ.symm (algebraMap _ _
        (AddMonoidAlgebra.single (⟨m₀, hm₀'⟩ : monoid (τ : PointedCone ℝ (Fin r → ℝ)))
          (1 : k)))} := by
    obtain ⟨U, hU⟩ := exists_affineOpens_mem y
    rw [hψ, stalkIdeal_eq_map_germ _ U hU, toricBoundary,
      Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton,
      Ideal.map_span, Set.image_singleton, TopCat.Presheaf.germ_res_apply]
  have hθ : (stalkIdeal (F.boundary k) (F.ι k τ y)).map θ =
      stalkIdeal ((F.boundary k).comap (F.ι k τ)) y := by
    rw [stalkIdeal_comap]
    rfl
  have hcomp : (stalkIdeal (F.boundary k) (F.ι k τ y)).map (θ.trans ψ) =
      ((stalkIdeal (F.boundary k) (F.ι k τ y)).map θ).map ψ := by
    simp only [← Ideal.comap_symm]
    rfl
  have hrad : ((stalkIdeal (F.boundary k) (F.ι k τ y)).map (θ.trans ψ)).radical =
      (Ideal.span {(algebraMap (toricRing k (τ : PointedCone ℝ (Fin r → ℝ)))
        (Localization.AtPrime y.asIdeal) (AddMonoidAlgebra.single ⟨m₀, hm₀'⟩ 1) :
          Localization.AtPrime y.asIdeal)}).radical := by
    rw [hcomp, hθ, ← Ideal.comap_symm, ← Ideal.comap_radical, ← stalkIdeal_radical, hJ,
      stalkIdeal_radical, Ideal.comap_radical, hT, Ideal.comap_symm, Ideal.map_span,
      Set.image_singleton, RingEquiv.apply_symm_apply]
  obtain ⟨C, e, he, hmono, hC, hfree⟩ :=
    exists_logChart_localization_of_isCompl k hτ y.asIdeal hle hm₀ hm₀' _ hrad M'' hM
  -- a free chart makes the local ring regular, so `τ` is regular
  have hiff : Nonempty (C.monoid ≃+ (Fin C.rank → ℕ)) ↔
      Toric.IsRegular (τ : PointedCone ℝ (Fin r → ℝ)) := by
    refine ⟨fun hφ => ?_, hfree⟩
    obtain ⟨φ⟩ := hφ
    have : IsNoetherianRing (toricRing k (τ : PointedCone ℝ (Fin r → ℝ))) :=
      isNoetherianRing_toricRing k hτ.1
    have : IsRegularLocalRing (Localization.AtPrime y.asIdeal) :=
      LogChart.isRegularLocalRing_of_free C φ
    exact isRegular_of_isRegularLocalRing_of_orbitIdeal_le k hτ y.asIdeal hle
  have hP : ((stalkIdeal (F.boundary k) (F.ι k τ y)).map (θ.trans ψ)).map (θ.trans ψ).symm =
      stalkIdeal (F.boundary k) (F.ι k τ y) := by
    rw [Ideal.map_symm, Ideal.comap_map_of_bijective _ (θ.trans ψ).bijective]
  obtain ⟨C', e', he', hmono', hC', hiff'⟩ := LogChart.exists_mapEquiv_monomial (θ.trans ψ).symm hP
    M'' (monoid (τ : PointedCone ℝ (Fin r → ℝ)))
    (fun m h => algebraMap (toricRing k (τ : PointedCone ℝ (Fin r → ℝ)))
      (Localization.AtPrime y.asIdeal) (AddMonoidAlgebra.single ⟨m, h⟩ 1)) _ _
    ⟨C, e, he, hmono, hC, hiff⟩
  refine ⟨C', e', he', fun a => ?_, hC', hiff'⟩
  obtain ⟨h, ha⟩ := hmono' a
  refine ⟨h, ?_⟩
  rw [ha, RingEquiv.symm_trans_apply, hψ]

/-- A point `y` of the chart `U_τ` that lies in the orbit closure `V(τ)` of `X_Σ` lies in `V(I_{τ,τ})`. -/
theorem orbitIdeal_le_of_mem_support (F : Fan r) (τ : F.cones)
    (y : toricScheme k (τ : PointedCone ℝ (Fin r → ℝ)))
    (hV : F.ι k τ y ∈ (F.orbitIdealSheaf k τ).support) :
    orbitIdeal k (τ : PointedCone ℝ (Fin r → ℝ)) τ ≤ y.asIdeal := by
  have hmem : y ∈ ((F.orbitIdealSheaf k τ).comap (F.ι k τ)).support := by
    rwa [Scheme.IdealSheafData.support_comap]
  rw [comap_ι_orbitIdealSheaf] at hmem
  change y ∈ ((Algebra.specIdealSheaf (orbitIdeal k (τ : PointedCone ℝ (Fin r → ℝ)) τ)).support :
    Set (Spec (CommRingCat.of (toricRing k (τ : PointedCone ℝ (Fin r → ℝ)))))) at hmem
  rw [support_specIdealSheaf] at hmem
  exact (PrimeSpectrum.mem_zeroLocus _ _).1 hmem

/-- **Proposition 6.4.4(7)** of Volume 10. Let `Σ` be a fan, `k` a field and `x` a point of `X_Σ`, and let `τ_x` be the smallest cone of `Σ` whose chart contains `x`. Then `𝒪_{X_Σ,x}` has a log chart (Definition 6.3.3) for the stalk of the boundary `π` of `X_Σ` whose monoid has rank `r - rank L`, where `L = S_{τ_x} ∩ (-S_{τ_x})` is the lattice of `τ_x^⊥`. This rank is `dim τ_x`. The monoid is free if and only if `τ_x` is regular. The chart is `q ↦ χ^q` on `S_{τ_x} ∩ M''` for a complement `M''` of `L` (`Singularity.Fan.exists_logChart_boundary_of_isCompl`). -/
theorem exists_logChart_boundary_orbitCone (F : Fan r) (x : F.toricVariety k) :
    ∃ τ : F.cones, x ∈ (F.ι k τ).opensRange ∧
      (∀ σ : F.cones, x ∈ (F.ι k σ).opensRange → τ ≤ σ) ∧
      ∃ C : LogChart ((F.toricVariety k).presheaf.stalk x) (stalkIdeal (F.boundary k) x),
        C.rank + Module.finrank ℤ
          (unitLattice (τ : PointedCone ℝ (Fin r → ℝ))).toIntSubmodule = r ∧
        (Nonempty (C.monoid ≃+ (Fin C.rank → ℕ)) ↔
          Toric.IsRegular (τ : PointedCone ℝ (Fin r → ℝ))) := by
  obtain ⟨τ, hx, hmin, hV⟩ := F.exists_orbitCone k x
  refine ⟨τ, hx, hmin, ?_⟩
  obtain ⟨y, rfl⟩ := Scheme.Hom.mem_opensRange.mp hx
  obtain ⟨M'', hM⟩ := exists_isCompl_unitLattice (τ := (τ : PointedCone ℝ (Fin r → ℝ)))
  obtain ⟨C, -, -, -, hC, hfree⟩ := exists_logChart_boundary_of_isCompl k F τ y
    (orbitIdeal_le_of_mem_support k F τ y hV) M'' hM
  exact ⟨C, hC, hfree⟩

end Fan

end Singularity
