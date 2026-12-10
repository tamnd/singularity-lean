/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.ReesBlowup
import Singularity.Link.ToricOrbitBlowup

/-!
# Theorem 6.4.5(3) over any domain: the star subdivision is the blowup glued from `Proj`

Let `Σ` be a fan, `k` a domain, and `τ ∈ Σ` a cone with primitive ray generators
`v_1, ..., v_t` such that every cone of `Σ` containing `τ` is regular. Let `v = v_1 + ... + v_t`.
Theorem 6.4.5(3) of Volume 10 of the handbook says that the toric morphism
`f : X_{Σ^*(v)} → X_Σ` is the blowup of `X_Σ` along the ideal sheaf `I_τ` of the orbit closure
`V(τ)`. The book states it over any domain `A`, where `X_Σ` need not be Noetherian, so the
universal property of `Singularity.IsBlowup`, which is among locally Noetherian schemes, does not
apply. This file proves it in the form of `Singularity.IsReesBlowup`: over every chart `U_σ`,
`f` is isomorphic to `Proj ⊕ I_{τ,σ}^n t^n ⟶ U_σ`
(`Singularity.Fan.isReesBlowup_orbitIdealSheaf_starSubdivision`). Over a Noetherian domain this
gives back `Singularity.Fan.isBlowup_orbitIdealSheaf_starSubdivision`
(`Singularity.IsReesBlowup.isBlowup`).

## Main results

* `Singularity.Toric.exists_iso_blowupScheme_monomialIdeal`: Proposition 6.4.6(2) over any ring.
  If every power of `I = (χ^{a_1}, ..., χ^{a_q}) ⊆ k[S_σ]` is integrally closed, then `X_{Σ_I}`
  is isomorphic to `Proj ⊕ I^n t^n` over `U_σ`.
* `Singularity.Toric.exists_iso_blowupScheme_top`,
  `Singularity.Toric.exists_iso_blowupScheme_orbitIdeal`: the two kinds of charts of
  Theorem 6.4.5(3), `τ ⊄ σ` and `τ ⊆ σ`.
* `Singularity.Fan.isReesBlowupChart_ι`: the chart `U_σ` of `X_Σ` is a chart of the blowup if
  `X_{Σ'_σ} → U_σ` is the affine blowup.
* `Singularity.Fan.isReesBlowupChart_ι_orbitIdealSheaf`: the chart `U_σ` is a chart of the blowup.
* `Singularity.Fan.isReesBlowup_orbitIdealSheaf_starSubdivision`: **Theorem 6.4.5(3)** over any
  domain.

## The proof

It is the proof of `Singularity.Fan.isBlowup_orbitIdealSheaf_starSubdivision` with the
isomorphisms kept: Proposition 6.4.6(2) gives the isomorphism `X_{Σ_I} ≅ Proj ⊕ I^n t^n` over
`U_σ` for any ring (`Singularity.Toric.blowupMonomialIdealIso`), and the Noetherian hypothesis
was only used to pass from it to the universal property.
-/

open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData Singularity.Algebra

universe u

namespace Singularity

namespace Toric

variable {r : ℕ}

/-- **Proposition 6.4.6(2)** on one chart, over any ring. Let `σ` be a toric cone and
`I = (χ^{a_1}, ..., χ^{a_q})` a monomial ideal of `k[S_σ]` such that every power of `I` is
integrally closed. Then the toric variety `X_{Σ_I}` of the normal fan `Σ_I` of the `a_i` is
isomorphic to `Proj ⊕ I^n t^n` over `U_σ`. -/
theorem exists_iso_blowupScheme_monomialIdeal (k : Type u) [CommRing k]
    {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : IsToricCone σ) {q : ℕ} (a : Fin q → monoid σ)
    (G : Fan r) (hG : G.cones = normalFan σ (fun i => (a i : Fin r → ℤ)))
    (hGσ : ∀ τ ∈ G.cones, τ ≤ σ)
    (hI : ∀ n, Algebra.integralClosurePow
      (Ideal.span (Set.range fun i => AddMonoidAlgebra.single (a i) (1 : k))) n =
        Ideal.span (Set.range fun i => AddMonoidAlgebra.single (a i) (1 : k)) ^ n) :
    ∃ Ψ : G.toricVariety k ≅
        blowupScheme (Ideal.span (Set.range fun i => AddMonoidAlgebra.single (a i) (1 : k))),
      Ψ.hom ≫ blowupSchemeToSpec _ = G.toricMorphism k σ hGσ := by
  obtain ⟨⟨s, rfl⟩, -⟩ := id hσ
  obtain ⟨cones, isFan⟩ := G
  subst hG
  exact ⟨(blowupMonomialIdealIso k hσ a hI).symm,
    blowupMonomialIdealIso_inv_blowupSchemeToSpec k hσ a hI⟩

/-- Theorem 6.4.5(3) on a chart `U_σ` with `v ∉ σ`, over any ring: `X_{Σ'_σ}`, for the cones
`Σ'_σ` of `Σ^*(v)` inside `σ`, is isomorphic over `U_σ` to the blowup of `U_σ` along the unit
ideal. -/
theorem exists_iso_blowupScheme_top (k : Type u) [CommRing k]
    {F : Set (PointedCone ℝ (Fin r → ℝ))} (hF : IsFan F) {σ : PointedCone ℝ (Fin r → ℝ)}
    (hσ : σ ∈ F) {v : Fin r → ℤ} (hv : toReal v ∉ σ) (G : Fan r)
    (hG : G.cones = {ρ | ρ ∈ starSubdivision F v ∧ ρ ≤ σ}) (hGσ : ∀ ρ ∈ G.cones, ρ ≤ σ) :
    ∃ Ψ : G.toricVariety k ≅ blowupScheme (⊤ : Ideal (toricRing k σ)),
      Ψ.hom ≫ blowupSchemeToSpec _ = G.toricMorphism k σ hGσ := by
  have hnf : G.cones = normalFan σ (fun _ : Fin 1 => ((0 : monoid σ) : Fin r → ℤ)) := by
    rw [hG, setOf_starSubdivision_le_of_notMem hF hσ hv, normalFan_const_zero]
  have hspan : Ideal.span (Set.range fun _ : Fin 1 =>
      AddMonoidAlgebra.single (0 : monoid σ) (1 : k)) = ⊤ := by
    rw [Set.range_const, ← AddMonoidAlgebra.one_def, Ideal.span_singleton_one]
  have H := exists_iso_blowupScheme_monomialIdeal k (hF.2.1 σ hσ)
    (fun _ : Fin 1 => (0 : monoid σ)) G hnf hGσ fun n => by
      rw [hspan, Ideal.top_pow]
      exact eq_top_iff.2 ((Ideal.top_pow _ n).symm.le.trans (Algebra.pow_le_integralClosurePow ⊤ n))
  rwa [hspan] at H

/-- **Theorem 6.4.5(3)** on a chart `U_σ` with `τ ⊆ σ` and `σ` regular, over any domain:
`X_{Σ'_σ}`, for the cones `Σ'_σ` of `Σ^*(v)` inside `σ` and `v` the sum of the primitive
generators of `τ`, is isomorphic over `U_σ` to the blowup of `U_σ` along `I_{τ,σ}`. -/
theorem exists_iso_blowupScheme_orbitIdeal (k : Type u) [CommRing k] [IsDomain k]
    {F : Set (PointedCone ℝ (Fin r → ℝ))} (hF : IsFan F)
    {σ τ : PointedCone ℝ (Fin r → ℝ)} (hσ : σ ∈ F) (hτ : τ ∈ F) (hτσ : τ ≤ σ)
    {g : Finset (Fin r → ℤ)} (hg : IsPrimGens g τ) (hreg : IsRegular σ) (G : Fan r)
    (hG : G.cones = {ρ | ρ ∈ starSubdivision F (∑ w ∈ g, w) ∧ ρ ≤ σ})
    (hGσ : ∀ ρ ∈ G.cones, ρ ≤ σ) :
    ∃ Ψ : G.toricVariety k ≅ blowupScheme (orbitIdeal k σ τ),
      Ψ.hom ≫ blowupSchemeToSpec _ = G.toricMorphism k σ hGσ := by
  classical
  obtain ⟨b, t, hσb⟩ := hreg
  rw [hull_basis_eq_cone] at hσb
  subst hσb
  obtain ⟨R, hR, rfl⟩ := (isFace_of_le_of_isFan hF hτ hσ hτσ).exists_subset
  have hgR : g = R := hg.eq ⟨fun w hw => by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 (hR hw)
      exact isPrimitive_basis b l,
    (linearIndepOn_image_basis b t).mono (Finset.coe_subset.2 hR), rfl⟩
  obtain ⟨U, hUt, hRU⟩ : ∃ U ⊆ t, R = U.image b := by
    refine ⟨t.filter fun l => b l ∈ R, Finset.filter_subset _ _, Finset.ext fun w => ⟨fun hw => ?_,
      fun hw => ?_⟩⟩
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (hR hw)
      exact Finset.mem_image_of_mem b (Finset.mem_filter.2 ⟨hl, hw⟩)
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hw
      exact (Finset.mem_filter.1 hl).2
  subst hRU
  rw [hgR, Finset.sum_image fun x _ y _ h => b.injective h] at hG
  rw [orbitIdeal_cone_image_dualGen b k hUt]
  exact exists_iso_blowupScheme_monomialIdeal k (hF.2.1 _ hσ) (dualGen b t U) G
    (hG.trans (setOf_starSubdivision_le_eq_normalFan b hF hσ hUt)) hGσ
    (integralClosurePow_monomialIdeal_dualGen b k hUt)

end Toric

namespace Fan

open Toric

variable {r : ℕ} (k : Type u) [CommRing k] {F F' : Fan r} {v : Fin r → ℤ}
  (h : ∀ τ ∈ F'.cones, ∃ σ ∈ F.cones, τ ≤ σ)

/-- The chart `U_σ` of `X_Σ`, `σ ∈ Σ`, on which `I` is the ideal sheaf of the ideal `J` of
`k[S_σ]`, is a chart of the blowup `f : X_{Σ'} → X_Σ` of `X_Σ` along `I`
(`Singularity.IsReesBlowupChart`) if `X_{Σ'_σ}`, for the cones `Σ'_σ` of `Σ'` inside `σ`, is
isomorphic over `U_σ` to `Proj ⊕ J^n t^n`. -/
theorem isReesBlowupChart_ι (I : (F.toricVariety k).IdealSheafData) (σ : F.cones)
    {J : Ideal (toricRing k (σ : PointedCone ℝ (Fin r → ℝ)))}
    (hJ : I.comap (F.ι k σ) = specIdealSheaf J)
    (H : ∃ Ψ : (F'.restrictLe σ).toricVariety k ≅ blowupScheme J,
      Ψ.hom ≫ blowupSchemeToSpec J = (F'.restrictLe σ).toricMorphism k σ (restrictLe_le F' σ)) :
    IsReesBlowupChart (subdivisionMorphism k h) I (F.ι k σ) J := by
  obtain ⟨Ψ, hΨ⟩ := H
  obtain ⟨Φ, hΦ⟩ := exists_iso_restrictLe k h σ
  refine ⟨hJ, Φ.symm ≪≫ Ψ, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, reassoc_of% hΨ, Iso.inv_comp_eq,
    ← morphismRestrict_ι, reassoc_of% hΦ, Scheme.Hom.isoOpensRange_hom_ι]

/-- **Theorem 6.4.5(3)** on the chart `U_σ`, over any domain: the chart `U_σ` of `X_Σ`, `σ ∈ Σ`,
is a chart of the blowup `f : X_{Σ^*(v)} → X_Σ` of `X_Σ` along `I_τ`. Over it `f` is isomorphic to
`Proj ⊕ I_{τ,σ}^n t^n ⟶ U_σ`. -/
theorem isReesBlowupChart_ι_orbitIdealSheaf [IsDomain k]
    (hF' : F'.cones = starSubdivision F.cones v) (τ : F.cones) {g : Finset (Fin r → ℤ)}
    (hg : IsPrimGens g τ) (hv : v = ∑ w ∈ g, w)
    (hreg : ∀ σ ∈ F.cones, (τ : PointedCone ℝ (Fin r → ℝ)) ≤ σ → Toric.IsRegular σ)
    (σ : F.cones) :
    IsReesBlowupChart (subdivisionMorphism k h) (F.orbitIdealSheaf k τ) (F.ι k σ)
      (orbitIdeal k (σ : PointedCone ℝ (Fin r → ℝ)) τ) := by
  subst hv
  refine isReesBlowupChart_ι k h _ σ (F.comap_ι_orbitIdealSheaf k τ σ) ?_
  have hG : (F'.restrictLe σ).cones =
      {ρ | ρ ∈ starSubdivision F.cones (∑ w ∈ g, w) ∧ ρ ≤ (σ : PointedCone ℝ (Fin r → ℝ))} := by
    rw [← hF']
    rfl
  by_cases hτσ : (τ : PointedCone ℝ (Fin r → ℝ)) ≤ σ
  · exact exists_iso_blowupScheme_orbitIdeal k F.isFan σ.2 τ.2 hτσ hg (hreg σ σ.2 hτσ) _ hG _
  · rw [orbitIdeal_of_not_le hτσ]
    exact exists_iso_blowupScheme_top k F.isFan σ.2
      (toReal_sum_notMem F.isFan σ.2 τ.2 hg.2.2 hτσ) _ hG _

/-- **Theorem 6.4.5(3)** of Volume 10, over any domain. Let `Σ` be a fan, `k` a domain, and
`τ ∈ Σ` a cone with primitive ray generators `g = {v_1, ..., v_t}` such that every cone of `Σ`
containing `τ` is regular. Let `v = v_1 + ... + v_t` and `Σ' = Σ^*(v)`. Then the toric morphism
`f : X_{Σ'} → X_Σ` is the blowup of `X_Σ` along the ideal sheaf `I_τ` of the orbit closure
`V(τ)`, glued from `Proj` of Rees algebras: over every chart `U_σ`, `σ ∈ Σ`, it is isomorphic to
`Proj ⊕ I_{τ,σ}^n t^n ⟶ U_σ`. So `X_{Σ^*(v)} ≅ Bl_{I_τ} X_Σ` over `X_Σ`. -/
theorem isReesBlowup_orbitIdealSheaf_starSubdivision [IsDomain k]
    (hF' : F'.cones = starSubdivision F.cones v) (τ : F.cones) {g : Finset (Fin r → ℤ)}
    (hg : IsPrimGens g τ) (hv : v = ∑ w ∈ g, w)
    (hreg : ∀ σ ∈ F.cones, (τ : PointedCone ℝ (Fin r → ℝ)) ≤ σ → Toric.IsRegular σ) :
    IsReesBlowup (subdivisionMorphism k h) (F.orbitIdealSheaf k τ) := fun x => by
  obtain ⟨σ, hxσ⟩ := TopologicalSpace.Opens.mem_iSup.1 ((F.iSup_opensRange_ι k).ge (Set.mem_univ x))
  exact ⟨_, _, _, _, _, hxσ, isReesBlowupChart_ι_orbitIdealSheaf k h hF' τ hg hv hreg σ⟩

end Fan

end Singularity
