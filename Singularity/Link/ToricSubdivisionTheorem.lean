/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Toric.StarFacets
import Singularity.Frames.Toric.StarFan
import Singularity.Link.ToricOrbitReesBlowup
import Singularity.Link.ToricProper

/-!
# Theorem 6.4.5: subdivisions and toric morphisms, in one statement

Theorem 6.4.5 of Volume 10 of the handbook (node SG0V10060Y) is about star subdivisions of a fan and the toric morphism of a subdivision. Each part is proved in its own file. This file states the three parts together, over a commutative ring `A`, as one theorem, `Singularity.Fan.subdivisionTheorem`.

1. For a fan `Σ` and a primitive `v ∈ |Σ| ∩ N`, the star subdivision `Σ^*(v)` is a fan that subdivides `Σ` (`Singularity.starSubdivisionIsFan`). For `σ ∈ Σ` with `v ∉ σ`, the cones of `Σ^*(v)` inside `σ` are the faces of `σ` (`Singularity.Toric.setOf_starSubdivision_le_of_notMem`). For `σ ∈ Σ` with `v ∈ σ`, they are the faces of the cones `⟨G, v⟩`, `G` a facet of `σ` with `v ∉ G` (`Singularity.Toric.setOf_starSubdivision_le_of_mem_eq_facets`), and on `⟨G, v⟩` the support function `φ_v` is `n_G / n_G(v)` for the inner normal `n_G` of `G` (`Singularity.Toric.starHeight_eq_div_of_isFace`).
2. Let `Σ'` subdivide `Σ` and `f : X_{Σ'} → X_Σ` be the toric morphism. Every cone `σ ∈ Σ` is the union of the cones of `Σ'` inside it (`Singularity.Fan.exists_mem_le_of_support_eq`), `f⁻¹(U_σ)` is the union of the charts `U_{σ'}`, `σ' ∈ Σ'`, `σ' ⊆ σ` (`Singularity.Fan.preimage_opensRange_ι_eq_iSup`), and `f` is proper (`Singularity.Fan.isProper_subdivisionMorphism`). For `σ ∈ Σ ∩ Σ'`, `f` is the identity of `U_σ` (`Singularity.Fan.ι_subdivisionMorphism_self`, `Singularity.Fan.preimage_opensRange_ι`, `Singularity.Fan.isIso_morphismRestrict`); the zero cone, whose chart is the torus `T`, is such a cone. For `A` a domain, `f` is birational (`Singularity.Fan.birational_subdivisionMorphism`).
3. For `A` a domain and `τ ∈ Σ` with primitive ray generators `v_1, ..., v_t` such that every cone of `Σ` containing `τ` is regular, the toric morphism `X_{Σ^*(v)} → X_Σ`, `v = v_1 + ... + v_t`, is the blowup of `X_Σ` along the ideal sheaf `I_τ`, glued from `Proj` of Rees algebras (`Singularity.Fan.isReesBlowup_orbitIdealSheaf_starSubdivision`), and it is the blowup in the sense of the universal property when `A` is also Noetherian (`Singularity.Fan.isBlowup_orbitIdealSheaf_starSubdivision`).

## Main results

* `Singularity.Fan.subdivisionTheorem`: Theorem 6.4.5 over a commutative ring `A`.
-/

open AlgebraicGeometry CategoryTheory

open scoped Matrix

universe u

namespace Singularity

namespace Fan

open Toric

variable {r : ℕ}

/-- **Theorem 6.4.5** over a commutative ring `A`.

1. For a fan `Σ` and a primitive `v ∈ |Σ| ∩ N`, the star subdivision `Σ^*(v)` is a fan that subdivides `Σ`. For `σ ∈ Σ`, the cones of `Σ^*(v)` inside `σ` are the faces of `σ` if `v ∉ σ`, and the faces of the cones `⟨G, v⟩`, `G` a facet of `σ` with `v ∉ G`, if `v ∈ σ`; on `⟨G, v⟩` the support function `φ_v` is `n / n(v)` for any `n ∈ σ^∨` with `G = σ ∩ n^⊥`.
2. For a fan `Σ'` that subdivides `Σ`, with toric morphism `f : X_{Σ'} → X_Σ`: every cone `σ ∈ Σ` is the union of the cones of `Σ'` inside it, `f⁻¹(U_σ)` is the union of the charts `U_{σ'}` for `σ' ∈ Σ'` inside `σ`, and `f` is proper. The zero cone, whose chart is the torus, lies in `Σ` and `Σ'`, and for every `σ ∈ Σ ∩ Σ'` the morphism `f` is the identity of `U_σ`: it restricts the chart `U_σ` of `X_{Σ'}` to that of `X_Σ`, `f⁻¹(U_σ) = U_σ`, and `f` is an isomorphism over `U_σ`. If `A` is a domain, `f` is birational: an isomorphism over a dense open whose preimage is dense.
3. For `A` a domain, a cone `τ ∈ Σ` with primitive ray generators `g` such that every cone of `Σ` containing `τ` is regular, and `Σ' = Σ^*(v)` for `v` the sum of the vectors of `g`, the toric morphism `X_{Σ'} → X_Σ` is the blowup of `X_Σ` along the ideal sheaf `I_τ` of the orbit closure `V(τ)`: glued from `Proj` of Rees algebras, and with the universal property of the blowup when `A` is Noetherian. -/
theorem subdivisionTheorem (A : Type u) [CommRing A] :
    -- part 1
    (∀ (F : Set (PointedCone ℝ (Fin r → ℝ))) (v : Fin r → ℤ), IsFan F → IsPrimitive v →
      toReal v ∈ support F →
      IsFan (starSubdivision F v) ∧ Subdivides (starSubdivision F v) F ∧
      (∀ σ ∈ F, toReal v ∉ σ → {ρ | ρ ∈ starSubdivision F v ∧ ρ ≤ σ} = {τ | IsFace τ σ}) ∧
      (∀ σ ∈ F, toReal v ∈ σ →
        {ρ | ρ ∈ starSubdivision F v ∧ ρ ≤ σ} =
          {ρ | ∃ G, IsFacet G σ ∧ toReal v ∉ G ∧ IsFace ρ (G ⊔ PointedCone.hull ℝ {toReal v})} ∧
        ∀ (G : PointedCone ℝ (Fin r → ℝ)) (n : Fin r → ℝ), IsFacet G σ → toReal v ∉ G →
          n ∈ dual σ → (∀ u, u ∈ G ↔ u ∈ σ ∧ n ⬝ᵥ u = 0) →
          ∀ u ∈ G ⊔ PointedCone.hull ℝ {toReal v},
            starHeight F (toReal v) u = n ⬝ᵥ u / n ⬝ᵥ toReal v)) ∧
    -- part 2
    (∀ (F F' : Fan r) (hs : Subdivides F'.cones F.cones),
      (∀ σ ∈ F.cones, ∀ u ∈ σ, ∃ τ ∈ F'.cones, τ ≤ σ ∧ u ∈ τ) ∧
      (∀ (σ : PointedCone ℝ (Fin r → ℝ)) (hσ : σ ∈ F.cones),
        subdivisionMorphism A hs.1 ⁻¹ᵁ (F.ι A ⟨σ, hσ⟩).opensRange =
          ⨆ κ : {κ : F'.cones // (κ : PointedCone ℝ (Fin r → ℝ)) ≤ σ},
            (F'.ι A κ.1).opensRange) ∧
      IsProper (subdivisionMorphism A hs.1) ∧
      (F.cones.Nonempty → (⊥ : PointedCone ℝ (Fin r → ℝ)) ∈ F.cones ∧
        (⊥ : PointedCone ℝ (Fin r → ℝ)) ∈ F'.cones) ∧
      (∀ (σ : PointedCone ℝ (Fin r → ℝ)) (hσ : σ ∈ F.cones) (hσ' : σ ∈ F'.cones),
        F'.ι A ⟨σ, hσ'⟩ ≫ subdivisionMorphism A hs.1 = F.ι A ⟨σ, hσ⟩ ∧
        subdivisionMorphism A hs.1 ⁻¹ᵁ (F.ι A ⟨σ, hσ⟩).opensRange = (F'.ι A ⟨σ, hσ'⟩).opensRange ∧
        IsIso (subdivisionMorphism A hs.1 ∣_ (F.ι A ⟨σ, hσ⟩).opensRange)) ∧
      (IsDomain A → F'.cones.Nonempty →
        ∃ U : (F.toricVariety A).Opens, Dense (U : Set (F.toricVariety A)) ∧
          Dense ((subdivisionMorphism A hs.1 ⁻¹ᵁ U : (F'.toricVariety A).Opens) :
            Set (F'.toricVariety A)) ∧ IsIso (subdivisionMorphism A hs.1 ∣_ U))) ∧
    -- part 3
    (IsDomain A → ∀ (F F' : Fan r) (h : ∀ τ ∈ F'.cones, ∃ σ ∈ F.cones, τ ≤ σ) (τ : F.cones)
      (g : Finset (Fin r → ℤ)), IsPrimGens g τ →
      (∀ σ ∈ F.cones, (τ : PointedCone ℝ (Fin r → ℝ)) ≤ σ → Toric.IsRegular σ) →
      F'.cones = starSubdivision F.cones (∑ w ∈ g, w) →
      IsReesBlowup (subdivisionMorphism A h) (F.orbitIdealSheaf A τ) ∧
        (IsNoetherianRing A → IsBlowup (subdivisionMorphism A h) (F.orbitIdealSheaf A τ))) := by
  refine ⟨fun F v hF hv hvF => ?_, fun F F' hs => ?_, fun hA F F' h τ g hg hreg hF' => ?_⟩
  · refine ⟨(starSubdivisionIsFan r F v hF hv hvF).1, (starSubdivisionIsFan r F v hF hv hvF).2,
      fun σ hσ hx => setOf_starSubdivision_le_of_notMem hF hσ hx, fun σ hσ hx =>
        ⟨setOf_starSubdivision_le_of_mem_eq_facets hF hσ hx, fun G n _ hvG hn hGn u hu =>
          starHeight_eq_div_of_isFace hF hσ hx hn hGn hvG hu⟩⟩
  · refine ⟨fun σ hσ u hu => exists_mem_le_of_support_eq hs.1 hs.2 hσ hu,
      fun σ hσ => preimage_opensRange_ι_eq_iSup A hs.1 hσ,
      isProper_subdivisionMorphism A hs.1 hs.2, fun ⟨σ, hσ⟩ => ?_,
      fun σ hσ hσ' => ⟨ι_subdivisionMorphism_self A hs.1 hσ hσ',
        preimage_opensRange_ι A hs.1 hσ hσ', isIso_morphismRestrict A hs.1 hσ hσ'⟩,
      fun hA ⟨τ, hτ⟩ => ?_⟩
    · have h0 : (0 : Fin r → ℝ) ∈ support F'.cones := by
        rw [hs.2]
        exact Set.mem_biUnion hσ (zero_mem σ)
      obtain ⟨τ, hτ, -⟩ := Set.mem_iUnion₂.1 h0
      exact ⟨F.bot_mem hσ, F'.bot_mem hτ⟩
    · haveI := hA
      exact birational_subdivisionMorphism A hs.1 hτ
  · haveI := hA
    refine ⟨isReesBlowup_orbitIdealSheaf_starSubdivision A h hF' τ hg rfl hreg, fun hN => ?_⟩
    haveI := hN
    exact isBlowup_orbitIdealSheaf_starSubdivision A h hF' τ hg rfl hreg

end Fan

end Singularity
