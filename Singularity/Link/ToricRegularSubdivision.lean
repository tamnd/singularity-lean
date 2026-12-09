/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.ToricProper
import Singularity.Link.ToricResolutionSnc
import Singularity.Link.ToricSubdivisionIso

/-!
# Corollary 6.5.4(1): the toric morphism of a regular subdivision

Let `k` be a field, `Σ` a fan, `X = X_Σ` over `k` with torus `T`, and `Σ'` a regular subdivision of `Σ` with toric morphism `f : X' = X_{Σ'} → X`. Corollary 6.5.4(1) of Volume 10 of the handbook says that `X'` is regular, that `f` is proper and birational, that `f` is an isomorphism over `U_σ` for every `σ ∈ Σ ∩ Σ'`, that `f^{-1}(T) = T`, and that `f^{-1}(X ∖ T) = X' ∖ T` is an snc divisor. This file puts these claims together (`Singularity.Fan.regularSubdivision_resolution`).

## The proof

The book's argument, step by step.

* `X'` is regular because every cone of `Σ'` is regular (Proposition 6.4.4(6), `Singularity.Fan.isRegularScheme_toricVariety_iff`).
* `f` is proper by Theorem 6.4.5(2) (`Singularity.Fan.isProper_subdivisionMorphism_of_subdivides`), and it is an isomorphism over `U_σ` for `σ ∈ Σ ∩ Σ'` (`Singularity.Fan.isIso_morphismRestrict`).
* The torus `T` is the chart `U_{0}` of the zero cone (`Singularity.Fan.torus_eq`), and `{0}` lies in both fans when they have a cone. So `f^{-1}(T) = T` (`Singularity.Fan.preimage_torus_eq`), and `f` is an isomorphism over `T` (`Singularity.Fan.isIso_morphismRestrict_torus_of_subdivides`). The torus is dense (`Singularity.Fan.dense_torus`, from `Singularity.Fan.dense_opensRange_ι_bot`), and `f` is birational. When `Σ` is empty, `Σ'` is empty too, since the supports agree, and both schemes are empty.
* By Proposition 6.4.4(7) and Proposition 6.3.4, the complement of the torus in `X'` is an snc divisor (`Singularity.Fan.isSncDivisor_boundary`), and it is `f^{-1}(X ∖ T)` because `f^{-1}(T) = T`.

## Main results

* `Singularity.Fan.torus_eq`: the torus is the chart of the zero cone.
* `Singularity.Fan.dense_torus`: the torus is dense.
* `Singularity.Fan.preimage_torus_eq`: `f^{-1}(T) = T`.
* `Singularity.Fan.isIso_morphismRestrict_torus_of_subdivides`: `f` is an isomorphism over `T`.
* `Singularity.Fan.regularSubdivision_resolution`: Corollary 6.5.4(1).
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace Fan

open Toric

variable {r : ℕ} (k : Type u) [Field k]

/-- The torus of `X_Σ` is the chart `U_{0}` of the zero cone, when the zero cone lies in `Σ`. -/
theorem torus_eq (F : Fan r) (h : (⊥ : PointedCone ℝ (Fin r → ℝ)) ∈ F.cones) :
    F.torus k = (F.ι k ⟨⊥, h⟩).opensRange := by
  refine le_antisymm (iSup_le fun σ => ?_) (le_iSup_of_le ⟨⟨⊥, h⟩, rfl⟩ le_rfl)
  obtain ⟨⟨σ, hσ⟩, hσ0⟩ := σ
  change σ = ⊥ at hσ0
  subst hσ0
  exact le_rfl

/-- The toric variety of a fan with no cones is empty. -/
theorem isEmpty_toricVariety (F : Fan r) (h : ¬ F.cones.Nonempty) :
    IsEmpty (F.toricVariety k) :=
  ⟨fun x => h (let ⟨σ, _⟩ := F.exists_ι_eq k x; ⟨σ.1, σ.2⟩)⟩

/-- The torus of `X_Σ` is dense: it is the chart of the zero cone (`Singularity.Fan.dense_opensRange_ι_bot`), or `X_Σ` is empty. -/
theorem dense_torus (F : Fan r) : Dense (F.torus k : Set (F.toricVariety k)) := by
  by_cases hne : F.cones.Nonempty
  · obtain ⟨σ, hσ⟩ := hne
    rw [torus_eq k F (F.bot_mem hσ)]
    exact dense_opensRange_ι_bot k F hσ
  · have := isEmpty_toricVariety k F hne
    exact fun x => isEmptyElim x

variable {F F' : Fan r}

/-- **Corollary 6.5.4(1)**, `f^{-1}(T) = T`: the preimage of the torus of `X_Σ` under the toric morphism `f : X_{Σ'} → X_Σ` is the torus of `X_{Σ'}`. -/
theorem preimage_torus_eq (h : ∀ τ ∈ F'.cones, ∃ σ ∈ F.cones, τ ≤ σ) :
    subdivisionMorphism k h ⁻¹ᵁ F.torus k = F'.torus k := by
  by_cases hne : F'.cones.Nonempty
  · obtain ⟨τ, hτ⟩ := hne
    obtain ⟨σ, hσ, -⟩ := h τ hτ
    rw [torus_eq k F (F.bot_mem hσ), torus_eq k F' (F'.bot_mem hτ)]
    exact preimage_opensRange_ι k h _ _
  · have := isEmpty_toricVariety k F' hne
    ext x
    exact isEmptyElim x

/-- If `Σ'` subdivides `Σ` and `Σ` has a cone, then `Σ'` has a cone: the supports agree and contain `0`. -/
theorem nonempty_of_subdivides (hs : Subdivides F'.cones F.cones) (hne : F.cones.Nonempty) :
    F'.cones.Nonempty := by
  obtain ⟨σ, hσ⟩ := hne
  have h0 : (0 : Fin r → ℝ) ∈ support F'.cones :=
    hs.2 ▸ Set.mem_iUnion₂.2 ⟨σ, hσ, σ.zero_mem⟩
  obtain ⟨τ, hτ, -⟩ := Set.mem_iUnion₂.1 h0
  exact ⟨τ, hτ⟩

/-- **Corollary 6.5.4(1)**: if `Σ'` subdivides `Σ`, the toric morphism `f : X_{Σ'} → X_Σ` is an isomorphism over the torus `T` of `X_Σ`. -/
theorem isIso_morphismRestrict_torus_of_subdivides (hs : Subdivides F'.cones F.cones) :
    IsIso (subdivisionMorphism k hs.1 ∣_ F.torus k) := by
  by_cases hne : F.cones.Nonempty
  · obtain ⟨τ, hτ⟩ := nonempty_of_subdivides hs hne
    obtain ⟨σ, hσ⟩ := hne
    rw [torus_eq k F (F.bot_mem hσ)]
    exact isIso_morphismRestrict k hs.1 (F.bot_mem hσ) (F'.bot_mem hτ)
  · have := isEmpty_toricVariety k F hne
    have : IsEmpty (F.torus k) := ⟨fun x => isEmptyElim x.1⟩
    infer_instance

/-- **Corollary 6.5.4(1)** of Volume 10 (toric resolution). Let `k` be a field, `Σ` a fan, `X = X_Σ` over `k` with torus `T`, and `Σ'` a regular subdivision of `Σ` with toric morphism `f : X' = X_{Σ'} → X`. Then:

* `X'` is regular;
* `f` is proper;
* `f` is birational: it is an isomorphism over the dense open set `T`, whose preimage is dense;
* `f` is an isomorphism over `U_σ` for every `σ ∈ Σ ∩ Σ'`;
* `f^{-1}(T) = T`, so `f^{-1}(X ∖ T) = X' ∖ T`;
* `X' ∖ T`, with its reduced structure, is an snc divisor. -/
theorem regularSubdivision_resolution (hs : Subdivides F'.cones F.cones)
    (hreg : IsRegularFan F'.cones) :
    IsRegularScheme (F'.toricVariety k) ∧ IsProper (subdivisionMorphism k hs.1) ∧
      (Dense (F.torus k : Set (F.toricVariety k)) ∧
        Dense ((subdivisionMorphism k hs.1 ⁻¹ᵁ F.torus k : (F'.toricVariety k).Opens) :
          Set (F'.toricVariety k)) ∧
        IsIso (subdivisionMorphism k hs.1 ∣_ F.torus k)) ∧
      (∀ σ (hσ : σ ∈ F.cones), σ ∈ F'.cones →
        IsIso (subdivisionMorphism k hs.1 ∣_ (F.ι k ⟨σ, hσ⟩).opensRange)) ∧
      subdivisionMorphism k hs.1 ⁻¹ᵁ F.torus k = F'.torus k ∧
      ⇑(subdivisionMorphism k hs.1) ⁻¹' (F.torus k : Set (F.toricVariety k))ᶜ =
        (F'.torus k : Set (F'.toricVariety k))ᶜ ∧
      IsSncDivisor (F'.boundary k) := by
  have hT := preimage_torus_eq k hs.1
  refine ⟨(isRegularScheme_toricVariety_iff F' k).2 hreg,
    isProper_subdivisionMorphism_of_subdivides k hs,
    ⟨dense_torus k F, hT ▸ dense_torus k F', isIso_morphismRestrict_torus_of_subdivides k hs⟩,
    fun σ hσ hσ' => isIso_morphismRestrict k hs.1 hσ hσ', hT, ?_, F'.isSncDivisor_boundary hreg⟩
  rw [Set.preimage_compl]
  exact congrArg (fun U : (F'.toricVariety k).Opens => (U : Set (F'.toricVariety k))ᶜ) hT

end Fan

end Singularity
