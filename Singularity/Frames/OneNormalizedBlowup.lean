/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.RegularModel

/-!
# One normalized blowup of the normalization

This file proves Step 2 of the proof of Proposition 12.1.4 of Volume 10 and Step 5 of the proof of Theorem 12.3.1 on one component. Let `Y` be an integral Noetherian scheme with integrally closed local rings, locally of finite type over a field, and `F` a closed nowhere dense set. A normalized blowup along an ideal sheaf with support in `F`, followed by a normalized blowup along an ideal sheaf with support in the preimage of `F`, is again a normalized blowup of `Y` along an ideal sheaf with support in `F`. The ideal is `J J''_d`, for the ideal `J''_d` of Proposition 6.2.10(1) (`normalizedBlowupComposition`), and Proposition 6.2.10(3) (`IsNormalizedBlowup.comp_of_comap_eq`) identifies the composite. The support statement is (12.1.1).

Step 5 applies this three times to the chain `W ⟶ Y₁ ⟶ Z₀ ⟶ X₁ ⟶ X̃` of Steps 2 to 4 (`exists_regular_model`), where `X₁ ⟶ X̃` is the normalized blowup along `π`, `Z₀ ⟶ X₁` the one along `I` and `Y₁ ⟶ Z₀` the one along the ideal `𝔗₀` of the step. The book composes `Y₁ ⟶ X₁` first, as the normalized blowup along the step `I₁`, and applies Proposition 6.2.10 twice.

## Main results

* `Singularity.IsNormalizedBlowup.exists_comp_of_support_subset`: two normalized blowups over `F` compose to one (Step 2 of Proposition 12.1.4).
* `Singularity.IsNormalizedBlowup.exists_oneNormalizedBlowup`: Step 5 of the proof of Theorem 12.3.1 on one component.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData

universe u

namespace Singularity

variable {X X₁ X₂ : Scheme.{u}}

/-- Step 2 of the proof of **Proposition 12.1.4** of Volume 10, one application of Proposition 6.2.10. Let `X` be an integral Noetherian scheme with integrally closed local rings, locally of finite type over a field, and `F` a closed nowhere dense set in `X`. Let `p : X₁ ⟶ X` be a normalized blowup along an ideal sheaf `J` with support in `F`, and `q : X₂ ⟶ X₁` a normalized blowup along an ideal sheaf `J'` with support in the preimage of `F`. Then `q ≫ p` is the normalized blowup of `X` along an ideal sheaf with support in `F`. -/
theorem IsNormalizedBlowup.exists_comp_of_support_subset {k : Type u} [Field k] [IsIntegral X]
    [IsNoetherian X] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {F : Set X} (hF : IsClosed F) (hFn : IsNowhereDense F) {J : X.IdealSheafData}
    (hJF : (J.support : Set X) ⊆ F) {p : X₁ ⟶ X} (hp : IsNormalizedBlowup p J)
    {J' : X₁.IdealSheafData} (hJ'F : (J'.support : Set X₁) ⊆ p.base ⁻¹' F) {q : X₂ ⟶ X₁}
    (hq : IsNormalizedBlowup q J') :
    ∃ K : X.IdealSheafData, IsNormalizedBlowup (q ≫ p) K ∧ (K.support : Set X) ⊆ F := by
  have hJ := hFn.mono hJF
  have hJ' : IsNowhereDense (J'.support : Set X₁) :=
    (hp.preservesGenericPoints.isNowhereDense_preimage_of_isClosed hF hFn).mono hJ'F
  obtain ⟨d, hd⟩ := normalizedBlowupComposition (.of_field s) hX J hJ X₁ p hp J' hJ'
  obtain ⟨heq, hs⟩ := hd d le_rfl
  set J'' := compositeIdeal p J J' d
  have hy : ∀ y, stalkIdeal (J''.comap p) y = stalkIdeal (J.comap p ^ d * J') y := fun y => by
    rw [stalkIdeal_comap, heq, stalkIdeal_mul, stalkIdeal_pow, stalkIdeal_comap]
  have h : J''.comap p = J.comap p ^ d * J' :=
    le_antisymm (le_of_stalkIdeal_le fun y => (hy y).le) (le_of_stalkIdeal_le fun y => (hy y).ge)
  refine ⟨J * J'', hp.comp_of_comap_eq (.of_field s) hX hJ hJ' h hs hq, ?_⟩
  rw [support_mul, TopologicalSpace.Closeds.coe_sup]
  refine Set.union_subset hJF (hs.trans (Set.union_subset hJF ?_))
  rintro _ ⟨y, hy, rfl⟩
  exact hJ'F hy

/-- Step 5 of the proof of **Theorem 12.3.1** of Volume 10 on one component. Let `Y` be an integral Noetherian scheme with integrally closed local rings, locally of finite type over a field (the normalization `X̃`), `D` an ideal sheaf on `Y` with nowhere dense support (the ideal `π`), and `p₁ : X₁ ⟶ Y` the normalized blowup along `D`. Let `g₀ : Z₀ ⟶ X₁`, `ρ : Y₁ ⟶ Z₀` and `g' : W ⟶ Y₁` be normalized blowups along ideal sheaves over the support of `D` (Steps 2 to 4, `exists_regular_model`). Then `g' ≫ ρ ≫ g₀ ≫ p₁` is the normalized blowup of `Y` along an ideal sheaf with support in that of `D`, by three applications of Proposition 6.2.10 (`IsNormalizedBlowup.exists_comp_of_support_subset`). -/
theorem IsNormalizedBlowup.exists_oneNormalizedBlowup {k : Type u} [Field k] [IsIntegral X]
    [IsNoetherian X] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {D : X.IdealSheafData}
    (hDn : IsNowhereDense (D.support : Set X)) {p₁ : X₁ ⟶ X} (hp₁ : IsNormalizedBlowup p₁ D)
    {Z₀ Y₁ W : Scheme.{u}} {g₀ : Z₀ ⟶ X₁} {I : X₁.IdealSheafData}
    (hI : (I.support : Set X₁) ⊆ p₁.base ⁻¹' D.support) (hg₀ : IsNormalizedBlowup g₀ I)
    {ρ : Y₁ ⟶ Z₀} {T : Z₀.IdealSheafData}
    (hT : (T.support : Set Z₀) ⊆ (g₀ ≫ p₁).base ⁻¹' D.support) (hρ : IsNormalizedBlowup ρ T)
    {g' : W ⟶ Y₁} {I' : Y₁.IdealSheafData}
    (hI' : (I'.support : Set Y₁) ⊆ (ρ ≫ g₀ ≫ p₁).base ⁻¹' D.support)
    (hg' : IsNormalizedBlowup g' I') :
    ∃ K : X.IdealSheafData, IsNormalizedBlowup (g' ≫ ρ ≫ g₀ ≫ p₁) K ∧
      (K.support : Set X) ⊆ D.support := by
  have hF := D.support.isClosed
  obtain ⟨K₁, hK₁, hK₁D⟩ := hp₁.exists_comp_of_support_subset s hX hF hDn subset_rfl hI hg₀
  obtain ⟨K₂, hK₂, hK₂D⟩ := hK₁.exists_comp_of_support_subset s hX hF hDn hK₁D hT hρ
  exact hK₂.exists_comp_of_support_subset s hX hF hDn hK₂D hI' hg'

end Singularity
