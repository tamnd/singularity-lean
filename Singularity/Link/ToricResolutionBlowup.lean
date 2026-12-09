/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.ToricSubdivisionIso
import Singularity.Link.ToricVarietyNormal
import Singularity.Link.ToricVarietyRegular
import Singularity.Scheme.NormalizedBlowupSequence

/-!
# The toric resolution is one blowup

This file proves Corollary 6.5.4(3) of Volume 10 from the normalized blowup description of each step. Let `Σ = Σ_0, Σ_1, …, Σ_n` be fans, each a subdivision of the one before, with toric morphisms `f_i : X_{Σ_i} ⟶ X_{Σ_{i-1}}`, and let `π_n : X_{Σ_n} ⟶ X_Σ` be the composite (`Singularity.Fan.subdivisionMorphism_comp`). For a star sequence, `Σ_{i+1}` is the star subdivision of `Σ_i` at a vector `v_i`, and the book shows that `f_{i+1}` is the normalized blowup of `X_{Σ_i}` along an ideal sheaf `I'_i` that is the unit ideal on the chart `U_σ` of each cone `σ` not containing `v_i`. Each `X_{Σ_i}` is an integral Noetherian scheme, locally of finite type over `k`, with integrally closed local rings (`Singularity.Link.ToricVarietyNormal`), so there is an ideal sheaf `K` on `X_Σ` whose support contains no regular point of `X_Σ` such that `π_n` is the blowup of `X_Σ` along `K` (`Singularity.Fan.exists_isBlowup_of_isNormalizedBlowup`).

## The proof

The book's argument, step by step.

* The support `V(I'_i)` contains no regular point of `X_{Σ_i}`. A regular point lies in the chart `U_σ` of a regular cone `σ` (Proposition 6.4.4(6), a hypothesis here), the cone `σ` does not contain `v_i` since every cone containing `v_i` is singular, and `I'_i` is the unit ideal on `U_σ`.
* The image of `V(I'_i)` in `X_Σ` contains no regular point. The regular cones of `Σ` stay in `Σ_i`, so `π_i` is an isomorphism over the charts of the regular cones of `Σ` (`Singularity.Fan.isIso_morphismRestrict_regular`), which cover the regular locus of `X_Σ`; then `Singularity.image_subset_compl_regularLocus` applies.
* The support `V(I'_i)` is nowhere dense: it misses the torus `U_{0}`, which is a nonempty open set of the irreducible space `X_{Σ_i}`.
* By Proposition 6.2.9(3) each `f_{i+1}` is a blowup along an ideal sheaf with support `V(I'_i)` (`Singularity.IsBlowupSequenceIn.comp_isNormalizedBlowup`), and Corollary 6.1.8 (`Singularity.IsBlowupSequenceIn.exists_isBlowup`) gives `K`.

The hypotheses that are not proved here are the following: that `f_{i+1}` is the normalized blowup along `I'_i` (Corollary 6.5.4(2), which needs the ideal sheaf `I'_i` glued on `X_{Σ_i}`); that the regular locus is covered by the charts of the regular cones (Proposition 6.4.4(6)). That toric varieties are integral, Noetherian, of finite type over `k` and normal is proved in `Singularity.Link.ToricVarietyNormal`; it needs only that the fans have a cone. The combinatorial hypotheses on the fans hold for a star sequence.

## Main results

* `Singularity.Fan.subdivisionMorphism_comp`: the composite of two toric morphisms of subdivisions.
* `Singularity.Fan.exists_isBlowup_of_isNormalizedBlowup`: Corollary 6.5.4(3).
-/

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Singularity

namespace Fan

open Toric

variable {r : ℕ}

/-- If each cone of `Σ''` lies in a cone of `Σ'` and each cone of `Σ'` lies in a cone of `Σ`, then each cone of `Σ''` lies in a cone of `Σ`. -/
theorem subdivision_trans {F F' F'' : Fan r} (h : ∀ τ ∈ F'.cones, ∃ σ ∈ F.cones, τ ≤ σ)
    (h' : ∀ τ ∈ F''.cones, ∃ σ ∈ F'.cones, τ ≤ σ) : ∀ τ ∈ F''.cones, ∃ σ ∈ F.cones, τ ≤ σ :=
  fun τ hτ =>
    let ⟨σ', hσ', hτσ'⟩ := h' τ hτ
    let ⟨σ, hσ, hσ'σ⟩ := h σ' hσ'
    ⟨σ, hσ, hτσ'.trans hσ'σ⟩

/-- For a sequence of fans `Σ_0, Σ_1, …`, each cone of `Σ_{i+1}` lying in a cone of `Σ_i`, each cone of `Σ_i` lies in a cone of `Σ_0`. -/
theorem subdivision_zero (Fs : ℕ → Fan r)
    (hsub : ∀ i, ∀ τ ∈ (Fs (i + 1)).cones, ∃ σ ∈ (Fs i).cones, τ ≤ σ) :
    ∀ i, ∀ τ ∈ (Fs i).cones, ∃ σ ∈ (Fs 0).cones, τ ≤ σ
  | 0 => fun τ hτ => ⟨τ, hτ, le_rfl⟩
  | i + 1 => subdivision_trans (subdivision_zero Fs hsub i) (hsub i)

variable (k : Type u) [Field k]

/-- The toric morphism `X_{Σ''} ⟶ X_Σ` is the composite of the toric morphisms `X_{Σ''} ⟶ X_{Σ'}` and `X_{Σ'} ⟶ X_Σ`: on the chart `U_τ` both are `U_τ → U_σ → X_Σ` for a cone `σ ∈ Σ` containing `τ`. -/
theorem subdivisionMorphism_comp {F F' F'' : Fan r} (h : ∀ τ ∈ F'.cones, ∃ σ ∈ F.cones, τ ≤ σ)
    (h' : ∀ τ ∈ F''.cones, ∃ σ ∈ F'.cones, τ ≤ σ) :
    subdivisionMorphism k h' ≫ subdivisionMorphism k h =
      subdivisionMorphism k (subdivision_trans h h') := by
  refine colimit.hom_ext fun τ => ?_
  obtain ⟨σ', hσ', hτσ'⟩ := h' τ τ.2
  obtain ⟨σ, hσ, hσ'σ⟩ := h σ' hσ'
  have hc : Spec.map (CommRingCat.ofHom (faceHom k hτσ').toRingHom) ≫
      Spec.map (CommRingCat.ofHom (faceHom k hσ'σ).toRingHom) =
        Spec.map (CommRingCat.ofHom (faceHom k (hτσ'.trans hσ'σ)).toRingHom) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← faceHom_comp hτσ' hσ'σ]
    rfl
  change F''.ι k τ ≫ subdivisionMorphism k h' ≫ subdivisionMorphism k h =
    F''.ι k τ ≫ subdivisionMorphism k (subdivision_trans h h')
  rw [← Category.assoc, ι_subdivisionMorphism k h' τ hσ' hτσ', Category.assoc,
    ι_subdivisionMorphism k h ⟨σ', hσ'⟩ hσ hσ'σ, ← Category.assoc, hc,
    ι_subdivisionMorphism k _ τ hσ (hτσ'.trans hσ'σ)]

/-- The zero cone is regular: it is spanned by the empty part of the standard basis. -/
theorem isRegular_bot : Toric.IsRegular (⊥ : PointedCone ℝ (Fin r → ℝ)) :=
  ⟨Pi.basisFun ℤ (Fin r), ∅, by simp [PointedCone.hull]⟩

/-- Let `Σ'` be a nonempty fan, so that `Y = X_{Σ'}` is integral, and let `J` be an ideal sheaf on `Y` that is the unit ideal on the chart `U_σ` of each cone `σ` not containing the nonzero vector `v`. Then the support of `J` is nowhere dense: it misses the torus. -/
theorem isNowhereDense_support (F : Fan r) [Nonempty F.cones] {v : Fin r → ℝ}
    (hv : ∀ σ ∈ F.cones, v ∈ σ → ¬ Toric.IsRegular σ) {J : (F.toricVariety k).IdealSheafData}
    (hJ : ∀ σ : F.cones, v ∉ (σ : PointedCone ℝ (Fin r → ℝ)) →
      Disjoint (J.support : Set (F.toricVariety k)) (Set.range (F.ι k σ))) :
    IsNowhereDense (J.support : Set (F.toricVariety k)) := by
  obtain ⟨τ⟩ : Nonempty F.cones := inferInstance
  have hbot := F.bot_mem τ.2
  have hvbot : v ∉ (⊥ : PointedCone ℝ (Fin r → ℝ)) := fun h => hv ⊥ hbot h isRegular_bot
  rw [J.support.isClosed.isNowhereDense_iff, ← Set.not_nonempty_iff_eq_empty]
  intro hne
  have hU : (Set.range (F.ι k ⟨⊥, hbot⟩)).Nonempty := Set.range_nonempty _
  obtain ⟨y, hy₁, hy₂⟩ := nonempty_preirreducible_inter isOpen_interior
    (F.ι k ⟨⊥, hbot⟩).opensRange.isOpen hne hU
  exact Set.disjoint_left.1 (hJ ⟨⊥, hbot⟩ hvbot) (interior_subset hy₁) hy₂

/-- **Corollary 6.5.4(3) of Volume 10**, from the normalized blowup description of the steps. Let `Σ_0, …, Σ_n` be fans, each cone of `Σ_{i+1}` lying in a cone of `Σ_i`, such that the regular cones of `Σ_0` stay in each `Σ_i` and every cone of `Σ_i` containing `v_i` is singular. Assume:

* each toric morphism `f_{i+1} : X_{Σ_{i+1}} ⟶ X_{Σ_i}` is the normalized blowup along an ideal sheaf `I'_i` that is the unit ideal on the chart of each cone not containing `v_i` (Corollary 6.5.4(2));
* the regular locus of each `X_{Σ_i}` is covered by the charts of the regular cones (Proposition 6.4.4(6));
* the fan `Σ_n` has a cone, so that every `X_{Σ_i}` with `i ≤ n` is nonempty.

Each `X_{Σ_i}` is then an integral Noetherian scheme, locally of finite type over `k`, with integrally closed local rings (`Singularity.Fan.isIntegral_toricVariety`, `Singularity.Fan.isNoetherian_toricVariety`, `Singularity.Fan.locallyOfFiniteType_toSpec`, `Singularity.Fan.isIntegrallyClosed_stalk`). Then there is an ideal sheaf `K` on `X_Σ` whose support contains no regular point such that `π_n : X_{Σ_n} ⟶ X_Σ` is the blowup of `X_Σ` along `K`. -/
theorem exists_isBlowup_of_isNormalizedBlowup (Fs : ℕ → Fan r)
    (hsub : ∀ i, ∀ τ ∈ (Fs (i + 1)).cones, ∃ σ ∈ (Fs i).cones, τ ≤ σ) (v : ℕ → Fin r → ℤ)
    (n : ℕ) (hreg : ∀ i ≤ n, ∀ σ ∈ (Fs 0).cones, Toric.IsRegular σ → σ ∈ (Fs i).cones)
    (hv : ∀ i < n, ∀ σ ∈ (Fs i).cones, toReal (v i) ∈ σ → ¬ Toric.IsRegular σ)
    (hloc : ∀ i ≤ n, ∀ x ∈ regularLocus ((Fs i).toricVariety k), ∃ σ : (Fs i).cones,
      Toric.IsRegular (σ : PointedCone ℝ (Fin r → ℝ)) ∧ x ∈ Set.range ((Fs i).ι k σ))
    (hne : (Fs n).cones.Nonempty)
    (I : ∀ i, ((Fs i).toricVariety k).IdealSheafData)
    (hI : ∀ i < n, IsNormalizedBlowup (subdivisionMorphism k (hsub i)) (I i))
    (hIσ : ∀ i < n, ∀ σ : (Fs i).cones, toReal (v i) ∉ (σ : PointedCone ℝ (Fin r → ℝ)) →
      Disjoint ((I i).support : Set ((Fs i).toricVariety k)) (Set.range ((Fs i).ι k σ))) :
    ∃ K : ((Fs 0).toricVariety k).IdealSheafData,
      Disjoint (K.support : Set ((Fs 0).toricVariety k)) (regularLocus ((Fs 0).toricVariety k)) ∧
        IsBlowup (subdivisionMorphism k (subdivision_zero Fs hsub n)) K := by
  let S : Set ((Fs 0).toricVariety k) := (regularLocus ((Fs 0).toricVariety k))ᶜ
  let U : ((Fs 0).toricVariety k).Opens :=
    ⨆ σ : {σ : (Fs 0).cones // Toric.IsRegular σ.1}, ((Fs 0).ι k σ.1).opensRange
  have hU : regularLocus ((Fs 0).toricVariety k) ⊆ U := fun x hx => by
    obtain ⟨σ, hσ, hxσ⟩ := hloc 0 (Nat.zero_le n) x hx
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨σ, hσ⟩, hxσ⟩
  have hne' : ∀ j i, i + j = n → (Fs i).cones.Nonempty := by
    intro j
    induction j with
    | zero =>
      intro i hi
      obtain rfl : i = n := by omega
      exact hne
    | succ j ihj =>
      intro i hi
      obtain ⟨τ, hτ⟩ := ihj (i + 1) (by omega)
      obtain ⟨σ, hσ, -⟩ := hsub i τ hτ
      exact ⟨σ, hσ⟩
  have key : ∀ i ≤ n,
      IsBlowupSequenceIn S (subdivisionMorphism k (subdivision_zero Fs hsub i)) := by
    intro i
    induction i with
    | zero =>
      intro _
      have : subdivisionMorphism k (subdivision_zero Fs hsub 0) = 𝟙 _ := by
        refine colimit.hom_ext fun τ => ?_
        change (Fs 0).ι k τ ≫ _ = (Fs 0).ι k τ ≫ 𝟙 _
        rw [ι_subdivisionMorphism k _ τ τ.2 le_rfl, Category.comp_id]
        exact (Fs 0).faceHom_comp_ι k (τ := τ) (σ := τ) le_rfl
      rw [this]
      exact IsBlowupSequenceIn.refl
    | succ i ih =>
      intro hi
      have hin : i < n := hi
      have : Nonempty (Fs i).cones :=
        (hne' (n - i) i (Nat.add_sub_cancel' hin.le)).to_subtype
      have hcomp : subdivisionMorphism k (subdivision_zero Fs hsub (i + 1)) =
          subdivisionMorphism k (hsub i) ≫ subdivisionMorphism k (subdivision_zero Fs hsub i) :=
        (subdivisionMorphism_comp k _ _).symm
      -- The support of `I'_i` contains no regular point.
      have hdisj : Disjoint ((I i).support : Set ((Fs i).toricVariety k))
          (regularLocus ((Fs i).toricVariety k)) := by
        refine Set.disjoint_left.2 fun x hx hxreg => ?_
        obtain ⟨σ, hσ, hxσ⟩ := hloc i hin.le x hxreg
        exact Set.disjoint_left.1 (hIσ i hin σ fun hvσ => hv i hin σ σ.2 hvσ hσ) hx hxσ
      have hiso : IsIso (subdivisionMorphism k (subdivision_zero Fs hsub i) ∣_ U) :=
        isIso_morphismRestrict_regular k _ (hreg i hin.le)
      rw [hcomp]
      exact (ih hin.le).comp_isNormalizedBlowup ((Fs i).toSpec k)
        ((Fs i).isIntegrallyClosed_stalk k)
        (isNowhereDense_support k (Fs i) (hv i hin) (hIσ i hin))
        (image_subset_compl_regularLocus _ U hU hdisj) (hI i hin)
  obtain ⟨K, hKS, hK⟩ := (key n le_rfl).exists_isBlowup
  exact ⟨K, Set.disjoint_left.2 fun x hx => hKS hx, hK⟩

end Fan

end Singularity
