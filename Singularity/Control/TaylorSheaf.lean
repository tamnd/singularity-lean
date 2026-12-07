/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.LogRegular
import Singularity.Control.StepConstruction

/-!
# The Taylor ideal sheaf and its extension

Proposition 9.3.5(1) of Volume 10 of the handbook gives, on the log regular locus `U` of a normalized blowup `X_s`, a coherent ideal `𝔗` whose stalk at every point `z ∈ U` is the Taylor coefficient ideal `Tc_{𝒪_{X_s,z}}(J)`. The proof of Proposition 9.3.5(2) extends it to the ideal `𝔗₀` of `𝒪_{X_s}` that contains `J 𝒪_{X_s}`. This file carries out that extension, so that the hypothesis `TaylorIdealSheaf` used by `exists_isStepAt` follows from Proposition 9.3.5(1) itself.

The book takes for `𝔗₀` the kernel of `𝒪_{X_s} → j_*(𝒪_U/𝔗)`, where `j : U → X_s` is the inclusion. Here this kernel is the push-forward `𝔗.map j` of ideal sheaves, and `𝔗₀ = 𝔗.map j ⊔ J 𝒪_{X_s}`. The restriction of `𝔗.map j` to `U` is `𝔗` again because `j` is a quasi-compact open immersion, `X_s` being Noetherian. At a point of `U` the stalk of `𝔗₀` is `Tc(J) + J = Tc(J)`, by Lemma 9.1.5, and the inclusion `J 𝒪_{X_s} ⊆ 𝔗₀` holds by construction.

## Main definitions

* `TaylorIdealOnLocus p π s J`: Proposition 9.3.5(1), with the openness of the log regular locus (Proposition 9.1.2(a)), as a named hypothesis.

## Main results

* `comap_map_of_isOpenImmersion`: the restriction to `U` of the push-forward of an ideal sheaf on `U` along a quasi-compact open immersion is the ideal sheaf itself.
* `stalkIdeal_map_of_isOpenImmersion`: the stalks of the push-forward at the points of `U`.
* `taylorIdealSheaf_of_taylorIdealOnLocus`: `TaylorIdealSheaf` follows from Proposition 9.3.5(1) when `X` is Noetherian.
* `exists_isStepAt_of_taylorIdealOnLocus`: Proposition 9.3.5(1) and (2), the step, with Proposition 9.3.5(1) in the form of the book.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

variable {X Z : Scheme.{u}}

/-- Let `ι : U ⟶ Z` be a quasi-compact open immersion and `T` an ideal sheaf on `U`. The restriction to `U` of the push-forward `T.map ι` is `T`. The closed subscheme of `T` is the inverse image of itself along `ι`, because `ι` is a monomorphism, and the kernel of a quasi-compact morphism is compatible with restriction to open subschemes. -/
theorem comap_map_of_isOpenImmersion {U : Scheme.{u}} (ι : U ⟶ Z) [IsOpenImmersion ι]
    [QuasiCompact ι] (T : U.IdealSheafData) : (T.map ι).comap ι = T := by
  have H : IsPullback T.subschemeι (𝟙 _) ι (T.subschemeι ≫ ι) := by
    have h := (IsPullback.of_id_snd (f := T.subschemeι)).paste_horiz
      (IsKernelPair.id_of_mono ι)
    rwa [Category.comp_id] at h
  ext W : 2
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  have h := Scheme.ker_ideal_of_isPullback_of_isOpenImmersion
    (T.subschemeι ≫ ι) T.subschemeι (𝟙 _) ι H W
  rw [Scheme.IdealSheafData.ker_subschemeι] at h
  exact h.symm

/-- Let `ι : U ⟶ Z` be a quasi-compact open immersion and `T` an ideal sheaf on `U`. The stalk of `T` at `v` is the image of the stalk of the push-forward `T.map ι` at `ι v`. -/
theorem stalkIdeal_map_of_isOpenImmersion {U : Scheme.{u}} (ι : U ⟶ Z) [IsOpenImmersion ι]
    [QuasiCompact ι] (T : U.IdealSheafData) (v : U) :
    stalkIdeal T v = (stalkIdeal (T.map ι) (ι v)).map (ι.stalkMap v).hom := by
  conv_lhs => rw [← comap_map_of_isOpenImmersion ι T]
  rw [stalkIdeal_comap]
  rfl

/-- Proposition 9.3.5(1) of Volume 10 of the handbook for the ideals `s` and `J`, as a named hypothesis. Let `g : Z ⟶ X` be a normalized blowup along `s` and `U` the log regular locus of `Z` for `π 𝒪_Z`, which is open (Proposition 9.1.2(a)). There is a coherent ideal `𝔗` on `U` with `𝔗_z = Tc_{𝒪_{Z,z}}(J)` for every `z ∈ U`, where the Taylor coefficient ideal is computed with any log chart, any lifts of an absolute `p`-basis of the residue field and any log Taylor map (Lemma 9.1.6(1)). The book proves it for `X` of finite type over an F-finite field of characteristic `p`, by spreading the bijectivity of the map `Φ` of Theorem 9.1.4 to a neighbourhood of each point of `U` and gluing. -/
def TaylorIdealOnLocus (p : ℕ) (π s J : X.IdealSheafData) : Prop :=
  ∀ (Z : Scheme.{u}) (g : Z ⟶ X), IsNormalizedBlowup g s → ∃ U : Z.Opens,
    (U : Set Z) = logRegularLocus (π.comap g) ∧ ∃ T : U.toScheme.IdealSheafData,
    ∀ (z : U.toScheme) (C : LogChart (U.toScheme.presheaf.stalk z) (pullbackIdealAt (U.ι ≫ g) π z))
      (n : ℕ) (b : Fin n → U.toScheme.presheaf.stalk z),
      (∃ _ : ExpChar (ResidueField (U.toScheme.presheaf.stalk z)) p,
        IsAbsolutePBasis p (fun m => residue _ (b m))) →
      ∀ τ, IsLogTaylorMap C b τ → stalkIdeal T z = taylorCoeffIdeal τ (pullbackIdealAt (U.ι ≫ g) J z)

/-- The extension in the proof of Proposition 9.3.5(2) of Volume 10 of the handbook: for a Noetherian scheme `X`, Proposition 9.3.5(1) gives the hypothesis `TaylorIdealSheaf`. For a normalized blowup `g : Z ⟶ X` along `s` with log regular locus `j : U ⟶ Z` and the ideal `𝔗` on `U`, the ideal `𝔗₀ = 𝔗.map j ⊔ J 𝒪_Z` contains `J 𝒪_Z`, and its stalk at a point of `U` is `Tc(J) + J = Tc(J)`. The data at a point of `Z` are transported to `U` along the isomorphism of local rings. -/
theorem taylorIdealSheaf_of_taylorIdealOnLocus [IsNoetherian X] {p : ℕ}
    {π s J : X.IdealSheafData} (h : TaylorIdealOnLocus p π s J) : TaylorIdealSheaf p π s J := by
  intro Z g hg
  have := hg.isLocallyNoetherian
  have := hg.isProper
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace g
  have : IsNoetherian Z := {}
  obtain ⟨U, hU, T, hT⟩ := h Z g hg
  refine ⟨T.map U.ι ⊔ J.comap g, fun z => ?_, fun z C n b hb τ hτ => ?_⟩
  · rw [← stalkIdeal_comap]
    exact stalkIdeal_mono le_sup_right z
  · have hz : z ∈ U := by
      rw [← SetLike.mem_coe, hU]
      show IsLogRegular _ _
      rw [stalkIdeal_comap]
      exact ⟨C⟩
    obtain ⟨v, rfl⟩ : ∃ v : U.toScheme, U.ι v = z := ⟨⟨z, hz⟩, rfl⟩
    let e := (asIso (U.ι.stalkMap v)).commRingCatIsoToRingEquiv
    have hψ : ∀ I : X.IdealSheafData,
        (pullbackIdealAt g I (U.ι v)).map e = pullbackIdealAt (U.ι ≫ g) I v := fun I =>
      (pullbackIdealAt_comp U.ι g I v).symm
    have h1 := hT v (C.mapEquiv e (hψ π)) n (fun m => e (b m))
      (exists_isAbsolutePBasis_mapEquiv e hb) (taylorMapEquiv e τ) (hτ.mapEquiv e (hψ π))
    have h₂ : taylorCoeffIdeal (taylorMapEquiv e τ) ((pullbackIdealAt g J (U.ι v)).map e) =
        (taylorCoeffIdeal τ (pullbackIdealAt g J (U.ι v))).map e :=
      taylorCoeffIdeal_mapEquiv e τ _
    rw [← hψ J] at h1
    have h3 : (stalkIdeal (T.map U.ι) (U.ι v)).map e =
        (taylorCoeffIdeal τ (pullbackIdealAt g J (U.ι v))).map e :=
      (stalkIdeal_map_of_isOpenImmersion U.ι T v).symm.trans (h1.trans h₂)
    have h4 : stalkIdeal (T.map U.ι) (U.ι v) = taylorCoeffIdeal τ (pullbackIdealAt g J (U.ι v)) :=
      calc stalkIdeal (T.map U.ι) (U.ι v)
          = ((stalkIdeal (T.map U.ι) (U.ι v)).map e).map e.symm := (Ideal.map_of_equiv e).symm
        _ = ((taylorCoeffIdeal τ (pullbackIdealAt g J (U.ι v))).map e).map e.symm := by rw [h3]
        _ = taylorCoeffIdeal τ (pullbackIdealAt g J (U.ι v)) := Ideal.map_of_equiv e
    rw [stalkIdeal_sup, h4, stalkIdeal_comap]
    exact sup_eq_left.mpr (le_taylorCoeffIdeal hτ.constantCoeff_eq _)

/-- Proposition 9.3.5(1) and (2) of Volume 10 of the handbook, the step, with Proposition 9.3.5(1) in the form of the book. Let `X` be an integral normal Noetherian scheme, `π` an ideal sheaf whose support is nowhere dense, and `s` and `J` admissible ideals. Given Propositions 6.2.5(1), (2), 6.2.10(1), the remark after Definition 6.2.2 and Proposition 9.3.5(1), there is an admissible ideal `s'` such that every normalized blowup along `s'` has the property `IsStepAt` at every point of the link. -/
theorem exists_isStepAt_of_taylorIdealOnLocus [IsIntegral X] [IsNoetherian X]
    (hnormal : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    {p : ℕ} {π s J : X.IdealSheafData} (hπ : IsNowhereDense (π.support : Set X))
    (hs : IsAdmissible π s) (hJ : IsAdmissible π J)
    (hU : NormalizedBlowupUniversal.{u}) (hC : NormalizedBlowupComposition X)
    (hI : NormalizedBlowupIsoOffSupport.{u}) (hT : TaylorIdealOnLocus p π s J) :
    ∃ s' : X.IdealSheafData, IsAdmissible π s' ∧ ∀ (Y : Scheme.{u}) (f : Y ⟶ X),
      IsNormalizedBlowup f s' → ∀ w : LinkPoint X π, IsStepAt p f π s J w.toBethPoint :=
  exists_isStepAt hnormal hπ hs hJ hU hC hI (taylorIdealSheaf_of_taylorIdealOnLocus hT)

end Singularity
