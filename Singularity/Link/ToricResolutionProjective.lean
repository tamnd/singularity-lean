/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.ToricResolutionBlowup
import Singularity.Link.ToricResolutionRegularLocus
import Singularity.Scheme.Projective

/-!
# Theorem 24.3.1: the toric resolution is projective

Let `Σ` be a fan and `k` a field. Theorem 24.3.1 of Volume 10 of the handbook gives a regular fan `Σ'` that subdivides `Σ`, contains every regular cone of `Σ` and is projective over `Σ`, such that the toric morphism `f : X_{Σ'} → X_Σ` is projective. This file proves that `f` is projective, in the form `Singularity.IsLocallyProjective`, for the last fan `Σ'` of a star sequence of `Σ` as in Theorem 6.5.3(3), together with the claims of Theorem 24.3.1 already in Lean: `X_{Σ'}` is regular and `f` is an isomorphism over the regular locus of `X_Σ`. It also proves Corollary 6.5.4(3) for every star sequence (`Singularity.Fan.starSequence_resolution`).

The proof follows Section 6.5 of the book. By Corollary 6.5.4(3) (`Singularity.Fan.starSequence_resolution`, from `Singularity.Fan.exists_isBlowup_of_isNormalizedBlowup`), `f` is the blowup of `X_Σ` along an ideal sheaf `K` whose support contains no regular point, and a blowup of a locally Noetherian scheme is projective (`Singularity.IsBlowup.isLocallyProjective`, Proposition 6.1.4(1)). Corollary 6.5.4(3) uses the covering half of Proposition 6.4.4(6), that every regular point of a toric variety lies in the chart of a regular cone (`Singularity.Fan.exists_isRegular_of_mem_regularLocus`). It also rests on a result of the book that is not yet in Lean, and the results of this file take it as a named hypothesis.

* Corollary 6.5.4(2) for one star subdivision: the toric morphism `X_{Σ^*(v)} → X_Σ` is the normalized blowup of `X_Σ` along an ideal sheaf `I'` that is the unit ideal on the chart `U_σ` of every cone `σ` not containing `v` (`Singularity.Fan.StarSubdivisionIsNormalizedBlowup`). The book proves it for any projective subdivision with support function `φ`, with `I'` the unit ideal where `φ = 0`; for `Σ^*(v)` the function `φ_v` of (6.4.3) vanishes on the cones not containing `v`.

## Main results

* `Singularity.Fan.StarSubdivisionIsNormalizedBlowup`: the hypothesis.
* `Singularity.Fan.exists_fans_of_isStarSequence`: the fans of a star sequence as in Theorem 6.5.3(3), with the properties used in Corollary 6.5.4(3).
* `Singularity.Fan.starSequence_resolution`: Corollary 6.5.4(3) for every star sequence. The isomorphism over the regular locus is proved, and the blowup along `K` uses the hypothesis.
* `Singularity.Fan.exists_starSequence`: Theorem 6.5.3(3) for fans in the sense of `Singularity.Fan`, with the properties of the sequence used in Corollary 6.5.4(3).
* `Singularity.Fan.subdivisionMorphism_refl`: the toric morphism of `Σ` to itself is the identity.
* `Singularity.toric_resolution_isLocallyProjective`: Theorem 24.3.1, the projectivity of the toric morphism.
-/

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Singularity

namespace Fan

open Toric

variable {r : ℕ}

/-- Two fans with the same cones are equal. -/
theorem ext_cones {F G : Fan r} (h : F.cones = G.cones) : F = G := by
  cases F
  cases G
  subst h
  rfl

/-- **Theorem 6.5.3(3)**, the fans of a star sequence. Let `Σ = Σ_0, Σ_1, …, Σ_n` be a sequence of star subdivisions of the fan `Σ` as in Theorem 6.5.3(3): `Σ_{i+1} = Σ_i^*(v_i)` with `v_i` primitive in the relative interior of a cone of `Σ_i` that is not regular. Then the `Σ_i` are fans in the sense of `Singularity.Fan`, extended by `Σ_i = Σ_n` for `i > n`. Each `Σ_{i+1}` has its cones in cones of `Σ_i`, `v_i` lies in the support of `Σ_i`, every cone of `Σ_i` containing `v_i` is singular, every regular cone of `Σ` is a cone of every `Σ_i`, and `Σ_n` subdivides `Σ` and is projective over `Σ`. -/
theorem exists_fans_of_isStarSequence (F : Fan r) {n : ℕ}
    {Gs : ℕ → Set (PointedCone ℝ (Fin r → ℝ))} {v : ℕ → Fin r → ℤ}
    (hs : IsStarSequence F.cones n Gs v) :
    ∃ Fs : ℕ → Fan r, Fs 0 = F ∧ (∀ i ≤ n, (Fs i).cones = Gs i) ∧
      (∀ i, ∀ τ ∈ (Fs (i + 1)).cones, ∃ σ ∈ (Fs i).cones, τ ≤ σ) ∧
      (∀ i < n, IsPrimitive (v i) ∧ toReal (v i) ∈ support (Fs i).cones ∧
        (Fs (i + 1)).cones = starSubdivision (Fs i).cones (v i)) ∧
      (∀ i < n, ∀ σ ∈ (Fs i).cones, toReal (v i) ∈ σ → ¬ Toric.IsRegular σ) ∧
      (∀ i ≤ n, ∀ σ ∈ F.cones, Toric.IsRegular σ → σ ∈ (Fs i).cones) ∧
      Subdivides (Fs n).cones F.cones ∧ IsProjectiveOver (Fs n).cones F.cones := by
  have hfan := IsStarSequence.fan F.isFan hs
  let Fs : ℕ → Fan r := fun i => ⟨Gs (min i n), (hfan (min i n) (min_le_right i n)).1⟩
  have hFs : ∀ i ≤ n, (Fs i).cones = Gs i := fun i hi => by
    change Gs (min i n) = Gs i
    rw [min_eq_left hi]
  have hstep : ∀ i < n, IsPrimitive (v i) ∧ toReal (v i) ∈ support (Gs i) ∧
      (∃ τ ∈ Gs i, ¬ Toric.IsRegular τ ∧ toReal (v i) ∈ intrinsicInterior ℝ (τ : Set (Fin r → ℝ))) ∧
      Gs (i + 1) = starSubdivision (Gs i) (v i) := fun i hi => by
    obtain ⟨hvi, ⟨τ, hτ, hτreg, hvτ⟩, hnext⟩ := hs.2 i hi
    exact ⟨hvi, Set.mem_iUnion₂.mpr ⟨τ, hτ, intrinsicInterior_subset hvτ⟩,
      ⟨τ, hτ, hτreg, hvτ⟩, hnext⟩
  refine ⟨Fs, ext_cones ((hFs 0 (Nat.zero_le n)).trans hs.1), hFs, fun i τ hτ => ?_,
    fun i hi => ?_, fun i hi σ hσ hvσ hσreg => ?_, fun i hi σ hσ hσreg => ?_, ?_, ?_⟩
  · by_cases hi : i < n
    · rw [hFs (i + 1) hi] at hτ
      rw [hFs i hi.le]
      obtain ⟨hvi, hvF, -, hnext⟩ := hstep i hi
      rw [hnext] at hτ
      exact (starSubdivisionIsFan r (Gs i) (v i) (hfan i hi.le).1 hvi hvF).2.1 τ hτ
    · have h1 : min (i + 1) n = min i n := by omega
      refine ⟨τ, ?_, le_rfl⟩
      change τ ∈ Gs (min i n)
      rw [← h1]
      exact hτ
  · obtain ⟨hvi, hvF, -, hnext⟩ := hstep i hi
    rw [hFs i hi.le, hFs (i + 1) hi]
    exact ⟨hvi, hvF, hnext⟩
  · rw [hFs i hi.le] at hσ
    obtain ⟨-, -, ⟨τ, hτ, hτreg, hvτ⟩, -⟩ := hstep i hi
    have hFi := (hfan i hi.le).1
    have heq := (hFi.2.2.2 σ hσ τ hτ).2.eq_of_mem_intrinsicInterior hvτ
      (Submodule.mem_inf.mpr ⟨hvσ, intrinsicInterior_subset hvτ⟩)
    have hfσ := (hFi.2.2.2 σ hσ τ hτ).1
    rw [heq] at hfσ
    exact hτreg (hσreg.of_isFace hfσ)
  · rw [hFs i hi]
    exact (hfan i hi).2.2.2 σ hσ hσreg
  · rw [hFs n le_rfl]
    exact (hfan n le_rfl).2.1
  · rw [hFs n le_rfl]
    exact (hfan n le_rfl).2.2.1

/-- **Theorem 6.5.3(3)** for fans. A fan `Σ` has a star sequence `Σ = Σ_0, Σ_1, …, Σ_n`, `Σ_{i+1} = Σ_i^*(v_i)` with `v_i` primitive in the support of `Σ_i`, ending in a regular fan `Σ_n` that subdivides `Σ` and is projective over `Σ`. Each `Σ_{i+1}` subdivides `Σ_i`, every cone of `Σ_i` containing `v_i` is singular, and every regular cone of `Σ` is a cone of every `Σ_i`. The sequence is extended by `Σ_i = Σ_n` for `i > n`. -/
theorem exists_starSequence (F : Fan r) : ∃ (n : ℕ) (Fs : ℕ → Fan r) (v : ℕ → Fin r → ℤ),
    Fs 0 = F ∧ (∀ i, ∀ τ ∈ (Fs (i + 1)).cones, ∃ σ ∈ (Fs i).cones, τ ≤ σ) ∧
    (∀ i < n, IsPrimitive (v i) ∧ toReal (v i) ∈ support (Fs i).cones ∧
      (Fs (i + 1)).cones = starSubdivision (Fs i).cones (v i)) ∧
    (∀ i < n, ∀ σ ∈ (Fs i).cones, toReal (v i) ∈ σ → ¬ Toric.IsRegular σ) ∧
    (∀ i ≤ n, ∀ σ ∈ F.cones, Toric.IsRegular σ → σ ∈ (Fs i).cones) ∧
    IsRegularFan (Fs n).cones ∧ Subdivides (Fs n).cones F.cones ∧
      IsProjectiveOver (Fs n).cones F.cones := by
  obtain ⟨n, Gs, v, hs, hregn⟩ := IsStarSequence.exists_isRegularFan_of_isFan F.isFan
  obtain ⟨Fs, h0, hFs, hsub, hstep, hv, hreg, hsubn, hprojn⟩ := exists_fans_of_isStarSequence F hs
  refine ⟨n, Fs, v, h0, hsub, hstep, hv, hreg, ?_, hsubn, hprojn⟩
  rw [hFs n le_rfl]
  exact hregn

variable (k : Type u) [Field k]

/-- The toric morphism `X_Σ → X_Σ` of the fan `Σ`, as a subdivision of itself, is the identity. -/
theorem subdivisionMorphism_refl (F : Fan r) :
    subdivisionMorphism k (F := F) (F' := F) (fun τ hτ => ⟨τ, hτ, le_rfl⟩) = 𝟙 _ := by
  refine colimit.hom_ext fun τ => ?_
  change F.ι k τ ≫ _ = F.ι k τ ≫ 𝟙 _
  rw [ι_subdivisionMorphism k _ τ τ.2 le_rfl, Category.comp_id]
  exact F.faceHom_comp_ι k (τ := τ) (σ := τ) le_rfl

/-- **Corollary 6.5.4(2)** of Volume 10 for one star subdivision, as a hypothesis. For every fan `Σ` and every primitive `v` in the support of `Σ`, the toric morphism `X_{Σ^*(v)} → X_Σ` is the normalized blowup of `X_Σ` along an ideal sheaf `I'` that is the unit ideal on the chart `U_σ` of every cone `σ ∈ Σ` not containing `v`, so that the support of `I'` misses `U_σ`.

The book proves Corollary 6.5.4(2) for every subdivision `Σ'` projective over `Σ` with support function `φ`, with `I'` the unit ideal on `U_σ` when `φ = 0` on `σ`. The star subdivision is projective with the support function `φ_v` of (6.4.3) (Theorem 6.5.3(1)), which vanishes on the cones not containing `v`. The ideal sheaf `I'` is glued from the ideals `I'_σ` of `Singularity.Toric.supportIdeal`. The results of this file take it as a hypothesis, and `Singularity.Fan.starSubdivisionIsNormalizedBlowup` in `Link/ToricStarBlowup.lean` proves it over every field. -/
def StarSubdivisionIsNormalizedBlowup : Prop :=
  ∀ (r : ℕ) (F F' : Fan r) (v : Fin r → ℤ) (h : ∀ τ ∈ F'.cones, ∃ σ ∈ F.cones, τ ≤ σ),
    IsPrimitive v → toReal v ∈ support F.cones → F'.cones = starSubdivision F.cones v →
    ∃ I : (F.toricVariety k).IdealSheafData, IsNormalizedBlowup (subdivisionMorphism k h) I ∧
      ∀ σ : F.cones, toReal v ∉ (σ : PointedCone ℝ (Fin r → ℝ)) →
        Disjoint (I.support : Set (F.toricVariety k)) (Set.range (F.ι k σ))

/-- **Corollary 6.5.4(3)** of Volume 10 (toric resolution in every characteristic). Let `k` be a field, `Σ` a fan, `X = X_Σ` over `k`, and `Σ = Σ_0, Σ_1, …, Σ_n` a sequence of star subdivisions as in Theorem 6.5.3(3): `Σ_{i+1} = Σ_i^*(v_i)` with `v_i` primitive in the relative interior of a cone of `Σ_i` that is not regular. Let `Σ'` be the fan with the cones of `Σ_n`, and `f : X_{Σ'} → X` the toric morphism. Then `Σ'` subdivides `Σ`, is projective over `Σ` and has every regular cone of `Σ` as a cone, and:

* `f` is an isomorphism over the regular locus `X^reg`;
* assuming Corollary 6.5.4(2) for star subdivisions (`Singularity.Fan.StarSubdivisionIsNormalizedBlowup`), `f` is the blowup of `X` along an ideal sheaf `K` whose support misses `X^reg`.

In the book `Σ_n` is regular, as in Theorem 6.5.3(3); these claims do not use it. -/
theorem starSequence_resolution {F F' : Fan r} {n : ℕ}
    {Gs : ℕ → Set (PointedCone ℝ (Fin r → ℝ))} {v : ℕ → Fin r → ℤ}
    (hs : IsStarSequence F.cones n Gs v) (hF' : F'.cones = Gs n) :
    ∃ h : ∀ τ ∈ F'.cones, ∃ σ ∈ F.cones, τ ≤ σ,
      Subdivides F'.cones F.cones ∧ IsProjectiveOver F'.cones F.cones ∧
      (∀ σ ∈ F.cones, Toric.IsRegular σ → σ ∈ F'.cones) ∧
      IsIso (subdivisionMorphism k h ∣_ regularLocusOpens k F) ∧
      (StarSubdivisionIsNormalizedBlowup k → ∃ K : (F.toricVariety k).IdealSheafData,
        Disjoint (K.support : Set (F.toricVariety k)) (regularLocus (F.toricVariety k)) ∧
          IsBlowup (subdivisionMorphism k h) K) := by
  obtain ⟨Fs, h0, hFs, hsub, hstep, hv, hreg, hsubn, hprojn⟩ := exists_fans_of_isStarSequence F hs
  obtain rfl : Fs n = F' := ext_cones ((hFs n le_rfl).trans hF'.symm)
  subst h0
  refine ⟨subdivision_zero Fs hsub n, hsubn, hprojn, hreg n le_rfl,
    isIso_morphismRestrict_regularLocus k _ (hreg n le_rfl), fun H' => ?_⟩
  by_cases hne : (Fs n).cones.Nonempty
  · have hI : ∀ i, ∃ I : ((Fs i).toricVariety k).IdealSheafData, i < n →
        IsNormalizedBlowup (subdivisionMorphism k (hsub i)) I ∧
          ∀ σ : (Fs i).cones, toReal (v i) ∉ (σ : PointedCone ℝ (Fin r → ℝ)) →
            Disjoint (I.support : Set ((Fs i).toricVariety k)) (Set.range ((Fs i).ι k σ)) :=
      fun i => by
        by_cases hi : i < n
        · obtain ⟨hvi, hvF, hnext⟩ := hstep i hi
          obtain ⟨I, h1, h2⟩ := H' r (Fs i) (Fs (i + 1)) (v i) (hsub i) hvi hvF hnext
          exact ⟨I, fun _ => ⟨h1, h2⟩⟩
        · exact ⟨⊤, fun h => absurd h hi⟩
    choose I hI using hI
    exact exists_isBlowup_of_isNormalizedBlowup k Fs hsub v n hreg hv hne I
      (fun i hi => (hI i hi).1) fun i hi => (hI i hi).2
  · -- If `Σ_n` has no cone, neither has `Σ`, so the sequence has no step.
    obtain rfl : n = 0 := by
      by_contra hn
      obtain ⟨-, hv0, -⟩ := hstep 0 (Nat.pos_of_ne_zero hn)
      obtain ⟨σ, hσ, -⟩ := Set.mem_iUnion₂.1 hv0
      have h0 : (0 : Fin r → ℝ) ∈ support (Fs n).cones :=
        hsubn.2 ▸ Set.mem_iUnion₂.2 ⟨σ, hσ, σ.zero_mem⟩
      obtain ⟨τ, hτ, -⟩ := Set.mem_iUnion₂.1 h0
      exact hne ⟨τ, hτ⟩
    have hid : subdivisionMorphism k (subdivision_zero Fs hsub 0) = 𝟙 _ :=
      subdivisionMorphism_refl k (Fs 0)
    refine ⟨⊤, by simp, ?_⟩
    rw [hid]
    exact isBlowup_id_top

end Fan

open Toric

variable {r : ℕ} {k : Type u} [Field k]

/-- **Theorem 24.3.1** (toric resolution), the projectivity of the toric morphism, assuming Corollary 6.5.4(2) for star subdivisions (`Singularity.Fan.StarSubdivisionIsNormalizedBlowup`).

Let `Σ` be a fan and `k` a field. There is a fan `Σ'` that subdivides `Σ`, consists of regular cones, is projective over `Σ` and contains every regular cone of `Σ`, such that the toric morphism `f : X_{Σ'} → X_Σ` is projective. Moreover `X_{Σ'}` is regular, `f` is an isomorphism over the regular locus of `X_Σ`, and `f` is the blowup of `X_Σ` along an ideal sheaf `K` whose support contains no regular point (Corollary 6.5.4(3)). The fan `Σ'` is the last fan of a star sequence (`Singularity.Fan.exists_starSequence`). -/
theorem toric_resolution_isLocallyProjective (H' : Fan.StarSubdivisionIsNormalizedBlowup k)
    (F : Fan r) :
    ∃ (F' : Fan r) (h : ∀ τ ∈ F'.cones, ∃ σ ∈ F.cones, τ ≤ σ), IsRegularFan F'.cones ∧
      Subdivides F'.cones F.cones ∧ IsProjectiveOver F'.cones F.cones ∧
      (∀ σ ∈ F.cones, Toric.IsRegular σ → σ ∈ F'.cones) ∧ IsRegularScheme (F'.toricVariety k) ∧
      IsIso (Fan.subdivisionMorphism k h ∣_ Fan.regularLocusOpens k F) ∧
      (∃ K : (F.toricVariety k).IdealSheafData,
        Disjoint (K.support : Set (F.toricVariety k)) (regularLocus (F.toricVariety k)) ∧
          IsBlowup (Fan.subdivisionMorphism k h) K) ∧
      IsLocallyProjective (Fan.subdivisionMorphism k h) := by
  obtain ⟨n, Gs, v, hs, hregn⟩ := IsStarSequence.exists_isRegularFan_of_isFan F.isFan
  let F' : Fan r := ⟨Gs n, (IsStarSequence.fan F.isFan hs n le_rfl).1⟩
  obtain ⟨h, hsubn, hprojn, hkeep, hiso, hK⟩ := Fan.starSequence_resolution k (F' := F') hs rfl
  obtain ⟨K, hK, hKb⟩ := hK H'
  exact ⟨F', h, hregn, hsubn, hprojn, hkeep, (Fan.isRegularScheme_toricVariety_iff F' k).2 hregn,
    hiso, ⟨K, hK, hKb⟩, hKb.isLocallyProjective⟩

end Singularity
