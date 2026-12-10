/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.CommonRefinement

/-!
# Normalized blowups along locally principal ideals

This file proves two local facts used in the centre lemma for sums in the proof of P1 for the patching system of a frame (Question 11.3.4 of Volume 10 of the handbook).

The first is algebra. Let `φ : R ⟶ R'` be a local map of local rings with `R'` a domain, `A` an ideal of `R` contained in `g R`, and suppose that `A R' = φ(g) R'` with `φ(g) ≠ 0`. Then `A = g R`. Write `A = g C` with `C` the colon ideal `A : g`; then `φ(g) C R' = φ(g) R'`, so `C R' = R'`, and since `φ` is local, `C = R`.

The second is geometry. Let `q : Y ⟶ T` be a normalized blowup of an integral normal locally Noetherian scheme along an ideal sheaf `D` with nowhere dense support, and let `W` be a nonempty open set of `T` on which `D` is invertible. Then `q` is an isomorphism over `W`. By the universal property (Proposition 6.2.5(2)) the inclusion of `W` lifts to a section `k` of `q` over `W`. Over the complement `V` of the support of `D` the morphism `q` is an isomorphism, so `k` maps `W ∩ V` onto `q⁻¹(W ∩ V)`, a nonempty open set of the irreducible scheme `Y`. So the image of `k` is dense, and a section with dense image of a separated morphism to a reduced scheme is an isomorphism over its domain (`isIso_morphismRestrict_of_comp_eq_ι`).

## Main results

* `Ideal.eq_span_singleton_of_map_eq`: `A ⊆ g R` and `A R' = φ(g) R' ≠ 0` along a local map give `A = g R`.
* `IsNormalizedBlowup.isIso_restrict_of_isInvertibleInverseImage`: a normalized blowup along `D` is an isomorphism over every nonempty open set on which `D` is invertible.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

/-- Let `φ : R ⟶ R'` be a local map of local rings with `R'` a domain, `A` an ideal of `R` with `A ⊆ g R`, and suppose `A R' = φ(g) R'` with `φ(g) ≠ 0`. Then `A = g R`. The ideal `A` is `g C` for the colon ideal `C = A : g`, so `φ(g) C R' = φ(g) R'` and `C R' = R'` since `R'` is a domain. As `φ` is local, `C` is not contained in the maximal ideal, so `C = R` and `g ∈ A`. -/
theorem Ideal.eq_span_singleton_of_map_eq {R R' : Type*} [CommRing R] [IsLocalRing R]
    [CommRing R'] [IsDomain R'] [IsLocalRing R'] (φ : R →+* R') [IsLocalHom φ] {A : Ideal R}
    {g : R} (hA : A ≤ Ideal.span {g}) (hmap : A.map φ = Ideal.span {φ g}) (hg : φ g ≠ 0) :
    A = Ideal.span {g} := by
  refine le_antisymm hA ((Ideal.span_singleton_le_iff_mem _).2 ?_)
  set C : Ideal R := A.colon {g}
  have hAC : A = Ideal.span {g} * C := by
    refine le_antisymm (fun a ha => ?_) (Ideal.mul_le.2 fun x hx c hc => ?_)
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 (hA ha)
      have hc : c ∈ C := Submodule.mem_colon_singleton.2 ha
      rw [mul_comm]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self g) hc
    · obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      have h := A.mul_mem_left d (Submodule.mem_colon_singleton.1 hc)
      rw [smul_eq_mul] at h
      rw [show d * g * c = d * (c * g) by ring]
      exact h
  have hCmap : C.map φ = ⊤ := by
    rw [hAC, Ideal.map_mul, Ideal.map_span, Set.image_singleton,
      ← Ideal.mul_top (Ideal.span {φ g})] at hmap
    exact (Ideal.span_singleton_mul_right_inj hg).1 (by rwa [Ideal.mul_top] at hmap ⊢)
  have hC : C = ⊤ := by
    by_contra hC
    have hle : C.map φ ≤ maximalIdeal R' := Ideal.map_le_iff_le_comap.2 fun c hc =>
      (mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 (le_maximalIdeal hC hc)
        (isUnit_of_map_unit φ c hu)
    rw [hCmap] at hle
    exact (maximalIdeal.isMaximal R').ne_top (top_le_iff.1 hle)
  have h1 : (1 : R) ∈ C := hC ▸ Submodule.mem_top
  simpa using Submodule.mem_colon_singleton.1 h1

variable {T : Scheme.{u}}

/-- A normalized blowup `q : Y ⟶ T` of an integral locally Noetherian scheme with integrally closed local rings, along an ideal sheaf `D` with nowhere dense support, is an isomorphism over every nonempty open set `W` on which `D` is invertible. By Proposition 6.2.5(2) the inclusion of `W` lifts to `k : W ⟶ Y` with `k ≫ q` the inclusion. The morphism `q` is an isomorphism over the complement `V` of the support of `D`, hence injective there, so `k` maps `W ∩ V` onto the nonempty open set `q⁻¹(W ∩ V)` of the integral scheme `Y`. So `k` has dense image, and `q` is an isomorphism over `W` (`isIso_morphismRestrict_of_comp_eq_ι`). -/
theorem IsNormalizedBlowup.isIso_restrict_of_isInvertibleInverseImage [IsLocallyNoetherian T]
    [IsIntegral T]
    (hT : ∀ t : T, IsDomain (T.presheaf.stalk t) ∧ IsIntegrallyClosed (T.presheaf.stalk t))
    {Y : Scheme.{u}} {q : Y ⟶ T} {D : T.IdealSheafData} (hD : IsNowhereDense (D.support : Set T))
    (hq : IsNormalizedBlowup q D) {W : T.Opens} (hW : (W : Set T).Nonempty)
    (hinv : IsInvertibleInverseImage W.ι D) : IsIso (q ∣_ W) := by
  have := hq.isProper
  have := hq.isReduced
  have := hq.isIntegral (fun t => (hT t).2) hD
  obtain ⟨k, hk, -⟩ := ((hq.universalProperty hD).2 W.toScheme (isNormal_opens hT W) W.ι
    (preservesGenericPoints_ι W)).1 hinv
  have : IsIso (q ∣_ supportCompl D) := hq.isIso_restrict_supportCompl (fun t => (hT t).2)
  set V := supportCompl D
  have hinj : ∀ y₁ y₂ : Y, y₁ ∈ q ⁻¹ᵁ V → y₂ ∈ q ⁻¹ᵁ V → q y₁ = q y₂ → y₁ = y₂ := by
    intro y₁ y₂ h₁ h₂ he
    let y₁' : (q ⁻¹ᵁ V).toScheme := ⟨y₁, h₁⟩
    let y₂' : (q ⁻¹ᵁ V).toScheme := ⟨y₂, h₂⟩
    have h : (q ∣_ V) y₁' = (q ∣_ V) y₂' := Subtype.ext ((morphismRestrict_base_coe q V y₁').trans
      (he.trans (morphismRestrict_base_coe q V y₂').symm))
    exact congrArg Subtype.val ((q ∣_ V).isOpenEmbedding.injective h)
  have hkq : ∀ x : W.toScheme, q (k x) = x.1 := fun x => by
    rw [← Scheme.Hom.comp_apply, hk]
    rfl
  have hsub : ((q ⁻¹ᵁ (W ⊓ V) : Y.Opens) : Set Y) ⊆ Set.range k := by
    intro y hy
    have hyW : q y ∈ W := hy.1
    refine ⟨⟨q y, hyW⟩, hinj _ _ ?_ hy.2 (hkq _)⟩
    show q (k ⟨q y, hyW⟩) ∈ V
    rw [hkq]
    exact hy.2
  have hVne : (V : Set T).Nonempty := by
    by_contra h'
    have hS : (D.support : Set T) = Set.univ := by
      simpa [V, supportCompl, Set.not_nonempty_iff_eq_empty] using h'
    have := hD
    rw [IsNowhereDense, hS, closure_univ, interior_univ] at this
    exact Set.univ_nonempty.ne_empty this
  obtain ⟨t, htW, htV⟩ := nonempty_preirreducible_inter W.isOpen V.isOpen hW hVne
  let x : W.toScheme := ⟨t, htW⟩
  have hne : ((q ⁻¹ᵁ (W ⊓ V) : Y.Opens) : Set Y).Nonempty :=
    ⟨k x, show q (k x) ∈ W ⊓ V by rw [hkq]; exact ⟨htW, htV⟩⟩
  exact isIso_morphismRestrict_of_comp_eq_ι q W k hk
    (((q ⁻¹ᵁ (W ⊓ V)).isOpen.dense hne).mono hsub)

end Singularity
