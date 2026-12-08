/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.NormalizedBlowupComposition
import Singularity.Scheme.NormalizedBlowupComposite
import Singularity.Scheme.NormalizedBlowupValuations

/-!
# Proposition 6.2.10: composing normalized blowups

Proposition 6.2.10 of Volume 10 says the following. Let `X` be an integral Noetherian scheme,
locally of finite type over a field, whose local rings are integrally closed. Let `g : Z ⟶ X` be
the normalized blowup along an ideal sheaf `J` with nowhere dense support, and let `J'` be an ideal
sheaf on `Z` with nowhere dense support. There is `d₀` such that for each `d ≥ d₀` there is an
ideal sheaf `J''_d` on `X` with

1. `J''_d 𝒪_Z = (J 𝒪_Z)^d J'` and `V(J''_d) ⊆ V(J) ∪ g(V(J'))`,
2. (used in part 4) `J''_d` has the values of `J^d J'` on the valuations that dominate `X`,
3. the normalized blowup along `J'` of `Z` is the normalized blowup of `X` along `J J''_{d-1}`,
4. it is also the normalized blowup of `X` along `J''_d`.

This file only combines parts that are proved elsewhere. Part 1 is
`Singularity.normalizedBlowupComposition`, from Proposition 6.2.9(3) and the case of a blowup
along a power. Part 3 is `IsNormalizedBlowup.comp_of_comap_eq`. Part 4 is the new step here: the
ideal sheaves `J J''_{d-1}` and `J''_d` have the same inverse image `(J 𝒪_Z)^d J'` on `Z`, so they
have the same values on the valuations that dominate `X` (part 2,
`hasSameValuations_of_pullbackIdealAt_eq`), and by Corollary 6.2.7 their normalized blowups agree
(`IsNormalizedBlowup.of_comap_eq`).

## Main results

* `Singularity.IsNormalizedBlowup.of_comap_eq`: two ideal sheaves with nowhere dense supports and
  the same inverse image on the normalized blowup `g` along `J` have the same normalized blowups.
* `Singularity.IsNormalizedBlowup.exists_isNormalizedBlowup_comp`: Proposition 6.2.10.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

variable {X Z : Scheme.{u}}

/-- Part 4 of Proposition 6.2.10 of Volume 10, the comparison step. Let `X` be an integral
Noetherian scheme, locally of finite type over a field, whose local rings are integrally closed,
and let `g : Z ⟶ X` be the normalized blowup along `J` with nowhere dense support. Let `J₁` and
`J₂` be ideal sheaves on `X` with nowhere dense supports and `J₁ 𝒪_Z = J₂ 𝒪_Z`. Then the normalized
blowup along `J₁` is the normalized blowup along `J₂`. By Corollary 6.2.7, since `g` is proper and
an isomorphism over the complement of the support of `J`. -/
theorem IsNormalizedBlowup.of_comap_eq {k : Type u} [Field k] [IsIntegral X] [IsNoetherian X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {J : X.IdealSheafData}
    (hJ : IsNowhereDense (J.support : Set X)) {g : Z ⟶ X} (hg : IsNormalizedBlowup g J)
    {J₁ J₂ : X.IdealSheafData} (hJ₁ : IsNowhereDense (J₁.support : Set X))
    (hJ₂ : IsNowhereDense (J₂.support : Set X)) (h : J₁.comap g = J₂.comap g) {W : Scheme.{u}}
    {r : W ⟶ X} (hr : IsNormalizedBlowup r J₁) : IsNormalizedBlowup r J₂ := by
  have := hg.isIso_restrict_supportCompl hX
  have := hg.isProper
  have hU : ((supportCompl J : X.Opens) : Set X).Nonempty :=
    (interior_eq_empty_iff_dense_compl.1 (J.support.isClosed.isNowhereDense_iff.1 hJ)).nonempty
  obtain ⟨W', r', hr'⟩ := exists_isNormalizedBlowup X s J₂ hJ₂
  obtain ⟨e, he⟩ := hr.exists_iso_of_pullbackIdealAt_eq g hU hJ₁ hJ₂
    (fun z => by rw [← stalkIdeal_comap, h, stalkIdeal_comap]) hr'
  rw [← he]
  exact hr'.iso_hom_comp e

/-- **Proposition 6.2.10 of Volume 10.** Let `X` be an integral Noetherian scheme, locally of
finite type over a field `k`, whose local rings are integrally closed. Let `g : Z ⟶ X` be the
normalized blowup along an ideal sheaf `J` with nowhere dense support, and let `J'` be an ideal
sheaf on `Z` with nowhere dense support. There is `d₀` such that for each `d ≥ d₀` there is an
ideal sheaf `J''` on `X` with `J'' 𝒪_{Z,z} = (J 𝒪_{Z,z})^d J'_z` at each point `z` of `Z`, with
`V(J'') ⊆ V(J) ∪ g(V(J'))`, and such that for each normalized blowup `q : Y' ⟶ Z` along `J'`, the
composite `q ≫ g` is the normalized blowup of `X` along `J''`. -/
theorem IsNormalizedBlowup.exists_isNormalizedBlowup_comp {k : Type u} [Field k] [IsIntegral X]
    [IsNoetherian X] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {J : X.IdealSheafData}
    (hJ : IsNowhereDense (J.support : Set X)) {g : Z ⟶ X} (hg : IsNormalizedBlowup g J)
    {J' : Z.IdealSheafData} (hJ' : IsNowhereDense (J'.support : Set Z)) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ J'' : X.IdealSheafData,
      (∀ z : Z, pullbackIdealAt g J'' z = pullbackIdealAt g J z ^ d * stalkIdeal J' z) ∧
      (J''.support : Set X) ⊆ (J.support : Set X) ∪ g '' (J'.support : Set Z) ∧
      ∀ (Y' : Scheme.{u}) (q : Y' ⟶ Z), IsNormalizedBlowup q J' →
        IsNormalizedBlowup (q ≫ g) J'' := by
  obtain ⟨d₀, hd₀⟩ := normalizedBlowupComposition s hX J hJ Z g hg J' hJ'
  have hnd : IsNowhereDense ((J.support : Set X) ∪ g '' (J'.support : Set Z)) :=
    hg.isNowhereDense_support_union_image hX hJ J'.support.isClosed hJ'
  -- The stalk condition of part 1 as an equality of ideal sheaves on `Z`.
  have hcomap : ∀ {d : ℕ} {K : X.IdealSheafData},
      (∀ z, pullbackIdealAt g K z = pullbackIdealAt g J z ^ d * stalkIdeal J' z) →
        K.comap g = J.comap g ^ d * J' := fun {d} {K} hK => by
    have h : ∀ z, stalkIdeal (K.comap g) z = stalkIdeal (J.comap g ^ d * J') z := fun z => by
      rw [stalkIdeal_comap, hK, stalkIdeal_mul, stalkIdeal_pow, stalkIdeal_comap]
    exact le_antisymm (le_of_stalkIdeal_le fun z => (h z).le)
      (le_of_stalkIdeal_le fun z => (h z).ge)
  refine ⟨d₀ + 1, fun d hd => ?_⟩
  obtain ⟨J₂, hJ₂p, hJ₂s⟩ := hd₀ d (by omega)
  obtain ⟨J₁, hJ₁p, hJ₁s⟩ := hd₀ (d - 1) (by omega)
  refine ⟨J₂, hJ₂p, hJ₂s, fun Y' q hq => ?_⟩
  have h1 := hcomap hJ₁p
  have h3 : IsNormalizedBlowup (q ≫ g) (J * J₁) :=
    IsNormalizedBlowup.comp_of_comap_eq s hX hJ hg hJ' h1 hJ₁s hq
  refine IsNormalizedBlowup.of_comap_eq s hX hJ hg
    (isNowhereDense_support_mul hJ (hnd.mono hJ₁s)) (hnd.mono hJ₂s) ?_ h3
  rw [idealSheaf_comap_mul, h1, hcomap hJ₂p, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel (by omega : 1 ≤ d)]

end Singularity
