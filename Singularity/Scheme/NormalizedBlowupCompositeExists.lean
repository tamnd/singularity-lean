/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.NormalizedBlowupComposition
import Singularity.Scheme.NormalizedBlowupComposite
import Singularity.Scheme.NormalizedBlowupValuations

/-!
# Proposition 6.2.10: composing normalized blowups

Proposition 6.2.10 of Volume 10 says the following. Let `X` be an integral quasi-excellent Noetherian scheme whose local rings are integrally closed. Let `g : Z ⟶ X` be the normalized blowup along an ideal sheaf `J` with nowhere dense support, and let `J'` be an ideal sheaf on `Z` with nowhere dense support. Then `g_* 𝒪_Z = 𝒪_X` (`IsNormalizedBlowup.isIso_c`), and `J''_d = g_*((J 𝒪_Z)^d J')` is an ideal sheaf on `X` (`compositeIdeal g J J' d`, `IsNormalizedBlowup.map_compositeIdeal_ideal`). There is `d₀` such that for each `d ≥ d₀`

1. `J''_d 𝒪_Z = (J 𝒪_Z)^d J'` and `V(J''_d) ⊆ V(J) ∪ g(V(J'))`,
2. (used in part 4) `J''_d` has the values of `J^d J'` on the valuations that dominate `X`,
3. the normalized blowup along `J'` of `Z` is the normalized blowup of `X` along `J J''_{d-1}`,
4. it is also the normalized blowup of `X` along `J''_d`.

The proofs here assume that `X` has universally finite normalizations locally (`LocallyUniversallyFiniteNormalization`). This holds when `X` is locally of finite type over a field, and, given Theorem 6.2.4 as the named hypothesis `FiniteNormalizationOverQuasiExcellent`, when `X` is covered by spectra of quasi-excellent rings (`IsNormalizedBlowup.exists_isNormalizedBlowup_comp_of_isQuasiExcellent`).

This file only combines parts that are proved elsewhere. Part 1 is `Singularity.normalizedBlowupComposition`, from Proposition 6.2.9(3) and the case of a blowup along a power. Part 3 is `IsNormalizedBlowup.comp_of_comap_eq`. Part 4 is the new step here: the ideal sheaves `J J''_{d-1}` and `J''_d` have the same inverse image `(J 𝒪_Z)^d J'` on `Z`, so they have the same values on the valuations that dominate `X` (part 2, `hasSameValuations_of_pullbackIdealAt_eq`), and by Corollary 6.2.7 their normalized blowups agree (`IsNormalizedBlowup.of_comap_eq`).

## Main results

* `Singularity.IsNormalizedBlowup.of_comap_eq`: two ideal sheaves with nowhere dense supports and the same inverse image on the normalized blowup `g` along `J` have the same normalized blowups.
* `Singularity.IsNormalizedBlowup.exists_map_stalkIdeal_eq_pow_mul`: part 2 of Proposition 6.2.10, the values of `J''_d` at a valuation that dominates a point of `X`.
* `Singularity.IsNormalizedBlowup.exists_isNormalizedBlowup_comp`: Proposition 6.2.10 for `X` with universally finite normalizations locally.
* `Singularity.IsNormalizedBlowup.exists_isNormalizedBlowup_comp_of_isQuasiExcellent`: Proposition 6.2.10 for quasi-excellent `X`, given Theorem 6.2.4.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

variable {X Z : Scheme.{u}}

/-- Part 4 of Proposition 6.2.10 of Volume 10, the comparison step. Let `X` be an integral Noetherian scheme with universally finite normalizations locally whose local rings are integrally closed, and let `g : Z ⟶ X` be the normalized blowup along `J` with nowhere dense support. Let `J₁` and `J₂` be ideal sheaves on `X` with nowhere dense supports and `J₁ 𝒪_Z = J₂ 𝒪_Z`. Then the normalized blowup along `J₁` is the normalized blowup along `J₂`. By Corollary 6.2.7, since `g` is proper and an isomorphism over the complement of the support of `J`. -/
theorem IsNormalizedBlowup.of_comap_eq [IsIntegral X] [IsNoetherian X]
    (hN : LocallyUniversallyFiniteNormalization X)
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {J : X.IdealSheafData}
    (hJ : IsNowhereDense (J.support : Set X)) {g : Z ⟶ X} (hg : IsNormalizedBlowup g J)
    {J₁ J₂ : X.IdealSheafData} (hJ₁ : IsNowhereDense (J₁.support : Set X))
    (hJ₂ : IsNowhereDense (J₂.support : Set X)) (h : J₁.comap g = J₂.comap g) {W : Scheme.{u}}
    {r : W ⟶ X} (hr : IsNormalizedBlowup r J₁) : IsNormalizedBlowup r J₂ := by
  have := hg.isIso_restrict_supportCompl hX
  have := hg.isProper
  have hU : ((supportCompl J : X.Opens) : Set X).Nonempty :=
    (interior_eq_empty_iff_dense_compl.1 (J.support.isClosed.isNowhereDense_iff.1 hJ)).nonempty
  obtain ⟨W', r', hr'⟩ := hN.exists_isNormalizedBlowup J₂ hJ₂
  obtain ⟨e, he⟩ := hr.exists_iso_of_pullbackIdealAt_eq g hU hJ₁ hJ₂
    (fun z => by rw [← stalkIdeal_comap, h, stalkIdeal_comap]) hr'
  rw [← he]
  exact hr'.iso_hom_comp e

/-- **Part 2 of Proposition 6.2.10 of Volume 10.** Let `X` be an integral locally Noetherian scheme
whose local rings are integrally closed, `g : Z ⟶ X` the normalized blowup along an ideal sheaf `J`
with nowhere dense support, and `J'` an ideal sheaf on `Z`. Let `J''` be an ideal sheaf on `X` with
`J'' 𝒪_{Z,z} = (J 𝒪_{Z,z})^d J'_z` at every point `z` of `Z`, as in part 1. Let `O` be a valuation
ring of the function field that dominates a point `x` of `X`. Then there is a point `z` of `Z` over
`x` and a local map `ψ : 𝒪_{Z,z} ⟶ O` with `J''_x O = (J_x O)^d (J'_z O)`, that is,
`v(J'') = d v(J) + v(J')` for the valuation `v` of `O`. The normalized blowup is proper and an
isomorphism over the complement of the support of `J`, so `exists_map_stalkIdeal_eq_pow_mul`
applies. -/
theorem IsNormalizedBlowup.exists_map_stalkIdeal_eq_pow_mul [IsLocallyNoetherian X] [IsIntegral X]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {J : X.IdealSheafData}
    (hJ : IsNowhereDense (J.support : Set X)) {g : Z ⟶ X} (hg : IsNormalizedBlowup g J)
    {J' : Z.IdealSheafData} {J'' : X.IdealSheafData} {d : ℕ}
    (h : ∀ z, pullbackIdealAt g J'' z = pullbackIdealAt g J z ^ d * stalkIdeal J' z) (x : X)
    (O : ValuationSubring X.functionField)
    (hO : ∀ r, algebraMap (X.presheaf.stalk x) X.functionField r ∈ O)
    (hloc : IsLocalHom
      ((algebraMap (X.presheaf.stalk x) X.functionField).codRestrict O.toSubring hO)) :
    ∃ (z : Z) (ψ : Z.presheaf.stalk z ⟶ CommRingCat.of O), g z = x ∧ IsLocalHom ψ.hom ∧
      (stalkIdeal J'' x).map
          ((algebraMap (X.presheaf.stalk x) X.functionField).codRestrict O.toSubring hO) =
        (stalkIdeal J x).map
            ((algebraMap (X.presheaf.stalk x) X.functionField).codRestrict O.toSubring hO) ^ d *
          (stalkIdeal J' z).map ψ.hom := by
  have := hg.isIso_restrict_supportCompl hX
  have := hg.isProper
  have hU : ((supportCompl J : X.Opens) : Set X).Nonempty :=
    (interior_eq_empty_iff_dense_compl.1 (J.support.isClosed.isNowhereDense_iff.1 hJ)).nonempty
  exact Singularity.exists_map_stalkIdeal_eq_pow_mul g hU h x O hO hloc

/-- **Proposition 6.2.10 of Volume 10.** Let `X` be an integral Noetherian scheme with universally finite normalizations locally, for instance one locally of finite type over a field, whose local rings are integrally closed. Let `g : Z ⟶ X` be the normalized blowup along an ideal sheaf `J` with nowhere dense support, and let `J'` be an ideal sheaf on `Z` with nowhere dense support. There is `d₀` such that for each `d ≥ d₀` the ideal sheaf `J''_d = g_*((J 𝒪_Z)^d J')` on `X` (`compositeIdeal g J J' d`, a push forward by `IsNormalizedBlowup.map_compositeIdeal_ideal`) has `J''_d 𝒪_{Z,z} = (J 𝒪_{Z,z})^d J'_z` at each point `z` of `Z` and `V(J''_d) ⊆ V(J) ∪ g(V(J'))`, and for each normalized blowup `q : Y' ⟶ Z` along `J'`, the composite `q ≫ g` is the normalized blowup of `X` along `J''_d`. -/
theorem IsNormalizedBlowup.exists_isNormalizedBlowup_comp [IsIntegral X] [IsNoetherian X]
    (hN : LocallyUniversallyFiniteNormalization X)
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {J : X.IdealSheafData}
    (hJ : IsNowhereDense (J.support : Set X)) {g : Z ⟶ X} (hg : IsNormalizedBlowup g J)
    {J' : Z.IdealSheafData} (hJ' : IsNowhereDense (J'.support : Set Z)) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀,
      (∀ z : Z, pullbackIdealAt g (compositeIdeal g J J' d) z =
        pullbackIdealAt g J z ^ d * stalkIdeal J' z) ∧
      ((compositeIdeal g J J' d).support : Set X) ⊆
        (J.support : Set X) ∪ g '' (J'.support : Set Z) ∧
      ∀ (Y' : Scheme.{u}) (q : Y' ⟶ Z), IsNormalizedBlowup q J' →
        IsNormalizedBlowup (q ≫ g) (compositeIdeal g J J' d) := by
  obtain ⟨d₀, hd₀⟩ := normalizedBlowupComposition hN hX J hJ Z g hg J' hJ'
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
  obtain ⟨hJ₂p, hJ₂s⟩ := hd₀ d (by omega)
  obtain ⟨hJ₁p, hJ₁s⟩ := hd₀ (d - 1) (by omega)
  refine ⟨hJ₂p, hJ₂s, fun Y' q hq => ?_⟩
  have h1 := hcomap hJ₁p
  have h3 : IsNormalizedBlowup (q ≫ g) (J * compositeIdeal g J J' (d - 1)) :=
    IsNormalizedBlowup.comp_of_comap_eq hN hX hJ hg hJ' h1 hJ₁s hq
  refine IsNormalizedBlowup.of_comap_eq hN hX hJ hg
    (isNowhereDense_support_mul hJ (hnd.mono hJ₁s)) (hnd.mono hJ₂s) ?_ h3
  rw [idealSheaf_comap_mul, h1, hcomap hJ₂p, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel (by omega : 1 ≤ d)]

/-- **Proposition 6.2.10 of Volume 10** for a quasi-excellent scheme, given Theorem 6.2.4 (`FiniteNormalizationOverQuasiExcellent`). Let `X` be an integral Noetherian scheme covered by affine open sets with quasi-excellent rings of sections, whose local rings are integrally closed. Let `g : Z ⟶ X` be the normalized blowup along an ideal sheaf `J` with nowhere dense support, and let `J'` be an ideal sheaf on `Z` with nowhere dense support. There is `d₀` such that for each `d ≥ d₀` the ideal sheaf `J''_d = g_*((J 𝒪_Z)^d J')` on `X` (`compositeIdeal g J J' d`, a push forward by `IsNormalizedBlowup.map_compositeIdeal_ideal`) has `J''_d 𝒪_{Z,z} = (J 𝒪_{Z,z})^d J'_z` at each point `z` of `Z` and `V(J''_d) ⊆ V(J) ∪ g(V(J'))`, and for each normalized blowup `q : Y' ⟶ Z` along `J'`, the composite `q ≫ g` is the normalized blowup of `X` along `J''_d`. -/
theorem IsNormalizedBlowup.exists_isNormalizedBlowup_comp_of_isQuasiExcellent [IsIntegral X]
    [IsNoetherian X] (h624 : FiniteNormalizationOverQuasiExcellent.{u})
    (hQE : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ Algebra.IsQuasiExcellent Γ(X, U))
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {J : X.IdealSheafData}
    (hJ : IsNowhereDense (J.support : Set X)) {g : Z ⟶ X} (hg : IsNormalizedBlowup g J)
    {J' : Z.IdealSheafData} (hJ' : IsNowhereDense (J'.support : Set Z)) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀,
      (∀ z : Z, pullbackIdealAt g (compositeIdeal g J J' d) z =
        pullbackIdealAt g J z ^ d * stalkIdeal J' z) ∧
      ((compositeIdeal g J J' d).support : Set X) ⊆
        (J.support : Set X) ∪ g '' (J'.support : Set Z) ∧
      ∀ (Y' : Scheme.{u}) (q : Y' ⟶ Z), IsNormalizedBlowup q J' →
        IsNormalizedBlowup (q ≫ g) (compositeIdeal g J J' d) :=
  hg.exists_isNormalizedBlowup_comp (.of_isQuasiExcellent h624 hQE) hX hJ hJ'

end Singularity
