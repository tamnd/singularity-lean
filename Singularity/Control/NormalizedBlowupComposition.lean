/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.BlowupCompositePower
import Singularity.Scheme.BlowupPushforward
import Singularity.Scheme.NormalizedBlowupIntegralClosure

/-!
# Proposition 6.2.10: `p_* 𝒪 = 𝒪`, the ideals `J''_d` and part 1, for normal schemes

This file proves the first claim of Proposition 6.2.10 of Volume 10, `p_* 𝒪_{X_J} = 𝒪_X`, the description of `J''_d` as a push forward, and part 1, the composition of normalized blowups, for an integral Noetherian scheme `X` with integrally closed local rings and universally finite normalizations locally. This holds when `X` is locally of finite type over a field, and, by Theorem 6.2.4, when `X` is covered by spectra of quasi-excellent rings. Let `p : Z ⟶ X` be a normalized blowup along an ideal sheaf `J` with nowhere dense support. By Proposition 6.2.9(3) (`IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf`) there is `e ≥ 1` such that `p` is the blowup along `L = (J^e)⁻` with `L 𝒪_Z = (J 𝒪_Z)^e`. The ideal `L` is not zero, so `𝒪_X → p_* 𝒪_Z` is an isomorphism (`IsNormalizedBlowup.isIso_c`), as for any blowup of a normal integral scheme along a nonzero ideal (`IsBlowup.isIso_c`). The book argues instead that `p_* 𝒪_Z` is a coherent `𝒪_X`-algebra inside the function field. So the ideal `J''_d = compositeIdeal p J J' d` of the local sections `f` of `𝒪_X` with `f 𝒪_Z ⊆ (J 𝒪_Z)^d J'` is the push forward `p_*((J 𝒪_Z)^d J')`, as in the book (`IsNormalizedBlowup.map_compositeIdeal_ideal`). Then the argument of the book for a blowup along a power (`IsBlowup.exists_comap_compositeIdeal_eq_of_comap_eq_pow`) gives `J''_d 𝒪_Z = (J 𝒪_Z)^d J'` for `d` large, and `V(J''_d) ⊆ V(J) ∪ p(V(J'))` holds since `p` is proper (`support_compositeIdeal_subset`).

## Main results

* `Singularity.IsNormalizedBlowup.isIso_c`: the first claim of Proposition 6.2.10, `p_* 𝒪_Z = 𝒪_X`.
* `Singularity.IsNormalizedBlowup.map_compositeIdeal_ideal`: the ideal `J''_d` of Proposition 6.2.10 is the push forward `p_*((J 𝒪_Z)^d J')`.
* `Singularity.normalizedBlowupComposition`: Proposition 6.2.10(1) for an integral normal Noetherian scheme with universally finite normalizations locally.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

variable {X : Scheme.{u}}

/-- **Proposition 6.2.10** of Volume 10, the first claim: `p_* 𝒪_{X_J} = 𝒪_X`. Let `X` be an integral Noetherian scheme with integrally closed local rings and universally finite normalizations locally, and `g : Z ⟶ X` a normalized blowup along an ideal sheaf `J` whose support is nowhere dense. Then `𝒪_X → g_* 𝒪_Z` is an isomorphism of sheaves. By Proposition 6.2.9(3) (`IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf`), `g` is the blowup along `L = (J^e)⁻` for some `e ≥ 1`. The support of `L` is that of `J`, so `L ≠ 0`, and `IsBlowup.isIso_c` applies. -/
theorem IsNormalizedBlowup.isIso_c [IsIntegral X] [IsNoetherian X]
    (hN : LocallyUniversallyFiniteNormalization X)
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {J : X.IdealSheafData}
    (hJ : IsNowhereDense (J.support : Set X)) {Z : Scheme.{u}} {g : Z ⟶ X}
    (hg : IsNormalizedBlowup g J) : IsIso g.c := by
  obtain ⟨e, he, h⟩ := hg.exists_isBlowup_integralClosurePowSheaf hN hX hJ
  refine (h e le_rfl).1.isIso_c hX fun hL => ?_
  have hs := support_integralClosurePowSheaf J he.ne'
  rw [hL, Scheme.IdealSheafData.support_bot] at hs
  rw [← hs, TopologicalSpace.Closeds.coe_top, IsNowhereDense, closure_univ, interior_univ] at hJ
  exact Set.univ_nonempty.ne_empty hJ

/-- **Proposition 6.2.10** of Volume 10, the ideal `J''_d`. Let `X` be an integral Noetherian scheme with integrally closed local rings and universally finite normalizations locally, `g : Z ⟶ X` a normalized blowup along an ideal sheaf `J` whose support is nowhere dense, and `J'` an ideal sheaf on `Z`. Then for every `d` the ideal `J''_d = compositeIdeal g J J' d` of `𝒪_X` is the push forward `g_*((J 𝒪_Z)^d J')`: on every affine open set `U` of `X`, the isomorphism `g^# : Γ(X, U) → Γ(Z, g⁻¹ U)` maps `J''_d(U)` onto the sections of `(J 𝒪_Z)^d J'` over `g⁻¹ U`. This is the last clause of Proposition 6.1.7 (`map_compositeIdeal_ideal_of_isIso`) with `g_* 𝒪_Z = 𝒪_X` (`IsNormalizedBlowup.isIso_c`). -/
theorem IsNormalizedBlowup.map_compositeIdeal_ideal [IsIntegral X] [IsNoetherian X]
    (hN : LocallyUniversallyFiniteNormalization X)
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {J : X.IdealSheafData}
    (hJ : IsNowhereDense (J.support : Set X)) {Z : Scheme.{u}} {g : Z ⟶ X}
    (hg : IsNormalizedBlowup g J) (J' : Z.IdealSheafData) (d : ℕ) (U : X.affineOpens) :
    ((compositeIdeal g J J' d).ideal U).map (g.app U.1).hom =
      idealSections (J.comap g ^ d * J') (g ⁻¹ᵁ U.1) := by
  have := hg.isProper
  have := hg.isIso_c hN hX hJ
  exact map_compositeIdeal_ideal_of_isIso g J J' d U

/-- **Proposition 6.2.10(1)** of Volume 10 for an integral Noetherian scheme `X` with integrally closed local rings and universally finite normalizations locally. Let `J` be an ideal sheaf on `X` whose support is nowhere dense, `g : Z ⟶ X` a normalized blowup along `J`, and `J'` an ideal sheaf on `Z` whose support is nowhere dense. There is `d₀` such that for every `d ≥ d₀` the ideal `J''_d = g_*(J^d J')` of `𝒪_X` (`compositeIdeal g J J' d`, see `IsNormalizedBlowup.map_compositeIdeal_ideal`) satisfies `J''_d 𝒪_Z = (J 𝒪_Z)^d J'` and `V(J''_d) ⊆ V(J) ∪ g(V(J'))`. Statements 2 to 4 of the proposition are not used here. From Proposition 6.2.9(3) (`IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf`) and the case of a blowup along a power (`IsBlowup.exists_comap_compositeIdeal_eq_of_comap_eq_pow`). -/
theorem normalizedBlowupComposition [IsIntegral X] [IsNoetherian X]
    (hN : LocallyUniversallyFiniteNormalization X)
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) :
    ∀ J : X.IdealSheafData, IsNowhereDense (J.support : Set X) →
    ∀ (Z : Scheme.{u}) (g : Z ⟶ X), IsNormalizedBlowup g J →
    ∀ J' : Z.IdealSheafData, IsNowhereDense (J'.support : Set Z) →
    ∃ d₀ : ℕ, ∀ d ≥ d₀,
      (∀ z : Z, pullbackIdealAt g (compositeIdeal g J J' d) z =
        pullbackIdealAt g J z ^ d * stalkIdeal J' z) ∧
      ((compositeIdeal g J J' d).support : Set X) ⊆
        (J.support : Set X) ∪ g '' (J'.support : Set Z) := by
  intro J hJ Z g hg J' _
  obtain ⟨e, he, h⟩ := hg.exists_isBlowup_integralClosurePowSheaf hN hX hJ
  obtain ⟨hbl, hL⟩ := h e le_rfl
  have := hg.isProper
  obtain ⟨d₀, hd₀⟩ := hbl.exists_comap_compositeIdeal_eq_of_comap_eq_pow J he hL J'
  exact ⟨d₀, fun d hd => ⟨pullbackIdealAt_eq_of_comap_eq (hd₀ d hd),
    support_compositeIdeal_subset g g.isClosedMap J J' d⟩⟩

end Singularity
