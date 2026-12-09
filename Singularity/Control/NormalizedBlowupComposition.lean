/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.BlowupCompositePower
import Singularity.Scheme.NormalizedBlowupIntegralClosure

/-!
# Proposition 6.2.10(1) for normal varieties

This file proves Proposition 6.2.10(1) of Volume 10, the composition of normalized blowups, for an integral Noetherian scheme `X` with integrally closed local rings, locally of finite type over a field. Let `p : Z ⟶ X` be a normalized blowup along an ideal sheaf `J` with nowhere dense support. By Proposition 6.2.9(3) (`IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf`) there is `e ≥ 1` such that `p` is the blowup along `L = (J^e)⁻` with `L 𝒪_Z = (J 𝒪_Z)^e`. Then the argument of the book for a blowup along a power (`IsBlowup.exists_comap_compositeIdeal_eq_of_comap_eq_pow`) gives `J''_d`, the push forward of `(J 𝒪_Z)^d J'`, with `J''_d 𝒪_Z = (J 𝒪_Z)^d J'` for `d` large, and `V(J''_d) ⊆ V(J) ∪ p(V(J'))` holds since `p` is proper (`support_compositeIdeal_subset`).

## Main results

* `Singularity.normalizedBlowupComposition`: Proposition 6.2.10(1) for an integral normal Noetherian scheme locally of finite type over a field.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

variable {X : Scheme.{u}}

/-- **Proposition 6.2.10(1)** of Volume 10 for an integral Noetherian scheme `X` with integrally closed local rings, locally of finite type over a field `k`. Let `J` be an ideal sheaf on `X` whose support is nowhere dense, `g : Z ⟶ X` a normalized blowup along `J`, and `J'` an ideal sheaf on `Z` whose support is nowhere dense. There is `d₀` such that for every `d ≥ d₀` the ideal `J''_d = g_*(J^d J')` of `𝒪_X` satisfies `J''_d 𝒪_Z = (J 𝒪_Z)^d J'` and `V(J''_d) ⊆ V(J) ∪ g(V(J'))`. Statements 2 to 4 of the proposition are not used here. From Proposition 6.2.9(3) (`IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf`) and the case of a blowup along a power (`IsBlowup.exists_comap_compositeIdeal_eq_of_comap_eq_pow`). -/
theorem normalizedBlowupComposition {k : Type u} [Field k] [IsIntegral X] [IsNoetherian X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) :
    ∀ J : X.IdealSheafData, IsNowhereDense (J.support : Set X) →
    ∀ (Z : Scheme.{u}) (g : Z ⟶ X), IsNormalizedBlowup g J →
    ∀ J' : Z.IdealSheafData, IsNowhereDense (J'.support : Set Z) →
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ J'' : X.IdealSheafData,
      (∀ z : Z, pullbackIdealAt g J'' z = pullbackIdealAt g J z ^ d * stalkIdeal J' z) ∧
      (J''.support : Set X) ⊆ (J.support : Set X) ∪ g '' (J'.support : Set Z) := by
  intro J hJ Z g hg J' _
  obtain ⟨e, he, h⟩ := hg.exists_isBlowup_integralClosurePowSheaf (.of_field s) hX hJ
  obtain ⟨hbl, hL⟩ := h e le_rfl
  have := hg.isProper
  obtain ⟨d₀, hd₀⟩ := hbl.exists_comap_compositeIdeal_eq_of_comap_eq_pow J he hL J'
  exact ⟨d₀, fun d hd => ⟨compositeIdeal g J J' d, pullbackIdealAt_eq_of_comap_eq (hd₀ d hd),
    support_compositeIdeal_subset g g.isClosedMap J J' d⟩⟩

end Singularity
