/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.AllFields.BaseChange
import Singularity.AllFields.WeierstrassBaseChange

/-!
# Twisting the base change of a Weierstrass cubic by an automorphism

This file is for Proposition 23.3.5 of the handbook (Volume 10, Section 23.3), on the route of
Steps 3 and 4 that does not use Appendix A.6.9. Let `k ⊆ Ω` be fields, `E'` a Weierstrass
equation over `Ω` and `D` a scheme over `k` with `D ×_k Ω ≅ W(E')` over `Ω`. For an automorphism
`σ` of `Ω` over `k`, the twist of `W(E')` by `σ` is `W(σ E')`, the cubic of the equation with
coefficients `σ aᵢ`, and it is the base change of `W(E')` along `Spec σ`. Since `σ` fixes `k`,
the twist of `D ×_k Ω` by `σ` is again `D ×_k Ω`. So `W(σ E') ≅ W(E')` over `Ω`.

## Main results

* `Singularity.isPullback_weierstrassBaseChange_ringEquiv`: `W(σ E')` is the base change of
  `W(E')` along `Spec σ`.
* `Singularity.exists_iso_weierstrassProj_map_of_isPullback`: `W(σ E') ≅ W(E')` over `Ω` when
  `W(E')` is the base change of a scheme over `k` and `σ` fixes `k`.
-/

universe u

namespace Singularity

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {Ω : Type u} [Field Ω]

/-- **The twist of a Weierstrass cubic.** For a ring automorphism `σ` of `Ω`, `W(σ E')` is the
base change of `W(E')` along `Spec σ : Spec Ω ⟶ Spec Ω`. -/
theorem isPullback_weierstrassBaseChange_ringEquiv (E' : WeierstrassCurve Ω) (σ : Ω →+* Ω) :
    IsPullback (@weierstrassBaseChange Ω _ E' Ω _ σ.toAlgebra)
      (weierstrassToSpec (E'.map σ)) (weierstrassToSpec E')
      (Spec.map (CommRingCat.ofHom σ)) :=
  @isPullback_weierstrassBaseChange Ω _ E' Ω _ σ.toAlgebra

/-- An automorphism of `Ω` over a subfield `k` commutes with `Spec Ω ⟶ Spec k`. -/
theorem spec_map_comp_specOfSubfield (k : Subfield Ω) (σ : Ω ≃ₐ[k] Ω) :
    Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ specOfSubfield k = specOfSubfield k := by
  rw [specOfSubfield, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext x
  simp

/-- **The twist of `D ×_k Ω` by `σ` is `D ×_k Ω`.** Let `k ⊆ Ω` be fields, `E'` a Weierstrass
equation over `Ω` and `D` a scheme over `k` with `W(E') = D ×_k Ω`. For an automorphism `σ` of
`Ω` over `k`, there is an isomorphism `W(σ E') ≅ W(E')` over `Ω`. -/
theorem exists_iso_weierstrassProj_map_of_isPullback (k : Subfield Ω) (E' : WeierstrassCurve Ω)
    {D : Scheme.{u}} {fD : D ⟶ Spec (.of k)} {q : weierstrassProj E' ⟶ D}
    (hq : IsPullback q (weierstrassToSpec E') fD (specOfSubfield k)) (σ : Ω ≃ₐ[k] Ω) :
    ∃ e : weierstrassProj (E'.map (σ : Ω →+* Ω)) ≅ weierstrassProj E',
      e.hom ≫ weierstrassToSpec E' = weierstrassToSpec (E'.map (σ : Ω →+* Ω)) := by
  have P := (isPullback_weierstrassBaseChange_ringEquiv E' (σ : Ω →+* Ω)).paste_horiz hq
  rw [spec_map_comp_specOfSubfield k σ] at P
  exact ⟨P.isoIsPullback _ _ hq, IsPullback.isoIsPullback_hom_snd _ _ _ _⟩

end Singularity
