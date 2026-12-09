/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.NormalizedBlowupProduct
import Singularity.Scheme.NowhereDenseImage

/-!
# Proposition 6.2.10(3): a composite of normalized blowups

Let `X` be a normal integral Noetherian scheme, `p : X_J ⟶ X` the normalized blowup along an ideal
sheaf `J` with nowhere dense support, and `J'` an ideal sheaf on `X_J` with nowhere dense support.
Proposition 6.2.10 of Volume 10 constructs ideal sheaves `J''_d` on `X` with
`J''_d 𝒪_{X_J} = (J 𝒪_{X_J})^d J'` and `V(J''_d) ⊆ V(J) ∪ p(V(J'))` (part 1), and part 3 says that
the normalized blowup of `X` along `J J''_d` is the normalized blowup of `X_J` along `J'` followed
by `p`. This file proves part 3 for any ideal sheaf `J''` with these two properties.

The proof is the one of the book. The support of `J''` is nowhere dense, since `V(J) ∪ p(V(J'))`
is (`IsNormalizedBlowup.isNowhereDense_support_union_image`). The normalized blowup
`q : X₂ ⟶ X_J` along `J'` is also the normalized blowup along `(J 𝒪_{X_J})^d J' = J'' 𝒪_{X_J}`,
because the inverse image of `J 𝒪_{X_J}` on the blowup of `X_J` along `J'` is invertible (fact (a)
of Proposition 6.1.6, `IsBlowup.isInvertibleInverseImage_comp`) and then the blowup along `J'` is
the blowup along the product (Lemma 12.2.5, `IsBlowup.of_mul`). Proposition 6.2.5(3)
(`IsNormalizedBlowup.comp`) then says that `q ≫ p` is the normalized blowup along `J J''`. The
book uses Proposition 6.2.5(3) for an invertible factor at the second step; the argument here
needs no integrality of `X_J`.

## Main results

* `Singularity.IsNormalizedBlowup.mul_comap_pow`: the normalized blowup along `J'` is the
  normalized blowup along `(J 𝒪_{X_J})^d J'`.
* `Singularity.IsNormalizedBlowup.comp_of_comap_eq`: Proposition 6.2.10(3).
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

variable {X X₁ X₂ : Scheme.{u}}

/-- Let `p : X₁ ⟶ X` have an invertible inverse image of `J`, with `X₁` locally Noetherian. A
normalized blowup `q` of `X₁` along `J'` is also the normalized blowup along `(J 𝒪_{X₁})^d J'`: on
the blowup of `X₁` along `J'` the inverse image of `J` is invertible by fact (a) of Proposition
6.1.6 of Volume 10, and Lemma 12.2.5 adds the invertible factor. -/
theorem IsNormalizedBlowup.mul_comap_pow [IsLocallyNoetherian X₁] {p : X₁ ⟶ X}
    {J : X.IdealSheafData} (hpJ : IsInvertibleInverseImage p J) (d : ℕ)
    {J' : X₁.IdealSheafData} {q : X₂ ⟶ X₁} (hq : IsNormalizedBlowup q J') :
    IsNormalizedBlowup q (J.comap p ^ d * J') := by
  obtain ⟨B, b, ν, hb, hν, rfl⟩ := hq
  have hLb : IsInvertibleInverseImage b (J.comap p ^ d) :=
    isInvertibleInverseImage_pow b
      (isInvertibleInverseImage_comap_iff.2 (hb.isInvertibleInverseImage_comp hpJ)) d
  exact ⟨B, b, ν, hb.of_mul hLb (stalkIdeal_mul _ _), hν, rfl⟩

/-- **Proposition 6.2.10(3)** of Volume 10. Let `X` be an integral Noetherian scheme with integrally closed local rings and universally finite normalizations locally, for instance one locally of finite type over a field, `p : X₁ ⟶ X` the normalized blowup along an ideal sheaf `J` with nowhere dense support, and `J'` an ideal sheaf on `X₁` with nowhere dense support. Let `J''` be an ideal sheaf on `X` with `J'' 𝒪_{X₁} = (J 𝒪_{X₁})^d J'` and `V(J'') ⊆ V(J) ∪ p(V(J'))`. If `q : X₂ ⟶ X₁` is the normalized blowup along `J'`, then `q ≫ p` is the normalized blowup of `X` along `J J''`. -/
theorem IsNormalizedBlowup.comp_of_comap_eq [IsIntegral X] [IsNoetherian X]
    (hN : LocallyUniversallyFiniteNormalization X)
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {J : X.IdealSheafData}
    (hJ : IsNowhereDense (J.support : Set X)) {p : X₁ ⟶ X} (hp : IsNormalizedBlowup p J)
    {J' : X₁.IdealSheafData} (hJ' : IsNowhereDense (J'.support : Set X₁))
    {J'' : X.IdealSheafData} {d : ℕ} (h : J''.comap p = J.comap p ^ d * J')
    (hs : (J''.support : Set X) ⊆ (J.support : Set X) ∪ p '' (J'.support : Set X₁))
    {q : X₂ ⟶ X₁} (hq : IsNormalizedBlowup q J') :
    IsNormalizedBlowup (q ≫ p) (J * J'') := by
  have := hp.isLocallyNoetherian
  have hJ'' : IsNowhereDense (J''.support : Set X) :=
    (hp.isNowhereDense_support_union_image hX hJ J'.support.isClosed hJ').mono hs
  have hq' : IsNormalizedBlowup q (J''.comap p) := by
    rw [h]
    exact hq.mul_comap_pow (hp.isInvertibleInverseImage hJ) d
  exact hp.comp hN hJ hJ'' hq'

end Singularity
