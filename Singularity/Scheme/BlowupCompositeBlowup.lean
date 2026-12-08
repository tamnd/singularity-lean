/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.BlowupCompositePower
import Singularity.Scheme.BlowupProduct

/-!
# Proposition 6.1.7(2): a composite of blowups is a blowup

Let `X` be a Noetherian scheme, `p : X₁ ⟶ X` the blowup along `J` and `J'` an ideal sheaf on
`X₁`. Proposition 6.1.7(1) gives `d₀` such that the push forward `K_d` of `J^d J'` satisfies
`K_d 𝒪_{X₁} = J^d J'` for `d ≥ d₀` (`Singularity.IsBlowup.exists_comap_compositeIdeal_eq`).
Proposition 6.1.7(2) says that for these `d` the blowup `q : X₂ ⟶ X₁` along `J'` composed with `p`
is the blowup of `X` along `J K_d`, and that `V(J K_d) ⊆ V(J) ∪ p(V(J'))`.

The proof is Step 4 of the book. By Proposition 6.1.6 (`Singularity.IsBlowup.comp`) the blowup of
`X` along `J K_d` is the blowup of `X₁` along `K_d 𝒪_{X₁} = J^d J'`. Since `J 𝒪_{X₁}` is invertible,
so is its inverse image on `X₂` (fact (a) of Proposition 6.1.6), and Lemma 12.2.5
(`Singularity.IsBlowup.of_mul`) shows that `q` is also the blowup along `J^d J'`. Step 5, the
support, holds for every closed morphism (`Singularity.support_compositeIdeal_subset`).

## Main results

* `Singularity.IsBlowup.isBlowup_comp_of_comap_eq`: if `K 𝒪_{X₁} = J^d J'`, then `q ≫ p` is the
  blowup along `J K`.
* `Singularity.IsBlowup.exists_isBlowup_comp`: Proposition 6.1.7(2).
-/

open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData

universe u

namespace Singularity

variable {X Y Z : Scheme.{u}}

/-- Step 4 of the proof of Proposition 6.1.7 of Volume 10. Let `p : Y ⟶ X` be the blowup along
`J`, `q : Z ⟶ Y` the blowup along `J'`, and `K` an ideal sheaf on `X` with
`K 𝒪_Y = (J 𝒪_Y)^d J'`. Then `q ≫ p` is the blowup of `X` along `J K`. -/
theorem IsBlowup.isBlowup_comp_of_comap_eq {p : Y ⟶ X} {J K : X.IdealSheafData}
    (hp : IsBlowup p J) {J' : Y.IdealSheafData} {d : ℕ} (hK : K.comap p = J.comap p ^ d * J')
    {q : Z ⟶ Y} (hq : IsBlowup q J') : IsBlowup (q ≫ p) (J * K) := by
  have := hp.locallyNoetherian
  refine hp.comp ?_
  rw [hK]
  have h1 : IsInvertibleInverseImage q (J.comap p) :=
    (isInvertibleInverseImage_comap_iff q p J).2 (hq.isInvertibleInverseImage_comp hp.invertible)
  exact hq.of_mul (isInvertibleInverseImage_pow q h1 d) fun y => stalkIdeal_mul _ _ y

/-- **Proposition 6.1.7(2) of Volume 10.** Let `X` be a Noetherian scheme, `p : Y ⟶ X` the
blowup along `J` and `J'` an ideal sheaf on `Y`. There is `d₀` such that for all `d ≥ d₀` the
composite `q ≫ p` of the blowup `q` of `Y` along `J'` with `p` is the blowup of `X` along `J K_d`,
where `K_d` is the push forward of `J^d J'`, and `V(J K_d) ⊆ V(J) ∪ p(V(J'))`. -/
theorem IsBlowup.exists_isBlowup_comp [IsLocallyNoetherian X] [CompactSpace X] {p : Y ⟶ X}
    {J : X.IdealSheafData} (hp : IsBlowup p J) (J' : Y.IdealSheafData) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀,
      (∀ {Z : Scheme.{u}} {q : Z ⟶ Y}, IsBlowup q J' →
        IsBlowup (q ≫ p) (J * compositeIdeal p J J' d)) ∧
      ((J * compositeIdeal p J J' d).support : Set X) ⊆ (J.support : Set X) ∪ p '' J'.support := by
  obtain ⟨d₀, hd₀⟩ := hp.exists_comap_compositeIdeal_eq J'
  have := hp.isProper
  refine ⟨d₀, fun d hd => ⟨fun hq => hp.isBlowup_comp_of_comap_eq (hd₀ d hd) hq, ?_⟩⟩
  rw [support_mul, TopologicalSpace.Closeds.coe_sup]
  exact Set.union_subset Set.subset_union_left
    (support_compositeIdeal_subset p p.isClosedMap J J' d)

end Singularity
