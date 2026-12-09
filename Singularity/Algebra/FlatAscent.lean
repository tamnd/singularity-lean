/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Singularity.Algebra.FlatDescent
import Singularity.Valuation.ToricStepRegular

/-!
# Flat ascent of regularity

Let `A → B` be a flat local homomorphism of Noetherian local rings, and let `F = B ⧸ 𝔪_A B` be its closed fibre. This file proves the dimension formula `dim B = dim A + dim F` ([Mat89, Theorem 15.1]) and the ascent of regularity: if `A` and `F` are regular, then `B` is regular ([Mat89, Theorem 23.7 (ii)]). The converse direction, flat descent, is `Singularity.Algebra.isRegularLocalRing_of_flat`.

## Main results

* `Singularity.Algebra.ringKrullDim_eq_add_ringKrullDim_closedFibre`: `dim B = dim A + dim (B ⧸ 𝔪_A B)`.
* `Singularity.Algebra.exists_isRegularSystemOfParameters_of_flat`: if `A` and `F` are regular, then the image of a regular system of parameters of `A` is part of a regular system of parameters of `B`, and it has the same number of elements.
* `Singularity.Algebra.isRegularLocalRing_of_flat_of_closedFibre`: if `A` and `F` are regular, then `B` is regular.

## The proof

The dimension formula is the going down theorem for flat maps, in the form of Mathlib (`Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown`): the height of `𝔪_B` is the height of `𝔪_A` plus the height of the image of `𝔪_B` in `F`, which is the maximal ideal of `F`.

For the ascent, let `s` be a regular system of parameters of `A`, let `u` be one of `F`, and let `t` be a set of lifts of `u` to `B`. Then the image of `s` and `t` generate `𝔪_B`: an element `b` of `𝔪_B` agrees modulo `𝔪_A B` with an element `c` of the span of `t`, and `b - c` lies in `𝔪_A B`, which is the span of the image of `s`. These are at most `dim A + dim F = dim B` elements, so they form a regular system of parameters of `B` (`isRegularSystemOfParameters_union_of_card_le`). The map `A → B` is faithfully flat, hence injective, so the image of `s` has as many elements as `s`.

## References

* [Mat89] H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1989.
-/

open IsLocalRing Classical

universe u

namespace Singularity.Algebra

section

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing A]
  [IsLocalRing B] [IsLocalHom (algebraMap A B)]

/-- The ideal `𝔪_A B` of the closed fibre is contained in the maximal ideal of `B`. -/
theorem map_maximalIdeal_le_maximalIdeal :
    (maximalIdeal A).map (algebraMap A B) ≤ maximalIdeal B :=
  Ideal.map_le_iff_le_comap.2 fun _ ha => (mem_maximalIdeal _).2 fun h =>
    (mem_maximalIdeal _).1 ha (isUnit_of_map_unit (algebraMap A B) _ h)

/-- The closed fibre `B ⧸ 𝔪_A B` of a local homomorphism is a local ring. -/
theorem isLocalRing_closedFibre :
    IsLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B)) :=
  have : Nontrivial (B ⧸ (maximalIdeal A).map (algebraMap A B)) :=
    Ideal.Quotient.nontrivial_iff.2
      (ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top map_maximalIdeal_le_maximalIdeal)
  .of_surjective' _ Ideal.Quotient.mk_surjective

omit [IsLocalHom (algebraMap A B)] in
/-- The maximal ideal of the closed fibre is the image of the maximal ideal of `B`. -/
theorem map_maximalIdeal_closedFibre [IsLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B))] :
    (maximalIdeal B).map (Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A B))) =
      maximalIdeal (B ⧸ (maximalIdeal A).map (algebraMap A B)) :=
  map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective

variable [IsNoetherianRing A] [IsNoetherianRing B] [Module.Flat A B]

/-- **The dimension formula for a flat local homomorphism** ([Mat89, Theorem 15.1]). Let `A → B` be a flat local homomorphism of Noetherian local rings. Then `dim B = dim A + dim (B ⧸ 𝔪_A B)`. -/
theorem ringKrullDim_eq_add_ringKrullDim_closedFibre
    [IsLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B))] :
    ringKrullDim B = ringKrullDim A + ringKrullDim (B ⧸ (maximalIdeal A).map (algebraMap A B)) := by
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal A)
    (maximalIdeal B)
  rw [map_maximalIdeal_closedFibre] at h
  rw [← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim,
    ← maximalIdeal_height_eq_ringKrullDim, h]
  exact WithBot.coe_add _ _

/-- **Flat ascent of a regular system of parameters** ([Mat89, Theorem 23.7 (ii)]). Let `A → B` be a flat local homomorphism of Noetherian local rings such that `A` and the closed fibre `B ⧸ 𝔪_A B` are regular. Let `s` be a regular system of parameters of `A`. Then the image of `s` in `B` has as many elements as `s`, and there is a finite set `t ⊆ B` disjoint from it such that the image of `s` and `t` together are a regular system of parameters of `B`. -/
theorem exists_isRegularSystemOfParameters_of_flat
    [IsRegularLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B))] {s : Finset A}
    (hs : IsRegularSystemOfParameters s) :
    (s.image (algebraMap A B)).card = s.card ∧ ∃ t : Finset B,
      Disjoint (s.image (algebraMap A B)) t ∧
      IsRegularSystemOfParameters (s.image (algebraMap A B) ∪ t) := by
  set I := (maximalIdeal A).map (algebraMap A B)
  have : Module.FaithfullyFlat A B := .of_flat_of_isLocalHom
  have hinj : Function.Injective (algebraMap A B) := FaithfulSMul.algebraMap_injective A B
  have hcard : (s.image (algebraMap A B)).card = s.card := Finset.card_image_of_injective _ hinj
  refine ⟨hcard, ?_⟩
  obtain ⟨u, hu⟩ := exists_isRegularSystemOfParameters (R := B ⧸ I)
  let σ := Function.surjInv (Ideal.Quotient.mk_surjective (I := I))
  have hσ : ∀ x, Ideal.Quotient.mk I (σ x) = x := Function.surjInv_eq _
  set t := u.image σ
  have hmk : (t : Set B).image (Ideal.Quotient.mk I) = u := by
    rw [Finset.coe_image, Set.image_image]
    simp only [hσ, Set.image_id']
  have hdim := ringKrullDim_eq_add_ringKrullDim_closedFibre (A := A) (B := B)
  rw [← hs.2, ← hu.2] at hdim
  have hD : ((s.card + u.card : ℕ) : WithBot ℕ∞) ≤ ringKrullDim B := by
    rw [hdim]; push_cast; exact le_rfl
  have hspan : Ideal.span ((s.image (algebraMap A B) ∪ t : Finset B) : Set B) =
      maximalIdeal B := by
    apply le_antisymm
    · rw [Ideal.span_le]
      intro x hx
      rw [Finset.coe_union, Set.mem_union] at hx
      rcases hx with hx | hx
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
        exact map_maximalIdeal_le_maximalIdeal
          (Ideal.mem_map_of_mem _ (hs.1 ▸ Ideal.subset_span ha))
      · have hx' : Ideal.Quotient.mk I x ∈ maximalIdeal (B ⧸ I) := by
          rw [← hu.1]
          exact Ideal.subset_span (hmk ▸ Set.mem_image_of_mem _ hx)
        rw [← map_maximalIdeal_closedFibre] at hx'
        rwa [← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
          Ideal.mk_ker, sup_eq_left.2 map_maximalIdeal_le_maximalIdeal] at hx'
    · intro b hb
      have hb' : Ideal.Quotient.mk I b ∈ (Ideal.span (t : Set B)).map (Ideal.Quotient.mk I) := by
        rw [Ideal.map_span, hmk, hu.1, ← map_maximalIdeal_closedFibre]
        exact Ideal.mem_map_of_mem _ hb
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hb'
      obtain ⟨c, hc, hcb⟩ := hb'
      have hbc : b - c ∈ I := by
        rw [← Ideal.Quotient.eq]; exact hcb.symm
      have hI : I = Ideal.span ((s.image (algebraMap A B) : Finset B) : Set B) := by
        rw [Finset.coe_image, ← Ideal.map_span, hs.1]
      rw [Finset.coe_union, Ideal.span_union, ← sub_add_cancel b c]
      exact Submodule.add_mem_sup (hI ▸ hbc) hc
  have htc : t.card ≤ u.card := Finset.card_image_le
  obtain ⟨hdisj, hrsop, -, -⟩ := isRegularSystemOfParameters_union_of_card_le hD hspan
    (by omega)
  exact ⟨t, hdisj, hrsop⟩

end

/-- **Flat ascent of regularity** ([Mat89, Theorem 23.7 (ii)]). Let `A → B` be a flat local homomorphism of Noetherian local rings. If `A` and the closed fibre `B ⧸ 𝔪_A B` are regular, then `B` is regular. -/
theorem isRegularLocalRing_of_flat_of_closedFibre {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [IsRegularLocalRing A] [IsLocalRing B] [IsNoetherianRing B]
    [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    [IsRegularLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B))] : IsRegularLocalRing B := by
  obtain ⟨s, hs⟩ := exists_isRegularSystemOfParameters (R := A)
  obtain ⟨-, t, -, ht⟩ := exists_isRegularSystemOfParameters_of_flat (B := B) hs
  exact isRegularLocalRing_of_isRegularSystemOfParameters ht

end Singularity.Algebra
