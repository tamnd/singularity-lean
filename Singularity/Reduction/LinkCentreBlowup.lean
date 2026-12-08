/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.BoundaryCentres
import Singularity.Link.DominatingDVR
import Singularity.Link.Restrict
import Singularity.Control.Step
import Singularity.Reduction.BoundaryPair

/-!
# Points of the link with a given centre on a blowup of a boundary pair

This file proves part 3 of Lemma 8.2.4 of Volume 10 of the handbook in the form of the book. Let `(Y, π)` be a boundary pair and let `σ : W ⟶ Y` be the blowup along an ideal sheaf `J` with `V(J) ⊆ V(π)`. Then every point `y ∈ V(π 𝒪_W)` is the centre of a point of `W^beth` over a point of the normalized link `L(Y, π)`.

The proof follows the book. The ring `R = 𝒪_{W,y}` is a Noetherian local domain, since `W` is integral (Lemma 8.2.4(1), `IsBoundaryPair.blowup`). The ideal `π R` lies in the maximal ideal, and it is not zero: the blowup is an isomorphism over the dense open set `Y \ V(π)`, so `W` has a point outside `V(π 𝒪_W)`, and on the irreducible space `W` a stalk `π 𝒪_{W,y} = 0` would make the interior of `V(π 𝒪_W)` nonempty, hence dense (`stalkIdeal_ne_bot_of_interior_eq_empty`).

A discrete valuation ring that dominates `R` (A.1.16, `exists_dominating_isDiscreteValuationRing`) gives a seminorm `|·|` on `R` that is at most `1`, smaller than `1` on the maximal ideal, and equal to `e⁻¹` at a nonzero element of `π R` (`exists_dominating_seminorm`). This is a point `w₀` of `W^beth` with centre `y` and `0 < |π 𝒪_W|_{w₀} < 1`. The book normalizes the seminorm by `v(π R)` at once; here the point `w₀^s` with `s = -1 / log |π 𝒪_W|_{w₀}` of Proposition 7.3.6(3) (`BethPoint.linkRetraction`) does the same, and has the same centre. Its restriction to `Y` is a point of `L(Y, π)` (`LinkPoint.comap`), and `w₀^s` lies over it. The book also identifies `w₀^s` with a point of `L(W, π 𝒪_W)` by Theorem 7.3.5; the statement here does not need it.

The form in `Singularity.Reduction.LinkCentre` (`exists_linkPoint_centre`) assumes instead that the inverse image of `π` is invertible, which gives the normalization directly. It is the one used by Proposition 12.1.2 and Lemma 12.3.2, whose modules lie below the retraction of Proposition 7.3.6(3) in the import order.

## Main results

* `Singularity.IsBoundaryPair.exists_linkPoint_centre`: Lemma 8.2.4(3).
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

/-- **Lemma 8.2.4(3)** of Volume 10. Let `(Y, π)` be a boundary pair, let `J` be an ideal sheaf on `Y` with `V(J) ⊆ V(π)`, and let `σ : W ⟶ Y` be the blowup along `J`. Then every point `y ∈ V(π 𝒪_W)` is the centre of a point of `W^beth` over a point of the normalized link `L(Y, π)`. -/
theorem IsBoundaryPair.exists_linkPoint_centre {k : Type u} [Field k] {Y W : Scheme.{u}}
    {g : Y ⟶ Spec (.of k)} {π J : Y.IdealSheafData} (hY : IsBoundaryPair g π)
    (hJ : (J.support : Set Y) ⊆ π.support) {σ : W ⟶ Y} (hσ : IsBlowup σ J) (y : W)
    (hy : σ y ∈ π.support) :
    ∃ (w : LinkPoint Y π) (w' : BethPoint W), w'.LiesOver σ w.toBethPoint ∧ w'.centre = y := by
  obtain ⟨hW, -, hiso⟩ := hY.blowup hJ hσ
  have := hσ.locallyNoetherian
  -- `Y` has a point off the support of `π`, since the support is nowhere dense
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Y, y₀ ∉ π.support := by
    have := hY.irreducible
    by_contra! h
    have hn := hY.isNowhereDense_support
    rw [IsNowhereDense, Set.eq_univ_of_forall h, closure_univ, interior_univ] at hn
    exact Set.univ_nonempty.ne_empty hn
  -- so `W` has a point off `V(π 𝒪_W)`, as `σ` is an isomorphism over `Y \ V(π)`
  obtain ⟨w₁, -⟩ := (σ ∣_ supportCompl π).homeomorph.surjective ⟨y₀, hy₀⟩
  have hint : interior ((π.comap σ).support : Set W) = ∅ := by
    by_contra h
    have hd := isOpen_interior.dense (Set.nonempty_iff_ne_empty.2 h)
    have hw₁ : w₁.1 ∈ ((π.comap σ).support : Set W) :=
      closure_minimal interior_subset (π.comap σ).support.isClosed
        (hd.closure_eq ▸ Set.mem_univ w₁.1)
    exact w₁.2 ((mem_support_comap σ π w₁.1).1 hw₁)
  -- a nonzero element `t` of `π 𝒪_{W,y}`, in the maximal ideal
  have hne := stalkIdeal_ne_bot_of_interior_eq_empty hint y
  rw [stalkIdeal_comap] at hne
  have hle : pullbackIdealAt σ π y ≤ maximalIdeal (W.presheaf.stalk y) := by
    rw [pullbackIdealAt, Ideal.map_le_iff_le_comap, maximalIdeal_comap]
    exact stalkIdeal_le_maximalIdeal hy
  obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  -- the seminorm of a dominating discrete valuation ring, a point of the band of `π 𝒪_W`
  obtain ⟨v, hv1, hvm, hvt⟩ := exists_dominating_seminorm ht0 (hle ht)
  let w₀ : BethPoint W := ⟨y, v, hv1, hvm⟩
  have hband : w₀ ∈ BethPoint.band (π.comap σ) := by
    refine ⟨?_, (w₀.idealNorm_lt_one_iff).2 ((mem_support_comap σ π y).2 hy)⟩
    rw [BethPoint.idealNorm, BethPoint.norm, stalkIdeal_comap]
    refine lt_of_lt_of_le ?_ (le_seminormIdeal hv1 ht)
    rw [hvt]
    exact Real.exp_pos _
  -- its normalization has centre `y` and lies over a point of `L(Y, π)`
  let w' := BethPoint.linkRetraction (π.comap σ) ⟨w₀, hband⟩
  exact ⟨LinkPoint.comap σ w', w'.toBethPoint, BethPoint.liesOver_comap σ _, rfl⟩

end Singularity
