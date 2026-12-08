/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.DominatingDVR
import Singularity.Link.Models
import Singularity.Link.Orbits

/-!
# Every point of the boundary is a centre

This file proves Proposition 7.3.6(4) of Volume 10: if `(X, π)` is a pair, every point of `V(π)` is
the centre of a point of the normalized link `L(X, π)`, so the reduction map sends `L(X, π)` onto
`V(π)`. The book applies Theorem 6.2.6, the existence of a discrete valuation ring that dominates
a Noetherian local domain. Here this is the cited result A.1.16 (`Singularity.DominatingDVR`).

The proof follows the book, with one change. Let `x ∈ V(π)`. The book takes the prime `q` of
`𝒪_{X,x}` of the generic point of an irreducible component through `x`. Any prime `q` with
`π_x ⊄ q` works, and one exists because `𝒪_{X,x}` is reduced and `π_x ≠ 0`: otherwise `π_x` would
lie in the nilradical. The stalk `π_x` is not zero, since otherwise `π` vanishes near `x`, and then
`V(π)` contains a neighbourhood of `x` (`Singularity.mem_interior_support_of_stalkIdeal_eq_bot`),
while `V(π)` has empty interior. The ring `R = 𝒪_{X,x} / q` is a Noetherian local domain and not a
field, because `π_x ⊆ 𝔪_x` and `π_x ⊄ q`. For `f ∈ π_x \ q`, a dominating discrete valuation ring
of `R` gives a seminorm on `R` with value `e⁻¹` at `f`
(`Singularity.DominatingDVR.exists_seminorm`). Through `𝒪_{X,x} → R` it is a point `w` of
`X^beth` with centre `x` and `e⁻¹ ≤ |π|_w < 1`. Its point `r(w)` on the link (Proposition
7.3.6(3)) has the same centre.

## Main results

* `Singularity.mem_interior_support_of_stalkIdeal_eq_bot`: if the stalk of `J` at `x` is zero, then
  `x` is an interior point of `V(J)`.
* `Singularity.BethPoint.exists_linkPoint_centre_of_not_le`: if `x ∈ V(π)` and `π_x ⊄ q` for a prime
  `q` of `𝒪_{X,x}`, then `x` is the centre of a point of the link.
* `Singularity.IsPair.range_centre`: Proposition 7.3.6(4).
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

variable {X : Scheme.{u}}

/-- If the stalk of the ideal sheaf `J` at `x` is zero, then `J` vanishes near `x`, so `x` is an
interior point of the support of `J`. -/
theorem mem_interior_support_of_stalkIdeal_eq_bot [IsLocallyNoetherian X] {J : X.IdealSheafData}
    {x : X} (h : stalkIdeal J x = ⊥) : x ∈ interior (J.support : Set X) := by
  obtain ⟨V, hxV⟩ := exists_affineOpens_mem x
  have := IsLocallyNoetherian.component_noetherian V
  obtain ⟨s, hs⟩ : (J.ideal V).FG := IsNoetherian.noetherian _
  let S : Γ(X, V.1) → Set X := fun g => {y | ∃ hy : y ∈ V.1, X.presheaf.germ V.1 y hy g = 0}
  have hS : ∀ g, IsOpen (S g) := by
    intro g
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨hy, hg⟩
    obtain ⟨W, hyW, iU, iV, he⟩ := X.presheaf.germ_eq y hy hy g 0 (by rw [hg, map_zero])
    refine ⟨W, fun z hz => ⟨iU.le hz, ?_⟩, W.2, hyW⟩
    rw [← X.presheaf.germ_res_apply iU z hz g, he, map_zero, map_zero]
  have hx : x ∈ (V.1 : Set X) ∩ ⋂ g ∈ s, S g := by
    refine ⟨hxV, Set.mem_iInter₂.2 fun g hg => ⟨hxV, ?_⟩⟩
    have hmem : X.presheaf.germ V.1 x hxV g ∈ stalkIdeal J x := by
      rw [stalkIdeal_eq_map_germ J V hxV]
      exact Ideal.mem_map_of_mem _ (hs ▸ Ideal.subset_span hg)
    rw [h] at hmem
    exact hmem
  refine mem_interior.2 ⟨_, ?_, V.1.isOpen.inter (isOpen_biInter_finset fun g _ => hS g), hx⟩
  rintro y ⟨hyV, hy⟩
  rw [SetLike.mem_coe, ← stalkIdeal_ne_top_iff, stalkIdeal_eq_map_germ J V hyV, ← hs,
    Ideal.map_span]
  have hbot : Ideal.span ((X.presheaf.germ V.1 y hyV).hom '' (s : Set Γ(X, V.1))) = ⊥ := by
    rw [Ideal.span_eq_bot]
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨_, hgy⟩ := Set.mem_iInter₂.1 hy g hg
    exact hgy
  rw [hbot]
  exact bot_ne_top

/-- If `V(J)` has empty interior, the stalks of `J` are not zero. -/
theorem stalkIdeal_ne_bot_of_interior_eq_empty [IsLocallyNoetherian X] {J : X.IdealSheafData}
    (hJ : interior (J.support : Set X) = ∅) (x : X) : stalkIdeal J x ≠ ⊥ := fun h => by
  have hx := mem_interior_support_of_stalkIdeal_eq_bot h
  rw [hJ] at hx
  exact hx

namespace BethPoint

/-- Proposition 7.3.6(4), the main step, from the cited result A.1.16. If `x ∈ V(π)` and `q` is a
prime of `𝒪_{X,x}` with `π_x ⊄ q`, then `x` is the centre of a point of the normalized link. -/
theorem exists_linkPoint_centre_of_not_le (hD : DominatingDVR.{u}) [IsLocallyNoetherian X]
    {π : X.IdealSheafData} {x : X} (hx : x ∈ π.support) (q : Ideal (X.presheaf.stalk x))
    [hqp : q.IsPrime] (hq : ¬stalkIdeal π x ≤ q) : ∃ w : LinkPoint X π, w.centre = x := by
  obtain ⟨f, hfπ, hfq⟩ := Set.not_subset.1 hq
  have hm : stalkIdeal π x ≤ maximalIdeal _ := stalkIdeal_le_maximalIdeal hx
  have : IsLocalRing (X.presheaf.stalk x ⧸ q) :=
    .of_surjective' (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective
  have hmap : ∀ g ∈ maximalIdeal (X.presheaf.stalk x),
      Ideal.Quotient.mk q g ∈ maximalIdeal (X.presheaf.stalk x ⧸ q) := by
    intro g hg
    rw [mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : X.presheaf.stalk x ⧸ q)
    have h1 : g * c - 1 ∈ q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, ← hu, hc, Units.mul_inv,
        sub_self]
    have h2 : g * c - (g * c - 1) ∈ maximalIdeal (X.presheaf.stalk x) :=
      sub_mem (Ideal.mul_mem_right c _ hg) (le_maximalIdeal hqp.ne_top h1)
    rw [sub_sub_cancel] at h2
    exact (maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).2 h2)
  have ht : Ideal.Quotient.mk q f ≠ 0 := fun h => hfq (Ideal.Quotient.eq_zero_iff_mem.1 h)
  obtain ⟨v, hv1, hvm, hvt⟩ := hD.exists_seminorm (R := X.presheaf.stalk x ⧸ q) ht
    (hmap f (hm hfπ))
  let w : BethPoint X :=
    { centre := x
      seminorm :=
        { toFun := fun g => v (Ideal.Quotient.mk q g)
          map_zero' := by simp only [map_zero]
          add_le' := fun g g' => by
            simpa only [map_add] using map_add_le_add v (Ideal.Quotient.mk q g)
              (Ideal.Quotient.mk q g')
          neg' := fun g => by simp only [map_neg, map_neg_eq_map]
          map_one' := by simp only [map_one]
          map_mul' := fun g g' => by simp only [map_mul] }
      le_one := fun g => hv1 _
      lt_one := fun g hg => hvm _ (hmap g hg) }
  have hwf : w.seminorm f = Real.exp (-1) := hvt
  have hband : w ∈ band π := by
    refine ⟨(Real.exp_pos (-1)).trans_le ?_, (idealNorm_lt_one_iff w).2 hx⟩
    rw [← hwf]
    exact le_seminormIdeal w.le_one hfπ
  exact ⟨linkRetraction π ⟨w, hband⟩, rfl⟩

/-- Proposition 7.3.6(4) for a reduced local ring: if `x ∈ V(π)`, the local ring at `x` is reduced
and `π_x ≠ 0`, then `x` is the centre of a point of the normalized link. -/
theorem exists_linkPoint_centre_of_isReduced (hD : DominatingDVR.{u}) [IsLocallyNoetherian X]
    {π : X.IdealSheafData} {x : X} [IsReduced (X.presheaf.stalk x)] (hx : x ∈ π.support)
    (h0 : stalkIdeal π x ≠ ⊥) : ∃ w : LinkPoint X π, w.centre = x := by
  by_contra hne
  refine h0 (eq_bot_iff.2 fun f hf => Ideal.mem_bot.2 ?_)
  have hnil : f ∈ nilradical (X.presheaf.stalk x) := by
    rw [nilradical_eq_sInf, Ideal.mem_sInf]
    intro q hq
    have : q.IsPrime := hq
    by_contra hfq
    exact hne (exists_linkPoint_centre_of_not_le hD hx q fun hle => hfq (hle hf))
  exact (mem_nilradical.1 hnil).eq_zero

end BethPoint

/-- **Proposition 7.3.6(4)** of Volume 10, from the cited result A.1.16: if `(X, π)` is a pair, the
centres of the points of the normalized link `L(X, π)` are exactly the points of `V(π)`. -/
theorem IsPair.range_centre (hD : DominatingDVR.{u}) {k : Type u} [Field k]
    {f : X ⟶ Spec (CommRingCat.of k)} {π : X.IdealSheafData} (hp : IsPair f π) :
    Set.range (fun w : LinkPoint X π => w.centre) = (π.support : Set X) := by
  have := hp.locallyOfFiniteType
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have := hp.isReduced
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    exact (BethPoint.idealNorm_lt_one_iff w.toBethPoint).1 w.idealNorm_boundary_lt_one
  · intro hx
    exact BethPoint.exists_linkPoint_centre_of_isReduced hD hx
      (stalkIdeal_ne_bot_of_interior_eq_empty hp.interior_support x)

end Singularity
