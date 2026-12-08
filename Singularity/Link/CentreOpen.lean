/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.BethAn
import Singularity.Link.CentreStalk

/-!
# Centres and open subsets: Proposition 7.1.5(5)

Proposition 7.1.5(5) of Volume 10, for points of `U^an`, and the functoriality of the centre that
follows it in the book. Let `p : W ⟶ X` be a morphism and `p^an = Singularity.AnPoint.map p`.

* `Singularity.AnPoint.IsCentre.map`: if `y` satisfies the conditions of Proposition 7.1.5(1) for
  `v ∈ W^an`, then `p(y)` satisfies them for `p^an(v)`. Hence `p^an` maps `W^beth` into `X^beth`
  (`Singularity.AnPoint.IsBeth.map`), and `red_X(p^an(v)) = p(red_W(v))` for `X` separated
  (`Singularity.AnPoint.red_map`).
* For an open immersion `p`, the converse holds (`Singularity.AnPoint.isCentre_map_iff`), and
  `p^an` is injective (`Singularity.AnPoint.map_injective`).
* For an open set `U ⊆ X`, `ι^an` identifies `U^an` with the points of `X^an` over `U`
  (`Singularity.AnPoint.range_map_ι`), `U^beth = red_X⁻¹(U)`
  (`Singularity.AnPoint.isBeth_iff_red_mem`), and `red_U` is `red_X` read in `U`
  (`Singularity.AnPoint.red_map`).

The proof is that of the book: the map `𝒪_{X,p(y)} → 𝒪_{W,y}` is local, and it is bijective when
`p` is an open immersion.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

variable {X W : Scheme.{u}}

/-- The map `𝒪_{X,p(y)} → κ(p(ξ)) → κ(ξ)` is `𝒪_{X,p(y)} → 𝒪_{W,y} → κ(ξ)`, for a morphism
`p : W ⟶ X` and a generization `ξ` of `y`. -/
theorem residueFieldMap_stalkToResidueField (p : W ⟶ X) {ξ y : W} (h : ξ ⤳ y)
    (f : X.presheaf.stalk (p y)) :
    (p.residueFieldMap ξ).hom (stalkToResidueField (h.map p.continuous) f) =
      stalkToResidueField h ((p.stalkMap y).hom f) :=
  (congrArg (fun F => F.hom ((X.presheaf.stalkSpecializes (h.map p.continuous)).hom f))
    (Scheme.residue_residueFieldMap p ξ)).trans
    (congrArg (W.residue ξ).hom (Scheme.Hom.stalkSpecializes_stalkMap_apply p ξ y h f))

namespace AnPoint

/-- `|f|_{p^an(v)} = |p^# f|_v` for `f` in the local ring at `p(y)`. -/
theorem absValue_map_stalk (p : W ⟶ X) (v : AnPoint W) {y : W} (h : v.point ⤳ y)
    (f : X.presheaf.stalk (p y)) :
    (map p v).absValue (stalkToResidueField (h.map p.continuous) f) =
      v.absValue (stalkToResidueField h ((p.stalkMap y).hom f)) :=
  congrArg v.absValue (residueFieldMap_stalkToResidueField p h f)

/-- If `y` satisfies the conditions of Proposition 7.1.5(1) of Volume 10 for `v`, then `p(y)`
satisfies them for `p^an(v)`. -/
theorem IsCentre.map (p : W ⟶ X) {v : AnPoint W} {y : W} (hv : v.IsCentre y) :
    (AnPoint.map p v).IsCentre (p y) := by
  obtain ⟨h, hle, hlt⟩ := hv
  have hi : ∀ f, (p.stalkMap y).hom f ∈ maximalIdeal (W.presheaf.stalk y) ↔
      f ∈ maximalIdeal (X.presheaf.stalk (p y)) := fun f => by
    rw [mem_maximalIdeal, mem_nonunits_iff, mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
  refine ⟨h.map p.continuous, fun f => (absValue_map_stalk p v h f).trans_le (hle _),
    fun f => ?_⟩
  exact (iff_of_eq (congrArg (· < 1) (absValue_map_stalk p v h f))).trans ((hlt _).trans (hi f))

/-- For an open immersion `p`, `p(y)` satisfies the conditions of Proposition 7.1.5(1) of Volume 10
for `p^an(v)` if and only if `y` satisfies them for `v`. -/
theorem isCentre_map_iff (p : W ⟶ X) [IsOpenImmersion p] (v : AnPoint W) (y : W) :
    (map p v).IsCentre (p y) ↔ v.IsCentre y := by
  refine ⟨?_, fun hv => hv.map p⟩
  rintro ⟨h, hle, hlt⟩
  have hs : v.point ⤳ y := p.isOpenEmbedding.toIsEmbedding.toIsInducing.specializes_iff.1 h
  have hsurj := (ConcreteCategory.bijective_of_isIso (p.stalkMap y)).2
  have hi : ∀ f, (p.stalkMap y).hom f ∈ maximalIdeal (W.presheaf.stalk y) ↔
      f ∈ maximalIdeal (X.presheaf.stalk (p y)) := fun f => by
    rw [mem_maximalIdeal, mem_nonunits_iff, mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
  refine ⟨hs, fun g => ?_, fun g => ?_⟩
  · obtain ⟨f, rfl⟩ := hsurj g
    exact (absValue_map_stalk p v hs f).symm.trans_le (hle f)
  · obtain ⟨f, rfl⟩ := hsurj g
    have e := absValue_map_stalk p v hs f
    exact ⟨fun h1 => (hi f).2 ((hlt f).1 (e.trans_lt h1)),
      fun h1 => e.symm.trans_lt ((hlt f).2 ((hi f).1 h1))⟩

/-- The centre `red_X(w)` satisfies the conditions of Proposition 7.1.5(1) of Volume 10, with no
separation hypothesis. -/
theorem isCentre_red (w : AnPoint X) (hw : w.IsBeth) : w.IsCentre (w.red hw) :=
  (w.exists_isExtension_iff_isCentre _).1 ⟨hw.choose, hw.choose_spec, rfl⟩

/-- `p^an` maps `W^beth` into `X^beth`. -/
theorem IsBeth.map (p : W ⟶ X) {v : AnPoint W} (hv : v.IsBeth) : (AnPoint.map p v).IsBeth :=
  ((AnPoint.map p v).isBeth_iff_exists_isCentre).2 ⟨_, (v.isCentre_red hv).map p⟩

/-- `red_X(p^an(v)) = p(red_W(v))` for `X` separated. For the inclusion of an open set `U ⊆ X` this
is the last assertion of Proposition 7.1.5(5) of Volume 10: `red_U` is the restriction of
`red_X`. -/
theorem red_map [X.IsSeparated] (p : W ⟶ X) (v : AnPoint W) (hv : v.IsBeth) :
    (map p v).red (hv.map p) = p (v.red hv) :=
  ((map p v).red_eq_iff (hv.map p) _).2 ((v.isCentre_red hv).map p)

/-- Two points of `X^an` with the same point of `X` and the same absolute value are equal. -/
theorem mk_congr {ξ : X} {a a' : AbsoluteValue (X.residueField ξ) ℝ} {ha : IsNonarchimedean a}
    {ha' : IsNonarchimedean a'} (h : a = a') : AnPoint.mk ξ a ha = AnPoint.mk ξ a' ha' := by
  subst h
  rfl

/-- For an open immersion `p`, the map `p^an` is injective. -/
theorem map_injective (p : W ⟶ X) [IsOpenImmersion p] : Function.Injective (map p) := by
  rintro ⟨y, a, ha⟩ ⟨y', a', ha'⟩ h
  obtain rfl : y = y' := p.isOpenEmbedding.injective (congrArg AnPoint.point h)
  have h2 := eq_of_heq (AnPoint.mk.inj h).2
  have haa : a = a' := by
    ext t
    obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso (p.residueFieldMap y)).2 t
    exact congrArg (fun A : AbsoluteValue (X.residueField (p y)) ℝ => A s) h2
  subst haa
  rfl

/-- For an open set `U ⊆ X`, every point of `X^an` over `U` is `ι^an(v)` for a point `v` of `U^an`.
-/
theorem exists_map_ι_eq (U : X.Opens) (w : AnPoint X) (hw : w.point ∈ U) :
    ∃ v : AnPoint U, map U.ι v = w := by
  obtain ⟨ξ, a, ha⟩ := w
  obtain ⟨y, rfl⟩ : ξ ∈ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    exact hw
  let e := (asIso (U.ι.residueFieldMap y)).commRingCatIsoToRingEquiv
  refine ⟨⟨y, a.comp e.symm.toRingHom.injective, fun s t => ?_⟩, ?_⟩
  · simp only [AbsoluteValue.comp_apply, map_add]
    exact ha _ _
  · refine mk_congr ?_
    ext t
    exact congrArg a (e.symm_apply_apply t)

/-- For an open set `U ⊆ X`, `ι^an` maps `U^an` onto the points of `X^an` over `U`. -/
theorem range_map_ι (U : X.Opens) : Set.range (map U.ι) = {w : AnPoint X | w.point ∈ U} := by
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact v.point.2
  · exact exists_map_ι_eq U w

/-- **Proposition 7.1.5(5)** of Volume 10: for `X` separated and an open set `U ⊆ X`, a point `v`
of `U^an` lies in `U^beth` if and only if its image in `X^an` lies in `X^beth` with centre in `U`.
So `U^beth = red_X⁻¹(U)`. -/
theorem isBeth_iff_red_mem [X.IsSeparated] (U : X.Opens) (v : AnPoint U) :
    v.IsBeth ↔ ∃ hw : (map U.ι v).IsBeth, (map U.ι v).red hw ∈ U := by
  constructor
  · intro hv
    refine ⟨hv.map U.ι, ?_⟩
    rw [red_map]
    exact (v.red hv).2
  · rintro ⟨hw, hred⟩
    have hc := (map U.ι v).isCentre_red hw
    obtain ⟨y, hy⟩ : (map U.ι v).red hw ∈ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      exact hred
    rw [← hy, isCentre_map_iff] at hc
    exact (v.isBeth_iff_exists_isCentre).2 ⟨y, hc⟩

end AnPoint

end Singularity
