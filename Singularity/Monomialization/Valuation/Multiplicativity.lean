/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Relrank
import Singularity.Monomialization.Valuation.Extension
import Singularity.Valuation.Chevalley
import Singularity.Valuation.CompositeValuation

/-!
# Multiplicativity of the ramification index, the inertia degree and the defect

Proposition 4.4.5 of Volume 10 of the handbook. Let `M / L / K` be field extensions and `u` a valuation of `M`, with restrictions `w` to `L` and `v` to `K`. Then

`e(u / v) = e(u / w) e(w / v)`, `f(u / v) = f(u / w) f(w / v)` and `d(u / v) = d(u / w) d(w / v)`.

If `v` has exactly one extension to `M`, then it has exactly one extension to `L`, and that extension has exactly one extension to `M`.

## Main results

* `Singularity.Monomialization.ramificationIndex_mul`, `inertiaDegree_mul` and `defect_mul`: the three products of Proposition 4.4.5.
* `Singularity.Monomialization.HasUniqueExtension.tower`: the uniqueness statements of Proposition 4.4.5.
* `Singularity.Monomialization.IsHenselian.of_isAlgebraic`: an algebraic extension of a henselian field is henselian, as the book notes after Definition 4.5.1.
* `Singularity.Monomialization.IsExtension.expChar_residueField`: the residue field of an extension has the same characteristic exponent.

## Choices

The book states Proposition 4.4.5 for finite extensions, with `u` the only extension of `v` to `M`. The numbers `e`, `f` and `d` of `Singularity/Monomialization/Valuation/Extension.lean` are defined for one valuation `u` and its restrictions, so the three products hold for every valuation `u` of `M` and every tower. For infinite extensions both sides of each product are `0`, since an infinite index or degree is `0` in Mathlib.

The residue field of `w` maps to the residue field of `u` by `residueMap`. It sends the image of `κ_v` in `κ_w` onto the image of `κ_v` in `κ_u` (`map_residueImage`), and `κ_w` onto the image of `κ_w` in `κ_u` (`map_top_residueField`). The inertia degree `f(w / v)` is therefore a relative degree of subfields of `κ_u`. In the same way `e(w / v)` is the index in `L^×` of the preimage of `K^× O_u^×`, which is a relative index of subgroups of `M^×`.
-/

open IsLocalRing

universe u v w

namespace Singularity.Monomialization

section Residue

variable {L : Type v} {M : Type w} [Field L] [Field M]

/-- A unit of `L` is a unit of the restriction of `U` to `L` if and only if its image in `M` is a unit of `U`. -/
theorem mem_unitGroup_comap_iff (U : ValuationSubring M) (f : L →+* M) (x : Lˣ) :
    x ∈ (U.comap f).unitGroup ↔ Units.map (f : L →* M) x ∈ U.unitGroup := by
  rw [ValuationSubring.mem_unitGroup_iff, ValuationSubring.mem_unitGroup_iff,
    ValuationSubring.valuation_eq_one_iff_mem_and_inv_mem _ x.ne_zero,
    ValuationSubring.valuation_eq_one_iff_mem_and_inv_mem _ (Units.map (f : L →* M) x).ne_zero]
  simp [ValuationSubring.mem_comap, map_inv₀]

/-- The inclusion `O_w → O_u` of the valuation ring of the restriction `w` of `U` to `L` in the valuation ring of `U`. -/
def comapRingHom (U : ValuationSubring M) (f : L →+* M) : U.comap f →+* U :=
  f.restrict (U.comap f) U fun _ hx => hx

instance (U : ValuationSubring M) (f : L →+* M) : IsLocalHom (comapRingHom U f) where
  map_nonunit a ha := by
    rw [ValuationSubring.valuation_eq_one_iff] at ha ⊢
    change U.valuation (f a) = 1 at ha
    have ha0 : (a : L) ≠ 0 := fun h => by
      rw [h, map_zero, map_zero] at ha
      exact zero_ne_one ha
    rw [ValuationSubring.valuation_eq_one_iff_mem_and_inv_mem _ ((map_ne_zero f).mpr ha0)] at ha
    rw [ValuationSubring.valuation_eq_one_iff_mem_and_inv_mem _ ha0, ValuationSubring.mem_comap,
      ValuationSubring.mem_comap, map_inv₀]
    exact ha

/-- The map `κ_w → κ_u` of residue fields, for the restriction `w` of `U` to `L`. -/
noncomputable def residueMap (U : ValuationSubring M) (f : L →+* M) :
    ResidueField (U.comap f) →+* ResidueField U :=
  ResidueField.map (comapRingHom U f)

/-- The map of residue fields sends the residues of the elements of `O_w ∩ s` onto the residues of the elements of `O_u ∩ f(s)`. -/
theorem image_residueMap (U : ValuationSubring M) (f : L →+* M) (s : Set L) :
    residueMap U f '' (residue (U.comap f) '' {x | (x : L) ∈ s}) =
      residue U '' {y | (y : M) ∈ f '' s} := by
  rw [Set.image_image]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨comapRingHom U f x, ⟨x, hx, rfl⟩, (ResidueField.map_residue _ _).symm⟩
  · rintro ⟨y, ⟨a, ha, hay⟩, rfl⟩
    have hy : a ∈ U.comap f := by
      rw [ValuationSubring.mem_comap, hay]
      exact y.2
    exact ⟨⟨a, hy⟩, ha, (ResidueField.map_residue _ _).trans (congrArg (residue U) (Subtype.ext hay))⟩

variable (U : ValuationSubring M) [Algebra L M]

/-- The map of residue fields sends `κ_w` onto the image of `κ_w` in `κ_u`. -/
theorem map_top_residueField :
    (⊤ : Subfield (ResidueField (U.comap (algebraMap L M)))).map (residueMap U (algebraMap L M)) =
      residueImage L U := by
  have hu : residue (U.comap (algebraMap L M)) '' {x | (x : L) ∈ (Set.univ : Set L)} = Set.univ :=
    Set.eq_univ_of_forall fun r => by
      obtain ⟨x, rfl⟩ := residue_surjective r
      exact ⟨x, Set.mem_univ _, rfl⟩
  have h := image_residueMap U (algebraMap L M) Set.univ
  rw [Set.image_univ, hu] at h
  rw [residueImage, ← h, ← Subfield.closure_univ, RingHom.map_field_closure]

end Residue

section Tower

variable (K : Type u) {L : Type v} {M : Type w} [Field K] [Field L] [Field M] [Algebra K L]
  [Algebra L M] [Algebra K M] [IsScalarTower K L M] (U : ValuationSubring M)

/-- The map of residue fields sends the image of `κ_v` in `κ_w` onto the image of `κ_v` in `κ_u`. -/
theorem map_residueImage :
    (residueImage K (U.comap (algebraMap L M))).map (residueMap U (algebraMap L M)) =
      residueImage K U := by
  rw [residueImage, residueImage, RingHom.map_field_closure, image_residueMap, ← Set.range_comp,
    ← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq K L M]

/-- **Proposition 4.4.5, the inertia degree.** For a tower `M / L / K` and a valuation `u` of `M` with restriction `w` to `L`, `f(u / v) = f(u / w) f(w / v)`. -/
theorem inertiaDegree_mul :
    inertiaDegree K U = inertiaDegree L U * inertiaDegree K (U.comap (algebraMap L M)) := by
  have hle : residueImage K U ≤ residueImage L U := by
    rw [← map_residueImage (L := L) K U, ← map_top_residueField U]
    exact (Subfield.gc_map_comap _).monotone_l le_top
  have hr : (residueImage K U).relfinrank (residueImage L U) =
      inertiaDegree K (U.comap (algebraMap L M)) := by
    rw [← map_residueImage (L := L) K U, ← map_top_residueField U, Subfield.relfinrank_map_map,
      Subfield.relfinrank_top_right]
    rfl
  calc inertiaDegree K U
      = (residueImage K U).relfinrank (residueImage L U) * inertiaDegree L U :=
        (Subfield.relfinrank_mul_finrank_top hle).symm
    _ = _ := by rw [hr, mul_comm]

/-- **Proposition 4.4.5, the ramification index.** For a tower `M / L / K` and a valuation `u` of `M` with restriction `w` to `L`, `e(u / v) = e(u / w) e(w / v)`. The group `K^× O_w^×` is the preimage in `L^×` of `K^× O_u^×`, so `e(w / v)` is the index of `K^× O_u^×` in `L^× O_u^×`. -/
theorem ramificationIndex_mul :
    ramificationIndex K U =
      ramificationIndex L U * ramificationIndex K (U.comap (algebraMap L M)) := by
  have hφι : ∀ c : Kˣ, Units.map (algebraMap L M : L →* M) (Units.map (algebraMap K L : K →* L) c) =
      Units.map (algebraMap K M : K →* M) c := fun c =>
    Units.ext (by simp [IsScalarTower.algebraMap_apply K L M])
  have hle : U.unitGroup ⊔ (Units.map (algebraMap K M : K →* M)).range ≤
      U.unitGroup ⊔ (Units.map (algebraMap L M : L →* M)).range := by
    refine sup_le_sup_left ?_ _
    rintro _ ⟨c, rfl⟩
    exact ⟨_, hφι c⟩
  have hsup : (Units.map (algebraMap L M : L →* M)).range ⊔
      (U.unitGroup ⊔ (Units.map (algebraMap K M : K →* M)).range) =
        U.unitGroup ⊔ (Units.map (algebraMap L M : L →* M)).range :=
    le_antisymm (sup_le le_sup_right hle) (sup_le (le_sup_of_le_right le_sup_left) le_sup_left)
  have hcomap : (U.unitGroup ⊔ (Units.map (algebraMap K M : K →* M)).range).comap
      (Units.map (algebraMap L M : L →* M)) =
        (U.comap (algebraMap L M)).unitGroup ⊔ (Units.map (algebraMap K L : K →* L)).range := by
    ext x
    simp only [Subgroup.mem_comap, Subgroup.mem_sup, MonoidHom.mem_range]
    constructor
    · rintro ⟨y, hy, _, ⟨c, rfl⟩, hx⟩
      refine ⟨x * (Units.map (algebraMap K L : K →* L) c)⁻¹, ?_, _, ⟨c, rfl⟩,
        inv_mul_cancel_right _ _⟩
      rw [mem_unitGroup_comap_iff, map_mul, map_inv, hφι, ← hx, mul_inv_cancel_right]
      exact hy
    · rintro ⟨y, hy, _, ⟨c, rfl⟩, rfl⟩
      exact ⟨_, (mem_unitGroup_comap_iff _ _ _).mp hy, _, ⟨c, rfl⟩, by rw [map_mul, hφι]⟩
  have h1 : (U.unitGroup ⊔ (Units.map (algebraMap K M : K →* M)).range).relIndex
      (U.unitGroup ⊔ (Units.map (algebraMap L M : L →* M)).range) =
        ramificationIndex K (U.comap (algebraMap L M)) := by
    rw [← hsup, Subgroup.relIndex_sup_right, ← Subgroup.index_comap, hcomap]
    rfl
  calc ramificationIndex K U
      = _ * ramificationIndex L U := (Subgroup.relIndex_mul_index hle).symm
    _ = _ := by rw [h1, mul_comm]

/-- **Proposition 4.4.5, the defect.** For a tower `M / L / K` and a valuation `u` of `M` with restriction `w` to `L`, `d(u / v) = d(u / w) d(w / v)`. This follows from the two other products and `[M : K] = [M : L] [L : K]`. -/
theorem defect_mul :
    defect K U = defect L U * defect K (U.comap (algebraMap L M)) := by
  rw [defect, defect, defect, ramificationIndex_mul (L := L) K U, inertiaDegree_mul (L := L) K U,
    ← Module.finrank_mul_finrank K L M]
  push_cast
  ring

end Tower

section Unique

variable {K : Type u} {L : Type v} {M : Type w} [Field K] [Field L] [Field M] [Algebra K L]
  [Algebra L M] [Algebra K M] [IsScalarTower K L M]

/-- If `W` extends `V` and `U` extends `W`, then `U` extends `V`. -/
theorem IsExtension.trans {V : ValuationSubring K} {W : ValuationSubring L} {U : ValuationSubring M}
    (hW : IsExtension V W) (hU : IsExtension W U) : IsExtension V U := by
  unfold IsExtension at *
  rw [IsScalarTower.algebraMap_eq K L M, ← ValuationSubring.comap_comap, hU, hW]

/-- If `U` extends `V`, then the restriction of `U` to `L` extends `V`. -/
theorem IsExtension.comap {V : ValuationSubring K} {U : ValuationSubring M} (hU : IsExtension V U) :
    IsExtension V (U.comap (algebraMap L M)) := by
  unfold IsExtension at *
  rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq K L M]
  exact hU

/-- **Proposition 4.4.5, uniqueness.** If `v` has exactly one extension to `M`, then `v` has exactly one extension to `L`, and every extension of `v` to `L` has exactly one extension to `M`. Every extension of `v` to `L` extends further to `M` (Theorem 4.1.5). -/
theorem HasUniqueExtension.tower {V : ValuationSubring K} (h : HasUniqueExtension K V M) :
    HasUniqueExtension K V L ∧ ∀ W : ValuationSubring L, IsExtension V W → HasUniqueExtension L W M := by
  obtain ⟨U, hU, huniq⟩ := h
  refine ⟨⟨U.comap (algebraMap L M), hU.comap, fun W hW => ?_⟩, fun W hW => ?_⟩
  · obtain ⟨U', hU'⟩ := Singularity.ValuationSubring.exists_comap_eq (L := M) W
    rw [← hU', huniq U' (IsExtension.trans hW hU')]
  · obtain ⟨U', hU'⟩ := Singularity.ValuationSubring.exists_comap_eq (L := M) W
    refine ⟨U', hU', fun U'' hU'' => ?_⟩
    rw [huniq U'' (IsExtension.trans hW hU''), huniq U' (IsExtension.trans hW hU')]

variable {V : ValuationSubring K} {W : ValuationSubring L}

/-- The residue field `κ_w` of an extension `w` of `v` has the characteristic exponent of `κ_v`, since `κ_v` embeds in `κ_w`. -/
theorem IsExtension.expChar_residueField (hW : IsExtension V W) (p : ℕ)
    [ExpChar (ResidueField V) p] : ExpChar (ResidueField W) p := by
  subst hW
  exact expChar_of_injective_ringHom (residueMap W (algebraMap K L)).injective p

end Unique

section Henselian

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- An algebraic extension `L` of a henselian field `K` is henselian, for the unique extension `w` of `v`. The note after Definition 4.5.1: an extension of `w` to an algebraic extension `M` of `L` is an extension of `v` to `M`, and there is only one. -/
theorem IsHenselian.of_isAlgebraic {V : ValuationSubring K} (hV : IsHenselian V)
    [Algebra.IsAlgebraic K L] {W : ValuationSubring L} (hW : IsExtension V W) : IsHenselian W := by
  intro M _ _ hM
  let : Algebra K M := ((algebraMap L M).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic L M := hM
  exact (HasUniqueExtension.tower (L := L) (hV M (Algebra.IsAlgebraic.trans K L M))).2 W hW

end Henselian

end Singularity.Monomialization
