/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.TightFlatPinDescent

/-!
# Marked `C♭`: the descent from a pinned extension without clause (3c)

Let `D` be a marked datum of `C♭` and `D'` a pin shape of `D` (`Charts.Datum.IsPinShape`), with the Gauss tuple `z` of the marked translations. A solution `S'` of `C♭` for `D'` gives a marked solution of `D` (`Charts.Datum.Solution.IsMarkedFlatSolution`), with each marked translation at radius exactly its floor, once clause (3b) holds at each pin (`Charts.Datum.IsPinShape.exists_isMarkedFlatSolution`). Clause (3c) is not needed.

## The proof

Lower the cap of each marked translation to its floor (`Charts.Datum.floorCap`). The hypotheses of `C♭` bound the caps only by `0 < cap < 1`, so the result is again a marked datum, and `D'` is still a pin shape of it, since a pin shape reads only the caps of the unmarked translations. At the lowered caps clause (3c) at a pin asks for `ρ < ρ`, so it holds vacuously, and the tight descent `Charts.Datum.IsPinShape.exists_isTightFlatSolution` applies. Its solution is a solution of `D`, whose caps are at least the lowered ones.
-/

open NNReal

universe u

namespace Singularity

namespace Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

namespace Datum

/-- The datum `D` with the cap of each marked translation lowered to its floor `ρ_l`. -/
def floorCap (D : Datum k κ) (M : D.Marking) : Datum k κ :=
  { D with cap := fun l => if l ∈ M.Λ then M.ρ l else D.cap l }

/-- The marking `M` of `D`, as a marking of `D.floorCap M`. -/
def Marking.toFloorCap {D : Datum k κ} (M : D.Marking) : (D.floorCap M).Marking :=
  ⟨M.Λ, M.ρ⟩

variable {D : Datum k κ} {M : D.Marking}

theorem floorCap_cap_of_mem {l : Fin D.m} (hl : l ∈ M.Λ) : (D.floorCap M).cap l = M.ρ l :=
  if_pos hl

theorem floorCap_cap_of_not_mem {l : Fin D.m} (hl : l ∉ M.Λ) :
    (D.floorCap M).cap l = D.cap l :=
  if_neg hl

theorem floorCap_cap_le {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ}
    (hD : D.IsMarkedFlatDatum G n M) (l : Fin D.m) : (D.floorCap M).cap l ≤ D.cap l := by
  by_cases hl : l ∈ M.Λ
  · rw [floorCap_cap_of_mem hl]; exact hD.floor_le_cap l hl
  · rw [floorCap_cap_of_not_mem hl]

/-- Lowering the caps of the marked translations to their floors keeps a marked datum. -/
theorem IsMarkedFlatDatum.floorCap {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ}
    (hD : D.IsMarkedFlatDatum G n M) : (D.floorCap M).IsMarkedFlatDatum G n M.toFloorCap where
  flat :=
    { hD.flat with
      cap_pos := fun l => by
        by_cases hl : l ∈ M.Λ
        · rw [floorCap_cap_of_mem hl]; exact hD.floor_pos l hl
        · rw [floorCap_cap_of_not_mem hl]; exact hD.flat.cap_pos l
      cap_lt_one := fun l => (floorCap_cap_le hD l).trans_lt (hD.flat.cap_lt_one l) }
  floor_pos := hD.floor_pos
  floor_le_cap := fun l hl => (floorCap_cap_of_mem hl).ge
  floor_norm := hD.floor_norm

/-- A pin shape of `D` is a pin shape of `D` with the marked caps lowered to the floors. -/
theorem IsPinShape.floorCap {z : Fin M.Λ.card → HahnSeries ℝ κ} {D' : Datum k κ}
    {ext : Fin D.q → Fin D'.q} {tor : Fin M.Λ.card → Fin D'.q} {src : ∀ l, l ∉ M.Λ → Fin D'.m}
    (hE : IsPinShape D M z D' ext tor src) :
    IsPinShape (D.floorCap M) M.toFloorCap z D' ext tor src :=
  { hE with cap_eq := fun l hl => (hE.cap_eq l hl).trans (floorCap_cap_of_not_mem hl).symm }

/-- **The descent from a pinned extension, without (3c).** A solution `S'` of `C♭` for a pin shape `D'` of a marked datum `D` gives a marked solution of `D`, with new variables `(z, u')` and each marked translation at radius exactly its floor, provided clause (3b) holds at each `z_i` for every extension of the marked translation `α_{pin i}` to `K(z, u')` that fixes `(z, u')`. -/
theorem IsPinShape.exists_isMarkedFlatSolution
    {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ} (hD : D.IsMarkedFlatDatum G n M)
    {z : Fin M.Λ.card → HahnSeries ℝ κ} {D' : Datum k κ} {ext : Fin D.q → Fin D'.q}
    {tor : Fin M.Λ.card → Fin D'.q} {src : ∀ l, l ∉ M.Λ → Fin D'.m}
    (hE : IsPinShape D M z D' ext tor src) {S' : D'.Solution} (hS' : S'.IsFlatSolution G)
    (hpin : ∀ i (β : adjoinTuple D.field (Fin.append z S'.u) →+*
        PowerSeries (adjoinTuple D.field (Fin.append z S'.u))),
      (∀ f ∈ D.field, ∀ e, seriesCoeff (adjoinTuple D.field (Fin.append z S'.u)) β e f =
        seriesCoeff D.field (D.α (M.pin i)) e f) →
      (∀ b, β (ofAmbient _ (Fin.append z S'.u b)) =
        PowerSeries.C (ofAmbient _ (Fin.append z S'.u b))) →
      (∀ f ∈ S'.C.ring, ∀ e,
        z i ^ e * seriesCoeff (adjoinTuple D.field (Fin.append z S'.u)) β e f ∈ S'.C.ring) ∧
        ∀ j e, z i ^ e * seriesCoeff (adjoinTuple D.field (Fin.append z S'.u)) β e (S'.C.z j) /
          S'.C.z j ∈ S'.C.ring) :
    ∃ S : D.Solution, S.IsMarkedFlatSolution G M ∧ ∀ l ∈ M.Λ, S.c (S.ℓ l) = M.ρ l := by
  obtain ⟨Sf, hSf⟩ := IsPinShape.exists_isTightFlatSolution hD.floorCap hE.floorCap hS'
    fun i β h1 h2 => ⟨(hpin i β h1 h2).1, (hpin i β h1 h2).2,
      fun h => ((floorCap_cap_of_mem (M.pin_mem i)).le.not_lt h).elim⟩
  refine ⟨⟨Sf.d, Sf.u, Sf.c, Sf.ℓ, Sf.C, Sf.g', Sf.θ, Sf.α'⟩,
    ⟨{ hSf.flat with cap := fun l => (hSf.flat.cap l).trans (floorCap_cap_le hD l) },
      fun l hl => (hSf.radius_eq l hl).ge⟩, fun l hl => hSf.radius_eq l hl⟩

end Datum

end Charts

end Singularity
