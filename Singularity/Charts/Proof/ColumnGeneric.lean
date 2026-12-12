/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ColumnLetter
import Singularity.Charts.Proof.ColumnRankBound

/-!
# Columns at generic points

Item P3 of Lemma AB (Statement C, issue #1435), on the non-tight block II. Two pieces that the
degree bound for the columns of the letters uses before the word argument.

The columns of the letters form a cocycle in the pull-back order `M (g h) = g • M h * M g` for the
conjugation action through the diagonal units `D_g = χ_g`. The word argument wants the order
`M (g h) = M g * g • M h`. Conjugating by `D` and passing to `Gᵐᵒᵖ` gives it:
`op g ↦ D_g⁻¹ M_g D_g` is a cocycle on `Gᵐᵒᵖ` for the conjugation action through `op g ↦ D_g⁻¹`.

The residues of the entries are algebraic over the residue field of the field `M` of a generic
point when the parameters of the letters are algebraic over `M`: an element of absolute value at
most `1` at distance `0` from `E(a)^alg`, with `E ≤ M` and `a` algebraic over `M`, has residue
algebraic over the residue field of `M` (finite fibres).

## Main results

* `ColumnLetter.IsRightCocycle.isCocycle_op`: the pull-back cocycle, conjugated by `D`, is a cocycle
  on `Gᵐᵒᵖ`.
* `ColumnLetter.isAlgebraic_residue_of_finiteFibre`: residues at generic points are algebraic over
  the residue field of `M`.
-/

open NNReal

universe u

namespace Singularity.Charts.ColumnLetter

open Monomialization BoundaryCocycle

section Op

variable {G T : Type*} [Group G] [Monoid T]

/-- The hom `op g ↦ D_g⁻¹` on `Gᵐᵒᵖ` attached to a hom `D : G →* Tˣ`. -/
def opHom (D : G →* Tˣ) : Gᵐᵒᵖ →* Tˣ where
  toFun x := (D x.unop)⁻¹
  map_one' := by simp
  map_mul' x y := by simp [MulOpposite.unop_mul, mul_inv_rev]

theorem opHom_apply (D : G →* Tˣ) (g : G) : opHom D (MulOpposite.op g) = (D g)⁻¹ :=
  rfl

/-- **CA3-1.** A cocycle in the pull-back order `M (g h) = g • M h * M g` for the conjugation
action through `D` gives, after conjugation by `D`, the cocycle `op g ↦ D_g⁻¹ M_g D_g` on `Gᵐᵒᵖ`
in the order `M (x y) = M x * x • M y`, for the conjugation action through `opHom D`. -/
theorem IsRightCocycle.isCocycle_op (D : G →* Tˣ) {M : G → Tˣ}
    (hM : letI := conjAction D; IsRightCocycle M) :
    letI := conjAction (opHom D)
    IsCocycle (fun x : Gᵐᵒᵖ => (D x.unop)⁻¹ * M x.unop * D x.unop) := by
  intro x y
  have h : (M (y.unop * x.unop) : T) =
      D y.unop * (M x.unop : T) * ↑(D y.unop)⁻¹ * M y.unop := hM y.unop x.unop
  show (↑((D (x * y).unop)⁻¹ * M (x * y).unop * D (x * y).unop) : T) =
    ↑((D x.unop)⁻¹ * M x.unop * D x.unop) *
      (↑(opHom D x) * ↑((D y.unop)⁻¹ * M y.unop * D y.unop) * ↑(opHom D x)⁻¹)
  have hx : opHom D x = (D x.unop)⁻¹ := rfl
  rw [hx, inv_inv]
  simp only [MulOpposite.unop_mul, map_mul, mul_inv_rev, Units.val_mul, h, mul_assoc,
    Units.inv_mul_cancel_left, Units.mul_inv_cancel_left]

end Op

section Fibre

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]


/-- The distance to a subfield can only drop when the subfield grows. -/
theorem distance_anti {F F' : IntermediateField k (HahnSeries ℝ κ)} (h : F ≤ F')
    (U : HahnSeries ℝ κ) :
    distance F' U ≤ distance F U :=
  le_distance_iff.2 fun _ hc => distance_le (h hc)

/-- If `E ≤ M` and the tuple `a` is algebraic over `M`, then `E(a)` lies in `M^alg`. -/
theorem adjoinTuple_le_algHull {E M : IntermediateField k (HahnSeries ℝ κ)} (hEM : E ≤ M)
    {σ : Type*}
    {a : σ → HahnSeries ℝ κ} (ha : ∀ t, IsAlgebraic M (a t)) : adjoinTuple E a ≤ algHull M :=
  IntermediateField.adjoin_le_iff.2 (Set.union_subset (fun _ hx => le_algHull M (hEM hx))
    (by rintro _ ⟨t, rfl⟩; exact mem_algHull.2 (ha t)))

/-- If `E ≤ M` and the tuple `a` is algebraic over `M`, then `E(a)^alg ≤ M^alg`. -/
theorem algHull_adjoinTuple_le {E M : IntermediateField k (HahnSeries ℝ κ)} (hEM : E ≤ M)
    {σ : Type*} {a : σ → HahnSeries ℝ κ} (ha : ∀ t, IsAlgebraic M (a t)) :
    algHull (adjoinTuple E a) ≤ algHull M :=
  (algHull_mono (adjoinTuple_le_algHull hEM ha)).trans (algHull_algHull M).le

/-- **CA3-2, finite fibres.** If the parameters `a` are algebraic over `M` and the base `E` lies in
`M`, an element of absolute value at most `1` at distance `0` from `E(a)^alg` has residue algebraic
over the residue field of `M`. -/
theorem isAlgebraic_residue_of_finiteFibre {E M : IntermediateField k (HahnSeries ℝ κ)}
    (hEM : E ≤ M) {σ : Type*} {a : σ → HahnSeries ℝ κ} (ha : ∀ t, IsAlgebraic M (a t))
    {s : HahnSeries ℝ κ} (hs1 : absVal s ≤ 1)
    (hs : distance (algHull (adjoinTuple E a)) s = 0) :
    IsAlgebraic (IntermediateField.adjoin k (residueSet M)) (residue s) :=
  isAlgebraic_residue_of_distance_algHull_eq_zero hs1 <| le_antisymm
    ((distance_anti (algHull_adjoinTuple_le hEM ha) s).trans hs.le) zero_le

end Fibre

end Singularity.Charts.ColumnLetter
