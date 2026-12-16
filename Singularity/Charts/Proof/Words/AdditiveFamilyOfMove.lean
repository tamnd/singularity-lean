/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.Words.TranslateAlong

/-!
# An additive family from an additive move

Block B3.2a of route R1 for Statement C, issue #1435. If the move `(i₀, true)` keeps the graded
data and adds along `j₀`, then its translates do not depend on the tuples used, `(i₀, true)` at
a legal tuple `c` is the translate by `c j₀`, and the translates form an additive family once
the move is not the identity everywhere (over a parameter field of infinite rank).

## Main definitions

* `Words.MoveSystem.additiveFamilyOfMove`: the additive family of the translates.

## Main results

* `Words.MoveSystem.mv_mv_false_eq_translateAlong`: the translate does not depend on its tuples.
* `Words.MoveSystem.mv_eq_translateAlong`: `(i₀, true)` at `c` is the translate by `c j₀`.
* `Words.MoveSystem.nonempty_additiveFamily_of_isAdditiveMove`

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set

namespace Singularity.Words

open Dimension

namespace MoveSystem

variable {F κ 𝒜 Y Ξ I : Type*} [Field F] [Field κ] [Algebra F κ] [Group 𝒜] [MulAction 𝒜 Y]
  [MulAction 𝒜 Ξ] {N n : ℕ} {S : MoveSystem F κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N}

local notation "𝔸" => AlgebraicIndependent.matroid F κ

/-- **The translate does not depend on its tuples.** -/
theorem mv_mv_false_eq_translateAlong (hinf : ¬ (𝔸).IsRkFinite univ)
    (hi : S.MovePreservesIndex i₀) (hA : S.IsAdditiveMove i₀ j₀) {y : Y} {u x : Fin N → κ}
    {s : κ} (hu : S.IsLegal y u) (hx : S.IsLegal y x) (e : x j₀ = s + u j₀) :
    S.mv (i₀, true) x (S.mv (i₀, false) u y) = S.translateAlong hinf i₀ j₀ s y := by
  obtain ⟨g, hg, hT⟩ := translateAlong_spec (S := S) (i₀ := i₀) (j₀ := j₀) hinf s y
  rw [hT]
  have hg' : S.IsLegal y g := S.isLegal_iff_isGenericTupleOver.2 (hg.mono subset_union_left)
  have hx₀ : S.IsLegal y (g + Pi.single j₀ s) :=
    isLegal_add_single (mem_closure_union_singleton _ s) hg
  have e₀ : (g + Pi.single j₀ s : Fin N → κ) j₀ = s + g j₀ := by
    simp only [Pi.add_apply, Pi.single_eq_same]
    exact add_comm _ _
  obtain ⟨G, hG⟩ := exists_isGenericTupleOver_of_not_isRkFinite hinf
    (S.isRkFinite_defField_union y (A := range u ∪ range x ∪ range g ∪
      range (g + Pi.single j₀ s) ∪ {s}) (toFinite _)) (Fin N)
  have h1 := mv_sub_mv_mv_false hi hA hu hx e (hG.mono (by
    intro t ht
    simp only [mem_union] at ht ⊢
    tauto))
  have h2 := mv_sub_mv_mv_false hi hA hg' hx₀ e₀ (hG.mono (by
    intro t ht
    simp only [mem_union] at ht ⊢
    tauto))
  have hs : s ∈ (𝔸).closure ((S.defField (S.grade y) : Set κ) ∪ (range u ∪ range x ∪ range g ∪
      range (g + Pi.single j₀ s) ∪ {s})) :=
    (𝔸).subset_closure _ (subset_univ _) (.inr (.inr rfl))
  have hl : S.IsLegal y (G - Pi.single j₀ s) := by
    rw [sub_eq_add_neg, ← Pi.single_neg]
    exact isLegal_add_single (neg_mem_closure hs) hG
  exact S.move_injective (i₀, true) (hl.of_grade_eq (grade_mv_mv_false hi hu hx))
    (hl.of_grade_eq (grade_mv_mv_false hi hg' hx₀)) (h1.trans h2.symm)

/-- **`(i₀, true)` at a legal tuple `c` is the translate by `c j₀`.** -/
theorem mv_eq_translateAlong (hinf : ¬ (𝔸).IsRkFinite univ) (hi : S.MovePreservesIndex i₀)
    (hA : S.IsAdditiveMove i₀ j₀) {y : Y} {c : Fin N → κ} (hc : S.IsLegal y c) :
    S.mv (i₀, true) c y = S.translateAlong hinf i₀ j₀ (c j₀) y := by
  obtain ⟨u, hu⟩ := exists_isGenericTupleOver_of_not_isRkFinite hinf
    (S.isRkFinite_defField_union y (finite_range c)) (Fin N)
  have hc' := S.isLegal_iff_isGenericTupleOver.1 hc
  have hu' : S.IsLegal y u := S.isLegal_iff_isGenericTupleOver.2 (hu.mono subset_union_left)
  have huc : S.IsLegal y (u + c) := S.isLegal_iff_isGenericTupleOver.2
    ((hu.add_of_range_subset_closure fun t ht =>
      (𝔸).subset_closure _ (subset_univ _) (.inr ht)).mono subset_union_left)
  set z := S.mv (i₀, false) u y
  have hz : S.grade z = S.grade y := grade_mv_false hi hu'
  have hy : S.mv (i₀, true) u z = y := S.move_not_move i₀ false hu'
  have hind : AlgebraicIndependent (S.defField (S.grade z)) (Sum.elim u c) := by
    rw [hz]
    exact (isGenericTupleOver_intermediateField_iff _).1
      (isGenericTupleOver_sumElim_iff.2 ⟨hu.mono subset_union_left, hc'.exchange hu⟩)
  calc S.mv (i₀, true) c y = S.mv (i₀, true) c (S.mv (i₀, true) u z) := by rw [hy]
    _ = S.mv (i₀, true) (u + c) z := hA z u c (u + c) hind (huc.of_grade_eq hz) rfl
    _ = S.translateAlong hinf i₀ j₀ (c j₀) y :=
      mv_mv_false_eq_translateAlong hinf hi hA hu' huc (add_comm _ _)

theorem grade_translateAlong (hinf : ¬ (𝔸).IsRkFinite univ) (hi : S.MovePreservesIndex i₀)
    (s : κ) (y : Y) : S.grade (S.translateAlong hinf i₀ j₀ s y) = S.grade y := by
  obtain ⟨g, hg, hT⟩ := translateAlong_spec (S := S) (i₀ := i₀) (j₀ := j₀) hinf s y
  rw [hT]
  exact grade_mv_mv_false hi (S.isLegal_iff_isGenericTupleOver.2 (hg.mono subset_union_left))
    (isLegal_add_single (mem_closure_union_singleton _ s) hg)

theorem translateAlong_zero (hinf : ¬ (𝔸).IsRkFinite univ) (y : Y) :
    S.translateAlong hinf i₀ j₀ 0 y = y := by
  obtain ⟨g, hg, hT⟩ := translateAlong_spec (S := S) (i₀ := i₀) (j₀ := j₀) hinf 0 y
  rw [hT, Pi.single_zero, add_zero]
  exact S.move_not_move i₀ false (S.isLegal_iff_isGenericTupleOver.2 (hg.mono subset_union_left))

theorem translateAlong_add (hinf : ¬ (𝔸).IsRkFinite univ) (hi : S.MovePreservesIndex i₀)
    (hA : S.IsAdditiveMove i₀ j₀) (a b : κ) (y : Y) :
    S.translateAlong hinf i₀ j₀ (a + b) y =
      S.translateAlong hinf i₀ j₀ a (S.translateAlong hinf i₀ j₀ b y) := by
  obtain ⟨u, hu⟩ := exists_isGenericTupleOver_of_not_isRkFinite hinf
    (S.isRkFinite_defField_union y (toFinite {a, b})) (Fin N)
  have mem : ∀ t ∈ ({a, b} : Set κ), t ∈ (𝔸).closure ((S.defField (S.grade y) : Set κ) ∪ {a, b}) :=
    fun t ht => (𝔸).subset_closure _ (subset_univ _) (.inr ht)
  have hu' : S.IsLegal y u := S.isLegal_iff_isGenericTupleOver.2 (hu.mono subset_union_left)
  have hb : S.IsLegal y (u + Pi.single j₀ b) := isLegal_add_single (mem b (.inr rfl)) hu
  have hab : S.IsLegal y (u + Pi.single j₀ b + Pi.single j₀ a) :=
    S.isLegal_iff_isGenericTupleOver.2 (((hu.add_of_range_subset_closure
      (range_single_subset_closure j₀ (mem b (.inr rfl)))).add_of_range_subset_closure
      (range_single_subset_closure j₀ (mem a (.inl rfl)))).mono subset_union_left)
  set z := S.mv (i₀, false) u y
  set w := S.mv (i₀, true) (u + Pi.single j₀ b) z
  have hw : S.grade w = S.grade y := grade_mv_mv_false hi hu' hb
  have hwz : S.mv (i₀, false) (u + Pi.single j₀ b) w = z :=
    S.move_not_move i₀ true (hb.of_grade_eq (grade_mv_false hi hu'))
  have e1 : (u + Pi.single j₀ b : Fin N → κ) j₀ = b + u j₀ := by
    simp only [Pi.add_apply, Pi.single_eq_same]
    exact add_comm _ _
  have e2 : (u + Pi.single j₀ b + Pi.single j₀ a : Fin N → κ) j₀ =
      a + (u + Pi.single j₀ b : Fin N → κ) j₀ := by
    simp only [Pi.add_apply, Pi.single_eq_same]
    exact add_comm _ _
  have e3 : (u + Pi.single j₀ b + Pi.single j₀ a : Fin N → κ) j₀ = a + b + u j₀ := by
    simp only [Pi.add_apply, Pi.single_eq_same]
    ring
  calc S.translateAlong hinf i₀ j₀ (a + b) y
        = S.mv (i₀, true) (u + Pi.single j₀ b + Pi.single j₀ a) z :=
          (mv_mv_false_eq_translateAlong hinf hi hA hu' hab e3).symm
    _ = S.mv (i₀, true) (u + Pi.single j₀ b + Pi.single j₀ a)
          (S.mv (i₀, false) (u + Pi.single j₀ b) w) := by rw [hwz]
    _ = S.translateAlong hinf i₀ j₀ a w :=
        mv_mv_false_eq_translateAlong hinf hi hA (hb.of_grade_eq hw) (hab.of_grade_eq hw) e2
    _ = S.translateAlong hinf i₀ j₀ a (S.translateAlong hinf i₀ j₀ b y) := by
        rw [← mv_mv_false_eq_translateAlong hinf hi hA hu' hb e1]

theorem smul_translateAlong (hinf : ¬ (𝔸).IsRkFinite univ) (hi : S.MovePreservesIndex i₀)
    (hA : S.IsAdditiveMove i₀ j₀) (σ : 𝒜) (s : κ) (y : Y) :
    σ • S.translateAlong hinf i₀ j₀ s y = S.translateAlong hinf i₀ j₀ (S.res σ s) (σ • y) := by
  obtain ⟨g, hg, hT⟩ := translateAlong_spec (S := S) (i₀ := i₀) (j₀ := j₀) hinf s y
  have hg' : S.IsLegal y g := S.isLegal_iff_isGenericTupleOver.2 (hg.mono subset_union_left)
  have hx : S.IsLegal y (g + Pi.single j₀ s) :=
    isLegal_add_single (mem_closure_union_singleton _ s) hg
  rw [hT, S.mv_smul σ _ _ _ (hx.of_grade_eq (grade_mv_false hi hg')), S.mv_smul σ _ _ _ hg']
  refine mv_mv_false_eq_translateAlong hinf hi hA (hg'.smul σ) (hx.smul σ) ?_
  simp only [Pi.add_apply, Pi.single_eq_same, map_add]
  exact add_comm _ _

variable (S) in
/-- **The additive family of an additive move.** The translates along `j₀` of a move that keeps
the graded data, adds along `j₀` and moves some class. -/
noncomputable def additiveFamilyOfMove (hinf : ¬ (𝔸).IsRkFinite univ)
    (hi : S.MovePreservesIndex i₀) (hA : S.IsAdditiveMove i₀ j₀)
    (hne : ∃ y c, S.IsLegal y c ∧ S.mv (i₀, true) c y ≠ y) : S.AdditiveFamily i₀ j₀ where
  rho := S.translateAlong hinf i₀ j₀
  rho_mv _ _ hc := mv_eq_translateAlong hinf hi hA hc
  rho_grade := grade_translateAlong hinf hi
  rho_zero := translateAlong_zero hinf
  rho_add := translateAlong_add hinf hi hA
  rho_smul := smul_translateAlong hinf hi hA
  rho_ne := by
    obtain ⟨y, c, hc, h⟩ := hne
    exact ⟨c j₀, y, by rwa [← mv_eq_translateAlong hinf hi hA hc]⟩

theorem nonempty_additiveFamily_of_isAdditiveMove (hinf : ¬ (𝔸).IsRkFinite univ)
    (hi : S.MovePreservesIndex i₀) (hA : S.IsAdditiveMove i₀ j₀)
    (hne : ∃ y c, S.IsLegal y c ∧ S.mv (i₀, true) c y ≠ y) : Nonempty (S.AdditiveFamily i₀ j₀) :=
  ⟨S.additiveFamilyOfMove hinf hi hA hne⟩

end MoveSystem

end Singularity.Words
