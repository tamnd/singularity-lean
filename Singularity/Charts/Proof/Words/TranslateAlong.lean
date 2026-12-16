/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.Words.ConjugateProduct
import Singularity.Charts.Proof.Words.FiberAction

/-!
# Translates along an additive move

Block B3.2a of route R1 for Statement C, issue #1435. The move `(i₀, true)` adds along `j₀` when
moving at `c` and then at `c'` is moving once at any legal tuple with entry `c j₀ + c' j₀` at
`j₀`. Over a parameter field of infinite rank, the translate by `s` undoes the move at a tuple
generic over the defining field and `s`, then redoes it at that tuple plus `s e_{j₀}`.

## Main definitions

* `Words.MoveSystem.IsAdditiveMove`: `(i₀, true)` adds along `j₀` on jointly legal pairs.
* `Words.MoveSystem.translateAlong`: the translate by `s` along `j₀`.

## Main results

* `Words.MoveSystem.mv_sub_mv_mv_false`: undoing at `u`, redoing at `x` and moving at
  `G - s e_{j₀}` is moving at `G`, for `G` generic over everything in sight.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set

namespace Singularity.Words

open Dimension

section Translate

variable {F κ ι : Type*} [Field F] [Field κ] [Algebra F κ]

local notation "𝔸" => AlgebraicIndependent.matroid F κ

/-- Adding to a generic tuple a tuple in the closure of the base keeps it generic. -/
theorem IsGenericTupleOver.add_of_range_subset_closure [Finite ι] {B : Set κ} {a d : ι → κ}
    (h : IsGenericTupleOver F B a) (hd : range d ⊆ (𝔸).closure B) :
    IsGenericTupleOver F B (a + d) := by
  refine (h.of_range_subset_closure ?_ le_rfl).1
  set K := closureField F (B ∪ range (a + d))
  have hK : (K : Set κ) = (𝔸).closure (B ∪ range (a + d)) := coe_closureField _
  rintro _ ⟨j, rfl⟩
  have hj : (a + d) j ∈ K := by
    rw [← SetLike.mem_coe, hK]
    exact (𝔸).subset_closure _ (subset_univ _) (.inr ⟨j, rfl⟩)
  have hdj : d j ∈ K := by
    rw [← SetLike.mem_coe, hK]
    exact (𝔸).closure_subset_closure subset_union_left (hd ⟨j, rfl⟩)
  have := K.sub_mem hj hdj
  rw [← SetLike.mem_coe, hK] at this
  simpa using this

theorem neg_mem_closure {B : Set κ} {s : κ} (hs : s ∈ (𝔸).closure B) : -s ∈ (𝔸).closure B := by
  rw [← coe_closureField (κ₀ := F)] at hs ⊢
  exact neg_mem hs

/-- A tuple with one entry in the closure of `B` and zeros elsewhere lies in that closure. -/
theorem range_single_subset_closure [DecidableEq ι] (j : ι) {B : Set κ} {s : κ}
    (hs : s ∈ (𝔸).closure B) : range (Pi.single j s : ι → κ) ⊆ (𝔸).closure B := by
  rintro _ ⟨k, rfl⟩
  by_cases hk : k = j
  · subst hk
    simpa using hs
  · rw [Pi.single_eq_of_ne hk, ← coe_closureField (κ₀ := F)]
    exact zero_mem _

end Translate

namespace MoveSystem

variable {F κ 𝒜 Y Ξ I : Type*} [Field F] [Field κ] [Algebra F κ] [Group 𝒜] [MulAction 𝒜 Y]
  [MulAction 𝒜 Ξ] {N n : ℕ} {S : MoveSystem F κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N}

local notation "𝔸" => AlgebraicIndependent.matroid F κ

/-- A move that keeps the graded data keeps it when undone. -/
theorem grade_mv_false {i : I} (hi : S.MovePreservesIndex i) {y : Y} {c : Fin N → κ}
    (hc : S.IsLegal y c) : S.grade (S.mv (i, false) c y) = S.grade y := by
  have h := hi _ c (hc.move (i, false))
  have e : S.mv (i, true) c (S.mv (i, false) c y) = y := S.move_not_move i false hc
  rw [e] at h
  exact h.symm

theorem grade_mv_mv_false {i : I} (hi : S.MovePreservesIndex i) {y : Y} {u x : Fin N → κ}
    (hu : S.IsLegal y u) (hx : S.IsLegal y x) :
    S.grade (S.mv (i, true) x (S.mv (i, false) u y)) = S.grade y :=
  (hi _ x (hx.of_grade_eq (grade_mv_false hi hu))).trans (grade_mv_false hi hu)

variable (S) in
/-- The move `(i₀, true)` adds along `j₀`: on a jointly legal pair `(c, c')`, moving at `c` then
at `c'` is moving once at any legal tuple whose entry at `j₀` is `c j₀ + c' j₀`. -/
def IsAdditiveMove (i₀ : I) (j₀ : Fin N) : Prop :=
  ∀ y (c c' c'' : Fin N → κ), AlgebraicIndependent (S.defField (S.grade y)) (Sum.elim c c') →
    S.IsLegal y c'' → c'' j₀ = c j₀ + c' j₀ →
    S.mv (i₀, true) c' (S.mv (i₀, true) c y) = S.mv (i₀, true) c'' y

theorem isRkFinite_defField_union (y : Y) {A : Set κ} (hA : A.Finite) :
    (𝔸).IsRkFinite ((S.defField (S.grade y) : Set κ) ∪ A) :=
  (S.defField_fin _).union ((𝔸).isRkFinite_of_finite hA)

/-- Undo the move at `u`, redo it at `x`, then move at `G - s e_{j₀}`: this is moving at `G`,
for `G` generic over everything in sight. -/
theorem mv_sub_mv_mv_false (hi : S.MovePreservesIndex i₀) (hA : S.IsAdditiveMove i₀ j₀)
    {y : Y} {u x G : Fin N → κ} {s : κ} (hu : S.IsLegal y u) (hx : S.IsLegal y x)
    (e : x j₀ = s + u j₀)
    (hG : IsGenericTupleOver F ((S.defField (S.grade y) : Set κ) ∪ range u ∪ range x ∪ {s}) G) :
    S.mv (i₀, true) (G - Pi.single j₀ s) (S.mv (i₀, true) x (S.mv (i₀, false) u y)) =
      S.mv (i₀, true) G y := by
  set ξ := (S.defField (S.grade y) : Set κ)
  set z := S.mv (i₀, false) u y
  have hz : S.grade z = S.grade y := grade_mv_false hi hu
  have hy : S.mv (i₀, true) u z = y := S.move_not_move i₀ false hu
  have toZ : ∀ c, IsGenericTupleOver F ξ c → S.IsLegal z c := fun c h =>
    (S.isLegal_iff_isGenericTupleOver.2 h).of_grade_eq hz
  have toInd : ∀ a b : Fin N → κ, IsGenericTupleOver F ξ (Sum.elim a b) →
      AlgebraicIndependent (S.defField (S.grade z)) (Sum.elim a b) := fun a b h => by
    rw [hz]
    exact (isGenericTupleOver_intermediateField_iff _).1 h
  have hu' := S.isLegal_iff_isGenericTupleOver.1 hu
  have hx' := S.isLegal_iff_isGenericTupleOver.1 hx
  have hGu : IsGenericTupleOver F (ξ ∪ range u) G := hG.mono fun t ht => .inl (.inl ht)
  have hcl : range u ⊆ (𝔸).closure (ξ ∪ range u) := fun t ht =>
    (𝔸).subset_closure _ (subset_univ _) (.inr ht)
  have h1 : S.mv (i₀, true) G (S.mv (i₀, true) u z) = S.mv (i₀, true) (u + G) z := by
    refine hA z u G (u + G) (toInd _ _ (isGenericTupleOver_sumElim_iff.2 ⟨hu', hGu⟩))
      (toZ _ ?_) rfl
    rw [add_comm]
    exact (hGu.add_of_range_subset_closure hcl).mono subset_union_left
  have hs : -s ∈ (𝔸).closure (ξ ∪ range u ∪ range x ∪ {s}) :=
    neg_mem_closure ((𝔸).subset_closure _ (subset_univ _) (.inr rfl))
  have hG' : IsGenericTupleOver F (ξ ∪ range u ∪ range x ∪ {s}) (G - Pi.single j₀ s) := by
    rw [sub_eq_add_neg, ← Pi.single_neg]
    exact hG.add_of_range_subset_closure (range_single_subset_closure j₀ hs)
  have h2 : S.mv (i₀, true) (G - Pi.single j₀ s) (S.mv (i₀, true) x z) =
      S.mv (i₀, true) (u + G) z := by
    refine hA z x _ (u + G) (toInd _ _ (isGenericTupleOver_sumElim_iff.2 ⟨hx', ?_⟩))
      (toZ _ ?_) ?_
    · exact hG'.mono fun t ht => ht.elim (fun h => .inl (.inl (.inl h))) fun h => .inl (.inr h)
    · rw [add_comm]
      exact (hGu.add_of_range_subset_closure hcl).mono subset_union_left
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, e]
      ring
  rw [h2, ← h1, hy]

variable (S) in
/-- The translate by `s` along `j₀`: undo `(i₀, true)` at a tuple `g` generic over the defining
field and `s`, then redo it at `g + s e_{j₀}`. -/
noncomputable def translateAlong (hinf : ¬ (𝔸).IsRkFinite univ) (i₀ : I) (j₀ : Fin N) (s : κ)
    (y : Y) : Y :=
  let g := (exists_isGenericTupleOver_of_not_isRkFinite hinf
    (S.isRkFinite_defField_union y (finite_singleton s)) (Fin N)).choose
  S.mv (i₀, true) (g + Pi.single j₀ s) (S.mv (i₀, false) g y)

theorem translateAlong_spec (hinf : ¬ (𝔸).IsRkFinite univ) (s : κ) (y : Y) :
    ∃ g, IsGenericTupleOver F ((S.defField (S.grade y) : Set κ) ∪ {s}) g ∧
      S.translateAlong hinf i₀ j₀ s y =
        S.mv (i₀, true) (g + Pi.single j₀ s) (S.mv (i₀, false) g y) :=
  ⟨_, (exists_isGenericTupleOver_of_not_isRkFinite hinf
    (S.isRkFinite_defField_union y (finite_singleton s)) (Fin N)).choose_spec, rfl⟩

/-- A tuple generic over the defining field and a set `A`, plus `s e_{j₀}` for `s` in the closure,
is legal. -/
theorem isLegal_add_single {y : Y} {A : Set κ} {g : Fin N → κ} {s : κ}
    (hs : s ∈ (𝔸).closure ((S.defField (S.grade y) : Set κ) ∪ A))
    (hg : IsGenericTupleOver F ((S.defField (S.grade y) : Set κ) ∪ A) g) :
    S.IsLegal y (g + Pi.single j₀ s) :=
  S.isLegal_iff_isGenericTupleOver.2
    ((hg.add_of_range_subset_closure (range_single_subset_closure j₀ hs)).mono subset_union_left)

theorem mem_closure_union_singleton (B : Set κ) (s : κ) : s ∈ (𝔸).closure (B ∪ {s}) :=
  (𝔸).subset_closure _ (subset_univ _) (.inr rfl)

end MoveSystem

end Singularity.Words
