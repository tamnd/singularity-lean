/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.Defs

/-!
# Wound transporters: monomial orders and unipotent towers

This file is part of item F32 of the plan for the proof of Statement F (issue #1434). It proves the first three parts of `Singularity.Wound.TowersAndMonicBases`: there are monomial orders increasing on the variables, the lower unitriangular matrices are the points of a unipotent tower, and the points of a tower whose first `r` coordinates vanish are the points of a shorter tower.

The order is the lexicographic order for the reversed order on the variables (`Singularity.Wound.revLex`).

The tower of all lower unitriangular `m × m` matrices has one coordinate for each position `(a, l)` with `l < a`, and the coordinates are listed by increasing distance `a - l` to the diagonal (`Singularity.Wound.belowDiagonal`). If the entries of two lower unitriangular matrices vanish at all positions before `(a, l)`, the entry of the product at `(a, l)` is the sum of the entries, since every other term of the matrix product passes through a position closer to the diagonal (`Singularity.Wound.mul_apply_rowOf`).

The subtower of a tower of length `r + e` substitutes `0` for the first `r` coordinates (`Singularity.Wound.UnipotentTower.subtower`). Its points over a ring are the points of the tower whose first `r` coordinates vanish.

## Main definitions

* `Singularity.Wound.revLex m`: a monomial order on `m` variables with `X l < X a` for `l < a`.
* `Singularity.Wound.fullTower κ m`: the tower of all lower unitriangular `m × m` matrices.
* `Singularity.Wound.UnipotentTower.subtower T`: the subtower of `T` where the first `r` coordinates vanish.

## Main results

* `Singularity.Wound.isIncreasingOnVariables_revLex`: the order `revLex m` is increasing on the variables.
* `Singularity.Wound.fullTower_points`: the points of `fullTower κ m` are the lower unitriangular matrices.
* `Singularity.Wound.UnipotentTower.subtower_points`: the points of the subtower are the points of the tower whose first `r` coordinates vanish.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

universe u

namespace Singularity

namespace Wound

section Order

/-- The lexicographic order for the reversed order on the variables. -/
noncomputable def revLex (m : ℕ) : MonomialOrder.{0, 0} (Fin m) :=
  MonomialOrder.lex (σ := (Fin m)ᵒᵈ)

/-- In `revLex m` the variables increase: `X l < X a` for `l < a`. -/
theorem isIncreasingOnVariables_revLex (m : ℕ) : IsIncreasingOnVariables (revLex m) :=
  fun l a h => (Finsupp.Lex.single_lt_iff (α := (Fin m)ᵒᵈ) (a := OrderDual.toDual a)
    (b := OrderDual.toDual l)).2 (OrderDual.toDual_lt_toDual.2 h)

end Order

section Positions

variable (m : ℕ)

/-- The positions strictly below the diagonal of an `m × m` matrix, as pairs `(d, l)` of the
distance `d` to the diagonal and the column `l`, in the lexicographic order. -/
def belowDiagonal : Finset (ℕ ×ₗ ℕ) :=
  ((Finset.range m ×ˢ Finset.range m).filter fun q => 0 < q.1 ∧ q.1 + q.2 < m).map
    toLex.toEmbedding

variable {m}

theorem mem_belowDiagonal {q : ℕ ×ₗ ℕ} :
    q ∈ belowDiagonal m ↔ 0 < (ofLex q).1 ∧ (ofLex q).1 + (ofLex q).2 < m := by
  simp only [belowDiagonal, Finset.mem_map_equiv, toLex_symm_eq, Finset.mem_filter,
    Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨⟨by omega, by omega⟩, h⟩

variable (m) in
/-- The enumeration of the positions below the diagonal, by increasing distance to the diagonal. -/
noncomputable def belowDiagonalIso : Fin (belowDiagonal m).card ≃o belowDiagonal m :=
  (belowDiagonal m).orderIsoOfFin rfl

/-- The distance to the diagonal and the column of the `i`-th position below the diagonal. -/
noncomputable def posKey (i : Fin (belowDiagonal m).card) : ℕ × ℕ :=
  ofLex (belowDiagonalIso m i).1

theorem posKey_spec (i : Fin (belowDiagonal m).card) :
    0 < (posKey i).1 ∧ (posKey i).1 + (posKey i).2 < m :=
  mem_belowDiagonal.1 (belowDiagonalIso m i).2

/-- The row of the `i`-th position below the diagonal. -/
noncomputable def rowOf (i : Fin (belowDiagonal m).card) : Fin m :=
  ⟨(posKey i).1 + (posKey i).2, (posKey_spec i).2⟩

/-- The column of the `i`-th position below the diagonal. -/
noncomputable def colOf (i : Fin (belowDiagonal m).card) : Fin m :=
  ⟨(posKey i).2, by have := (posKey_spec i).2; omega⟩

theorem val_rowOf (i : Fin (belowDiagonal m).card) :
    (rowOf i).val = (posKey i).1 + (posKey i).2 := rfl

theorem val_colOf (i : Fin (belowDiagonal m).card) : (colOf i).val = (posKey i).2 := rfl

theorem colOf_lt_rowOf (i : Fin (belowDiagonal m).card) : colOf i < rowOf i := by
  rw [Fin.lt_def, val_rowOf, val_colOf]
  have := (posKey_spec i).1
  omega

/-- The index of the position `(a, l)` below the diagonal. -/
noncomputable def posOf (a l : Fin m) (h : l < a) : Fin (belowDiagonal m).card :=
  (belowDiagonalIso m).symm ⟨toLex (a.val - l.val, l.val), by
    rw [mem_belowDiagonal, ofLex_toLex]
    have h1 := Fin.lt_def.1 h
    have h2 := a.2
    dsimp only
    omega⟩

theorem posKey_posOf (a l : Fin m) (h : l < a) : posKey (posOf a l h) = (a.val - l.val, l.val) := by
  rw [posKey, posOf, OrderIso.apply_symm_apply]
  rfl

theorem rowOf_posOf (a l : Fin m) (h : l < a) : rowOf (posOf a l h) = a := by
  have := Fin.lt_def.1 h
  ext
  rw [val_rowOf, posKey_posOf]
  dsimp only
  omega

theorem colOf_posOf (a l : Fin m) (h : l < a) : colOf (posOf a l h) = l := by
  ext
  rw [val_colOf, posKey_posOf]

theorem posOf_rowOf (i : Fin (belowDiagonal m).card) :
    posOf (rowOf i) (colOf i) (colOf_lt_rowOf i) = i := by
  apply (belowDiagonalIso m).injective
  rw [posOf, OrderIso.apply_symm_apply]
  apply Subtype.ext
  change toLex ((rowOf i).val - (colOf i).val, (colOf i).val) = toLex (posKey i)
  rw [val_rowOf, val_colOf, Nat.add_sub_cancel]

/-- Positions closer to the diagonal come first. -/
theorem posOf_lt {a l : Fin m} (h : l < a) {i : Fin (belowDiagonal m).card}
    (hd : a.val - l.val < (posKey i).1) : posOf a l h < i := by
  rw [← (belowDiagonalIso m).lt_iff_lt, posOf, OrderIso.apply_symm_apply, ← Subtype.coe_lt_coe]
  change toLex (a.val - l.val, l.val) < toLex (posKey i)
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inl hd

end Positions

section Full

variable {m : ℕ}

/-- The generic lower unitriangular matrix, with the entries below the diagonal as variables. -/
noncomputable def fullS (κ : Type*) [CommRing κ] (m : ℕ) : Matrix (Fin m) (Fin m) (MvPolynomial (Fin (belowDiagonal m).card) κ) :=
  Matrix.of fun a l => if h : l < a then X (posOf a l h) else if a = l then 1 else 0

variable {κ : Type*} [CommRing κ]

theorem fullS_rowOf (i : Fin (belowDiagonal m).card) : fullS κ m (rowOf i) (colOf i) = X i := by
  rw [fullS, Matrix.of_apply, dite_eq_left (colOf_lt_rowOf i), posOf_rowOf]

theorem isLowerUnitriangular_fullS : IsLowerUnitriangular (fullS κ m) := by
  refine ⟨fun a l h => ?_, fun a => ?_⟩
  · have h' : a < l := OrderDual.toDual_lt_toDual.1 h
    rw [fullS, Matrix.of_apply, dite_eq_right (not_lt.2 h'.le), ite_eq_right_iff]
    exact fun h'' => absurd h'' h'.ne
  · rw [fullS, Matrix.of_apply, dite_eq_right (lt_irrefl a), ite_eq_left_iff]
    exact fun h => absurd rfl h

variable {R : Type*} [CommRing R] [Algebra κ R]

/-- A lower unitriangular matrix is the generic one at its entries below the diagonal. -/
theorem fullS_map_aeval {P : Matrix (Fin m) (Fin m) R} (hP : IsLowerUnitriangular P) :
    (fullS κ m).map (aeval fun i => P (rowOf i) (colOf i)) = P := by
  ext a l
  rw [Matrix.map_apply, fullS, Matrix.of_apply]
  split_ifs with h1 h2
  · simp only [aeval_X, rowOf_posOf, colOf_posOf]
  · subst h2
    rw [map_one, hP.2]
  · rw [map_zero, hP.apply_eq_zero (lt_of_le_of_ne (not_lt.1 h1) h2)]

theorem fullS_map_aeval_rowOf (x : Fin (belowDiagonal m).card → R)
    (i : Fin (belowDiagonal m).card) : (fullS κ m).map (aeval x) (rowOf i) (colOf i) = x i := by
  rw [Matrix.map_apply, fullS_rowOf, aeval_X]

end Full

/-- **The product along the filtration.** If two lower unitriangular matrices vanish at all
positions before the `i`-th position below the diagonal, the entry of their product at the `i`-th
position is the sum of their entries. -/
theorem mul_apply_rowOf {m : ℕ} {R : Type*} [CommRing R] {g h : Matrix (Fin m) (Fin m) R}
    (hg : IsLowerUnitriangular g) (hh : IsLowerUnitriangular h) (i : Fin (belowDiagonal m).card)
    (hi : ∀ j < i, g (rowOf j) (colOf j) = 0 ∧ h (rowOf j) (colOf j) = 0) :
    (g * h) (rowOf i) (colOf i) = g (rowOf i) (colOf i) + h (rowOf i) (colOf i) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add (colOf i) (rowOf i) (colOf_lt_rowOf i).ne]
  · rw [hh.2, mul_one, hg.2, one_mul]
  · rintro k ⟨hk1, hk2⟩
    rcases lt_or_gt_of_ne hk1 with hk | hk
    · rw [hh.apply_eq_zero hk, mul_zero]
    rcases lt_or_gt_of_ne hk2 with hk' | hk'
    · have hd : (rowOf i).val - k.val < (posKey i).1 := by
        have h1 := Fin.lt_def.1 hk
        have h2 := (posKey_spec i).1
        rw [val_rowOf]
        rw [val_colOf] at h1
        omega
      have h0 := (hi _ (posOf_lt hk' hd)).1
      rw [rowOf_posOf, colOf_posOf] at h0
      rw [h0, zero_mul]
    · rw [hg.apply_eq_zero hk', zero_mul]

section FullTower

variable (κ : Type u) [Field κ] (m : ℕ)

/-- **The full tower.** The lower unitriangular `m × m` matrices, with their entries below the
diagonal as coordinates, listed by increasing distance to the diagonal. -/
noncomputable def fullTower : UnipotentTower κ m (belowDiagonal m).card where
  S := fullS κ m
  ξ i := X (rowOf i, colOf i)
  isLowerUnitriangular := isLowerUnitriangular_fullS
  map_zero := by
    rw [show (0 : Fin (belowDiagonal m).card → κ) =
        fun i => (1 : Matrix (Fin m) (Fin m) κ) (rowOf i) (colOf i) from
      funext fun i => (Matrix.one_apply_ne (colOf_lt_rowOf i).ne').symm]
    exact fullS_map_aeval isLowerUnitriangular_one
  aeval_ξ i := by
    rw [aeval_X]
    exact fullS_rowOf i
  mul R _ _ x y := by
    have hx : IsLowerUnitriangular ((fullS κ m).map (aeval x)) := isLowerUnitriangular_fullS.map _
    have hy : IsLowerUnitriangular ((fullS κ m).map (aeval y)) := isLowerUnitriangular_fullS.map _
    refine ⟨fun i => ((fullS κ m).map (aeval x) * (fullS κ m).map (aeval y)) (rowOf i) (colOf i),
      (fullS_map_aeval (hx.mul hy)).symm, fun i hi => ⟨fun l hl => ?_, ?_⟩⟩
    · dsimp only
      rw [mul_apply_rowOf hx hy l fun j hj => by
          rw [fullS_map_aeval_rowOf, fullS_map_aeval_rowOf]; exact hi j (hj.trans hl),
        fullS_map_aeval_rowOf, fullS_map_aeval_rowOf, (hi l hl).1, (hi l hl).2, add_zero]
    · dsimp only
      rw [mul_apply_rowOf hx hy i fun j hj => by
          rw [fullS_map_aeval_rowOf, fullS_map_aeval_rowOf]; exact hi j hj,
        fullS_map_aeval_rowOf, fullS_map_aeval_rowOf]
  inv R _ _ x := by
    set g := (fullS κ m).map (aeval x) with hgdef
    have hg : IsLowerUnitriangular g := isLowerUnitriangular_fullS.map _
    have hcoord : ∀ j, g (rowOf j) (colOf j) = x j := fun j => by
      rw [hgdef]
      exact fullS_map_aeval_rowOf x j
    refine ⟨fun i => g⁻¹ (rowOf i) (colOf i), by rw [fullS_map_aeval hg.inv]; exact hg.mul_inv,
      fun i hi => ?_⟩
    suffices ∀ l, l < i → g⁻¹ (rowOf l) (colOf l) = 0 from this
    intro l
    induction l using WellFoundedLT.induction with
    | ind l ih =>
      intro hl
      have h := mul_apply_rowOf hg hg.inv l fun j hj =>
        ⟨by rw [hcoord]; exact hi j (hj.trans hl), ih j hj (hj.trans hl)⟩
      rwa [hg.mul_inv, Matrix.one_apply_ne (colOf_lt_rowOf l).ne', hcoord, hi l hl, zero_add,
        eq_comm] at h

/-- The points of the full tower are the lower unitriangular matrices. -/
theorem fullTower_points (R : Type u) [CommRing R] [Algebra κ R] :
    (fullTower κ m).points R = {g | IsLowerUnitriangular g} := by
  ext g
  exact ⟨fun hg => UnipotentTower.isLowerUnitriangular_of_mem_points hg,
    fun hg => ⟨_, fullS_map_aeval hg⟩⟩

end FullTower

namespace UnipotentTower

variable {κ : Type u} [Field κ] {m n r e : ℕ}

/-- In a product equal to `1` of two points whose coordinates vanish before `i`, the coordinates
at `i` are opposite. -/
theorem add_eq_zero_of_mul_eq_one (T : UnipotentTower κ m n) {R : Type u} [CommRing R]
    [Algebra κ R] {x y : Fin n → R} (hxy : T.S.map (aeval x) * T.S.map (aeval y) = 1) (i : Fin n)
    (hi : ∀ l < i, x l = 0 ∧ y l = 0) : x i + y i = 0 := by
  obtain ⟨z, hz, hzi⟩ := T.mul R x y
  have h1 : T.S.map (aeval (0 : Fin n → R)) = 1 := by
    ext a b
    have hab := congrFun (congrFun T.map_zero a) b
    simp only [Matrix.map_apply, aeval_zero, Algebra.algebraMap_self, RingHom.id_apply] at hab ⊢
    rw [hab, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [← (hzi i hi).2, ← aeval_entries_ξ (T := T) z i, ← hz, hxy, ← h1, aeval_entries_ξ]
  rfl

/-- Substituting `0` for the first `r` coordinates and then `x` for the others is substituting
`(0, x)`. -/
theorem map_aeval_append (S : Matrix (Fin m) (Fin m) (MvPolynomial (Fin (r + e)) κ)) {R : Type u}
    [CommRing R] [Algebra κ R] (x : Fin e → R) :
    (S.map (aeval (Fin.append (0 : Fin r → MvPolynomial (Fin e) κ) X))).map (aeval x) =
      S.map (aeval (Fin.append (0 : Fin r → R) x)) := by
  rw [Matrix.map_map]
  congr 1
  funext p
  have h : (fun i => aeval x (Fin.append (0 : Fin r → MvPolynomial (Fin e) κ) X i)) =
      Fin.append 0 x := by
    funext i
    induction i using Fin.addCases with
    | left l => simp
    | right l => simp
  rw [Function.comp_apply, comp_aeval_apply, h]

theorem lt_of_natAdd_lt_natAdd {i j : Fin e} (h : Fin.natAdd r i < Fin.natAdd r j) : i < j := by
  rw [Fin.lt_def] at h ⊢
  simp only [Fin.val_natAdd] at h
  omega

theorem natAdd_lt_natAdd {i j : Fin e} (h : i < j) : Fin.natAdd r i < Fin.natAdd r j := by
  rw [Fin.lt_def] at h ⊢
  simp only [Fin.val_natAdd]
  omega

theorem append_zero_apply_of_val_lt {R : Type*} [Zero R] (x : Fin e → R) {l : Fin (r + e)}
    (hl : l.val < r) : Fin.append (0 : Fin r → R) x l = 0 := by
  rw [show l = Fin.castAdd e ⟨l.val, hl⟩ from Fin.ext rfl, Fin.append_left]
  rfl

theorem append_zero_apply_of_lt {R : Type*} [Zero R] (x : Fin e → R) {l i : Fin (r + e)}
    (hl : l < i) (hi : ∀ k : Fin e, Fin.natAdd r k < i → x k = 0) :
    Fin.append (0 : Fin r → R) x l = 0 := by
  induction l using Fin.addCases with
  | left l => simp
  | right l => rw [Fin.append_right]; exact hi l hl

/-- **The subtower.** The tower obtained by substituting `0` for the first `r` coordinates. -/
noncomputable def subtower (T : UnipotentTower κ m (r + e)) : UnipotentTower κ m e where
  S := T.S.map (aeval (Fin.append (0 : Fin r → MvPolynomial (Fin e) κ) X))
  ξ l := T.ξ (Fin.natAdd r l)
  isLowerUnitriangular := T.isLowerUnitriangular.map _
  map_zero := by
    rw [map_aeval_append, show Fin.append (0 : Fin r → κ) (0 : Fin e → κ) = 0 from
      funext fun i => Fin.addCases (fun l => by simp) (fun l => by simp) i]
    exact T.map_zero
  aeval_ξ l := by
    have h := congrArg (aeval (Fin.append (0 : Fin r → MvPolynomial (Fin e) κ) X))
      (T.aeval_ξ (Fin.natAdd r l))
    rw [aeval_X, comp_aeval_apply, Fin.append_right] at h
    exact h
  mul R _ _ x y := by
    obtain ⟨z, hz, hzi⟩ := T.mul R (Fin.append 0 x) (Fin.append 0 y)
    have hz0 : ∀ l : Fin r, z (Fin.castAdd e l) = 0 := by
      intro l
      have h := (hzi (Fin.castAdd e l) fun k hk =>
        ⟨append_zero_apply_of_val_lt x (lt_trans (Fin.lt_def.1 hk) l.isLt),
          append_zero_apply_of_val_lt y (lt_trans (Fin.lt_def.1 hk) l.isLt)⟩).2
      simpa using h
    have hz' : z = Fin.append 0 fun l => z (Fin.natAdd r l) := funext fun i =>
      Fin.addCases (fun l => by rw [Fin.append_left, hz0 l]; rfl)
        (fun l => by rw [Fin.append_right]) i
    refine ⟨fun l => z (Fin.natAdd r l), ?_, fun i hi => ?_⟩
    · rw [map_aeval_append, map_aeval_append, map_aeval_append, hz, ← hz']
    · have h := hzi (Fin.natAdd r i) fun k hk =>
        ⟨append_zero_apply_of_lt x hk fun k' hk' => (hi k' (lt_of_natAdd_lt_natAdd hk')).1,
          append_zero_apply_of_lt y hk fun k' hk' => (hi k' (lt_of_natAdd_lt_natAdd hk')).2⟩
      refine ⟨fun l hl => h.1 _ (natAdd_lt_natAdd hl), ?_⟩
      show z (Fin.natAdd r i) = x i + y i
      rw [h.2, Fin.append_right, Fin.append_right]
  inv R _ _ x := by
    obtain ⟨y, hy, hyi⟩ := T.inv R (Fin.append 0 x)
    have hy0 : ∀ l : Fin r, y (Fin.castAdd e l) = 0 := by
      intro l
      have hx0 : ∀ k < Fin.castAdd e l, Fin.append (0 : Fin r → R) x k = 0 := fun k hk =>
        append_zero_apply_of_val_lt x (lt_trans (Fin.lt_def.1 hk) l.isLt)
      have h := T.add_eq_zero_of_mul_eq_one hy (Fin.castAdd e l) fun k hk =>
        ⟨hx0 k hk, hyi _ hx0 k hk⟩
      simpa using h
    have hy' : y = Fin.append 0 fun l => y (Fin.natAdd r l) := funext fun i =>
      Fin.addCases (fun l => by rw [Fin.append_left, hy0 l]; rfl)
        (fun l => by rw [Fin.append_right]) i
    refine ⟨fun l => y (Fin.natAdd r l), ?_, fun i hi l hl => ?_⟩
    · rw [map_aeval_append, map_aeval_append, ← hy', hy]
    · exact hyi (Fin.natAdd r i) (fun k hk => append_zero_apply_of_lt x hk fun k' hk' =>
        hi k' (lt_of_natAdd_lt_natAdd hk')) _ (natAdd_lt_natAdd hl)

/-- The points of the subtower are the points of the tower whose first `r` coordinates vanish. -/
theorem subtower_points (T : UnipotentTower κ m (r + e)) (R : Type u) [CommRing R]
    [Algebra κ R] : T.subtower.points R =
      {g ∈ T.points R | ∀ l, aeval (entries g) (T.ξ (Fin.castAdd e l)) = 0} := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    change (T.S.map (aeval (Fin.append (0 : Fin r → MvPolynomial (Fin e) κ) X))).map (aeval x) ∈
      _
    rw [map_aeval_append]
    exact ⟨⟨_, rfl⟩, fun l => by rw [aeval_entries_ξ, Fin.append_left]; rfl⟩
  · rintro ⟨⟨z, rfl⟩, hz⟩
    have hz0 : ∀ l : Fin r, z (Fin.castAdd e l) = 0 := fun l => by
      rw [← aeval_entries_ξ (T := T) z]; exact hz l
    have hz' : z = Fin.append 0 fun l => z (Fin.natAdd r l) := funext fun i =>
      Fin.addCases (fun l => by rw [Fin.append_left, hz0 l]; rfl)
        (fun l => by rw [Fin.append_right]) i
    refine ⟨fun l => z (Fin.natAdd r l), ?_⟩
    change (T.S.map (aeval (Fin.append (0 : Fin r → MvPolynomial (Fin e) κ) X))).map
      (aeval fun l => z (Fin.natAdd r l)) = _
    rw [map_aeval_append, ← hz']

end UnipotentTower

end Wound

end Singularity
