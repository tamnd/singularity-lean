/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Order.Prod.Lex.Basic
import Singularity.Flows.Proof.Frame.Wound

/-!
# Levels of unipotent matrices and carried spans

This file starts the canonical subgroup C1 of item F41 (S9) of the plan for the proof of Statement F (issue #1434). The canonical subgroup is a one-parameter subgroup of the stabilizer of a set `J` of polynomials that is not wound, chosen so that every lower triangular change of coordinates carrying the span of `J` normalises it. This file gives the matrix calculus that the construction uses.

A matrix `N` lies in the band of width `r` when `N a l = 0` for `a < l + r`, so it vanishes on and above the diagonal and on the first `r - 1` subdiagonals. Bands multiply by adding widths (`Singularity.Wound.IsBand.mul`), and lower triangular factors on either side keep the width. A matrix has level `r` when `g - 1` lies in the band of width `r`. For `r ≥ 1` this is a subgroup of the lower unitriangular group, normalised by lower triangular matrices, and on the subdiagonals `r, ..., 2r - 1` the product and the inverse are additive: `(g h - 1) a l = (g - 1) a l + (h - 1) a l` and `(g⁻¹ - 1) a l = -(g - 1) a l`.

Positions `(a, l)` are ordered by the key `(a + m - l, a)`, lexicographically, so by the distance `a - l` from the diagonal and then by the row. If `b ≤ a` and `l ≤ c` then `(b, c)` comes before `(a, l)` or equals it. So for lower triangular `A` and `B`, and `N` vanishing at all positions before `(a, l)`, the entry `(A N B) a l` is `A a a * N a l * B l l` (`Singularity.Wound.lowerTriangular_mul_mul_apply`). This is where the scale `A l₀ l₀ / A a₀ a₀` of the canonical subgroup comes from.

Finally `Singularity.Wound.Carries T₁ T₂ J A` says that the linear substitution of `A` maps the span of the image of `J` under `T₂` into the span of its image under `T₁`. Stabilizing is carrying with `T₁ = T₂`, carrying composes, and it is enough to check it on `J`.

## Main definitions

* `Singularity.Wound.IsBand r N`: `N a l = 0` whenever `a < l + r`.
* `Singularity.Wound.HasLevel r g`: `g - 1` lies in the band of width `r`.
* `Singularity.Wound.levelKey a l`: the key `(a + m - l, a)` of a position, ordered lexicographically.
* `Singularity.Wound.Carries T₁ T₂ J A`: the substitution of `A` carries the span of the image of `J` under `T₂` into that under `T₁`.

## Main results

* `Singularity.Wound.HasLevel.mul`, `Singularity.Wound.HasLevel.inv` and `Singularity.Wound.HasLevel.conj`: the matrices of level `r ≥ 1` form a group normalised by lower triangular matrices.
* `Singularity.Wound.HasLevel.mul_sub_one_apply` and `Singularity.Wound.HasLevel.inv_sub_one_apply`: additivity on the subdiagonals `r, ..., 2r - 1`.
* `Singularity.Wound.lowerTriangular_mul_mul_apply`: the first entry of `A N B` in the key order.
* `Singularity.Wound.carries_iff` and `Singularity.Wound.Carries.mul`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

namespace Singularity

namespace Wound

variable {m : ℕ}

section Band

variable {R : Type*} [CommRing R]

/-- The matrix `N` lies in the band of width `r`: `N a l = 0` whenever `a < l + r`. -/
def IsBand (r : ℕ) (N : Matrix (Fin m) (Fin m) R) : Prop :=
  ∀ a l : Fin m, (a : ℕ) < l + r → N a l = 0

theorem isBand_zero (r : ℕ) : IsBand r (0 : Matrix (Fin m) (Fin m) R) := fun _ _ _ => rfl

theorem IsBand.mono {r s : ℕ} {N : Matrix (Fin m) (Fin m) R} (hN : IsBand r N) (h : s ≤ r) :
    IsBand s N := fun a l hal => hN a l (by omega)

theorem IsBand.add {r : ℕ} {N M : Matrix (Fin m) (Fin m) R} (hN : IsBand r N) (hM : IsBand r M) :
    IsBand r (N + M) := fun a l hal => by
  rw [Matrix.add_apply, hN a l hal, hM a l hal, add_zero]

theorem IsBand.neg {r : ℕ} {N : Matrix (Fin m) (Fin m) R} (hN : IsBand r N) : IsBand r (-N) :=
  fun a l hal => by rw [Matrix.neg_apply, hN a l hal, neg_zero]

theorem IsBand.sub {r : ℕ} {N M : Matrix (Fin m) (Fin m) R} (hN : IsBand r N) (hM : IsBand r M) :
    IsBand r (N - M) := by
  rw [sub_eq_add_neg]
  exact hN.add hM.neg

theorem IsBand.smul {r : ℕ} {N : Matrix (Fin m) (Fin m) R} (hN : IsBand r N) (c : R) :
    IsBand r (c • N) := fun a l hal => by rw [Matrix.smul_apply, hN a l hal, smul_zero]

theorem IsBand.map {S : Type*} [CommRing S] (f : R →+* S) {r : ℕ}
    {N : Matrix (Fin m) (Fin m) R} (hN : IsBand r N) : IsBand r (N.map f) := fun a l hal => by
  rw [Matrix.map_apply, hN a l hal, map_zero]

/-- Bands multiply by adding widths. -/
theorem IsBand.mul {r s : ℕ} {N M : Matrix (Fin m) (Fin m) R} (hN : IsBand r N)
    (hM : IsBand s M) : IsBand (r + s) (N * M) := fun a l hal => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hab : (a : ℕ) < b + r
  · rw [hN a b hab, zero_mul]
  · rw [hM b l (by omega), mul_zero]

/-- A lower triangular factor on the left keeps the band. -/
theorem IsBand.lowerTriangular_mul {r : ℕ} {A N : Matrix (Fin m) (Fin m) R}
    (hA : A.IsLowerTriangular) (hN : IsBand r N) : IsBand r (A * N) := fun a l hal => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rcases lt_or_ge a b with hab | hab
  · rw [hA (OrderDual.toDual_lt_toDual.mpr hab), zero_mul]
  · rw [hN b l (lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hab) hal), mul_zero]

/-- A lower triangular factor on the right keeps the band. -/
theorem IsBand.mul_lowerTriangular {r : ℕ} {N A : Matrix (Fin m) (Fin m) R}
    (hN : IsBand r N) (hA : A.IsLowerTriangular) : IsBand r (N * A) := fun a l hal => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  rcases lt_or_ge c l with hcl | hcl
  · rw [hA (OrderDual.toDual_lt_toDual.mpr hcl), mul_zero]
  · rw [hN a c (by have := Fin.le_iff_val_le_val.mp hcl; omega), zero_mul]

end Band

section Level

variable {R : Type*} [CommRing R]

/-- The matrix `g` has level `r`: `g - 1` lies in the band of width `r`. -/
def HasLevel (r : ℕ) (g : Matrix (Fin m) (Fin m) R) : Prop :=
  IsBand r (g - 1)

theorem hasLevel_one (r : ℕ) : HasLevel r (1 : Matrix (Fin m) (Fin m) R) := by
  rw [HasLevel, sub_self]
  exact isBand_zero r

theorem HasLevel.mono {r s : ℕ} {g : Matrix (Fin m) (Fin m) R} (hg : HasLevel r g) (h : s ≤ r) :
    HasLevel s g :=
  IsBand.mono hg h

theorem HasLevel.map {S : Type*} [CommRing S] (f : R →+* S) {r : ℕ}
    {g : Matrix (Fin m) (Fin m) R} (hg : HasLevel r g) : HasLevel r (g.map f) := by
  intro a l hal
  have := hg a l hal
  rw [Matrix.sub_apply, sub_eq_zero] at this
  rw [Matrix.sub_apply, sub_eq_zero, Matrix.map_apply, this, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- The matrices of level `1` are the lower unitriangular matrices. -/
theorem hasLevel_one_iff {g : Matrix (Fin m) (Fin m) R} :
    HasLevel 1 g ↔ IsLowerUnitriangular g := by
  refine ⟨fun hg => ⟨fun a l hal => ?_, fun a => ?_⟩, fun hg a l hal => ?_⟩
  · have hal : a < l := OrderDual.toDual_lt_toDual.mp hal
    have := hg a l (by have := Fin.lt_def.mp hal; omega)
    rwa [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_lt hal), sub_zero] at this
  · have := hg a a (by omega)
    rwa [Matrix.sub_apply, Matrix.one_apply_eq, sub_eq_zero] at this
  · rw [Matrix.sub_apply]
    rcases lt_or_eq_of_le (Fin.le_iff_val_le_val.mpr (Nat.lt_add_one_iff.mp hal)) with h | rfl
    · rw [hg.apply_eq_zero h, Matrix.one_apply_ne (ne_of_lt h), sub_zero]
    · rw [hg.2, Matrix.one_apply_eq, sub_self]

theorem HasLevel.isLowerUnitriangular {r : ℕ} (hr : 1 ≤ r) {g : Matrix (Fin m) (Fin m) R}
    (hg : HasLevel r g) : IsLowerUnitriangular g :=
  hasLevel_one_iff.mp (hg.mono hr)

theorem mul_sub_one_eq (g h : Matrix (Fin m) (Fin m) R) :
    g * h - 1 = (g - 1) + (h - 1) + (g - 1) * (h - 1) := by
  simp only [mul_sub, sub_mul, mul_one, one_mul]
  abel

/-- On the subdiagonals `r, ..., 2r - 1` the product of matrices of level `r` is additive. -/
theorem HasLevel.mul_sub_one_apply {r : ℕ} {g h : Matrix (Fin m) (Fin m) R} (hg : HasLevel r g)
    (hh : HasLevel r h) {a l : Fin m} (hal : (a : ℕ) < l + (r + r)) :
    (g * h - 1) a l = (g - 1) a l + (h - 1) a l := by
  rw [mul_sub_one_eq, Matrix.add_apply, IsBand.mul hg hh a l hal, add_zero, Matrix.add_apply]

theorem HasLevel.mul {r : ℕ} {g h : Matrix (Fin m) (Fin m) R} (hg : HasLevel r g)
    (hh : HasLevel r h) : HasLevel r (g * h) := by
  rw [HasLevel, mul_sub_one_eq]
  exact IsBand.add (IsBand.add hg hh) ((IsBand.mul hg hh).mono (Nat.le_add_right r r))

theorem inv_sub_one_eq {g : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g) :
    g⁻¹ - 1 = -(g - 1) - (g⁻¹ - 1) * (g - 1) := by
  have h := hg.inv_mul
  have : (g⁻¹ - 1) * (g - 1) = 1 - g⁻¹ - (g - 1) := by
    simp only [sub_mul, mul_sub, h, one_mul, mul_one]
    abel
  rw [this]
  abel

/-- The inverse of a matrix of level `r ≥ 1` has level `r`. -/
theorem HasLevel.inv {r : ℕ} (hr : 1 ≤ r) {g : Matrix (Fin m) (Fin m) R} (hg : HasLevel r g) :
    HasLevel r g⁻¹ := by
  have hu := hg.isLowerUnitriangular hr
  have h1 : HasLevel 1 g⁻¹ := hasLevel_one_iff.mpr hu.inv
  rw [HasLevel, inv_sub_one_eq hu]
  exact IsBand.sub (IsBand.neg hg) ((IsBand.mul h1 hg).mono (by omega))

/-- On the subdiagonals `r, ..., 2r - 1` the inverse of a matrix of level `r` is the negative. -/
theorem HasLevel.inv_sub_one_apply {r : ℕ} (hr : 1 ≤ r) {g : Matrix (Fin m) (Fin m) R}
    (hg : HasLevel r g) {a l : Fin m} (hal : (a : ℕ) < l + (r + r)) :
    (g⁻¹ - 1) a l = -(g - 1) a l := by
  rw [inv_sub_one_eq (hg.isLowerUnitriangular hr), Matrix.sub_apply,
    IsBand.mul (hg.inv hr) hg a l hal, sub_zero, Matrix.neg_apply]

/-- Conjugation by a lower triangular matrix keeps the level: if `B * A = 1` then `B g A` has the
level of `g`. -/
theorem HasLevel.conj {r : ℕ} {g A B : Matrix (Fin m) (Fin m) R} (hg : HasLevel r g)
    (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular) (hBA : B * A = 1) :
    HasLevel r (B * g * A) := by
  have : B * g * A - 1 = B * (g - 1) * A := by
    rw [mul_sub, sub_mul, mul_one, hBA]
  rw [HasLevel, this]
  exact IsBand.mul_lowerTriangular (IsBand.lowerTriangular_mul hB hg) hA

end Level

section Key

variable {R : Type*} [CommRing R]

/-- The key `(a + m - l, a)` of the position `(a, l)`, ordered lexicographically: first by the
distance `a - l` from the diagonal, then by the row. -/
def levelKey (a l : Fin m) : ℕ ×ₗ ℕ :=
  toLex ((a : ℕ) + m - l, (a : ℕ))

/-- Moving up a column or right along a row moves a position earlier in the key order. -/
theorem levelKey_lt {a l b c : Fin m} (hb : b ≤ a) (hc : l ≤ c) (hne : b ≠ a ∨ c ≠ l) :
    levelKey b c < levelKey a l := by
  rw [levelKey, levelKey, Prod.Lex.toLex_lt_toLex]
  dsimp only
  have hb' := Fin.le_iff_val_le_val.mp hb
  have hc' := Fin.le_iff_val_le_val.mp hc
  have hne' : (b : ℕ) ≠ a ∨ (c : ℕ) ≠ l := by
    rcases hne with h | h
    · exact Or.inl (Fin.val_ne_iff.mpr h)
    · exact Or.inr (Fin.val_ne_iff.mpr h)
  have := l.isLt
  have := c.isLt
  omega

/-- For lower triangular `A` and `B`, and `N` vanishing at every position before `(a, l)` in the
key order, `(A N B) a l = A a a * N a l * B l l`. -/
theorem lowerTriangular_mul_mul_apply {A N B : Matrix (Fin m) (Fin m) R}
    (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular) {a l : Fin m}
    (hN : ∀ b c, levelKey b c < levelKey a l → N b c = 0) :
    (A * N * B) a l = A a a * N a l * B l l := by
  have hAN : ∀ c, l ≤ c → (A * N) a c = A a a * N a c := by
    intro c hc
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · intro b _ hba
      rcases lt_or_gt_of_ne hba with h | h
      · rw [hN b c (levelKey_lt h.le hc (Or.inl hba)), mul_zero]
      · rw [hA (OrderDual.toDual_lt_toDual.mpr h), zero_mul]
    · simp
  rw [Matrix.mul_apply, Finset.sum_eq_single l]
  · rw [hAN l le_rfl]
  · intro c _ hcl
    rcases lt_or_gt_of_ne hcl with h | h
    · rw [hB (OrderDual.toDual_lt_toDual.mpr h), mul_zero]
    · rw [hAN c h.le, hN a c (levelKey_lt le_rfl h.le (Or.inr hcl)), mul_zero, zero_mul]
  · simp

/-- For lower triangular `A` and `B`, if `N` vanishes at every position before the key `k` then so
does `A N B`. -/
theorem lowerTriangular_mul_mul_apply_eq_zero {A N B : Matrix (Fin m) (Fin m) R}
    (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular) {k : ℕ ×ₗ ℕ}
    (hN : ∀ b c, levelKey b c < k → N b c = 0) {a l : Fin m} (hal : levelKey a l < k) :
    (A * N * B) a l = 0 := by
  rw [lowerTriangular_mul_mul_apply hA hB fun b c h => hN b c (h.trans hal), hN a l hal,
    mul_zero, zero_mul]

end Key

section Carries

variable {κ R : Type*} [CommRing κ] [CommRing R]

/-- The linear substitution of `A` carries the span of the image of `J` under `T₂` into the span of
its image under `T₁`. -/
def Carries (T₁ T₂ : κ →+* R) (J : Set (MvPolynomial (Fin m) κ))
    (A : Matrix (Fin m) (Fin m) R) : Prop :=
  ∀ G ∈ spanMap T₂ J, linearSubst A G ∈ spanMap T₁ J

theorem stabilizes_iff_carries {φ : κ →+* R} {J : Set (MvPolynomial (Fin m) κ)}
    {g : Matrix (Fin m) (Fin m) R} : Stabilizes φ J g ↔ Carries φ φ J g :=
  Iff.rfl

/-- It is enough to check carrying on the images of the members of `J`. -/
theorem carries_iff {T₁ T₂ : κ →+* R} {J : Set (MvPolynomial (Fin m) κ)}
    {A : Matrix (Fin m) (Fin m) R} :
    Carries T₁ T₂ J A ↔ ∀ F ∈ J, linearSubst A (MvPolynomial.map T₂ F) ∈ spanMap T₁ J := by
  refine ⟨fun h F hF => h _ (Submodule.subset_span ⟨F, hF, rfl⟩), fun h G hG => ?_⟩
  have : spanMap T₂ J ≤ (spanMap T₁ J).comap (linearSubst A).toLinearMap := by
    rw [spanMap, Submodule.span_le]
    rintro _ ⟨F, hF, rfl⟩
    exact h F hF
  exact this hG

theorem carries_one (T : κ →+* R) (J : Set (MvPolynomial (Fin m) κ)) : Carries T T J 1 :=
  stabilizes_one T J

/-- Carrying composes: `B` carries from `T₃` to `T₂` and then `A` from `T₂` to `T₁`. -/
theorem Carries.mul {T₁ T₂ T₃ : κ →+* R} {J : Set (MvPolynomial (Fin m) κ)}
    {A B : Matrix (Fin m) (Fin m) R} (hA : Carries T₁ T₂ J A) (hB : Carries T₂ T₃ J B) :
    Carries T₁ T₃ J (B * A) := fun G hG => by
  rw [linearSubst_mul_apply]
  exact hA _ (hB G hG)

/-- Conjugating a stabilizing matrix by carrying matrices gives a stabilizing matrix. -/
theorem Stabilizes.conj {T₁ T₂ : κ →+* R} {J : Set (MvPolynomial (Fin m) κ)}
    {g A B : Matrix (Fin m) (Fin m) R} (hg : Stabilizes T₂ J g) (hA : Carries T₁ T₂ J A)
    (hB : Carries T₂ T₁ J B) : Stabilizes T₁ J (B * g * A) :=
  Carries.mul hA (Carries.mul hg hB)

end Carries

end Wound

end Singularity
