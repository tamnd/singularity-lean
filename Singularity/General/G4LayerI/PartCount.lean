/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G4LayerI.Parts

/-!
# The count of the cells and of the open parts

This file counts the cells `(r, s)` with `2 ≤ s` and the open parts of the kernel K3 (Volume 9, Lemma 14.11.2, parts 3 and 4 of the handbook). In dimension `m` the open parts are `N(r, m - r)` for `1 ≤ r ≤ m - 2` and `Z(r, m - r)` for `2 ≤ r ≤ m - 2` (`kernelThreeInDim_iff_parts` in `Singularity/General/G4LayerI/Parts.lean`). The part `Z(1, m - 1)` is not in the list, because it is empty over an algebraically closed field (`not_isPartZ_one`). So dimension `m` has `m - 2` cells and `2m - 5` open parts, and the dimensions `4 ≤ m ≤ n` have `(n - 2)(n - 1)/2 - 1` cells and `(n - 3)(n - 1)` open parts.

* Target: G4.3, G4.4.
* Handbook: Volume 10, Chapter 4; Volume 9, Lemma 14.11.2 and Example 14.11.11.
* Status: proved.
* Source: issue #1267, tracking issue #1235.

## Main definitions

* `OpenPart`: the name of an open part, `OpenPart.n r s` for `N(r, s)` and `OpenPart.z r s` for `Z(r, s)`.
* `cellsInDim m`: the cells `(r, m - r)` with `1 ≤ r ≤ m - 2`, that is the cells of dimension `m` with `1 ≤ r` and `2 ≤ s`.
* `openParts m`: the open parts of dimension `m`.
* `cellsUpTo n` and `openPartsUpTo n`: the same for the dimensions `4 ≤ m ≤ n`.
* `OpenPart.LocalUniformization p`: the open statement on a part, `LocalUniformizationPartN` or `LocalUniformizationPartZ`.

## Main results

* `kernelThreeInDim_iff_openParts`: `KernelThreeInDim p m` is the open statement on each part of `openParts m` (Lemma 14.11.2, part 3).
* `card_cellsInDim` and `card_openParts`: `m - 2` cells and `2m - 5` open parts in dimension `m` (Lemma 14.11.2, part 3).
* `card_cellsUpTo` and `card_openPartsUpTo`: `(n - 2)(n - 1)/2 - 1` cells for `3 ≤ n`, and `(n - 3)(n - 1)` open parts, in the dimensions `4 ≤ m ≤ n` (Lemma 14.11.2, part 4).
* The `decide` checks at the end of the file compute the two counts for each `n ≤ 8`.

## References

* Volume 9, Lemma 14.11.2 and Example 14.11.11 of the handbook.
-/

universe u

namespace Singularity.General

/-- **The name of an open part** (Volume 9, Definition 14.11.1, part 3 of the handbook): `n r s` is the part `N(r, s)` and `z r s` is the part `Z(r, s)`. -/
inductive OpenPart where
  /-- The part `N(r, s)`: the value group is not finitely generated. -/
  | n (r s : ℕ)
  /-- The part `Z(r, s)`: the value group is finitely generated and the valuation is not in the complete case. -/
  | z (r s : ℕ)
  deriving DecidableEq

namespace OpenPart

/-- The dimension `r + s` of the cell of a part. -/
def dim : OpenPart → ℕ
  | n r s => r + s
  | z r s => r + s

/-- The open statement on a part: `Singularity.General.LocalUniformizationPartN p r s` for `N(r, s)` and `Singularity.General.LocalUniformizationPartZ p r s` for `Z(r, s)`. -/
def LocalUniformization (p : ℕ) : OpenPart → Prop
  | n r s => LocalUniformizationPartN.{u} p r s
  | z r s => LocalUniformizationPartZ.{u} p r s

end OpenPart

/-- **The cells of dimension `m` with `1 ≤ r` and `2 ≤ s`**: the pairs `(r, m - r)` with `1 ≤ r ≤ m - 2`. -/
def cellsInDim (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (m - 2)).image fun r => (r, m - r)

/-- **The open parts of dimension `m`** (Volume 9, Lemma 14.11.2, part 3 of the handbook): `N(r, m - r)` for `1 ≤ r ≤ m - 2` and `Z(r, m - r)` for `2 ≤ r ≤ m - 2`. -/
def openParts (m : ℕ) : Finset OpenPart :=
  (Finset.Icc 1 (m - 2)).image (fun r => OpenPart.n r (m - r)) ∪
    (Finset.Icc 2 (m - 2)).image fun r => OpenPart.z r (m - r)

/-- The cells `(r, s)` with `1 ≤ r`, `2 ≤ s` and `4 ≤ r + s ≤ n`. -/
def cellsUpTo (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 4 n).biUnion cellsInDim

/-- The open parts of the dimensions `4 ≤ m ≤ n`. -/
def openPartsUpTo (n : ℕ) : Finset OpenPart :=
  (Finset.Icc 4 n).biUnion openParts

theorem mem_cellsInDim {m r s : ℕ} : (r, s) ∈ cellsInDim m ↔ r + s = m ∧ 1 ≤ r ∧ 2 ≤ s := by
  simp only [cellsInDim, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, rfl, rfl⟩
    omega
  · rintro ⟨hrs, hr, hs⟩
    exact ⟨r, ⟨hr, by omega⟩, rfl, by omega⟩

theorem n_mem_openParts {m r s : ℕ} : OpenPart.n r s ∈ openParts m ↔ r + s = m ∧ 1 ≤ r ∧ 2 ≤ s := by
  simp only [openParts, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, OpenPart.n.injEq,
    reduceCtorEq, and_false, exists_false, or_false]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, rfl, rfl⟩
    omega
  · rintro ⟨hrs, hr, hs⟩
    exact ⟨r, ⟨hr, by omega⟩, rfl, by omega⟩

theorem z_mem_openParts {m r s : ℕ} : OpenPart.z r s ∈ openParts m ↔ r + s = m ∧ 2 ≤ r ∧ 2 ≤ s := by
  simp only [openParts, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, OpenPart.z.injEq,
    reduceCtorEq, and_false, exists_false, false_or]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, rfl, rfl⟩
    omega
  · rintro ⟨hrs, hr, hs⟩
    exact ⟨r, ⟨hr, by omega⟩, rfl, by omega⟩

/-- A part of `openParts m` has dimension `m`. -/
theorem OpenPart.dim_of_mem_openParts {m : ℕ} {x : OpenPart} (hx : x ∈ openParts m) : x.dim = m := by
  cases x with
  | n r s => exact (n_mem_openParts.mp hx).1
  | z r s => exact (z_mem_openParts.mp hx).1

/-- **K3 as the open statements on the parts** (Volume 9, Lemma 14.11.2, part 3 of the handbook): `KernelThreeInDim p m` holds if and only if the open statement holds on each part of `openParts m`. -/
theorem kernelThreeInDim_iff_openParts {p m : ℕ} :
    KernelThreeInDim.{u} p m ↔ ∀ x ∈ openParts m, OpenPart.LocalUniformization.{u} p x := by
  rw [kernelThreeInDim_iff_parts]
  constructor
  · rintro ⟨hn, hz⟩ x hx
    cases x with
    | n r s =>
      obtain ⟨hrs, hr, hs⟩ := n_mem_openParts.mp hx
      exact hn r s hrs hr hs
    | z r s =>
      obtain ⟨hrs, hr, hs⟩ := z_mem_openParts.mp hx
      exact hz r s hrs hr hs
  · intro h
    exact ⟨fun r s hrs hr hs => h (OpenPart.n r s) (n_mem_openParts.mpr ⟨hrs, hr, hs⟩),
      fun r s hrs hr hs => h (OpenPart.z r s) (z_mem_openParts.mpr ⟨hrs, hr, hs⟩)⟩

/-- **The cells of dimension `m`** (Volume 9, Lemma 14.11.2, part 3 of the handbook): there are `m - 2` cells with `1 ≤ r` and `2 ≤ s`. -/
theorem card_cellsInDim (m : ℕ) : (cellsInDim m).card = m - 2 := by
  rw [cellsInDim, Finset.card_image_of_injective _ fun a b h => (Prod.mk.inj h).1, Nat.card_Icc]
  omega

/-- **The open parts of dimension `m`** (Volume 9, Lemma 14.11.2, part 3 of the handbook): there are `2m - 5` open parts. For `m ≤ 2` both sides are `0`. -/
theorem card_openParts (m : ℕ) : (openParts m).card = 2 * m - 5 := by
  have hd : Disjoint ((Finset.Icc 1 (m - 2)).image fun r => OpenPart.n r (m - r))
      ((Finset.Icc 2 (m - 2)).image fun r => OpenPart.z r (m - r)) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, -, h⟩ := Finset.mem_image.mp hy
    cases h
  rw [openParts, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ fun a b h => (OpenPart.n.inj h).1,
    Finset.card_image_of_injective _ fun a b h => (OpenPart.z.inj h).1, Nat.card_Icc, Nat.card_Icc]
  omega

/-- The open parts of distinct dimensions are distinct. -/
theorem pairwiseDisjoint_openParts (t : Finset ℕ) : (t : Set ℕ).PairwiseDisjoint openParts := by
  intro a _ b _ hab
  refine Finset.disjoint_left.mpr fun x hx hy => hab ?_
  rw [← OpenPart.dim_of_mem_openParts hx, OpenPart.dim_of_mem_openParts hy]

/-- The cells of distinct dimensions are distinct. -/
theorem pairwiseDisjoint_cellsInDim (t : Finset ℕ) : (t : Set ℕ).PairwiseDisjoint cellsInDim := by
  intro a _ b _ hab
  refine Finset.disjoint_left.mpr fun x hx hy => hab ?_
  rw [← (mem_cellsInDim.mp hx).1, (mem_cellsInDim.mp hy).1]

theorem two_mul_card_cellsUpTo (n : ℕ) (hn : 3 ≤ n) :
    2 * ((cellsUpTo n).card + 1) = (n - 2) * (n - 1) := by
  rw [cellsUpTo, Finset.card_biUnion (pairwiseDisjoint_cellsInDim _)]
  simp only [card_cellsInDim]
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have h1 : k + 3 + 1 - 2 = k + 2 := by omega
    have h2 : k + 3 - 2 = k + 1 := by omega
    have h3 : k + 3 - 1 = k + 2 := by omega
    have h4 : k + 3 + 1 - 1 = k + 3 := by omega
    rw [h2, h3] at ih
    rw [h1, h4]
    nlinarith [ih]

/-- **The cells of the dimensions `4 ≤ m ≤ n`** (Volume 9, Lemma 14.11.2, part 4 of the handbook): for `3 ≤ n` there are `(n - 2)(n - 1)/2 - 1` cells `(r, s)` with `1 ≤ r`, `2 ≤ s` and `4 ≤ r + s ≤ n`. -/
theorem card_cellsUpTo (n : ℕ) (hn : 3 ≤ n) : (cellsUpTo n).card = (n - 2) * (n - 1) / 2 - 1 := by
  have := two_mul_card_cellsUpTo n hn
  omega

/-- **The open parts of the dimensions `4 ≤ m ≤ n`** (Volume 9, Lemma 14.11.2, part 4 of the handbook): there are `(n - 3)(n - 1)` open parts. For `n ≤ 3` both sides are `0`. -/
theorem card_openPartsUpTo (n : ℕ) : (openPartsUpTo n).card = (n - 3) * (n - 1) := by
  rw [openPartsUpTo, Finset.card_biUnion (pairwiseDisjoint_openParts _)]
  simp only [card_openParts]
  rcases Nat.lt_or_ge n 3 with hn | hn
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Nat.sub_eq_zero_of_le hn.le, zero_mul]
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have h1 : 2 * (k + 3 + 1) - 5 = 2 * k + 3 := by omega
    have h2 : k + 3 + 1 - 3 = k + 1 := by omega
    have h3 : k + 3 + 1 - 1 = k + 3 := by omega
    have h4 : k + 3 - 3 = k := by omega
    have h5 : k + 3 - 1 = k + 2 := by omega
    rw [h1, h2, h3, h4, h5]
    ring

/-! ### The counts for `n ≤ 8`

These checks compute the finite sets with `decide`. They match the last two columns of the table of Volume 9, Example 14.11.11 of the handbook. -/

example : (openParts 4).card = 3 := by decide
example : (openParts 8).card = 11 := by decide
example : ∀ m ≤ 8, (openParts m).card = 2 * m - 5 := by decide
example : (cellsUpTo 8).card = 20 := by decide
example : ∀ n ≤ 8, 3 ≤ n → (cellsUpTo n).card = (n - 2) * (n - 1) / 2 - 1 := by decide
example : (openPartsUpTo 4).card = 3 := by decide
example : (openPartsUpTo 5).card = 8 := by decide
example : (openPartsUpTo 6).card = 15 := by decide
example : (openPartsUpTo 7).card = 24 := by decide
example : (openPartsUpTo 8).card = 35 := by decide
example : ∀ n ≤ 8, (openPartsUpTo n).card = (n - 3) * (n - 1) := by decide

end Singularity.General
