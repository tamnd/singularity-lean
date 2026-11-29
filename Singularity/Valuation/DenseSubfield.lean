/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.RingTheory.Valuation.Basic

/-!
# Dense subfields of a valued field

Let `L` be a field with a valuation `v` and let `E` be a subfield of `L`. The subfield `E` is dense if each element of `L` has elements of `E` at each distance. This file gives the definition and proves parts 1 to 3 of Volume 9, Lemma 3.45.5 of the handbook: a dense subfield on which `v` is trivial is all of `L`, the extension `L/E` is immediate, and density goes up and down in a tower of fields.

The valuations are multiplicative, as in the other files of the repository. A larger additive value is a smaller multiplicative value. So the condition `ν(z - c) > γ` of the handbook is `v (z - c) < v y` here, where `y` is a nonzero element of `L` with value `γ`.

## Main definitions

* `Singularity.DenseSubfield v E`: for each `z ∈ L` and each nonzero `y ∈ L` there is `c ∈ E` with `v (z - c) < v y`. This is Volume 9, Definition 3.45.4 of the handbook in multiplicative notation.

## Main results

* `Singularity.DenseSubfield.eq_top_of_valuation_eq_one`: if `E` is dense and `v c = 1` for each nonzero `c ∈ E`, then `E = ⊤` (part 1 of Lemma 3.45.5).
* `Singularity.DenseSubfield.exists_valuation_sub_lt`: if `E` is dense and `z ≠ 0`, then there is `c ∈ E` with `v (z - c) < v z` and `v c = v z` (part 2).
* `Singularity.DenseSubfield.image_eq_range`: if `E` is dense, then `v` takes the same values on `E` and on `L` (part 2, the value group).
* `Singularity.DenseSubfield.exists_valuation_sub_lt_one`: if `E` is dense and `v z = 1`, then there is `c ∈ E` with `v (z - c) < 1` (part 2, the residue field).
* `Singularity.DenseSubfield.of_le`: if `E ≤ E'` and `E` is dense, then `E'` is dense (part 3).
* `Singularity.DenseSubfield.exists_valuation_sub_lt_of_mem` and `Singularity.DenseSubfield.comap_subtype`: if `E` is dense in `L` and `E ≤ E'`, then `E` is dense in `E'`, in an elementary form and for the restriction of `v` to `E'` (part 3).

## The proof

For part 1, two elements `c ≠ c'` of `E` have `v (c - c') = 1`. Density with `y = 1` gives `c₀ ∈ E` with `v (z - c₀) < 1`. If `z ≠ c₀`, then density with `y = z - c₀` gives `c ∈ E` with `v (z - c) < v (z - c₀) < 1`. The ultrametric inequality gives `v (c - c₀) < 1`, so `c = c₀`, and `v (z - c₀) < v (z - c₀)`. This is a contradiction, so `z = c₀ ∈ E`. For part 2, density with `y = z` gives `c` with `v (z - c) < v z`, and then `v c = v z` because `c = z - (z - c)`. Part 3 is a direct consequence of the definition.

## What is not proved

* Part 4 of Lemma 3.45.5 (the rank one case) is not proved.
* The file has no statement on completions or henselizations. It does not prove that `E` is dense in `L` if and only if `L` is in the completion of `E` in rank one.
* The residue form of part 2 is stated with elements of `L`, not with the residue fields of `E` and `L`.
* The file does not prove the completion principle (Volume 9, Theorem 3.45.12 of the handbook).
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. Resolution of singularities in characteristic `p` in dimension 4 or more is open. This file does not prove them, and it does not prove a part of a proof of them.

## References

* The handbook, Volume 9, Section 3.45, Definition 3.45.4 and Lemma 3.45.5.
* H. Knaf and F.-V. Kuhlmann, Every place admits local uniformization in a finite extension of the function field, Adv. Math. 221 (2009).
-/

namespace Singularity

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀]

/-- The subfield `E` of `L` is dense for `v` if for each `z ∈ L` and each nonzero `y ∈ L` there is `c ∈ E` with `v (z - c) < v y`. This is Volume 9, Definition 3.45.4 of the handbook in multiplicative notation: the values `v y` with `y ≠ 0` are the elements of the value group, and the additive condition `ν(z - c) > γ` is `v (z - c) < v y`. -/
def DenseSubfield (v : Valuation L Γ₀) (E : Subfield L) : Prop :=
  ∀ z y : L, y ≠ 0 → ∃ c ∈ E, v (z - c) < v y

namespace DenseSubfield

variable {v : Valuation L Γ₀} {E E' : Subfield L}

/-- Part 1 of Volume 9, Lemma 3.45.5 of the handbook. If `E` is dense and `v` is trivial on `E`, that is `v c = 1` for each nonzero `c ∈ E`, then `E` is all of `L`. -/
theorem eq_top_of_valuation_eq_one (hE : DenseSubfield v E)
    (htriv : ∀ c ∈ E, c ≠ 0 → v c = 1) : E = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨c₀, hc₀, h₀⟩ := hE z 1 one_ne_zero
  rw [map_one] at h₀
  by_contra hz
  have hne : z - c₀ ≠ 0 := sub_ne_zero.mpr fun h => hz (h ▸ hc₀)
  obtain ⟨c, hc, h⟩ := hE z (z - c₀) hne
  have hlt : v (c - c₀) < 1 := by
    have := v.map_sub_lt h₀ (h.trans h₀)
    rwa [sub_sub_sub_cancel_left] at this
  have hcc : c - c₀ = 0 := by
    by_contra hcc
    exact absurd (htriv _ (E.sub_mem hc hc₀) hcc) hlt.ne
  rw [sub_eq_zero.mp hcc] at h
  exact lt_irrefl _ h

/-- Part 2 of Volume 9, Lemma 3.45.5 of the handbook. If `E` is dense and `z ≠ 0`, then there is `c ∈ E` with `v (z - c) < v z`, and then `v c = v z`. -/
theorem exists_valuation_sub_lt (hE : DenseSubfield v E) {z : L} (hz : z ≠ 0) :
    ∃ c ∈ E, v (z - c) < v z ∧ v c = v z := by
  obtain ⟨c, hc, h⟩ := hE z z hz
  refine ⟨c, hc, h, ?_⟩
  have := v.map_sub_eq_of_lt_right h
  rwa [sub_sub_cancel_left, Valuation.map_neg] at this

/-- Part 2 of Volume 9, Lemma 3.45.5 of the handbook, the value group. If `E` is dense, then the set of the values of `v` on `E` is the set of the values of `v` on `L`. -/
theorem image_eq_range (hE : DenseSubfield v E) : v '' (E : Set L) = Set.range v := by
  refine Set.Subset.antisymm (Set.image_subset_range _ _) ?_
  rintro _ ⟨z, rfl⟩
  by_cases hz : z = 0
  · exact ⟨0, E.zero_mem, by rw [hz]⟩
  · obtain ⟨c, hc, -, h⟩ := hE.exists_valuation_sub_lt hz
    exact ⟨c, hc, h⟩

/-- Part 2 of Volume 9, Lemma 3.45.5 of the handbook, the residue field. If `E` is dense and `v z = 1`, then there is `c ∈ E` with `v (z - c) < 1`. So `z` and `c` have the same residue. -/
theorem exists_valuation_sub_lt_one (hE : DenseSubfield v E) {z : L} (hz : v z = 1) :
    ∃ c ∈ E, v (z - c) < 1 := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact zero_ne_one (Valuation.map_zero v ▸ hz)
  obtain ⟨c, hc, h, -⟩ := hE.exists_valuation_sub_lt hz0
  exact ⟨c, hc, hz ▸ h⟩

/-- Part 3 of Volume 9, Lemma 3.45.5 of the handbook. If `E ≤ E'` and `E` is dense, then `E'` is dense. -/
theorem of_le (hE : DenseSubfield v E) (hEE' : E ≤ E') : DenseSubfield v E' := by
  intro z y hy
  obtain ⟨c, hc, h⟩ := hE z y hy
  exact ⟨c, hEE' hc, h⟩

/-- Part 3 of Volume 9, Lemma 3.45.5 of the handbook, in an elementary form. If `E` is dense in `L`, then for each `z ∈ E'` and each nonzero `y ∈ E'` there is `c ∈ E` with `v (z - c) < v y`. So `E` is dense in `E'`, and no new valuation on `E'` is necessary for this statement. -/
theorem exists_valuation_sub_lt_of_mem (hE : DenseSubfield v E) {z y : L} (_hz : z ∈ E')
    (_hy : y ∈ E') (hy0 : y ≠ 0) : ∃ c ∈ E, v (z - c) < v y :=
  hE z y hy0

/-- Part 3 of Volume 9, Lemma 3.45.5 of the handbook, with the restriction of `v` to `E'`. If `E ≤ E'` and `E` is dense in `L`, then `E`, as a subfield of `E'`, is dense for the restriction of `v` to `E'`. -/
theorem comap_subtype (hE : DenseSubfield v E) (hEE' : E ≤ E') :
    DenseSubfield (v.comap E'.subtype) (E.comap E'.subtype) := by
  intro z y hy
  have hy' : (y : L) ≠ 0 := fun h => hy (Subtype.ext h)
  obtain ⟨c, hc, h⟩ := hE z y hy'
  exact ⟨⟨c, hEE' hc⟩, hc, h⟩

end DenseSubfield

end Singularity
