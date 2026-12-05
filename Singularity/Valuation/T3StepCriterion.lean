/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.StepByPthRoot
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.GroupWithZero.Range
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.Perfect
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# The criterion of the step by a `p`-th root

This file is part of the Lean work on Target T3 (milestone S11, issue #673), step B7 of the proof tree. It proves the facts of Volume 9, Sections 6.11 and 6.12 of the handbook on the set `S` of the good elements that the current definitions of `Singularity/Valuation/StepByPthRoot.lean` can reach.

Let `F` be a field of characteristic `p` and let `s ∈ F` be an element that is not a `p`-th power. The handbook uses the field `F(s^{1/p})`, with the unique extension of the valuation. The file `StepByPthRoot.lean` uses its image `F^p(s)` (`pthPowerAdjoin p s`) under the map `u ↦ u ^ p`. This file proves that the two forms agree. So `IsGoodElement` is the condition of the handbook, and `StepByPthRootStatement` is the statement (UP) of the handbook.

## Main results

* `Singularity.T3StepCriterion.frobeniusToBase`: if `u ^ p ∈ F` for each `u` of an extension `L` of `F`, then `u ↦ u ^ p` is a ring homomorphism from `L` to `F`.
* `Singularity.T3StepCriterion.frobeniusAdjoinEquiv`: if `L = F(y)` with `y ^ p = s`, then `u ↦ u ^ p` is an isomorphism of rings from `L` onto `F^p(s)`. It maps `F` onto `F^p` (`map_fieldRange_algebraMap_frobeniusToBase`).
* `Singularity.T3StepCriterion.isRationalCoordinateSystem_map_iff`: a ring homomorphism that raises the values to the power `n ≠ 0` and maps `k` onto `k` takes rational coordinate systems to rational coordinate systems, and back.
* `Singularity.T3StepCriterion.isGoodElement_iff`: if `L = F(y)` with `y ^ p = s`, and the valuation `w` of `L` extends `v`, then `s` is good if and only if `s` is not a `p`-th power and `L` has a rational coordinate system for `w` with the same `m`. This is the condition of the handbook.
* `Singularity.T3StepCriterion.extensionValuation` and `Singularity.T3StepCriterion.eq_extensionValuation`: for values in `ℝ≥0`, the valuation `v` has exactly one extension to `L` (fact (P2) of Section 6.11).
* `Singularity.T3StepCriterion.isGoodElement_iff_adjoinRoot`: the same criterion with `L = F[X]/(X ^ p - s)`.
* `Singularity.T3StepCriterion.stepByPthRootStatement_iff`: `StepByPthRootStatement` is the statement (UP) of the handbook, with `F(s^{1/p})` for each model of this field.
* `Singularity.T3StepCriterion.adjoin_eq_adjoin_iff`: `F(s^{1/p}) = F(s'^{1/p})` if and only if `F^p(s) = F^p(s')` (Proposition 6.11.11, part 3, the first claim).
* `Singularity.T3StepCriterion.isGoodElement_map_iff` and `Singularity.T3StepCriterion.isGoodElement_algEquiv_iff`: an isomorphism of valued fields over `k` takes good elements to good elements (Proposition 6.11.11, part 1).
* `Singularity.T3StepCriterion.isGoodElement_coordinate`: each entry of a rational coordinate system of `F` that is not a `p`-th power is good (Proposition 6.11.11, part 4).
* `Singularity.T3StepCriterion.isGoodElement_of_pthPowerAdjoin_eq_coordinate`: the sufficient condition after Problem 6.11.13.
* `Singularity.T3StepCriterion.valuation_sub_pow_le`, `Singularity.T3StepCriterion.exists_valuation_sub_pow_lt` and `Singularity.T3StepCriterion.valuation_sub_pow_dichotomy`: Lemma 6.11.12, parts 2 to 4, without the claim `s ∈ S` of part 2.
* `Singularity.T3StepCriterion.relIndex_map_pow_eq` and `Singularity.T3StepCriterion.relIndex_valueGroup_eq`: the step keeps the index of `pΓ` in `Γ` (Proposition 6.12.1, part 1).

## The proof

The map `u ↦ u ^ p` of a field of characteristic `p` is an injective ring homomorphism. If `L = F(y)` and `y ^ p ∈ F`, then the elements `u` of `L` with `u ^ p ∈ F` form a subfield that contains `F` and `y`, so it is `L`. So `u ↦ u ^ p` is a homomorphism from `L` to `F`. Its image is a subfield of `F` that contains `s` and the `p`-th powers, and its preimage of `F^p(s)` is a subfield of `L` that contains `F` and `y`. So the image is `F^p(s)`.

A ring homomorphism `φ` with `v (φ u) = w u ^ n` keeps the four conditions of a rational coordinate system. It maps `k(ζ)` onto `k(φ ∘ ζ)` because it maps `k` onto `k`. It keeps algebraic independence over `k` (`AlgebraicIndependent.of_ringHom_of_comp_eq`). It raises a product of values to the power `n`, and `x ^ n = 1` only for `x = 1`. It keeps density, because `x ↦ x ^ n` is strictly increasing on the values. For the Frobenius map, `n = p`, and `k` is perfect, so the map is onto `k`.

For part 4 of Proposition 6.11.11, the field `F^p(ζ j)` has the system that keeps `ζ j` and replaces the other entries by their `p`-th powers. The elements of `F^p(ζ j)` that are limits of elements of `k(ζ')` form a subfield. It contains `ζ j` and each `x ^ p`, because `x ^ p` is the limit of `c ^ p` with `c ∈ k(ζ)`. So it is all of `F^p(ζ j)`.

For Proposition 6.12.1, part 1, let `P` be the map `x ↦ x ^ p` of the units of the value group. Then `P Γ ≤ P Γ' ≤ Γ ≤ Γ'`. The two products `[Γ : P Γ] = [P Γ' : P Γ] [Γ : P Γ']` and `[Γ' : P Γ'] = [Γ : P Γ'] [Γ' : Γ]` have the same factors, because `P` is injective.

## The scope

* The criterion is for the multiplicative values of the repository. The handbook valuation of `F(s^{1/p})` is the extension of `v`. For a general group `Γ₀` of values the file takes any valuation `w` of `L` that extends `v`. For values in `ℝ≥0` the extension exists and is unique.
* Part 4 of Proposition 6.11.11 has the hypothesis that `ζ j` is not a `p`-th power. In the handbook this follows from Lemma 6.11.9, part 1 (`ζ` is a `p`-basis). That lemma needs completeness and the equivalence of norms, which are not in the library.
* Parts 2, 5 and 6 of Proposition 6.11.11 are not proved. Part 2 needs the automorphisms of Theorem 6.11.5. Part 5 needs Proposition 3.50.7 and Lemma 3.50.10. Part 6 needs the Taylor map of Lemma 6.11.3 and the bound of Lemma 6.11.4.
* Lemma 6.11.12, part 1, needs part 6 of Proposition 6.11.11. The claim `s ∈ S` of part 2 needs part 5. They are not proved.
* Proposition 6.12.1, part 2, and Corollary 6.12.2 need Theorem 5.1.1 and the structure of the value group (Lemma 3.55.6). They are not proved.
* Theorem 6.11.10 is not proved. Its statement needs HR, completions and the setting of Section 6.8, which are not in the library. The file proves only that `StepByPthRootStatement` is the statement (UP).
* This file does not prove (UP), Problem 6.11.13. `Singularity.T3StepByPthRootProof.stepByPthRootProblem_holds` proves it in Lean for each `m` (#1035).

## References

* The handbook, Volume 9, Section 6.11: the facts (P1) to (P3), Proposition 6.11.11, Lemma 6.11.12, the statement (UP) and the sufficient condition after Problem 6.11.13.
* The handbook, Volume 9, Section 6.12: Proposition 6.12.1, part 1.
-/

open scoped NNReal

open Polynomial

universe u

namespace Singularity

namespace T3StepCriterion

section ValueLemmas

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **Powers keep the strict order of the values.** For `n ≠ 0` and values `a`, `b`, the inequality `a ^ n < b ^ n` holds if and only if `a < b`. -/
theorem pow_lt_pow_iff {n : ℕ} (hn : n ≠ 0) {a b : Γ₀} : a ^ n < b ^ n ↔ a < b := by
  constructor
  · intro h
    by_contra h'
    exact (not_le.mpr h) (pow_le_pow_left' (not_lt.mp h') n)
  · intro h
    exact pow_lt_pow_left₀ h zero_le hn

/-- **Powers are injective on the values.** For `n ≠ 0`, `a ^ n = b ^ n` holds if and only if `a = b`. -/
theorem pow_eq_pow_iff {n : ℕ} (hn : n ≠ 0) {a b : Γ₀} : a ^ n = b ^ n ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h ((pow_lt_pow_iff hn).mpr hab).ne
  · exact hab
  · exact absurd h ((pow_lt_pow_iff hn).mpr hab).ne'

/-- **A power of a value equal to `1`.** For `n ≠ 0`, `a ^ n = 1` holds if and only if `a = 1`. -/
theorem pow_eq_one_iff_of_ne_zero {n : ℕ} (hn : n ≠ 0) {a : Γ₀} : a ^ n = 1 ↔ a = 1 := by
  conv_lhs => rw [← one_pow n]
  exact pow_eq_pow_iff hn

end ValueLemmas

section Transport

variable {k L F Γ₀ : Type*} [Field k] [Field L] [Field F] [Algebra k L] [Algebra k F]
  [LinearOrderedCommGroupWithZero Γ₀]

/-- **The image of a subfield under a field homomorphism.** For a homomorphism `φ` of fields, `A.map φ ≤ B.map φ` holds if and only if `A ≤ B`. -/
theorem map_le_map_iff (φ : L →+* F) {A B : Subfield L} : A.map φ ≤ B.map φ ↔ A ≤ B := by
  constructor
  · intro h x hx
    obtain ⟨y, hy, hxy⟩ := Subfield.mem_map.mp (h (Subfield.mem_map.mpr ⟨x, hx, rfl⟩))
    rwa [φ.injective hxy] at hy
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := Subfield.mem_map.mp hy
    exact Subfield.mem_map.mpr ⟨x, h hx, rfl⟩

/-- **Equal images of subfields.** For a homomorphism `φ` of fields, `A.map φ = B.map φ` holds if and only if `A = B`. -/
theorem map_eq_map_iff (φ : L →+* F) {A B : Subfield L} : A.map φ = B.map φ ↔ A = B := by
  simp only [le_antisymm_iff, map_le_map_iff]

/-- **The image of `k(ζ)`.** Let `φ : L → F` be a ring homomorphism that maps `k` onto `k` by a surjective map `σ`. Then `φ` maps the field `k(ζ)` onto the field `k(φ ∘ ζ)`. -/
theorem adjoin_toSubfield_map (φ : L →+* F) (σ : k →+* k) (hσ : Function.Surjective σ)
    (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k F (σ c)) {ι : Type*} (ζ : ι → L) :
    (IntermediateField.adjoin k (Set.range ζ)).toSubfield.map φ =
      (IntermediateField.adjoin k (Set.range (φ ∘ ζ))).toSubfield := by
  rw [IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield,
    RingHom.map_field_closure, Set.image_union, ← Set.range_comp, ← Set.range_comp]
  congr 2
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨σ c, (hφ c).symm⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨d, rfl⟩ := hσ c
    exact ⟨d, hφ d⟩

/-- **Density and a homomorphism that raises the values to a power.** Let `φ : L → F` be a ring homomorphism with `v (φ u) = w u ^ n` and `n ≠ 0`. Then `K.map φ` is dense in `E.map φ` for `v` if and only if `K` is dense in `E` for `w`. -/
theorem denseSubfield_map_iff (φ : L →+* F) {n : ℕ} (hn : n ≠ 0) {w : Valuation L Γ₀}
    {v : Valuation F Γ₀} (hv : ∀ u, v (φ u) = w u ^ n) (E K : Subfield L) :
    DenseSubfield (v.comap (E.map φ).subtype) ((K.map φ).comap (E.map φ).subtype) ↔
      DenseSubfield (w.comap E.subtype) (K.comap E.subtype) := by
  constructor
  · intro h z y hy
    have hy' : φ (y : L) ≠ 0 := by
      intro h0
      exact hy (Subtype.ext ((map_eq_zero φ).mp h0))
    obtain ⟨c, hc, hlt⟩ := h ⟨φ z, Subfield.mem_map.mpr ⟨z, z.2, rfl⟩⟩
      ⟨φ y, Subfield.mem_map.mpr ⟨y, y.2, rfl⟩⟩ (fun h0 => hy' (congrArg Subtype.val h0))
    obtain ⟨c₁, hc₁K, hc₁⟩ := Subfield.mem_map.mp (Subfield.mem_comap.mp hc)
    obtain ⟨c₂, hc₂E, hc₂⟩ := Subfield.mem_map.mp c.2
    have hc₁₂ : c₁ = c₂ := φ.injective (hc₁.trans hc₂.symm)
    refine ⟨⟨c₁, hc₁₂ ▸ hc₂E⟩, Subfield.mem_comap.mpr hc₁K, ?_⟩
    have hc₁' : φ c₁ = (c : F) := hc₁
    simp only [Valuation.comap_apply, Subfield.coe_subtype, Subfield.coe_sub] at hlt ⊢
    rw [← hc₁', ← map_sub, hv, hv] at hlt
    exact (pow_lt_pow_iff hn).mp hlt
  · intro h z y hy
    obtain ⟨z₁, hz₁, hz⟩ := Subfield.mem_map.mp z.2
    obtain ⟨y₁, hy₁, hyy⟩ := Subfield.mem_map.mp y.2
    have hy₁0 : y₁ ≠ 0 := by
      rintro rfl
      apply hy
      ext
      rw [← hyy, map_zero]
      rfl
    obtain ⟨c, hc, hlt⟩ := h ⟨z₁, hz₁⟩ ⟨y₁, hy₁⟩ (fun h0 => hy₁0 (congrArg Subtype.val h0))
    refine ⟨⟨φ c, Subfield.mem_map.mpr ⟨c, c.2, rfl⟩⟩,
      Subfield.mem_comap.mpr (Subfield.mem_map.mpr ⟨c, Subfield.mem_comap.mp hc, rfl⟩), ?_⟩
    simp only [Valuation.comap_apply, Subfield.coe_subtype, Subfield.coe_sub] at hlt ⊢
    rw [← hz, ← hyy, ← map_sub, hv, hv]
    exact (pow_lt_pow_iff hn).mpr hlt

/-- **The transport of a rational coordinate system.** Let `φ : L → F` be a ring homomorphism that maps `k` onto `k` by a surjective map `σ`, with `v (φ u) = w u ^ n` and `n ≠ 0`. Then `φ ∘ ζ` is a rational coordinate system of `E.map φ` for `v` if and only if `ζ` is a rational coordinate system of `E` for `w`. For an isomorphism of valued fields over `k`, `σ` is the identity and `n = 1`. For the Frobenius map, `σ` is the Frobenius map of the perfect field `k` and `n = p`. -/
theorem isRationalCoordinateSystem_map_iff (φ : L →+* F) (σ : k →+* k)
    (hσ : Function.Surjective σ) (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k F (σ c))
    {n : ℕ} (hn : n ≠ 0) {w : Valuation L Γ₀} {v : Valuation F Γ₀}
    (hv : ∀ u, v (φ u) = w u ^ n) (E : Subfield L) {m : ℕ} (ζ : Fin (m + 1) → L) :
    IsRationalCoordinateSystem k v (E.map φ) (φ ∘ ζ) ↔ IsRationalCoordinateSystem k w E ζ := by
  have hK := adjoin_toSubfield_map φ σ hσ hφ ζ
  have hcomp : (algebraMap k F).comp σ = φ.comp (algebraMap k L) :=
    RingHom.ext fun c => (hφ c).symm
  have hind : AlgebraicIndependent k (φ ∘ ζ) ↔ AlgebraicIndependent k ζ :=
    ⟨fun H => H.of_ringHom_of_comp_eq σ φ σ.injective hcomp,
      fun H => H.ringHom_of_comp_eq σ φ hσ φ.injective hcomp⟩
  have hne : ∀ i : Fin m, v ((φ ∘ ζ) i.succ) ≠ 0 ↔ w (ζ i.succ) ≠ 0 := fun i => by
    rw [Function.comp_apply, hv]
    exact pow_ne_zero_iff hn
  have hprod : ∀ a : Fin m → ℤ,
      ∏ i, v ((φ ∘ ζ) i.succ) ^ a i = (∏ i, w (ζ i.succ) ^ a i) ^ n := by
    intro a
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Function.comp_apply, hv, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
      mul_comm]
  unfold IsRationalCoordinateSystem
  rw [← hK, map_le_map_iff, denseSubfield_map_iff φ hn hv, hind]
  simp only [hne, hprod, pow_eq_one_iff_of_ne_zero hn]

end Transport

section Frobenius

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {p : ℕ} [hp : Fact p.Prime]
  [CharP F p]

include F in
omit hp in
/-- **The characteristic of an extension.** An extension field of a field of characteristic `p` has characteristic `p`. -/
theorem charP_of_algebra : CharP L p :=
  charP_of_injective_algebraMap (algebraMap F L).injective p

/-- **The `p`-th powers of `F(y)`.** If `y ^ p ∈ F` and `L = F(y)`, then `u ^ p ∈ F` for each `u ∈ L`. This is the last step of fact (P2) of Volume 9, Section 6.11 of the handbook. -/
theorem pow_mem_range_algebraMap {y : L} (hgen : IntermediateField.adjoin F {y} = ⊤)
    (hy : y ^ p ∈ Set.range (algebraMap F L)) (u : L) :
    u ^ p ∈ Set.range (algebraMap F L) := by
  have : CharP L p := charP_of_algebra (F := F)
  let S : Subfield L := ((algebraMap F L).fieldRange).comap (frobenius L p)
  have hle : (IntermediateField.adjoin F {y}).toSubfield ≤ S := by
    rw [IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨a, rfl⟩
      exact Subfield.mem_comap.mpr (RingHom.mem_fieldRange.mpr ⟨a ^ p, by
        rw [map_pow, frobenius_def]⟩)
    · rintro _ rfl
      obtain ⟨a, ha⟩ := hy
      exact Subfield.mem_comap.mpr (RingHom.mem_fieldRange.mpr ⟨a, by rw [ha, frobenius_def]⟩)
  have hu : u ∈ S := hle (by rw [hgen]; trivial)
  obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.mp (Subfield.mem_comap.mp hu)
  exact ⟨a, by rw [ha, frobenius_def]⟩

variable (p) in
/-- **The Frobenius map to the base field.** If `u ^ p ∈ F` for each `u ∈ L`, then `u ↦ u ^ p` is a ring homomorphism from `L` to `F`. The value at `u` is the element `a` of `F` with `a = u ^ p` in `L`. -/
noncomputable def frobeniusToBase (h : ∀ u : L, u ^ p ∈ Set.range (algebraMap F L)) : L →+* F where
  toFun u := (h u).choose
  map_one' := (algebraMap F L).injective (by rw [(h 1).choose_spec, one_pow, map_one])
  map_mul' a b := (algebraMap F L).injective (by
    rw [map_mul, (h _).choose_spec, (h a).choose_spec, (h b).choose_spec, mul_pow])
  map_zero' := (algebraMap F L).injective (by
    rw [(h 0).choose_spec, map_zero, zero_pow hp.out.ne_zero])
  map_add' a b := by
    have : CharP L p := charP_of_algebra (F := F)
    exact (algebraMap F L).injective (by
      rw [map_add, (h _).choose_spec, (h a).choose_spec, (h b).choose_spec, add_pow_char])

/-- **The defining property of `frobeniusToBase`.** The image of `frobeniusToBase p h u` in `L` is `u ^ p`. -/
theorem algebraMap_frobeniusToBase (h : ∀ u : L, u ^ p ∈ Set.range (algebraMap F L)) (u : L) :
    algebraMap F L (frobeniusToBase p h u) = u ^ p :=
  (h u).choose_spec

/-- **`frobeniusToBase` on `F`.** For `a ∈ F`, the value of `frobeniusToBase` at `a` is `a ^ p`. -/
theorem frobeniusToBase_algebraMap (h : ∀ u : L, u ^ p ∈ Set.range (algebraMap F L)) (a : F) :
    frobeniusToBase p h (algebraMap F L a) = a ^ p :=
  (algebraMap F L).injective (by rw [algebraMap_frobeniusToBase, map_pow])

/-- **`frobeniusToBase` at a `p`-th root.** If `y ^ p = s`, then the value of `frobeniusToBase` at `y` is `s`. -/
theorem frobeniusToBase_root (h : ∀ u : L, u ^ p ∈ Set.range (algebraMap F L)) {s : F} {y : L}
    (hy : y ^ p = algebraMap F L s) : frobeniusToBase p h y = s :=
  (algebraMap F L).injective (by rw [algebraMap_frobeniusToBase, hy])

/-- **`F` goes onto `F^p`.** The map `frobeniusToBase` maps the image of `F` in `L` onto the field `F^p`. -/
theorem map_fieldRange_algebraMap_frobeniusToBase
    (h : ∀ u : L, u ^ p ∈ Set.range (algebraMap F L)) :
    (algebraMap F L).fieldRange.map (frobeniusToBase p h) = pthPowers F p := by
  rw [RingHom.map_fieldRange]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨a, rfl⟩
    rw [RingHom.comp_apply, frobeniusToBase_algebraMap]
    exact pow_mem_pthPowers p a
  · refine Subfield.closure_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨a, by rw [RingHom.comp_apply, frobeniusToBase_algebraMap]⟩

/-- **The image of `F(y)` is `F^p(s)`.** If `L = F(y)` with `y ^ p = s`, then the image of `u ↦ u ^ p` is the field `F^p(s)`. -/
theorem fieldRange_frobeniusToBase (h : ∀ u : L, u ^ p ∈ Set.range (algebraMap F L)) {s : F}
    {y : L} (hy : y ^ p = algebraMap F L s) (hgen : IntermediateField.adjoin F {y} = ⊤) :
    (frobeniusToBase p h).fieldRange = pthPowerAdjoin p s := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    let S : Subfield L := (pthPowerAdjoin p s).comap (frobeniusToBase p h)
    have hle : (IntermediateField.adjoin F {y}).toSubfield ≤ S := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
      · rintro _ ⟨a, rfl⟩
        refine Subfield.mem_comap.mpr ?_
        rw [frobeniusToBase_algebraMap]
        exact pow_mem_pthPowerAdjoin p s a
      · rintro _ rfl
        refine Subfield.mem_comap.mpr ?_
        rw [frobeniusToBase_root h hy]
        exact self_mem_pthPowerAdjoin p s
    exact Subfield.mem_comap.mp (hle (by rw [hgen]; trivial))
  · refine pthPowerAdjoin_le ⟨y, frobeniusToBase_root h hy⟩ fun x => ?_
    exact ⟨algebraMap F L x, frobeniusToBase_algebraMap h x⟩

/-- **The Frobenius isomorphism.** If `L = F(y)` with `y ^ p = s`, then `u ↦ u ^ p` is an isomorphism of rings from `L` onto `F^p(s)`. This is the map of Volume 9, Proposition 6.11.11, part 3, of the handbook, read backwards. -/
noncomputable def frobeniusAdjoinEquiv {s : F} {y : L} (hy : y ^ p = algebraMap F L s)
    (hgen : IntermediateField.adjoin F {y} = ⊤) : L ≃+* pthPowerAdjoin p s :=
  let h := pow_mem_range_algebraMap hgen ⟨s, hy.symm⟩
  (frobeniusToBase p h).rangeRestrictFieldEquiv.trans
    (RingEquiv.subfieldCongr (fieldRange_frobeniusToBase h hy hgen))

/-- **The value of the Frobenius isomorphism.** The isomorphism `frobeniusAdjoinEquiv` maps `u` to `u ^ p`. -/
theorem algebraMap_frobeniusAdjoinEquiv {s : F} {y : L} (hy : y ^ p = algebraMap F L s)
    (hgen : IntermediateField.adjoin F {y} = ⊤) (u : L) :
    algebraMap F L (frobeniusAdjoinEquiv hy hgen u) = u ^ p :=
  algebraMap_frobeniusToBase _ u

/-- **A `p`-th root outside `F`.** If `y ^ p = s`, then `s` is not a `p`-th power in `F` if and only if `y` is not in `F`. -/
theorem forall_pow_ne_iff {s : F} {y : L} (hy : y ^ p = algebraMap F L s) :
    (∀ b : F, b ^ p ≠ s) ↔ y ∉ Set.range (algebraMap F L) := by
  have : CharP L p := charP_of_algebra (F := F)
  constructor
  · rintro hs ⟨b, rfl⟩
    exact hs b ((algebraMap F L).injective (by rw [map_pow, hy]))
  · intro hy' b hb
    refine hy' ⟨b, frobenius_inj L p ?_⟩
    rw [frobenius_def, frobenius_def, ← map_pow, hb, hy]

/-- **The values under the Frobenius map.** If the valuation `w` of `L` extends `v`, then `v (u ^ p) = w u ^ p`, where `u ^ p` is seen in `F`. -/
theorem valuation_frobeniusToBase {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation F Γ₀} {w : Valuation L Γ₀} (hw : ∀ a, w (algebraMap F L a) = v a)
    (h : ∀ u : L, u ^ p ∈ Set.range (algebraMap F L)) (u : L) :
    v (frobeniusToBase p h u) = w u ^ p := by
  rw [← hw, algebraMap_frobeniusToBase, map_pow]

section Criterion

variable {k Γ₀ : Type*} [Field k] [Algebra k F] [Algebra k L] [IsScalarTower k F L] [CharP k p]
  [PerfectRing k p] [LinearOrderedCommGroupWithZero Γ₀]

/-- **The Frobenius map and the coordinate systems.** If `L = F(y)` with `y ^ p = s`, and the valuation `w` of `L` extends `v`, then `φ ∘ ζ` is a rational coordinate system of `F^p(s)` for `v` if and only if `ζ` is a rational coordinate system of `L` for `w`. Here `φ` is the map `u ↦ u ^ p`. -/
theorem isRationalCoordinateSystem_frobenius_iff {v : Valuation F Γ₀} {w : Valuation L Γ₀}
    (hw : ∀ a, w (algebraMap F L a) = v a) {s : F} {y : L} (hy : y ^ p = algebraMap F L s)
    (hgen : IntermediateField.adjoin F {y} = ⊤) {m : ℕ} (ζ : Fin (m + 1) → L) :
    IsRationalCoordinateSystem k v (pthPowerAdjoin p s)
        (frobeniusToBase p (pow_mem_range_algebraMap hgen ⟨s, hy.symm⟩) ∘ ζ) ↔
      IsRationalCoordinateSystem k w ⊤ ζ := by
  set h := pow_mem_range_algebraMap hgen ⟨s, hy.symm⟩
  have hφ : ∀ c : k, frobeniusToBase p h (algebraMap k L c) =
      algebraMap k F ((frobeniusEquiv k p : k →+* k) c) := by
    intro c
    change frobeniusToBase p h (algebraMap k L c) = algebraMap k F (frobenius k p c)
    rw [IsScalarTower.algebraMap_apply k F L c, frobeniusToBase_algebraMap, frobenius_def, map_pow]
  have hrange : (⊤ : Subfield L).map (frobeniusToBase p h) = pthPowerAdjoin p s := by
    rw [← RingHom.fieldRange_eq_map, fieldRange_frobeniusToBase h hy hgen]
  rw [← hrange]
  exact isRationalCoordinateSystem_map_iff _ _ (frobeniusEquiv k p).surjective hφ
    hp.out.ne_zero (valuation_frobeniusToBase hw h) ⊤ ζ

/-- **The criterion of the step.** Volume 9, Section 6.11 of the handbook, the set `S`, and Proposition 6.11.11, part 3, the Frobenius map. Let `L = F(y)` with `y ^ p = s`, and let the valuation `w` of `L` extend `v`. Then `s` is good if and only if `s` is not a `p`-th power and `L` has a rational coordinate system for `w` with `m + 1` entries. So `IsGoodElement` is the condition of the handbook on the field `F(s^{1/p})`. -/
theorem isGoodElement_iff {v : Valuation F Γ₀} {w : Valuation L Γ₀}
    (hw : ∀ a, w (algebraMap F L a) = v a) {s : F} {y : L} (hy : y ^ p = algebraMap F L s)
    (hgen : IntermediateField.adjoin F {y} = ⊤) {m : ℕ} :
    IsGoodElement k v p m s ↔
      (∀ b : F, b ^ p ≠ s) ∧ ∃ ζ : Fin (m + 1) → L, IsRationalCoordinateSystem k w ⊤ ζ := by
  set h := pow_mem_range_algebraMap hgen ⟨s, hy.symm⟩
  constructor
  · rintro ⟨hs, ζ', hζ'⟩
    have hmem : ∀ i, ζ' i ∈ (frobeniusToBase p h).fieldRange := by
      intro i
      rw [fieldRange_frobeniusToBase h hy hgen]
      exact hζ'.mem i
    choose ζ hζ using fun i => RingHom.mem_fieldRange.mp (hmem i)
    have hζeq : frobeniusToBase p h ∘ ζ = ζ' := funext hζ
    refine ⟨hs, ζ, (isRationalCoordinateSystem_frobenius_iff hw hy hgen ζ).mp ?_⟩
    rw [hζeq]
    exact hζ'
  · rintro ⟨hs, ζ, hζ⟩
    exact ⟨hs, _, (isRationalCoordinateSystem_frobenius_iff hw hy hgen ζ).mpr hζ⟩

end Criterion

section Extension

variable (p) in
/-- **The extension of a real valuation.** If `u ^ p ∈ F` for each `u ∈ L`, then `u ↦ v (u ^ p) ^ (1 / p)` is a valuation of `L` with values in `ℝ≥0`. It extends `v` (`extensionValuation_algebraMap`), and it is the only extension (`eq_extensionValuation`). This is fact (P2) of Volume 9, Section 6.11 of the handbook. -/
noncomputable def extensionValuation (h : ∀ u : L, u ^ p ∈ Set.range (algebraMap F L))
    (v : Valuation F ℝ≥0) : Valuation L ℝ≥0 where
  toFun u := v (frobeniusToBase p h u) ^ ((p : ℝ)⁻¹)
  map_zero' := by
    rw [map_zero, map_zero, NNReal.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero))]
  map_one' := by rw [map_one, map_one, NNReal.one_rpow]
  map_mul' a b := by rw [map_mul, map_mul, NNReal.mul_rpow]
  map_add_le_max' a b := by
    have hmono : Monotone fun x : ℝ≥0 => x ^ ((p : ℝ)⁻¹) :=
      fun x y hxy => NNReal.rpow_le_rpow hxy (inv_nonneg.mpr (Nat.cast_nonneg p))
    show v (frobeniusToBase p h (a + b)) ^ ((p : ℝ)⁻¹) ≤
      max (v (frobeniusToBase p h a) ^ ((p : ℝ)⁻¹)) (v (frobeniusToBase p h b) ^ ((p : ℝ)⁻¹))
    rw [← hmono.map_max, map_add]
    exact hmono (v.map_add _ _)

/-- **The extension extends `v`.** -/
theorem extensionValuation_algebraMap (h : ∀ u : L, u ^ p ∈ Set.range (algebraMap F L))
    (v : Valuation F ℝ≥0) (a : F) : extensionValuation p h v (algebraMap F L a) = v a := by
  show v (frobeniusToBase p h (algebraMap F L a)) ^ ((p : ℝ)⁻¹) = v a
  rw [frobeniusToBase_algebraMap, map_pow, NNReal.pow_rpow_inv_natCast _ hp.out.ne_zero]

/-- **The extension is unique.** Fact (P2) of Volume 9, Section 6.11 of the handbook: if `u ^ p ∈ F` for each `u ∈ L`, then each valuation `w` of `L` with values in `ℝ≥0` that extends `v` is `extensionValuation p h v`. -/
theorem eq_extensionValuation (h : ∀ u : L, u ^ p ∈ Set.range (algebraMap F L))
    {v : Valuation F ℝ≥0} {w : Valuation L ℝ≥0} (hw : ∀ a, w (algebraMap F L a) = v a) :
    w = extensionValuation p h v := by
  refine Valuation.ext fun u => ?_
  show w u = v (frobeniusToBase p h u) ^ ((p : ℝ)⁻¹)
  rw [valuation_frobeniusToBase hw h, NNReal.pow_rpow_inv_natCast _ hp.out.ne_zero]

end Extension

section AdjoinRoot

omit [CharP F p] in
variable (p) in
/-- **The polynomial `X ^ p - s` is irreducible.** If `s` is not a `p`-th power, then `X ^ p - s` is irreducible (Mathlib, `X_pow_sub_C_irreducible_of_prime`). -/
theorem irreducible_X_pow_sub_C {s : F} (hs : ∀ b : F, b ^ p ≠ s) :
    Irreducible (X ^ p - C s : F[X]) :=
  X_pow_sub_C_irreducible_of_prime hp.out hs

omit hp [CharP F p] in
variable (p) in
/-- **The root of `X ^ p - s`.** In `F[X]/(X ^ p - s)`, the root `y` has `y ^ p = s`. -/
theorem adjoinRoot_root_pow (s : F) :
    AdjoinRoot.root (X ^ p - C s) ^ p = algebraMap F (AdjoinRoot (X ^ p - C s)) s := by
  have h := AdjoinRoot.eval₂_root (X ^ p - C s)
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
  rw [h, AdjoinRoot.algebraMap_eq]

omit hp [CharP F p] in
variable (p) in
/-- **The root generates `F[X]/(X ^ p - s)`.** -/
theorem adjoinRoot_adjoin_eq_top (s : F) [Fact (Irreducible (X ^ p - C s))] :
    IntermediateField.adjoin F {AdjoinRoot.root (X ^ p - C s)} = ⊤ := by
  refine eq_top_iff.mpr fun x _ => IntermediateField.algebra_adjoin_le_adjoin F _ ?_
  rw [AdjoinRoot.adjoinRoot_eq_top]
  trivial

variable (p) in
/-- **The `p`-th powers of `F[X]/(X ^ p - s)` are in `F`.** -/
theorem adjoinRoot_pow_mem (s : F) [Fact (Irreducible (X ^ p - C s))]
    (u : AdjoinRoot (X ^ p - C s)) :
    u ^ p ∈ Set.range (algebraMap F (AdjoinRoot (X ^ p - C s))) :=
  pow_mem_range_algebraMap (adjoinRoot_adjoin_eq_top p s) ⟨s, (adjoinRoot_root_pow p s).symm⟩ u

/-- **The criterion with `F[X]/(X ^ p - s)`.** Volume 9, Section 6.11 of the handbook, the set `S`. If `X ^ p - s` is irreducible and `w` is a valuation of `F[X]/(X ^ p - s)` that extends `v`, then `s` is good if and only if `F[X]/(X ^ p - s)`, with `w`, has a rational coordinate system with `m + 1` entries. For values in `ℝ≥0`, the valuation `w` exists and is unique (`extensionValuation`, `eq_extensionValuation`). -/
theorem isGoodElement_iff_adjoinRoot {k : Type*} [Field k] [Algebra k F] [CharP k p]
    [PerfectRing k p] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation F Γ₀}
    {s : F} [Fact (Irreducible (X ^ p - C s))] {m : ℕ}
    {w : Valuation (AdjoinRoot (X ^ p - C s)) Γ₀}
    (hw : ∀ a, w (algebraMap F (AdjoinRoot (X ^ p - C s)) a) = v a) :
    IsGoodElement k v p m s ↔ ∃ ζ : Fin (m + 1) → AdjoinRoot (X ^ p - C s),
      IsRationalCoordinateSystem k w ⊤ ζ := by
  rw [isGoodElement_iff hw (adjoinRoot_root_pow p s) (adjoinRoot_adjoin_eq_top p s)]
  have hs : ∀ b : F, b ^ p ≠ s := by
    intro b hb
    have hroot : (X ^ p - C s : F[X]).IsRoot b := by
      rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, hb, sub_self]
    have hdeg : (1 : WithBot ℕ) < (X ^ p - C s : F[X]).degree := by
      rw [degree_X_pow_sub_C hp.out.pos]
      exact_mod_cast hp.out.one_lt
    exact hdeg.ne' (Polynomial.degree_eq_one_of_irreducible_of_root Fact.out hroot)
  exact and_iff_right hs

end AdjoinRoot

end Frobenius

section Statement

variable {k : Type*} {F : Type u} [Field k] [Field F] [Algebra k F] {p : ℕ} [hp : Fact p.Prime]
  [CharP k p] [PerfectRing k p]

/-- **The statement (UP) of the handbook.** Volume 9, Section 6.11 of the handbook, the statement (UP) for one field. `StepByPthRootStatement k p v m` holds if and only if, for each rational complete field `F` of rational rank `m` of the analytic regime and each `s` that is not a `p`-th power, each field `L = F(y)` with `y ^ p = s` has a rational coordinate system for each valuation `w` that extends `v`. By `eq_extensionValuation` there is exactly one such `w`. The field `L` is in the universe of `F`. -/
theorem stepByPthRootStatement_iff {v : Valuation F ℝ≥0} {m : ℕ} :
    StepByPthRootStatement k p v m ↔
      (IsRationalCompleteField k v m → IsAnalyticRegime F p m → ∀ s : F, (∀ b : F, b ^ p ≠ s) →
        ∀ (L : Type u) [Field L] [Algebra F L] [Algebra k L] [IsScalarTower k F L] (y : L),
          y ^ p = algebraMap F L s → IntermediateField.adjoin F {y} = ⊤ →
          ∀ w : Valuation L ℝ≥0, (∀ a, w (algebraMap F L a) = v a) →
            ∃ ζ : Fin (m + 1) → L, IsRationalCoordinateSystem k w ⊤ ζ) := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  constructor
  · intro H hF hreg s hs L _ _ _ _ y hy hgen w hw
    exact ((isGoodElement_iff hw hy hgen).mp (H hF hreg s hs)).2
  · intro H hF hreg s hs
    have : Fact (Irreducible (X ^ p - C s)) := ⟨irreducible_X_pow_sub_C p hs⟩
    have hv := extensionValuation_algebraMap (L := AdjoinRoot (X ^ p - C s))
      (adjoinRoot_pow_mem p s) v
    exact (isGoodElement_iff_adjoinRoot hv).mpr
      (H hF hreg s hs _ _ (adjoinRoot_root_pow p s) (adjoinRoot_adjoin_eq_top p s) _ hv)

end Statement

section SameRoot

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {p : ℕ} [hp : Fact p.Prime] [CharP F p]

/-- **The image of `F(y)` under the Frobenius map of `L`.** If `y ^ p = s`, then the Frobenius map of `L` maps the field `F(y)` onto the image of `F^p(s)` in `L`. -/
theorem adjoin_toSubfield_map_frobenius {s : F} {y : L} (hy : y ^ p = algebraMap F L s) :
    haveI : CharP L p := charP_of_algebra (F := F)
    (IntermediateField.adjoin F {y}).toSubfield.map (frobenius L p) =
      (pthPowerAdjoin p s).map (algebraMap F L) := by
  have : CharP L p := charP_of_algebra (F := F)
  rw [IntermediateField.adjoin_toSubfield, RingHom.map_field_closure, pthPowerAdjoin,
    RingHom.map_field_closure, Set.image_union, Set.image_singleton, Set.image_insert_eq,
    ← Set.range_comp, ← Set.range_comp, Set.union_singleton, frobenius_def, hy]
  congr 2
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, by rw [Function.comp_apply, Function.comp_apply, frobenius_def, map_pow]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, by rw [Function.comp_apply, Function.comp_apply, frobenius_def, map_pow]⟩

/-- **The field `F(s^{1/p})` depends only on `F^p(s)`.** Volume 9, Proposition 6.11.11, part 3, of the handbook, the first claim. Let `y` and `y'` be elements of an extension `L` of `F` with `y ^ p = s` and `y' ^ p = s'`. Then `F(y) = F(y')` if and only if `F^p(s) = F^p(s')`. -/
theorem adjoin_eq_adjoin_iff {s s' : F} {y y' : L} (hy : y ^ p = algebraMap F L s)
    (hy' : y' ^ p = algebraMap F L s') :
    IntermediateField.adjoin F {y} = IntermediateField.adjoin F {y'} ↔
      pthPowerAdjoin p s = pthPowerAdjoin p s' := by
  have : CharP L p := charP_of_algebra (F := F)
  have h₁ := adjoin_toSubfield_map_frobenius hy
  have h₂ := adjoin_toSubfield_map_frobenius hy'
  rw [← IntermediateField.toSubfield_injective.eq_iff, ← map_eq_map_iff (frobenius L p), h₁, h₂,
    map_eq_map_iff]

end SameRoot

section Automorphism

variable {k F F' Γ₀ : Type*} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [LinearOrderedCommGroupWithZero Γ₀]

/-- **The image of `F^p(s)` under an isomorphism.** An isomorphism of fields `σ` maps `F^p(s)` onto `F'^p(σ s)`. -/
theorem pthPowerAdjoin_map (σ : F ≃+* F') (p : ℕ) (s : F) :
    (pthPowerAdjoin p s).map (σ : F →+* F') = pthPowerAdjoin p (σ s) := by
  unfold pthPowerAdjoin
  rw [RingHom.map_field_closure, Set.image_insert_eq, ← Set.range_comp]
  congr 2
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨σ a, by simp⟩
  · rintro ⟨a, rfl⟩
    exact ⟨σ.symm a, by simp⟩

/-- **An isomorphism of valued fields keeps the good elements.** Volume 9, Proposition 6.11.11, part 1, of the handbook, for an isomorphism. Let `σ : F → F'` be an isomorphism of fields over `k` with `v' (σ x) = v x ^ n` and `n ≠ 0`. Then `σ s` is good for `v'` if and only if `s` is good for `v`. -/
theorem isGoodElement_map_iff (σ : F ≃ₐ[k] F') {n : ℕ} (hn : n ≠ 0) {v : Valuation F Γ₀}
    {v' : Valuation F' Γ₀} (hv : ∀ x, v' (σ x) = v x ^ n) {p m : ℕ} (s : F) :
    IsGoodElement k v' p m (σ s) ↔ IsGoodElement k v p m s := by
  have hmap : (pthPowerAdjoin p s).map (σ.toRingEquiv : F →+* F') = pthPowerAdjoin p (σ s) :=
    pthPowerAdjoin_map σ.toRingEquiv p s
  have hrcs : ∀ ζ : Fin (m + 1) → F,
      IsRationalCoordinateSystem k v' (pthPowerAdjoin p (σ s)) (σ ∘ ζ) ↔
        IsRationalCoordinateSystem k v (pthPowerAdjoin p s) ζ := by
    intro ζ
    rw [← hmap]
    exact isRationalCoordinateSystem_map_iff (σ.toRingEquiv : F →+* F') (RingHom.id k)
      Function.surjective_id (fun c => σ.commutes c) hn hv _ ζ
  constructor
  · rintro ⟨hs, ζ', hζ'⟩
    refine ⟨fun b hb => hs (σ b) (by rw [← map_pow, hb]), σ.symm ∘ ζ', (hrcs _).mp ?_⟩
    have hcomp : σ ∘ (σ.symm ∘ ζ') = ζ' := funext fun i => σ.apply_symm_apply _
    rw [hcomp]
    exact hζ'
  · rintro ⟨hs, ζ, hζ⟩
    exact ⟨fun b hb => hs (σ.symm b) (σ.injective (by rw [map_pow, σ.apply_symm_apply, hb])),
      σ ∘ ζ, (hrcs ζ).mpr hζ⟩

/-- **An automorphism of the valued field keeps the set `S`.** Volume 9, Proposition 6.11.11, part 1, of the handbook. If `σ` is an automorphism of `F` over `k` that keeps `v`, then `σ s` is good if and only if `s` is good. -/
theorem isGoodElement_algEquiv_iff (σ : F ≃ₐ[k] F) {v : Valuation F Γ₀}
    (hv : ∀ x, v (σ x) = v x) {p m : ℕ} (s : F) :
    IsGoodElement k v p m (σ s) ↔ IsGoodElement k v p m s :=
  isGoodElement_map_iff σ one_ne_zero (fun x => by rw [pow_one, hv]) s

end Automorphism

section Approximation

variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)

/-- **A nonzero element with a smaller value.** For two nonzero elements `a` and `b`, one of them has a value that is at most `v a` and at most `v b`. -/
theorem exists_valuation_le_min {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ v c ≤ v a ∧ v c ≤ v b := by
  rcases le_total (v a) (v b) with h | h
  · exact ⟨a, ha, le_rfl, h⟩
  · exact ⟨b, hb, h, le_rfl⟩

/-- **The limits of a subfield.** For a subfield `K` of `F`, the elements `z` of `F` that are limits of elements of `K` for `v`: for each `y ≠ 0` there is `c ∈ K` with `v (z - c) < v y`. They form a subfield of `F`. The subfield `K` is dense in a subfield `E` exactly when `K ≤ E ≤ approxSubfield v K` (`denseSubfield_of_le_approxSubfield`). -/
def approxSubfield (K : Subfield F) : Subfield F where
  carrier := {z | ∀ y : F, y ≠ 0 → ∃ c ∈ K, v (z - c) < v y}
  mul_mem' := by
    intro a b ha hb y hy
    by_cases ha0 : a = 0
    · refine ⟨0, K.zero_mem, ?_⟩
      rw [ha0, zero_mul, sub_zero, map_zero]
      exact zero_lt_iff.mpr ((v.ne_zero_iff).mpr hy)
    by_cases hb0 : b = 0
    · refine ⟨0, K.zero_mem, ?_⟩
      rw [hb0, mul_zero, sub_zero, map_zero]
      exact zero_lt_iff.mpr ((v.ne_zero_iff).mpr hy)
    have hva : 0 < v a := zero_lt_iff.mpr ((v.ne_zero_iff).mpr ha0)
    have hvb : 0 < v b := zero_lt_iff.mpr ((v.ne_zero_iff).mpr hb0)
    obtain ⟨e, he, hea, heb⟩ := exists_valuation_le_min v ha0 (div_ne_zero hy hb0)
    obtain ⟨c, hc, h₁⟩ := ha e he
    have hvc : v c = v a := by
      have := v.map_sub_eq_of_lt_right (h₁.trans_le hea)
      rwa [sub_sub_cancel_left, Valuation.map_neg] at this
    obtain ⟨d, hd, h₂⟩ := hb (y / a) (div_ne_zero hy ha0)
    refine ⟨c * d, K.mul_mem hc hd, ?_⟩
    have heq : a * b - c * d = (a - c) * b + c * (b - d) := by ring
    rw [heq]
    refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      have := h₁.trans_le heb
      rwa [map_div₀, lt_div_iff₀ hvb] at this
    · rw [map_mul, hvc, mul_comm]
      rwa [map_div₀, lt_div_iff₀ hva] at h₂
  one_mem' := fun y hy => ⟨1, K.one_mem, by
    rw [sub_self, map_zero]
    exact zero_lt_iff.mpr ((v.ne_zero_iff).mpr hy)⟩
  add_mem' := by
    intro a b ha hb y hy
    obtain ⟨c, hc, h₁⟩ := ha y hy
    obtain ⟨d, hd, h₂⟩ := hb y hy
    refine ⟨c + d, K.add_mem hc hd, ?_⟩
    rw [show a + b - (c + d) = (a - c) + (b - d) by ring]
    exact lt_of_le_of_lt (v.map_add _ _) (max_lt h₁ h₂)
  zero_mem' := fun y hy => ⟨0, K.zero_mem, by
    rw [sub_self, map_zero]
    exact zero_lt_iff.mpr ((v.ne_zero_iff).mpr hy)⟩
  neg_mem' := by
    intro a ha y hy
    obtain ⟨c, hc, h⟩ := ha y hy
    refine ⟨-c, K.neg_mem hc, ?_⟩
    rw [show -a - -c = -(a - c) by ring, Valuation.map_neg]
    exact h
  inv_mem' := by
    intro a ha y hy
    by_cases ha0 : a = 0
    · refine ⟨0, K.zero_mem, ?_⟩
      rw [ha0, inv_zero, sub_zero, map_zero]
      exact zero_lt_iff.mpr ((v.ne_zero_iff).mpr hy)
    have hva : 0 < v a := zero_lt_iff.mpr ((v.ne_zero_iff).mpr ha0)
    obtain ⟨e, he, hea, hey⟩ :=
      exists_valuation_le_min v ha0 (mul_ne_zero hy (mul_ne_zero ha0 ha0))
    obtain ⟨c, hc, h₁⟩ := ha e he
    have hvc : v c = v a := by
      have := v.map_sub_eq_of_lt_right (h₁.trans_le hea)
      rwa [sub_sub_cancel_left, Valuation.map_neg] at this
    have hc0 : c ≠ 0 := (v.ne_zero_iff).mp (by rw [hvc]; exact hva.ne')
    refine ⟨c⁻¹, K.inv_mem hc, ?_⟩
    rw [inv_sub_inv ha0 hc0, map_div₀, map_mul, hvc, Valuation.map_sub_swap,
      div_lt_iff₀ (mul_pos hva hva)]
    have := h₁.trans_le hey
    rwa [map_mul, map_mul] at this

variable {v} in
/-- **The membership in `approxSubfield`.** -/
theorem mem_approxSubfield {K : Subfield F} {z : F} :
    z ∈ approxSubfield v K ↔ ∀ y : F, y ≠ 0 → ∃ c ∈ K, v (z - c) < v y :=
  Iff.rfl

/-- **A subfield is in its limits.** -/
theorem le_approxSubfield (K : Subfield F) : K ≤ approxSubfield v K := by
  intro z hz
  refine mem_approxSubfield.mpr fun y hy => ⟨z, hz, ?_⟩
  rw [sub_self, map_zero]
  exact zero_lt_iff.mpr ((v.ne_zero_iff).mpr hy)

variable {v} in
/-- **Density from the limits.** If `K ≤ E` and each element of `E` is a limit of elements of `K`, then `K` is dense in `E` for the restriction of `v`. -/
theorem denseSubfield_of_le_approxSubfield {K E : Subfield F} (hKE : K ≤ E)
    (hE : E ≤ approxSubfield v K) : DenseSubfield (v.comap E.subtype) (K.comap E.subtype) := by
  intro z y hy
  have hy' : (y : F) ≠ 0 := fun h0 => hy (Subtype.ext h0)
  obtain ⟨c, hc, h⟩ := mem_approxSubfield.mp (hE z.2) y hy'
  exact ⟨⟨c, hKE hc⟩, hc, h⟩

variable {v} in
/-- **The `p`-th powers of limits.** Let `F` have characteristic `p`. If `K` is dense in `F` and `c ^ p ∈ K'` for each `c ∈ K`, then each `p`-th power `x ^ p` is a limit of elements of `K'`. Indeed `x ^ p` is the limit of `c ^ p` with `c ∈ K`. -/
theorem pow_mem_approxSubfield {p : ℕ} [hp : Fact p.Prime] [CharP F p] {K K' : Subfield F}
    (hK : ∀ z y : F, y ≠ 0 → ∃ c ∈ K, v (z - c) < v y) (hpow : ∀ c ∈ K, c ^ p ∈ K') (x : F) :
    x ^ p ∈ approxSubfield v K' := by
  refine mem_approxSubfield.mpr fun y hy => ?_
  obtain ⟨e, he, hey, he1⟩ := exists_valuation_le_min v hy one_ne_zero
  obtain ⟨c, hc, h⟩ := hK x e he
  refine ⟨c ^ p, hpow c hc, ?_⟩
  rw [← sub_pow_char, map_pow]
  have h1 : v (x - c) < 1 := by
    have := h.trans_le he1
    rwa [map_one] at this
  exact (pow_le_of_le_one zero_le h1.le hp.out.ne_zero).trans_lt (h.trans_le hey)

end Approximation

section Coordinate

variable {k F Γ₀ : Type*} [Field k] [Field F] [Algebra k F] [LinearOrderedCommGroupWithZero Γ₀]
  {p : ℕ} [hp : Fact p.Prime] [CharP F p] [CharP k p] [PerfectRing k p] {v : Valuation F Γ₀}

/-- **The entries of a coordinate system are good.** Volume 9, Proposition 6.11.11, part 4, of the handbook. Let `ζ` be a rational coordinate system of `F`, and let `ζ j` be an entry that is not a `p`-th power. Then `ζ j` is good. The coordinate system of `F^p(ζ j)` keeps `ζ j` and replaces each other entry by its `p`-th power. In the handbook the hypothesis on `ζ j` follows from Lemma 6.11.9, part 1, which needs completeness. -/
theorem isGoodElement_coordinate {m : ℕ} {ζ : Fin (m + 1) → F}
    (hζ : IsRationalCoordinateSystem k v ⊤ ζ) (j : Fin (m + 1)) (hj : ∀ b : F, b ^ p ≠ ζ j) :
    IsGoodElement k v p m (ζ j) := by
  obtain ⟨e, he⟩ : ∃ e : Fin (m + 1) → ℕ, e = fun i => if i = j then 1 else p := ⟨_, rfl⟩
  have he0 : ∀ i, e i ≠ 0 := fun i => by
    rw [he]
    dsimp only
    split_ifs
    exacts [one_ne_zero, hp.out.ne_zero]
  have hej : e j = 1 := by rw [he]; simp
  have hei : ∀ i, i ≠ j → e i = p := fun i hi => by rw [he]; simp [hi]
  obtain ⟨ζ', hζ'⟩ : ∃ ζ' : Fin (m + 1) → F, ζ' = fun i => ζ i ^ e i := ⟨_, rfl⟩
  have hζ'i : ∀ i, ζ' i = ζ i ^ e i := fun i => by rw [hζ']
  have hval : ∀ i, v (ζ' i) = v (ζ i) ^ e i := fun i => by rw [hζ'i, map_pow]
  set K := (IntermediateField.adjoin k (Set.range ζ)).toSubfield with hK_def
  set K' := (IntermediateField.adjoin k (Set.range ζ')).toSubfield with hK'_def
  set E := pthPowerAdjoin p (ζ j) with hE_def
  have hmemK' : ∀ i, ζ' i ∈ K' := fun i =>
    (IntermediateField.mem_toSubfield _ _).mpr
      (IntermediateField.subset_adjoin k _ (Set.mem_range_self i))
  have hζj : ζ' j = ζ j := by rw [hζ'i, hej, pow_one]
  -- the `p`-th powers of `k(ζ)` are in `k(ζ')`
  have hpowK' : ∀ i, ζ i ^ p ∈ K' := by
    intro i
    by_cases hi : i = j
    · rw [hi, ← hζj]
      exact K'.pow_mem (hmemK' j) p
    · rw [← hei i hi, ← hζ'i]
      exact hmemK' i
  have hφ : ∀ c : k, frobenius F p (algebraMap k F c) =
      algebraMap k F ((frobeniusEquiv k p : k →+* k) c) := by
    intro c
    change frobenius F p (algebraMap k F c) = algebraMap k F (frobenius k p c)
    rw [frobenius_def, frobenius_def, map_pow]
  have hpowK : ∀ c ∈ K, c ^ p ∈ K' := by
    intro c hc
    have hmap := adjoin_toSubfield_map (frobenius F p) (frobeniusEquiv k p : k →+* k)
      (frobeniusEquiv k p).surjective hφ ζ
    have hle : (IntermediateField.adjoin k (Set.range (frobenius F p ∘ ζ))).toSubfield ≤ K' := by
      intro x hx
      refine IntermediateField.adjoin_le_iff.mpr ?_ hx
      rintro _ ⟨i, rfl⟩
      rw [Function.comp_apply, frobenius_def]
      exact hpowK' i
    have hc' : c ^ p ∈ K.map (frobenius F p) := Subfield.mem_map.mpr ⟨c, hc, frobenius_def p c⟩
    rw [hmap] at hc'
    exact hle hc'
  -- `k(ζ')` is in `F^p(ζ j)`
  have hKE : K' ≤ E := by
    rw [hK'_def, IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨c, rfl⟩
      rw [← frobeniusEquiv_symm_pow_p k p c, map_pow]
      exact pow_mem_pthPowerAdjoin p _ _
    · rintro _ ⟨i, rfl⟩
      by_cases hi : i = j
      · rw [hi, hζj]
        exact self_mem_pthPowerAdjoin p _
      · rw [hζ'i, hei i hi]
        exact pow_mem_pthPowerAdjoin p _ _
  -- `k(ζ)` is dense in `F`
  have hdense : ∀ z y : F, y ≠ 0 → ∃ c ∈ K, v (z - c) < v y := by
    intro z y hy
    obtain ⟨c, hc, h⟩ := hζ.2.2.2.2 ⟨z, trivial⟩ ⟨y, trivial⟩
      (fun h0 => hy (congrArg Subtype.val h0))
    exact ⟨(c : F), hc, h⟩
  have hEC : E ≤ approxSubfield v K' := by
    refine pthPowerAdjoin_le ?_ (pow_mem_approxSubfield hdense hpowK)
    rw [← hζj]
    exact le_approxSubfield v K' (hmemK' j)
  refine ⟨hj, ζ', hKE, ?_, ?_, ?_, denseSubfield_of_le_approxSubfield hKE hEC⟩
  · have hfun : ζ' = fun i => Polynomial.aeval (ζ i) ((Polynomial.X : k[X]) ^ e i) :=
      funext fun i => by rw [map_pow, Polynomial.aeval_X, hζ'i]
    rw [hfun]
    exact hζ.2.1.polynomial_aeval_of_transcendental
      (fun i => (Polynomial.transcendental_X k).pow (Nat.pos_of_ne_zero (he0 i)))
  · intro i
    rw [hval]
    exact pow_ne_zero _ (hζ.2.2.1 i)
  · intro a ha
    have h := hζ.2.2.2.1 (fun i => (e i.succ : ℤ) * a i) (by
      rw [← ha]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hval, ← zpow_natCast, ← zpow_mul])
    funext i
    have hi := congrFun h i
    simp only [Pi.zero_apply] at hi ⊢
    exact (mul_eq_zero.mp hi).resolve_left (by exact_mod_cast he0 i.succ)

/-- **The elements of `F^p`.** In characteristic `p`, an element of the subfield `F^p` is a `p`-th power. -/
theorem exists_pow_eq_of_mem_pthPowers {x : F} (hx : x ∈ pthPowers F p) : ∃ b : F, b ^ p = x := by
  have hle : pthPowers F p ≤ (frobenius F p).fieldRange := by
    unfold pthPowers
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨b, rfl⟩
    exact ⟨b, frobenius_def p b⟩
  obtain ⟨b, hb⟩ := hle hx
  exact ⟨b, by rw [← frobenius_def, hb]⟩

/-- **The sufficient condition after Problem 6.11.13.** Volume 9, Section 6.11 of the handbook. Let `s` be an element that is not a `p`-th power. Assume that there are an automorphism `σ` of `F` over `k` that keeps `v` and a rational coordinate system `ζ` of `F` with `F^p(σ s) = F^p(ζ j)`. Then `s` is good. -/
theorem isGoodElement_of_pthPowerAdjoin_eq_coordinate {m : ℕ} {ζ : Fin (m + 1) → F}
    (hζ : IsRationalCoordinateSystem k v ⊤ ζ) (j : Fin (m + 1)) (σ : F ≃ₐ[k] F)
    (hσ : ∀ x, v (σ x) = v x) {s : F} (hs : ∀ b : F, b ^ p ≠ s)
    (h : pthPowerAdjoin p (σ s) = pthPowerAdjoin p (ζ j)) : IsGoodElement k v p m s := by
  have hσs : ∀ b : F, b ^ p ≠ σ s := fun b hb =>
    hs (σ.symm b) (σ.injective (by rw [map_pow, σ.apply_symm_apply, hb]))
  have hj : ∀ b : F, b ^ p ≠ ζ j := by
    intro b hb
    rw [← hb, pthPowerAdjoin_pow] at h
    obtain ⟨c, hc⟩ := exists_pow_eq_of_mem_pthPowers (h ▸ self_mem_pthPowerAdjoin p (σ s))
    exact hσs c hc
  have hgood := (isGoodElement_coordinate hζ j hj).of_pthPowerAdjoin_eq h.symm hσs
  exact (isGoodElement_algEquiv_iff σ hσ s).mp hgood

end Coordinate

section Distance

variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation F Γ₀}
  {p : ℕ} [hp : Fact p.Prime] [CharP F p]

/-- **A best approximation by a `p`-th power.** Volume 9, Lemma 6.11.12, part 2, of the handbook, without the claim `s ∈ S`. If the value `v (s - b ^ p)` is not the `p`-th power of a value, then `v (s - b ^ p) ≤ v (s - b' ^ p)` for each `b'`. In additive notation this is `ν (s - b' ^ p) ≤ ν (s - b ^ p)`. -/
theorem valuation_sub_pow_le {s b : F} (h : ∀ a : F, v (s - b ^ p) ≠ v a ^ p) (b' : F) :
    v (s - b ^ p) ≤ v (s - b' ^ p) := by
  have heq : s - b' ^ p = (s - b ^ p) + (b - b') ^ p := by rw [sub_pow_char]; ring
  rw [heq, Valuation.map_add_of_distinct_val v (by rw [map_pow]; exact h (b - b'))]
  exact le_max_left _ _

/-- **A better approximation by a `p`-th power.** Volume 9, Lemma 6.11.12, part 3, of the handbook. Let `k` be a perfect field of characteristic `p` in `F`, and assume that for each `x` with `v x = 1` there is `c ∈ k` with `v (x - c) < 1` (the residue field is `k`). If `v (s - b ^ p) = v a ^ p` with `a ≠ 0`, then there is `b'` with `v (s - b' ^ p) < v (s - b ^ p)`. -/
theorem exists_valuation_sub_pow_lt {k : Type*} [Field k] [Algebra k F] [CharP k p]
    [PerfectRing k p] (hres : ∀ x : F, v x = 1 → ∃ c : k, v (x - algebraMap k F c) < 1)
    {s b a : F} (ha : a ≠ 0) (h : v (s - b ^ p) = v a ^ p) :
    ∃ b' : F, v (s - b' ^ p) < v (s - b ^ p) := by
  have hap : a ^ p ≠ 0 := pow_ne_zero p ha
  have hvap : 0 < v (a ^ p) := zero_lt_iff.mpr ((v.ne_zero_iff).mpr hap)
  obtain ⟨c, hc⟩ := hres ((s - b ^ p) / a ^ p) (by
    rw [map_div₀, map_pow, h, div_self (pow_ne_zero p ((v.ne_zero_iff).mpr ha))])
  obtain ⟨d, rfl⟩ := surjective_frobenius k p c
  refine ⟨b + algebraMap k F d * a, ?_⟩
  have hx : a ^ p * ((s - b ^ p) / a ^ p) = s - b ^ p := by field_simp
  have heq : s - (b + algebraMap k F d * a) ^ p =
      a ^ p * ((s - b ^ p) / a ^ p - algebraMap k F (frobenius k p d)) := by
    rw [add_pow_char, mul_pow, frobenius_def, map_pow, mul_sub, hx]
    ring
  rw [heq, map_mul, h, ← map_pow]
  exact mul_lt_of_lt_one_right hvap hc

/-- **The dichotomy for the distance to the `p`-th powers.** Volume 9, Lemma 6.11.12, parts 2 to 4, of the handbook, without the claim `s ∈ S`. Let `s` be an element that is not a `p`-th power, under the hypotheses of `exists_valuation_sub_pow_lt`. Then `b` gives the smallest value `v (s - b ^ p)` if and only if `v (s - b ^ p)` is not the `p`-th power of a value. So if no value `v (s - b ^ p)` is outside the `p`-th powers, then the smallest value is not attained. -/
theorem forall_valuation_sub_pow_le_iff {k : Type*} [Field k] [Algebra k F] [CharP k p]
    [PerfectRing k p] (hres : ∀ x : F, v x = 1 → ∃ c : k, v (x - algebraMap k F c) < 1)
    {s : F} (hs : ∀ b : F, b ^ p ≠ s) (b : F) :
    (∀ b' : F, v (s - b ^ p) ≤ v (s - b' ^ p)) ↔ ∀ a : F, v (s - b ^ p) ≠ v a ^ p := by
  refine ⟨fun H a ha => ?_, fun h => valuation_sub_pow_le h⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow hp.out.ne_zero, v.zero_iff, sub_eq_zero] at ha
    exact hs b ha.symm
  obtain ⟨b', hb'⟩ := exists_valuation_sub_pow_lt hres ha0 ha
  exact (not_le.mpr hb') (H b')

end Distance

section Index

/-- **The index of the `n`-th powers.** Let `G` be a commutative group in which `x ↦ x ^ n` is injective, and let `H ≤ K` be subgroups with `K ^ n ≤ H` and `[K : H]` finite. Then `[H : H ^ n] = [K : K ^ n]`. -/
theorem relIndex_map_pow_eq {G : Type*} [CommGroup G] {n : ℕ}
    (hinj : Function.Injective (powMonoidHom n : G →* G)) {H K : Subgroup G} (hHK : H ≤ K)
    (hK : K.map (powMonoidHom n) ≤ H) (hfin : H.relIndex K ≠ 0) :
    (H.map (powMonoidHom n)).relIndex H = (K.map (powMonoidHom n)).relIndex K := by
  have h₁ : (H.map (powMonoidHom n)).relIndex (K.map (powMonoidHom n)) = H.relIndex K :=
    Subgroup.relIndex_map_map_of_injective H K hinj
  have hPHK : H.map (powMonoidHom n) ≤ K.map (powMonoidHom n) := Subgroup.map_mono hHK
  have e₁ := Subgroup.relIndex_mul_relIndex _ _ _ (hPHK.trans hK) hHK
  have e₂ := Subgroup.relIndex_mul_relIndex _ _ _ hPHK (hK.trans hHK)
  rw [← e₂, h₁, mul_comm] at e₁
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hfin) e₁

/-- **The value group in the units.** For a valuation `v` of a field, a unit `u` of `Γ₀` is in the value group of `v` if and only if `u` is a value of `v`. -/
theorem mem_valueGroup_iff {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) (u : Γ₀ˣ) :
    u ∈ (v : F →*₀ Γ₀).valueGroup ↔ (u : Γ₀) ∈ Set.range v := by
  rw [← SetLike.mem_coe, ← MonoidWithZeroHom.valueMonoid_eq_valueGroup']
  rfl

/-- **The index after a step.** Volume 9, Proposition 6.12.1, part 1, of the handbook. Let `L` be an extension of `F` with `u ^ p ∈ F` for each `u ∈ L` (for example `L = F(s^{1/p})`), and let the valuation `w` of `L` extend `v`. Let `Γ` and `Γ'` be the value groups, as subgroups of the units of `Γ₀`. If `[Γ' : Γ]` is finite, then `[Γ : Γ ^ p] = [Γ' : Γ' ^ p]`. In additive notation this is `[Γ : pΓ] = [Γ' : pΓ']`. -/
theorem relIndex_valueGroup_eq {F L Γ₀ : Type*} [Field F] [Field L] [Algebra F L]
    [LinearOrderedCommGroupWithZero Γ₀] {p : ℕ} (hp : p ≠ 0) {v : Valuation F Γ₀}
    {w : Valuation L Γ₀} (hw : ∀ a, w (algebraMap F L a) = v a)
    (h : ∀ u : L, u ^ p ∈ Set.range (algebraMap F L))
    (hfin : (v : F →*₀ Γ₀).valueGroup.relIndex (w : L →*₀ Γ₀).valueGroup ≠ 0) :
    ((v : F →*₀ Γ₀).valueGroup.map (powMonoidHom p)).relIndex (v : F →*₀ Γ₀).valueGroup =
      ((w : L →*₀ Γ₀).valueGroup.map (powMonoidHom p)).relIndex
        (w : L →*₀ Γ₀).valueGroup := by
  have hinj : Function.Injective (powMonoidHom p : Γ₀ˣ →* Γ₀ˣ) := by
    intro x y hxy
    have hxy' : (x : Γ₀) ^ p = (y : Γ₀) ^ p := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val]
      exact congrArg Units.val hxy
    exact Units.ext ((pow_eq_pow_iff hp).mp hxy')
  refine relIndex_map_pow_eq hinj ?_ ?_ hfin
  · intro u hu
    obtain ⟨a, ha⟩ := (mem_valueGroup_iff v u).mp hu
    exact (mem_valueGroup_iff w u).mpr ⟨algebraMap F L a, by rw [hw, ha]⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu⟩ := (mem_valueGroup_iff w x).mp hx
    obtain ⟨a, ha⟩ := h u
    refine (mem_valueGroup_iff v _).mpr ⟨a, ?_⟩
    rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, ← hu, ← map_pow, ← ha, hw]

end Index

end T3StepCriterion

end Singularity
